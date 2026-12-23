/-
The charge of the complex of a closed braid.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.EdgeClasses
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.EdgeLevels
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Signs

/-!
# The charge of the complex of a closed braid

The charges of `QuantumHyperbolic.BraidComplex` form an integral charge for the edges of the
diagram but the cut one, the edge of the poles in the outer face and the edges from the ends of
the cut edge to the poles: `2` around every edge but these, and `0` around these.  Along a loop
the parity is seen from a potential of the faces and from the signs of the tetrahedra.

## Main definitions

* `QuantumHyperbolic.BraidComplex.tetCharge`: the charge on the edges of the tetrahedra.
* `QuantumHyperbolic.BraidComplex.linkEdges`: the edges of charge total zero.

## Main results

* `QuantumHyperbolic.BraidComplex.isIntegralCharge`: the integral charge.
-/

noncomputable section

open TuraevViro Finset
open scoped Classical

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The charge of an edge of a tetrahedron. -/
def tetCharge (t : Tet w) (s : TetEdge) : ℤ := charge w t (edgePair s).1

/-- The labels of the edges in the link. -/
def IsLinkLabel : EdgeLabel w → Prop
  | .crossing _ => False
  | .edge e => isCut w e = false
  | .poleCrossing z c => isCut w (edgeAt w (c, z, !sgn w c)) = true
  | .poleEnd h => isCut w (edgeAt w h) = true ∧ h.2.1 ≠ isOver w h
  | .region _ => False
  | .outer => True
  | .centre => False

/-- The three charges of a tetrahedron have sum one. -/
theorem charge_sum (t : Tet w) : charge w t 0 + charge w t 1 + charge w t 2 = 1 := by
  rcases t with k | ⟨e, s⟩
  · simp [charge]; ring
  · cases hr : reversed w e <;> simp [charge, hr]; ring

/-- The contribution of the edge at an end to the total of a pole and the point there. -/
def endCharge (z : Bool) (h : End w) : ℤ :=
  if h.2.1 = z ∧ isCut w (edgeAt w h) = true then -1 else 1

/-- The total of the charges of the places with one label. -/
def labelTotal (ℓ : EdgeLabel w) : ℤ :=
  ∑ t : Tet w, ∑ p : Fin 3 × Bool, if pairLabel w t p = ℓ then charge w t p.1 else 0

/-- Sums over the two ends of all edges are sums over all ends. -/
theorem sum_ends (F : End w → ℤ) : ∑ e : Edge w, (F (source w e) + F (target w e)) = ∑ h, F h := by
  rw [← (endEquiv (w := w)).sum_comp F, Fintype.sum_sum_type, sum_add_distrib]
  rfl

/-- The pole edges of the tetrahedra of the edges, by ends. -/
theorem sum_pole_edge (ℓ : EdgeLabel w) (z : Bool) :
    ∑ x : Edge w × Bool, ((if poleLabel w z (endAt w (.inr x) z) = ℓ
        then charge w (.inr x) 1 else 0) +
      if poleLabel w z (endAt w (.inr x) !z) = ℓ then charge w (.inr x) 2 else 0) =
      ∑ h, if poleLabel w z h = ℓ then endCharge w z h else 0 := by
  rw [← sum_ends w fun h => if poleLabel w z h = ℓ then endCharge w z h else 0,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  cases z <;> cases hr : reversed w e <;> cases hc : isCut w e <;> cases hw : wraps w e <;>
    simp [endAt, endCharge, charge, hr, hc, hw, edgeAt_source, edgeAt_target, target_snd_fst,
      show (source w e).2.1 = true from rfl] <;>
    split_ifs <;> simp

/-- The edges of the poles in the corners of positive charge. -/
theorem sum_region_corner (ℓ : EdgeLabel w) :
    ∑ k : Fin w.length × Bool × Bool,
      (if regionLabel w (.inl k) = ℓ then charge w (.inl k) 0 else 0) =
      ∑ c, if .region c = ℓ then 2 else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  simp [charge, regionLabel, cornerStrip,
    regionAt_of_starts w (K := gen w c + 1) (Nat.succ_ne_zero _) (gen_succ_lt c) (c := c) rfl]

/-- A sum with cancelling neighbours. -/
theorem sum_range_telescope (f : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ range (m + 1), (f (j + 1) - if j = 0 then 0 else f j) = f (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; simp

/-- The edges of the poles in the tetrahedra of the edges. -/
theorem sum_region_edge (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) (hn : 2 ≤ n)
    (ℓ : EdgeLabel w) :
    ∑ x : Edge w × Bool,
      (if regionLabel w (.inr x) = ℓ then charge w (.inr x) 0 else 0) =
      if .centre = ℓ then 2 else 0 := by
  obtain ⟨c₀, -⟩ := hgen 0 (by omega)
  set c : Fin w.length := ⟨0, c₀.pos⟩
  set R : ℕ → EdgeLabel w := fun K => regionAt w K (prev w c)
  set f : ℕ → ℤ := fun K => if R K = ℓ then 2 else 0
  set g : Edge w → ℤ := fun e => f (slot w (source w e) + 1) -
    if slot w (source w e) = 0 then 0 else f (slot w (source w e))
  have hiff : ∀ e : Edge w, wraps w e = true ↔
      ∃ k, 0 < k ∧ k ≤ offset w e ∧ later w e.1 k = c := by
    intro e
    simp only [wraps, decide_eq_true_eq]
    have := e.1.isLt
    constructor
    · intro h
      refine ⟨w.length - e.1.val, by omega, by omega, Fin.ext ?_⟩
      show (e.1.val + (w.length - e.1.val)) % w.length = 0
      rw [Nat.add_sub_cancel' (by omega), Nat.mod_self]
    · rintro ⟨k, h0, hk, he⟩
      by_contra hlt
      have h := congrArg Fin.val he
      change (e.1.val + k) % w.length = 0 at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  have hterm : ∀ e : Edge w,
      ∑ s, (if regionLabel w (.inr (e, s)) = ℓ then charge w (.inr (e, s)) 0 else 0) =
        if wraps w e = true then g e else 0 := by
    intro e
    rw [Fintype.sum_bool]
    cases hw : wraps w e
    · have hc : isCut w e = false := by simp [isCut, hw]
      cases hr : reversed w e <;> simp [charge, hw, hc, hr]
    · obtain ⟨k, h0, hk, he⟩ := (hiff e).1 hw
      have hreg : ∀ s : Bool, regionLabel w (.inr (e, s)) = R (slot w (source w e) + s.toNat) :=
        fun s => by
          have hp : prev w c = later w e.1 (k - 1) := by
            rw [prev, ← he, later_later, show k + (w.length - 1) = k - 1 + w.length by
              have := e.1.pos; omega, later_add_length]
          show regionAt w _ e.1 = regionAt w _ (prev w c)
          rw [hp]
          exact (regionAt_later w hgen fun j hj hle =>
            not_starts_of_lt w s rfl hj (by omega)).symm
      simp only [hreg, Bool.toNat_true, Bool.toNat_false, add_zero]
      by_cases h0' : slot w (source w e) = 0
      · have hc : isCut w e = true := by simp [isCut, hw, h0']
        cases hr : reversed w e <;> simp [charge, hc, hr, g, f, h0']
      · have hc : isCut w e = false := by simp [isCut, h0']
        cases hr : reversed w e <;> simp [charge, hc, hr, g, f, h0'] <;> split_ifs <;> simp
  have hreindex : ∑ e ∈ univ.filter (fun e => wraps w e = true), g e =
      ∑ m ∈ range n, (f (m + 1) - if m = 0 then 0 else f m) := by
    refine sum_bij (fun e _ => slot w (source w e))
      (fun e _ => mem_range.2 (slot_lt _)) (fun e he e' he' h => ?_) (fun m hm => ?_)
      fun e _ => rfl
    · rw [mem_filter] at he he'
      exact (existsUnique_passing w c ⟨e.1, meetsSlot_slot w (source w e)⟩).unique
        ⟨rfl, (hiff e).1 he.2⟩ ⟨h.symm, (hiff e').1 he'.2⟩
    · rw [mem_range] at hm
      have hmeet : ∃ c', MeetsSlot w c' m := by
        rcases Nat.lt_or_ge (m + 1) n with h | h
        · obtain ⟨c', hc'⟩ := hgen m h; exact ⟨c', Or.inl hc'⟩
        · obtain ⟨c', hc'⟩ := hgen (m - 1) (by omega); exact ⟨c', Or.inr (by omega)⟩
      obtain ⟨e, he, hk⟩ := (existsUnique_passing w c hmeet).exists
      exact ⟨e, mem_filter.2 ⟨mem_univ _, (hiff e).2 hk⟩, he⟩
  rw [Fintype.sum_prod_type]
  simp only [hterm]
  have htel := sum_range_telescope f (n - 1)
  rw [Nat.sub_add_cancel (by omega)] at htel
  rw [← sum_filter, hreindex, htel]
  simp [f, R, regionAt, show n ≠ 0 by omega]

/-- The parts of a total. -/
theorem labelTotal_eq (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) (hn : 2 ≤ n)
    (ℓ : EdgeLabel w) :
    labelTotal w ℓ = (∑ c, if .region c = ℓ then 2 else 0) + (if .centre = ℓ then 2 else 0) +
      (∑ c, if .crossing c = ℓ then 2 else 0) +
      (∑ e, if .edge e = ℓ then (if isCut w e = true then 2 else 0) else 0) +
      ∑ z : Bool, ((∑ k : Fin w.length × Bool × Bool,
          ((if .poleCrossing z k.1 = ℓ then charge w (.inl k) 1 else 0) +
            if .poleEnd (cornerEnd w k !z) = ℓ then charge w (.inl k) 2 else 0)) +
        ∑ h, if poleLabel w z h = ℓ then endCharge w z h else 0) := by
  have hp : ∀ t, (∑ p : Fin 3 × Bool, if pairLabel w t p = ℓ then charge w t p.1 else 0) =
      ((if regionLabel w t = ℓ then charge w t 0 else 0) +
        if spanLabel w t = ℓ then charge w t 0 else 0) +
      ∑ z : Bool, ((if poleLabel w z (endAt w t z) = ℓ then charge w t 1 else 0) +
        if poleLabel w z (endAt w t !z) = ℓ then charge w t 2 else 0) := fun t => by
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, pairLabel]
    ring
  have hspan : ∑ k : Fin w.length × Bool × Bool,
      (if spanLabel w (.inl k) = ℓ then charge w (.inl k) 0 else 0) =
      ∑ c, if .crossing c = ℓ then 2 else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type]
    simp [spanLabel, charge]
  have hedge : ∑ x : Edge w × Bool,
      (if spanLabel w (.inr x) = ℓ then charge w (.inr x) 0 else 0) =
      ∑ e, if .edge e = ℓ then (if isCut w e = true then 2 else 0) else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    cases hr : reversed w e <;> cases hc : isCut w e <;> cases hw : wraps w e <;>
      simp [spanLabel, charge, hr, hc, hw] <;> split_ifs <;> simp
  have hcorner : ∀ (z : Bool) (k : Fin w.length × Bool × Bool),
      poleLabel w z (endAt w (.inl k) z) = .poleCrossing z k.1 ∧
        poleLabel w z (endAt w (.inl k) !z) = .poleEnd (cornerEnd w k !z) := fun z k => by
    cases z <;> simp [endAt, poleLabel, isOver_cornerEnd, cornerEnd_fst]
  have hpoles : ∀ z, ∑ t : Tet w,
      ((if poleLabel w z (endAt w t z) = ℓ then charge w t 1 else 0) +
        if poleLabel w z (endAt w t !z) = ℓ then charge w t 2 else 0) =
      (∑ k : Fin w.length × Bool × Bool,
          ((if .poleCrossing z k.1 = ℓ then charge w (.inl k) 1 else 0) +
            if .poleEnd (cornerEnd w k !z) = ℓ then charge w (.inl k) 2 else 0)) +
        ∑ h, if poleLabel w z h = ℓ then endCharge w z h else 0 := fun z => by
    rw [Fintype.sum_sum_type, sum_pole_edge]
    simp only [(hcorner _ _).1, (hcorner _ _).2]
  rw [labelTotal, sum_congr rfl fun t _ => hp t, sum_add_distrib,
    sum_comm (s := (univ : Finset (Tet w))), sum_congr rfl fun z _ => hpoles z, sum_add_distrib,
    Fintype.sum_sum_type, Fintype.sum_sum_type, sum_region_corner, sum_region_edge w hgen hn,
    hspan, hedge, sum_add_distrib]
  ring

/-- The total is zero on the link and two elsewhere. -/
theorem labelTotal_eq_ite (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) (hn : 2 ≤ n)
    (ℓ : EdgeLabel w) : labelTotal w ℓ = if IsLinkLabel w ℓ then 0 else 2 := by
  rw [labelTotal_eq w hgen hn]
  have hno : (∀ z c, ℓ ≠ .poleCrossing z c) → (∀ h, ℓ ≠ .poleEnd h) → ∀ z,
      (∑ h, if poleLabel w z h = ℓ then endCharge w z h else 0) = 0 := fun h1 h2 z =>
    sum_eq_zero fun h _ => if_neg fun e => by
      cases hb : (z == isOver w h) <;> simp [poleLabel, hb] at e
      exacts [h2 _ e.symm, h1 _ _ e.symm]
  cases ℓ with
  | crossing c => simp [IsLinkLabel, hno (by simp) (by simp)]
  | edge e =>
    simp [IsLinkLabel, hno (by simp) (by simp)]
    rcases Bool.eq_false_or_eq_true (isCut w e) with hc | hc <;> simp [hc]
  | region c => simp [IsLinkLabel, hno (by simp) (by simp)]
  | outer => simp [IsLinkLabel, hno (by simp) (by simp)]
  | centre => simp [IsLinkLabel, hno (by simp) (by simp)]
  | poleCrossing z c =>
    have hiff : ∀ z' h, poleLabel w z' h = .poleCrossing z c ↔
        z' = z ∧ h.1 = c ∧ isOver w h = z := fun z' h => by
      cases z' <;> cases z <;> cases ho : isOver w h <;> simp [poleLabel, ho]
    simp only [hiff]
    have hk : ∀ z' : Bool, (∑ k : Fin w.length × Bool × Bool,
        if EdgeLabel.poleCrossing z' k.1 = .poleCrossing z c then charge w (.inl k) 1 else 0) =
          0 := by
      intro z'
      rw [Fintype.sum_prod_type, sum_eq_zero fun c' _ => ?_]
      rw [Fintype.sum_prod_type]
      by_cases h : EdgeLabel.poleCrossing z' c' = EdgeLabel.poleCrossing (w := w) z c <;>
        simp [h, charge]
    simp only [sum_add_distrib, hk]
    simp [IsLinkLabel, ite_and, Fintype.sum_prod_type]
    cases z <;> rcases Bool.eq_false_or_eq_true (sgn w c) with hs | hs <;>
      simp [endCharge, isOver, hs, sum_add_distrib] <;>
      split_ifs <;> simp_all
  | poleEnd h =>
    have hiff : ∀ z' h', poleLabel w z' h' = .poleEnd h ↔ z' = (!isOver w h) ∧ h' = h :=
      fun z' h' => by
        constructor
        · intro e
          cases hb : (z' == isOver w h') <;> simp [poleLabel, hb] at e
          subst e
          refine ⟨?_, rfl⟩
          revert hb
          cases z' <;> cases isOver w h' <;> simp
        · rintro ⟨rfl, rfl⟩
          cases ho : isOver w h' <;> simp [poleLabel, ho]
    have hk : ∀ z' : Bool, (∑ k : Fin w.length × Bool × Bool,
        if EdgeLabel.poleEnd (cornerEnd w k !z') = .poleEnd h then charge w (.inl k) 2 else 0) =
        if z' = (!isOver w h) then 1 else 0 := by
      intro z'
      by_cases hz : z' = (!isOver w h)
      · subst hz
        have hset : univ.filter (fun k : Fin w.length × Bool × Bool =>
            cornerEnd w k (isOver w h) = h) = {cornerOf w h false, cornerOf w h true} := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · intro e
            have := cornerOf_cornerEnd w k (isOver w h)
            rw [e] at this
            cases hb : k.2.1 <;> rw [hb] at this
            exacts [Or.inl this.symm, Or.inr this.symm]
          · rintro (rfl | rfl) <;> exact cornerEnd_self w h _
        simp only [EdgeLabel.poleEnd.injEq, Bool.not_not, if_true]
        rw [← sum_filter, hset, sum_pair (by simp [cornerOf])]
        simp [cornerOf, charge]
      · rw [if_neg hz, sum_eq_zero fun k _ => if_neg fun e => hz ?_]
        injection e with e
        rw [← e, isOver_cornerEnd, Bool.not_not]
    simp only [sum_add_distrib, hk, hiff, ite_and]
    simp [IsLinkLabel, endCharge]
    rcases Bool.eq_false_or_eq_true (isOver w h) with ho | ho <;>
      rcases Bool.eq_false_or_eq_true h.2.1 with hl | hl <;>
      rcases Bool.eq_false_or_eq_true (isCut w (edgeAt w h)) with hc | hc <;> simp [ho, hl, hc]

/-- The potential of a face. -/
def potential : Face w → ZMod 2
  | .atCrossing h => gen w h.1
  | .atPoles h i => slot w h + i.toNat
  | .atEdge e _ => slot w (source w e) + (isCut w e).toNat + (reversed w e).toNat

/-- The parity of a charge from the two faces off the edge. -/
theorem parity_charge (t : Tet w) (a b : Fin 4) (s : TetEdge) (hab : a ≠ b) (ha : a ∉ s.1)
    (hb : b ∉ s.1) :
    (tetCharge w t s : ZMod 2) =
      potential w (face w t a) + potential w (face w t b) + 1 + (a : ℕ) + (b : ℕ) := by
  have key : ∀ (a b : Fin 4) (s : TetEdge), a ≠ b → a ∉ s.1 → b ∉ s.1 →
      (edgePair s).1 = ![![0, 0, 2, 1], ![0, 0, 1, 2], ![2, 1, 0, 0], ![1, 2, 0, 0]] a b := by
    decide
  rw [tetCharge, key a b s hab ha hb]
  rcases t with ⟨c, b', v⟩ | ⟨e, s'⟩
  · fin_cases a <;> fin_cases b <;>
      first
        | exact absurd rfl hab
        | (cases b' <;> cases v <;> cases hs : sgn w c <;>
            simp [charge, potential, face, cornerEnd, cornerSide, slot, hs] <;>
            generalize (gen w c : ZMod 2) = g <;> revert g <;> decide)
  · fin_cases a <;> fin_cases b <;>
      first
        | exact absurd rfl hab
        | (cases s' <;> cases hr : reversed w e <;> cases hc : isCut w e <;>
            cases hw : wraps w e <;>
            simp [charge, potential, face, slot_target, hr, hc, hw] <;>
            generalize (slot w (source w e) : ZMod 2) = m <;> revert m <;> decide)

/-- The signs on the two sides of a face differ as the places do. -/
theorem isPos_side (f : Face w) (b : Bool) :
    ((isPos w (side w (f, !b)).1).toNat : ZMod 2) =
      (isPos w (side w (f, b)).1).toNat + 1 + ((side w (f, b)).2 : ℕ) +
        ((side w (f, !b)).2 : ℕ) := by
  have key : ∀ (p q : Bool) (a a' : Fin 4),
      (-1 : ℤ) ^ a.val * (bif p then 1 else -1) + (-1 : ℤ) ^ a'.val * (bif q then 1 else -1) = 0 →
        (q.toNat : ZMod 2) = p.toNat + 1 + (a : ℕ) + (a' : ℕ) ∧
          (p.toNat : ZMod 2) = q.toNat + 1 + (a' : ℕ) + (a : ℕ) := by decide
  cases b
  exacts [(key _ _ _ _ (isPos_cancels w f)).1, (key _ _ _ _ (isPos_cancels w f)).2]

/-- Along a closed sequence of glued tetrahedra the charge of the edges off the two faces is
even. -/
theorem even_sum_loop {m : ℕ} [NeZero m] (tet : Fin m → Tet w) (enter leave : Fin m → Fin 4)
    (s : Fin m → TetEdge) (hne : ∀ i, enter i ≠ leave i)
    (hglue : ∀ i, ∃ (f : Face w) (b : Bool), side w (f, b) = (tet i, leave i) ∧
      side w (f, !b) = (tet (i + 1), enter (i + 1)))
    (hs : ∀ i, enter i ∉ (s i).1 ∧ leave i ∉ (s i).1) :
    Even (∑ i, tetCharge w (tet i) (s i)) := by
  have hstep : ∀ i, face w (tet (i + 1)) (enter (i + 1)) = face w (tet i) (leave i) ∧
      ((isPos w (tet (i + 1))).toNat : ZMod 2) =
        (isPos w (tet i)).toNat + 1 + (leave i : ℕ) + (enter (i + 1) : ℕ) := fun i => by
    obtain ⟨f, b, h1, h2⟩ := hglue i
    refine ⟨?_, ?_⟩
    · rw [← side_symm_fst, ← side_symm_fst, ← h1, ← h2, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
    · have := isPos_side w f b
      rwa [h1, h2] at this
  have hshift : ∀ g : Fin m → ZMod 2, ∑ i, g (i + 1) = ∑ i, g i := fun g =>
    Equiv.sum_comp (Equiv.addRight (1 : Fin m)) g
  have hpos := hshift fun i => ((isPos w (tet i)).toNat : ZMod 2)
  simp only [(hstep _).2, sum_add_distrib] at hpos
  rw [hshift fun i => ((enter i : ℕ) : ZMod 2)] at hpos
  have hpsi := hshift fun i => potential w (face w (tet i) (enter i))
  simp only [(hstep _).1] at hpsi
  have hsum : ((∑ i, tetCharge w (tet i) (s i) : ℤ) : ZMod 2) = 0 := by
    push_cast
    rw [sum_congr rfl fun i _ =>
      parity_charge w (tet i) _ _ (s i) (hne i) (hs i).1 (hs i).2]
    simp only [sum_add_distrib]
    rw [hpsi, CharTwo.add_self_eq_zero]
    linear_combination hpos
  exact even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hsum)

variable {M : Type*} [TopologicalSpace M]
  (φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ M)

/-- The edges of the link. -/
def linkEdges : Set (tri w φ).Edge :=
  {E | ∃ (t : Tet w) (s : TetEdge), (tri w φ).edge t s = E ∧ IsLinkLabel w (edgeLabel w t s)}

/-- An edge is in the link when its label is. -/
theorem edge_mem_linkEdges_iff (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) (t : Tet w)
    (s : TetEdge) : (tri w φ).edge t s ∈ linkEdges w φ ↔ IsLinkLabel w (edgeLabel w t s) :=
  ⟨fun ⟨_, _, e, h⟩ => edgeLabel_eq_of_edge_eq w φ hgen e ▸ h, fun h => ⟨t, s, rfl, h⟩⟩

/-- **The charge is an integral charge.** -/
theorem isIntegralCharge (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) (hn : 2 ≤ n) :
    IsIntegralCharge (tri w φ) (linkEdges w φ) (tetCharge w) := by
  refine ⟨?_, ?_, fun E => ?_, ?_⟩
  · have key : ∀ s s' : TetEdge, Disjoint s.1 s'.1 → (edgePair s).1 = (edgePair s').1 := by decide
    exact fun t s s' h => congrArg (charge w t) (key s s' h)
  · intro t a
    rw [sum_filter, ← edgePair.symm.sum_comp]
    simp only [tetCharge, Equiv.apply_symm_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_bool]
    have := charge_sum w t
    fin_cases a <;> simp [edgePair, pairEdge] <;> omega
  · obtain ⟨⟨t₀, s₀⟩, rfl⟩ := Quot.exists_rep E
    rw [show (Quot.mk _ (t₀, s₀) : (tri w φ).Edge) = (tri w φ).edge t₀ s₀ from rfl]
    refine Eq.trans ?_ ((labelTotal_eq_ite w hgen hn (edgeLabel w t₀ s₀)).trans
      (if_congr (edge_mem_linkEdges_iff w φ hgen t₀ s₀).symm rfl rfl))
    rw [labelTotal]
    show ∑ x ∈ (univ : Finset (Tet w × TetEdge)).filter
        (fun x => (tri w φ).edge x.1 x.2 = (tri w φ).edge t₀ s₀), tetCharge w x.1 x.2 = _
    rw [show (univ : Finset (Tet w × TetEdge)).filter
        (fun x => (tri w φ).edge x.1 x.2 = (tri w φ).edge t₀ s₀) =
        univ.filter fun x => edgeLabel w x.1 x.2 = edgeLabel w t₀ s₀ from
      filter_congr fun x _ => edge_eq_iff w φ hgen]
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [← edgePair.symm.sum_comp]
    simp only [tetCharge, edgeLabel, Equiv.apply_symm_apply]
    exact sum_congr (Finset.ext fun x => by simp) fun x _ => rfl
  · intro m _ tet enter leave s hloop hs
    exact even_sum_loop w tet enter leave s (fun i => (hloop i).1)
      (fun i => (hloop i).2) hs

end QuantumHyperbolic.BraidComplex

end
