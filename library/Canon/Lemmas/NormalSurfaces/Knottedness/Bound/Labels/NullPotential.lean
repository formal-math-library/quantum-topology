/-
The potential of a named class of class zero.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.Stacks

/-!
# The potential of a class of class zero

A class of named curves of class zero gives the gaps a potential, which rises by the class across
its points, is kept along arcs and edges, and is kept across glued gaps where the labelling has no
defect.

## Main results

* `NormalSurfaces.Knottedness.PatternedComplex.Pattern.exists_potential`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Function

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- The points of one dart are the numbers below its count. -/
private theorem sum_dart (F : Point P.count → ℤ) (d : Fin C.size) :
    ∑ p : Point P.count with p.1 = d, F p = ∑ i : Fin (P.count d), F ⟨d, i⟩ := by
  rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single d
    (fun e _ he => Finset.sum_eq_zero fun i _ => if_neg he)
    fun hn => absurd (Finset.mem_univ d) hn]
  exact Finset.sum_congr rfl fun i _ => if_pos rfl

/-- The signed weight below a gap. -/
private def signedBelow (P : C.Pattern) (s : Point P.count → Bool) (m : Point P.count → ℤ)
    (x : Place P.count) : ℤ :=
  ∑ p : Point P.count with p.1 = x.1 ∧ p.2.1 < x.2.1, sideSign (s p) * m p

/-- The potential of a gap. -/
private def gapValue (P : C.Pattern) (s : Point P.count → Bool) (m : Point P.count → ℤ)
    (g : Fin C.size → ℤ) (x : Place P.count) : ℤ :=
  g x.1 + signedBelow P s m x

variable {m : Point P.count → ℤ} {g : Fin C.size → ℤ}
  (hg : ∀ d e, C.vertexSetoid d e → g d = g e)
  (hgw : ∀ d, g (C.next d) = g d + ∑ p : Point P.count with p.1 = d, sideSign (s p) * m p)

/-- The potential rises across a point in its upper direction. -/
private theorem gapValue_upperGap (p : Point P.count) :
    gapValue P s m g (P.upperGap s p) = gapValue P s m g (P.lowerGap s p) + m p := by
  have h : signedBelow P s m p.place =
      signedBelow P s m (P.gapBefore p) + sideSign (s p) * m p := by
    have hset : (Finset.univ.filter fun q : Point P.count =>
        q.1 = p.place.1 ∧ q.2.1 < p.place.2.1) =
        insert p (Finset.univ.filter fun q : Point P.count =>
          q.1 = (P.gapBefore p).1 ∧ q.2.1 < (P.gapBefore p).2.1) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc]
      refine ⟨fun ⟨e, hlt⟩ => ?_, ?_⟩
      · rcases (Nat.le_of_lt_succ hlt).lt_or_eq with hlt' | heq
        · exact Or.inr ⟨e, hlt'⟩
        · exact Or.inl (Point.ext_val e heq)
      · rintro (rfl | ⟨e, hlt⟩)
        · exact ⟨rfl, Nat.lt_succ_self _⟩
        · exact ⟨e, Nat.lt_succ_of_lt hlt⟩
    rw [signedBelow, hset, Finset.sum_insert fun e =>
      Nat.lt_irrefl _ (Finset.mem_filter.1 e).2.2, add_comm]
    rfl
  cases hsp : s p
  · rw [upperGap_of_down hsp, lowerGap, upperGap_of_up (by simp [hsp])]
    simp only [gapValue, h, hsp, sideSign, Bool.false_eq_true, if_false]
    simp only [Point.place, gapBefore]
    ring
  · rw [upperGap_of_up hsp, lowerGap, upperGap_of_down (by simp [hsp])]
    simp only [gapValue, h, hsp, sideSign, if_true]
    simp only [Point.place, gapBefore]
    ring

include hg hgw

/-- The potential is the same from both ends of an edge. -/
private theorem gapValue_flipGap (hs : P.IsCoorientation s)
    (hm : ∀ p, m (P.flipPoint p) = m p) (x : Place P.count) :
    gapValue P s m g (P.flipGap x) = gapValue P s m g x := by
  have h₁ : g (C.flip x.1) = g (C.next x.1) := by
    rw [next_apply]
    exact hg _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
  have h₂ : signedBelow P s m (P.flipGap x) =
      -∑ p : Point P.count with p.1 = x.1 ∧ ¬ p.2.1 < x.2.1, sideSign (s p) * m p := by
    rw [signedBelow, ← Finset.sum_neg_distrib]
    refine Finset.sum_equiv P.flipPoint (fun p => ?_) fun p _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [fst_flipGap, fst_flipPoint]
      have hv := P.val_flipPoint p
      have hval : (P.flipGap x).2.1 = P.count x.1 - x.2.1 := rfl
      have hp := p.2.2
      have hx : x.2.1 ≤ P.count x.1 := Nat.le_of_lt_succ x.2.2
      constructor
      · rintro ⟨e, hlt⟩
        have hc : P.count p.1 = P.count x.1 := by rw [e, P.count_flip]
        exact ⟨by rw [e, C.flip_flip], by omega⟩
      · rintro ⟨e, hlt⟩
        have e' : p.1 = C.flip x.1 := by rw [← e, C.flip_flip]
        have hc : P.count p.1 = P.count x.1 := by rw [e', P.count_flip]
        exact ⟨e', by omega⟩
    · rw [hs.flip, sideSign_not, hm]
      ring
  have h₃ := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun p : Point P.count => p.1 = x.1) (fun p => p.2.1 < x.2.1)
    fun p => sideSign (s p) * m p
  rw [Finset.filter_filter, Finset.filter_filter, ← signedBelow] at h₃
  simp only [gapValue, fst_flipGap, h₁, hgw, h₂]
  linarith

/-- The potential is the same seen from a glued region where the weight balances. -/
private theorem gapValue_glueGap {x : Place P.count} (hk : C.kind x.1 = .glued)
    (hbal : signedBelow P s m x +
      ∑ p : Point P.count with p.1 = C.glue x.1 ∧ ¬ p.2.1 < (P.glueGap x).2.1,
        sideSign (s p) * m p = 0) :
    gapValue P s m g (P.glueGap x) = gapValue P s m g x := by
  have h₁ : g x.1 = g (C.next (C.glue x.1)) :=
    hg _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩))
  have h₃ := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun p : Point P.count => p.1 = C.glue x.1)
    (fun p => p.2.1 < (P.glueGap x).2.1) fun p => sideSign (s p) * m p
  rw [Finset.filter_filter, Finset.filter_filter] at h₃
  rw [hgw] at h₁
  unfold signedBelow at hbal
  show g (C.glue x.1) +
    ∑ p : Point P.count with p.1 = C.glue x.1 ∧ p.2.1 < (P.glueGap x).2.1, sideSign (s p) * m p =
      g x.1 + ∑ p : Point P.count with p.1 = x.1 ∧ p.2.1 < x.2.1, sideSign (s p) * m p
  linarith

omit hg in
open Classical in
/-- The value at a dart of a region counts the signed weight of the darts before it. -/
private theorem value_iterate (d : Fin C.size) :
    ∀ k < minimalPeriod C.next d, g (C.next^[k] d) = g d +
      ∑ p : Point P.count with C.SameRegion d p.1 ∧ dartDist d p.1 < k,
        sideSign (s p) * m p := by
  classical
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : k < minimalPeriod C.next d := Nat.lt_of_succ_lt hk
    have hreg : C.SameRegion d (C.next^[k] d) :=
      ⟨k, by rw [zpow_natCast, Perm.coe_pow]⟩
    have hdd : dartDist d (C.next^[k] d) = k :=
      iterate_injOn_Iio_minimalPeriod (dartDist_spec hreg).1 hk' (dartDist_spec hreg).2
    rw [iterate_succ_apply', hgw, ih hk', add_assoc, ← Finset.sum_union]
    · refine congrArg (g d + ·) (Finset.sum_congr ?_ fun _ _ => rfl)
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, hlt⟩ | e)
        · exact ⟨h, Nat.lt_succ_of_lt hlt⟩
        · rw [e]
          exact ⟨hreg, by omega⟩
      · rintro ⟨h, hlt⟩
        rcases (Nat.le_of_lt_succ hlt).lt_or_eq with hlt' | heq
        · exact Or.inl ⟨h, hlt'⟩
        · exact Or.inr (by rw [← (dartDist_spec h).2, heq])
    · exact Finset.disjoint_filter.2 fun p _ h e => by
        have := h.2
        rw [e, hdd] at this
        omega

omit hg in
/-- The gap after a point has the potential of the gap before the other end of its arc. -/
private theorem gapValue_arc (hA : IsArcSystem P.arc) (hs : P.IsCoorientation s)
    (hm : ∀ p, m (P.arc p) = m p) (p : Point P.count) :
    gapValue P s m g p.place = gapValue P s m g (P.gapBefore (P.arc p)) := by
  classical
  set d := p.1 with hd
  set a := P.arc p with ha
  have hra : C.SameRegion d a.1 := P.sameRegion_arc p
  set k := dartDist d a.1 with hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => hA.dart_ne p (by
    have := (dartDist_spec hra).2
    rw [← hk, e] at this
    exact this.symm)
  have hpos : ∀ {q : Point P.count}, C.SameRegion d q.1 → (rimPos d q < rimPos d a ↔
      dartDist d q.1 < k ∨ q.1 = a.1 ∧ q.2.1 < a.2.1) := fun {q} hq => by
    rcases lt_trichotomy (dartDist d q.1) k with hlt | heq | hlt
    · exact iff_of_true (rimPos_lt_rimPos_of_dartDist_lt hq hlt) (Or.inl hlt)
    · have e : q.1 = a.1 := by rw [← (dartDist_spec hq).2, heq, hk, (dartDist_spec hra).2]
      simp only [rimPos, e, ← hk, lt_irrefl, false_or, true_and]
      omega
    · refine iff_of_false (fun h => ?_) ?_
      · have := rimPos_lt_rimPos_of_dartDist_lt (q := q) hra hlt
        omega
      · rintro (h | ⟨e, -⟩)
        · omega
        · rw [e] at hlt
          omega
  have hlow : ∀ {q : Point P.count}, C.SameRegion d q.1 → (rimPos d q ≤ rimPos d p ↔
      q.1 = d ∧ q.2.1 ≤ p.2.1) := fun {q} hq => by
    by_cases e : q.1 = d
    · simp only [rimPos, e, ← hd, true_and]
      omega
    · refine iff_of_false (fun h => ?_) fun h => e h.1
      have h0 : 0 < dartDist d q.1 := Nat.pos_of_ne_zero fun h0 => e (by
        have := (dartDist_spec hq).2
        rw [h0] at this
        exact this.symm)
      have := rimPos_lt_rimPos_of_dartDist_lt (p := p) (q := q) (d := d) (Perm.SameCycle.refl _ _)
        (by rw [← hd, dartDist_self]; exact h0)
      omega
  have hplt : rimPos d p < rimPos d a :=
    rimPos_lt_rimPos_of_dartDist_lt (Perm.SameCycle.refl _ _)
      (by rw [← hd, dartDist_self]; exact hk0)
  -- both sides count a beginning of the rim
  let F : Finset (Point P.count) := Finset.univ.filter fun q =>
    C.SameRegion d q.1 ∧ rimPos d q < rimPos d a
  have h₁ : gapValue P s m g (P.gapBefore a) = g d + ∑ q ∈ F, sideSign (s q) * m q := by
    have hv := value_iterate hgw d k (dartDist_spec hra).1
    rw [(dartDist_spec hra).2] at hv
    show g a.1 + ∑ q : Point P.count with q.1 = a.1 ∧ q.2.1 < a.2.1, sideSign (s q) * m q = _
    rw [hv, add_assoc, ← Finset.sum_union]
    · refine congrArg (g d + ·) (Finset.sum_congr ?_ fun _ _ => rfl)
      ext q
      simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, hlt⟩ | ⟨e, hlt⟩)
        · exact ⟨h, (hpos h).2 (Or.inl hlt)⟩
        · have h : C.SameRegion d q.1 := e ▸ hra
          exact ⟨h, (hpos h).2 (Or.inr ⟨e, hlt⟩)⟩
      · rintro ⟨h, hlt⟩
        rcases (hpos h).1 hlt with hl | hr
        · exact Or.inl ⟨h, hl⟩
        · exact Or.inr hr
    · exact Finset.disjoint_filter.2 fun q _ h e => by
        have := h.2
        rw [e.1, ← hk] at this
        omega
  have h₂ : gapValue P s m g p.place =
      g d + ∑ q ∈ F.filter (fun q => rimPos d q ≤ rimPos d p), sideSign (s q) * m q := by
    show g d + ∑ q : Point P.count with q.1 = d ∧ q.2.1 < p.2.1 + 1, sideSign (s q) * m q = _
    refine congrArg (g d + ·) (Finset.sum_congr ?_ fun _ _ => rfl)
    ext q
    simp only [F, Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, hlt⟩
      have h : C.SameRegion d q.1 := e ▸ Perm.SameCycle.refl _ _
      have hle := (hlow h).2 ⟨e, by omega⟩
      exact ⟨⟨h, by omega⟩, hle⟩
    · rintro ⟨⟨h, -⟩, hle⟩
      exact ⟨((hlow h).1 hle).1, by have := ((hlow h).1 hle).2; omega⟩
  -- the points between pair up along their arcs
  have h₃ : ∑ q ∈ F.filter (fun q => ¬ rimPos d q ≤ rimPos d p), sideSign (s q) * m q = 0 := by
    refine Finset.sum_involution (fun q _ => P.arc q) (fun q _ => ?_) (fun q _ _ => P.arc_ne q)
      (fun q hq => ?_) fun q _ => P.arc_arc q
    · rw [hs.arc, sideSign_not, hm]
      ring
    · simp only [F, Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hq ⊢
      obtain ⟨⟨hreg, hlt⟩, hgt⟩ := hq
      have hreg' : C.SameRegion d (P.arc q).1 := hreg.trans (P.sameRegion_arc q)
      have := (between_place_iff (d := d) (p := p) (Perm.SameCycle.refl _ _) hra hreg').1
        (hA.between p q ((between_place_iff (d := d) (p := p) (Perm.SameCycle.refl _ _) hra hreg).2
          (Or.inl ⟨hgt, hlt⟩)))
      rcases this with ⟨u, v⟩ | ⟨u, -⟩
      · exact ⟨⟨hreg', v⟩, u⟩
      · omega
  rw [h₁, h₂, ← Finset.sum_filter_add_sum_filter_not F (fun q => rimPos d q ≤ rimPos d p), h₃,
    add_zero]

omit hg hgw

/-- The signed sum over named points of a kept class, read on the points they name. -/
private theorem sum_indicator_namedPoint {ℓ : Point P.count → Bool} {hA : IsArcSystem P.arc}
    (hℓ : (P.selfCarrier hA).SolvesMatching (P.labelWeight ℓ))
    (keep : Point (Carrier.blow hℓ).count → Prop) [DecidablePred keep]
    (R : Point P.count → Prop) [DecidablePred R]
    [DecidablePred fun p => ∃ u, keep u ∧ namedPoint hℓ u = p] :
    (∑ p : Point P.count with R p,
        sideSign (s p) * if ∃ u, keep u ∧ namedPoint hℓ u = p then 1 else 0) =
      ∑ u : Point (Carrier.blow hℓ).count with keep u ∧ R (namedPoint hℓ u),
        sideSign (s (namedPoint hℓ u)) := by
  classical
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_filter,
    ← Finset.sum_image (f := fun p => sideSign (s p))
      fun u _ v _ e => namedPoint_injective hℓ e]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hR, u, hu, e⟩ => ⟨u, ⟨hu, e.symm ▸ hR⟩, e⟩,
    fun ⟨u, ⟨hu, hR⟩, e⟩ => ⟨e ▸ hR, u, hu, e⟩⟩

/-- A class of named curves of class zero gives the gaps a potential, which rises by the class
across points, is kept along arcs and edges, and is kept across glued gaps without defect. -/
theorem exists_potential {ℓ : Point P.count → Bool} (hs : P.IsCoorientation s)
    {hA : IsArcSystem P.arc} {hℓ : (P.selfCarrier hA).SolvesMatching (P.labelWeight ℓ)}
    (hσ : (Carrier.blow hℓ).IsCoorientation (s ∘ namedPoint hℓ))
    (u₁ : Point (Carrier.blow hℓ).count)
    (hnull : C.IsNull ((part ((Carrier.blow hℓ).isPartition_component u₁)).signedCount
      ((s ∘ namedPoint hℓ) ∘ oldPoint _))) :
    ∃ (V : Place P.count → ℤ) (m : Point P.count → ℤ), (∀ p, 0 ≤ m p) ∧
      m (namedPoint hℓ u₁) = 1 ∧ (∀ p, V (P.upperGap s p) = V (P.lowerGap s p) + m p) ∧
      (∀ t, P.IsCoorientation t → ∀ p, V (P.upperGap t (P.arc p)) = V (P.upperGap t p)) ∧
      (∀ t, P.IsCoorientation t → ∀ p, V (P.upperGap t (P.flipPoint p)) = V (P.upperGap t p)) ∧
      ∀ x : Place P.count, C.kind x.1 = .glued → P.labelDefect ℓ x = 0 →
        V (P.glueGap x) = V x := by
  classical
  obtain ⟨g, hg, hgw⟩ := hnull
  let B := Carrier.blow hℓ
  let keep : Point B.count → Prop :=
    Relation.EqvGen (fun x y => y = B.arc x ∨ y = B.flipPoint x ∨ y = B.gluePoint x) u₁
  have hk : B.IsPartition keep := B.isPartition_component u₁
  let m : Point P.count → ℤ := fun p => if ∃ u, keep u ∧ namedPoint hℓ u = p then 1 else 0
  have hm₀ : ∀ p, 0 ≤ m p := fun p => by simp only [m]; split_ifs <;> omega
  have hsum : ∀ (R : Point P.count → Prop) [DecidablePred R],
      ∑ p : Point P.count with R p, sideSign (s p) * m p =
        ∑ u : Point B.count with keep u ∧ R (namedPoint hℓ u), sideSign (s (namedPoint hℓ u)) :=
    fun R _ => sum_indicator_namedPoint hℓ keep R
  have hw : ∀ d, g (C.next d) = g d + ∑ p : Point P.count with p.1 = d, sideSign (s p) * m p := by
    intro d
    rw [hgw d, signedCount_part, hsum]
    refine congrArg (g d + ·) ?_
    refine (Finset.sum_filter _ _).trans (Eq.trans (sum_dart (P := B)
      (fun u => if keep u then sideSign (s (namedPoint hℓ u)) else 0) d).symm ?_)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [fst_namedPoint]
    by_cases hd : u.1 = d <;> by_cases hu : keep u <;>
      simp [hd, hu]
  have hmf : ∀ p, m (P.flipPoint p) = m p := fun p => by
    refine if_congr ⟨fun ⟨u, hu, e⟩ => ⟨B.flipPoint u, (hk.flip u).2 hu, ?_⟩,
      fun ⟨u, hu, e⟩ => ⟨B.flipPoint u, (hk.flip u).2 hu, ?_⟩⟩ rfl rfl
    · exact (namedPoint_flipPoint hℓ u).trans (by rw [e, P.flipPoint_flipPoint])
    · exact (namedPoint_flipPoint hℓ u).trans (by rw [e])
  have hma : ∀ p, m (P.arc p) = m p := fun p => by
    refine if_congr ⟨fun ⟨u, hu, e⟩ => ⟨B.arc u, (hk.arc u).2 hu, ?_⟩,
      fun ⟨u, hu, e⟩ => ⟨B.arc u, (hk.arc u).2 hu, ?_⟩⟩ rfl rfl
    · exact (namedPoint_arc hℓ u).trans (by rw [e, P.arc_arc])
    · exact (namedPoint_arc hℓ u).trans (by rw [e])
  let V := gapValue P s m g
  -- across a glued gap without defect
  have hglue : ∀ x : Place P.count, C.kind x.1 = .glued → P.labelDefect ℓ x = 0 →
      V (P.glueGap x) = V x := by
    intro x hkx hD
    refine gapValue_glueGap hg hw hkx ?_
    rw [signedBelow, hsum, hsum, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_equiv B.gluePoint (fun u => ?_) fun u hu => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk.glue, fst_namedPoint,
        fst_gluePoint]
      refine and_congr_right fun _ => ?_
      have hTd : (B.count x.1 : ℤ) = P.copiesOn (P.labelWeight ℓ) x.1 := by
        rw [copiesOn, ← Nat.cast_sum]
        rfl
      have hval : ∀ hu : u.1 = x.1, ((B.gluePoint u).2.1 : ℤ) = B.count x.1 - 1 - u.2.1 := by
        intro hu
        have hlt : u.2.1 < B.count u.1 := u.2.2
        rw [B.val_gluePoint (hu ▸ hkx), ← hu]
        omega
      constructor
      · rintro ⟨e, hlt⟩
        refine ⟨congrArg C.glue e, fun hlt' => ?_⟩
        rw [namedPoint_lt_iff hℓ e.symm] at hlt
        rw [namedPoint_lt_iff hℓ (by rw [fst_glueGap, fst_gluePoint, e])] at hlt'
        rw [hval e] at hlt'
        simp only [labelDefect] at hD
        omega
      · rintro ⟨e, hge⟩
        have e' : u.1 = x.1 := C.glue.injective e
        refine ⟨e', by_contra fun hge' => hge ?_⟩
        rw [namedPoint_lt_iff hℓ e'.symm] at hge'
        rw [namedPoint_lt_iff hℓ (by rw [fst_glueGap, fst_gluePoint, e']), hval e']
        simp only [labelDefect] at hD
        omega
    · obtain ⟨-, -, e, -⟩ := Finset.mem_filter.1 hu
      rw [fst_namedPoint] at e
      have := hσ.glue u (e ▸ hkx)
      simp only [comp_apply] at this
      rw [this, sideSign_not, neg_neg]
  -- along arcs and edges
  have harcV : ∀ t : Point P.count → Bool, P.IsCoorientation t → ∀ p,
      V (P.upperGap t (P.arc p)) = V (P.upperGap t p) := by
    intro t ht p
    cases htp : t p
    · rw [upperGap_of_down htp, upperGap_of_up (by simp [ht.arc, htp])]
      have := gapValue_arc hw hA hs hma (P.arc p)
      rwa [P.arc_arc] at this
    · rw [upperGap_of_up htp, upperGap_of_down (by simp [ht.arc, htp])]
      exact (gapValue_arc hw hA hs hma p).symm
  have hflipV : ∀ t : Point P.count → Bool, P.IsCoorientation t → ∀ p,
      V (P.upperGap t (P.flipPoint p)) = V (P.upperGap t p) := fun t ht p => by
    rw [upperGap_flipPoint ht]
    exact gapValue_flipGap hg hw hs hmf _
  exact ⟨V, m, hm₀, if_pos ⟨u₁, .refl _, rfl⟩, gapValue_upperGap, harcV, hflipV, hglue⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
