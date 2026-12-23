/-
A periodic trace line is not the boundary of a periodic set of regions.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Column
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PeriodicSide
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TraceLine
import Canon.Lemmas.NormalSurfaces.Haken.Normalise

/-!
# One line is no boundary

Let a translation move a trace line along itself.  A parity of the copies that the translation
changes is changed along one period of the line, and it changes only across the faces of the
tetrahedra.  When the line is the whole boundary of a periodic side, the crossings with these
faces are counted by the side at the heights of arcs and points.  Positions of the faces and of
the edges pair these counts by the changes of the end, the face and the tetrahedron, so their
sum is even.

## Main results

* `NormalSurfaces.Haken.Naming.not_isPeriodicSide_line`: one line bounds no periodic side.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ}

/-- A parity changed by left multiplication with an element of infinite order. -/
private theorem exists_parity {k : G} (hk : ∀ j : ℤ, k ^ j = 1 → j = 0) :
    ∃ σ : G → ZMod 2, ∀ h, σ (k * h) = σ h + 1 := by
  let S := QuotientGroup.rightRel (Subgroup.zpowers k)
  have hex : ∀ h, ∃ j : ℤ, k ^ j * (Quotient.mk S h).out = h := fun h => by
    obtain ⟨j, hj⟩ := QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := S) h)
    dsimp only at hj
    exact ⟨j, by rw [hj, inv_mul_cancel_right]⟩
  choose j hj using hex
  refine ⟨fun h => (j h : ZMod 2), fun h => ?_⟩
  have hcls : Quotient.mk S (k * h) = Quotient.mk S h :=
    Quotient.sound (QuotientGroup.rightRel_apply.2 (by
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      exact inv_mem (Subgroup.mem_zpowers k)))
  have e : k ^ j (k * h) = k ^ (j h + 1) := by
    refine mul_right_cancel (b := (Quotient.mk S h).out) ?_
    conv_lhs => rw [← hcls]
    rw [hj, add_comm (j h), zpow_add, zpow_one, mul_assoc, hj]
  have : j (k * h) = j h + 1 := by
    have h0 := hk (j (k * h) - (j h + 1)) (by rw [zpow_sub, e, mul_inv_cancel])
    omega
  show ((j (k * h) : ℤ) : ZMod 2) = (j h : ZMod 2) + 1
  rw [this, Int.cast_add, Int.cast_one]

/-- A value of the orbits summed over a set of them that a free involution keeps. -/
private theorem sum_orbits_eq_zero {k : G}
    (F : CellFlag (liftCoordinates G x) → CellFlag (liftCoordinates G x))
    (hFk : ∀ (a : G) ψ, F (translate a ψ) = translate a (F ψ)) (hFF : ∀ ψ, F (F ψ) = ψ)
    (hne : ∀ ψ, flagBelow (F ψ) ≠ flagBelow ψ) {e : CellFlag (liftCoordinates G x) → Bool}
    (he : ∀ ψ (m : ℤ), e (translate (k ^ m) ψ) = e ψ) (heF : ∀ ψ, e (F ψ) = e ψ)
    {D : CellFlag (liftCoordinates G x) → ZMod 2}
    (hD : ∀ ψ (m : ℤ), D (translate (k ^ m) ψ) = D ψ) (hDF : ∀ ψ, D (F ψ) = D ψ)
    (O : Finset (Quotient (orbitSetoid (x := x) k)))
    (hO : ∀ ψ, e ψ = true → Quotient.mk (orbitSetoid k) ψ ∈ O) :
    ∑ o ∈ O with e o.out = true, D o.out = 0 := by
  have hout : ∀ ψ : CellFlag (liftCoordinates G x), ∃ m : ℤ,
      translate (k ^ m) ψ = (Quotient.mk (orbitSetoid k) ψ).out := fun ψ =>
    Setoid.symm' _ (Quotient.mk_out (s := orbitSetoid k) ψ)
  refine Finset.sum_involution (fun o _ => Quotient.mk (orbitSetoid k) (F o.out))
    (fun o _ => ?_) (fun o _ _ h => ?_) (fun o ho => ?_) fun o _ => ?_
  · obtain ⟨m, hm⟩ := hout (F o.out)
    rw [← hm, hD, hDF]
    exact CharTwo.add_self_eq_zero _
  · obtain ⟨m, hm⟩ := hout (F o.out)
    rw [h] at hm
    exact hne o.out ((flagBelow_translate _ _).symm.trans (congrArg flagBelow hm))
  · rw [Finset.mem_filter] at ho ⊢
    refine ⟨hO _ (by rw [heF]; exact ho.2), ?_⟩
    obtain ⟨m, hm⟩ := hout (F o.out)
    rw [← hm, he, heF]
    exact ho.2
  · obtain ⟨m, hm⟩ := hout (F o.out)
    rw [← hm, hFk, hFF]
    exact (Quotient.sound (s := orbitSetoid k) ⟨m, rfl⟩).symm.trans (Quotient.out_eq o)

omit [Group G] in
/-- The position of the edge of a flag does not see the change of the face. -/
private theorem position_sideFlip {U : τ → Fin 4 → Fin 4 → G}
    (hU : ∀ t a b, U t a b = U t b a) (ψ : CellFlag (liftCoordinates G x)) :
    U ψ.sideFlip.tetrahedron.1 ψ.sideFlip.corner ψ.sideFlip.far =
      U ψ.tetrahedron.1 ψ.corner ψ.far := by
  unfold CellFlag.sideFlip flagAt
  split_ifs <;> first | rfl | exact hU _ _ _

namespace Naming

variable {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  (N : Naming g hx) (hκ : ∀ f, κ f * κ (g.partner f) = 1)

open scoped Classical in
/-- The regions of a side at the arcs and at the points of the orbits count, round one period,
the crossings of the boundary line between arcs and points. -/
private theorem sum_crossings {k : G} {n : ℕ} {f : ℤ → CellFlag (liftCoordinates G x) × ℕ}
    (hf : Function.Injective f) (hshift : ∀ i, translateRegion k (f i) = f (i + n))
    (hn : 0 < n) {U : CellFlag (liftCoordinates G x) × ℕ → Bool}
    (hU : N.IsPeriodicSide hκ k (Set.range f) U) (ψ : CellFlag (liftCoordinates G x)) :
    (∑ i ∈ Finset.range n with
        Quotient.mk (orbitSetoid k) (f (i : ℕ)).1 = Quotient.mk (orbitSetoid k) ψ,
      if CrossesSide (f (i : ℕ)).1 (N.lift hκ).arc (N.lift hκ).point (f (i : ℕ)).2
        then (1 : ZMod 2) else 0) =
    (if U (ψ, flagHeight (N.lift hκ).arc ψ) = true then 1 else 0) +
      if U (ψ, flagHeight (N.lift hκ).point ψ) = true then 1 else 0 := by
  rw [Finset.sum_boole, Finset.filter_filter]
  let T := (N.lift hκ).total ψ
  have hA : flagHeight (N.lift hκ).arc ψ ≤ 2 * T := (N.lift hκ).flagHeight_le 1 ψ
  have hQ : flagHeight (N.lift hκ).point ψ ≤ 2 * T := (N.lift hκ).flagHeight_le 2 ψ
  let u : ℕ → ZMod 2 := fun v => if U (ψ, v) = true then 1 else 0
  refine Eq.trans ?_ (sum_neighbours_between u hA hQ)
  rw [show (∑ v ∈ Finset.range (2 * T),
      if (v < flagHeight (N.lift hκ).arc ψ ↔ v < flagHeight (N.lift hκ).point ψ) then 0
        else u v + u (v + 1)) =
      ((Finset.range (2 * T)).filter fun v =>
        CrossesSide ψ (N.lift hκ).arc (N.lift hκ).point v ∧ (ψ, v) ∈ Set.range f).card by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hc : CrossesSide ψ (N.lift hκ).arc (N.lift hκ).point v
    · rw [if_neg hc]
      have hj := hU.jump ψ v (isTrace_of_crossesSide (a := 1) (b := 2) hc)
      by_cases hm : (ψ, v) ∈ Set.range f
      · rw [if_pos ⟨hc, hm⟩]
        have := hj.2 hm
        simp only [u]
        rcases h : U (ψ, v) <;> rcases h' : U (ψ, v + 1) <;> simp_all
      · rw [if_neg fun h => hm h.2]
        simp only [u, not_not.1 (mt hj.1 hm)]
        exact CharTwo.add_self_eq_zero _
    · rw [if_pos (not_not.1 hc), if_neg fun h => hc h.1]]
  refine congrArg Nat.cast ?_
  have hc : ∀ (m : ℤ) p,
      CrossesSide (translateRegion (k ^ m) p).1 (N.lift hκ).arc (N.lift hκ).point
          (translateRegion (k ^ m) p).2 ↔
        CrossesSide p.1 (N.lift hκ).arc (N.lift hκ).point p.2 := fun m p =>
    crossesKind_translate hκ (k ^ m) 2 p
  refine (card_period_at_flag hn hshift hf
    (P := fun p => CrossesSide p.1 (N.lift hκ).arc (N.lift hκ).point p.2) hc ψ (B := 2 * T)
    fun v hv => ?_).trans (by simp only [and_comm])
  simp only [CrossesSide] at hv
  omega

/-- A choice of whole patches at the heights of arcs and points across the sides. -/
private theorem apply_height_flip {α : Type*} (M : Naming g hx) {F : CellFlag x × ℕ → α}
    (hF : ∀ p q, M.patchSetoid p q → F p = F q) (φ : CellFlag x) :
    F (φ.endFlip, flagHeight M.arc φ.endFlip) = F (φ, flagHeight M.arc φ) ∧
      F (φ.sideFlip, flagHeight M.point φ.sideFlip) = F (φ, flagHeight M.point φ) ∧
      F (g.sheetFlip hx φ, flagHeight M.point (g.sheetFlip hx φ)) =
        F (φ, flagHeight M.point φ) := by
  have h₀ : M.patchSetoid (φ, flagHeight M.arc φ) (φ.endFlip, flagHeight M.arc φ) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨(surrounds_self φ M.piece M.arc).2, rfl⟩)
  have h₁ : M.patchSetoid (φ, flagHeight M.point φ)
      (φ.sideFlip, sideHeight φ (M.total φ) (flagHeight M.point φ)) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨(surrounds_self φ M.piece M.point).2, rfl⟩))
  have h₂ : M.patchSetoid (φ, flagHeight M.point φ) (g.sheetFlip hx φ, flagHeight M.point φ) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨(surrounds_self φ M.arc M.point).2, rfl⟩))
  rw [(M.flagHeight_piece_endFlip φ).2, (M.flagHeight_piece_sideFlip φ).2,
    (M.flagHeight_arc_sheetFlip φ).2]
  exact ⟨(hF _ _ h₀).symm, (hF _ _ h₁).symm, (hF _ _ h₂).symm⟩

/-- Colours of the flags for an element of infinite order: a parity of the copy, one colour read
from the slots of the faces and one from the edges. -/
private theorem exists_colours (hplaced : IsEdgePlaced g κ) {k : G}
    (hk : ∀ j : ℤ, k ^ j = 1 → j = 0) :
    ∃ s d e : CellFlag (liftCoordinates G x) → ZMod 2,
      (∀ ψ, s (translate k ψ) = s ψ + 1) ∧ (∀ ψ, s ψ.endFlip = s ψ) ∧
      (∀ ψ, s ψ.sideFlip = s ψ) ∧ (∀ ψ (m : ℤ), d (translate (k ^ m) ψ) = d ψ) ∧
      (∀ ψ (m : ℤ), e (translate (k ^ m) ψ) = e ψ) ∧ (∀ ψ, d ψ.endFlip = d ψ) ∧
      (∀ ψ, e ψ.sideFlip = e ψ) ∧
      ∀ ψ, d ψ + d ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) ψ) =
          s ψ + s ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) ψ) ∧
        e ψ + e ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) ψ) =
          s ψ + s ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) ψ) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_parity hk
  obtain ⟨E, hEsymm, hE⟩ := hplaced
  let V : τ × Fin 4 → G := fun F => if WellOrderingRel F (g.partner F) then κ F else 1
  have hV : ∀ F, κ F * V (g.partner F) = V F := fun F => by
    rcases trichotomous_of WellOrderingRel F (g.partner F) with h | h | h
    · have h' : ¬ WellOrderingRel (g.partner F) F := asymm h
      simp only [V, g.partner_partner, if_pos h, if_neg h', mul_one]
    · exact absurd h.symm (g.partner_ne F)
    · have h' : ¬ WellOrderingRel F (g.partner F) := asymm h
      simp only [V, g.partner_partner, if_pos h, if_neg h', hκ F]
  have hside : ∀ ψ : CellFlag (liftCoordinates G x), ψ.sideFlip.tetrahedron = ψ.tetrahedron :=
    fun ψ => tetrahedron_flagAt ψ.edge _ _ _ ψ.index ψ.index_lt_edgeCount
  have hkey : ∀ p q : ZMod 2, p + 1 + (q + 1) = p + q := by decide
  have hz : ∀ (P : τ → Fin 4 → Fin 4 → Fin 4 → G) (ψ : CellFlag (liftCoordinates G x)) (m : ℤ),
      σ (translate (k ^ m) ψ).tetrahedron.2 + σ ((translate (k ^ m) ψ).tetrahedron.2 *
          P ψ.tetrahedron.1 ψ.face ψ.corner ψ.far) =
        σ ψ.tetrahedron.2 + σ (ψ.tetrahedron.2 * P ψ.tetrahedron.1 ψ.face ψ.corner ψ.far) := by
    intro P ψ m
    rw [tetrahedron_translate]
    induction m using Int.induction_on with
    | zero => rw [zpow_zero, one_mul]
    | succ m ih =>
      refine Eq.trans ?_ ih
      dsimp only
      rw [show (m : ℤ) + 1 = 1 + m by ring, zpow_add, zpow_one, mul_assoc k, mul_assoc k, hσ, hσ]
      exact hkey _ _
    | pred m ih =>
      refine Eq.trans ?_ ih
      dsimp only
      conv_rhs => rw [show -(m : ℤ) = 1 + (-(m : ℤ) - 1) by ring, zpow_add, zpow_one, mul_assoc k,
        mul_assoc k, hσ, hσ]
      exact (hkey _ _).symm
  refine ⟨fun ψ => σ ψ.tetrahedron.2,
    fun ψ => σ ψ.tetrahedron.2 + σ (ψ.tetrahedron.2 * V (ψ.tetrahedron.1, ψ.face)),
    fun ψ => σ ψ.tetrahedron.2 + σ (ψ.tetrahedron.2 * E ψ.tetrahedron.1 ψ.corner ψ.far),
    fun ψ => hσ _, fun ψ => rfl, fun ψ => congrArg (fun T => σ T.2) (hside ψ),
    hz fun t c _ _ => V (t, c), hz fun t _ a b => E t a b, fun ψ => rfl, fun ψ => ?_, fun ψ => ?_⟩
  · dsimp only
    rw [position_sideFlip hEsymm, hside]
  · have hadd : ∀ p q r : ZMod 2, p + q + (r + q) = p + r := by decide
    have h₁ : σ (ψ.tetrahedron.2 * κ (ψ.tetrahedron.1, ψ.face) *
        V (g.partner (ψ.tetrahedron.1, ψ.face))) =
          σ (ψ.tetrahedron.2 * V (ψ.tetrahedron.1, ψ.face)) := by
      rw [mul_assoc, hV]
    have h₂ : σ (ψ.tetrahedron.2 * κ (ψ.tetrahedron.1, ψ.face) *
        E (g.partner (ψ.tetrahedron.1, ψ.face)).1 (g.vertexMap (ψ.tetrahedron.1, ψ.face) ψ.corner)
          (g.vertexMap (ψ.tetrahedron.1, ψ.face) ψ.far)) =
          σ (ψ.tetrahedron.2 * E ψ.tetrahedron.1 ψ.corner ψ.far) := by
      rw [hE (ψ.tetrahedron.1, ψ.face) ψ.corner ψ.far ψ.corner_ne_far ψ.face_ne_corner
        ψ.face_ne_far, mul_assoc, inv_mul_cancel_right]
    constructor
    · show _ + (_ + σ (ψ.tetrahedron.2 * κ (ψ.tetrahedron.1, ψ.face) *
        V (g.partner (ψ.tetrahedron.1, ψ.face)))) = _
      rw [h₁]
      exact hadd _ _ _
    · show _ + (_ + σ (ψ.tetrahedron.2 * κ (ψ.tetrahedron.1, ψ.face) *
        E (g.partner (ψ.tetrahedron.1, ψ.face)).1 (g.vertexMap (ψ.tetrahedron.1, ψ.face) ψ.corner)
          (g.vertexMap (ψ.tetrahedron.1, ψ.face) ψ.far))) = _
      rw [h₂]
      exact hadd _ _ _

open scoped Classical in
/-- The crossings with the faces of the tetrahedra round one period carry an odd colour. -/
private theorem sum_period {k : G} {n : ℕ} {f : ℤ → CellFlag (liftCoordinates G x) × ℕ}
    (hf : Function.Injective f) (hstep : ∀ i, (N.lift hκ).TraceStep (f i) (f (i + 1)))
    (hshift : ∀ i, translateRegion k (f i) = f (i + n))
    {s d : CellFlag (liftCoordinates G x) → ZMod 2} (hs : ∀ ψ, s (translate k ψ) = s ψ + 1)
    (hs₀ : ∀ ψ, s ψ.endFlip = s ψ) (hs₁ : ∀ ψ, s ψ.sideFlip = s ψ)
    (hd : ∀ ψ, d (translate k ψ) = d ψ)
    (hd₂ : ∀ ψ, d ψ + d ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) ψ) =
      s ψ + s ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) ψ)) :
    ∑ i ∈ Finset.range n,
      (if CrossesSide (f (i : ℕ)).1 (N.lift hκ).arc (N.lift hκ).point (f (i : ℕ)).2
        then (1 : ZMod 2) else 0) * d (f (i : ℕ)).1 = 1 := by
  let M := N.lift hκ
  let F₂ := (liftGluing g κ hκ).sheetFlip (lift_matching hκ hx)
  let C : ℤ → Prop := fun i => CrossesSide (f i).1 M.arc M.point (f i).2
  let t : ℤ → Prop := fun i => C i ∧ f (i + 1) = (F₂ (f i).1, (f i).2)
  let T : ℤ → ZMod 2 := fun i => if t i then 1 else 0
  have hFF : ∀ ψ, F₂ (F₂ ψ) = ψ :=
    (liftGluing g κ hκ).sheetFlip_sheetFlip (lift_matching hκ hx)
  have hcross : ∀ ψ v, CrossesSide (F₂ ψ) M.arc M.point v ↔ CrossesSide ψ M.arc M.point v :=
    fun ψ v => by
      unfold CrossesSide
      rw [(M.flagHeight_arc_sheetFlip ψ).1, (M.flagHeight_arc_sheetFlip ψ).2]
  have hprev : ∀ i, t (i - 1) ↔ C i ∧ f (i - 1) = (F₂ (f i).1, (f i).2) := fun i => by
    simp only [t, C, sub_add_cancel]
    refine ⟨fun ⟨h, e⟩ => ?_, fun ⟨h, e⟩ => ?_⟩ <;> rw [e]
    · exact ⟨(hcross _ _).2 h, by rw [hFF]⟩
    · exact ⟨(hcross _ _).2 h, by rw [hFF]⟩
  have hct : ∀ i, T (i - 1) + T i = if C i then 1 else 0 := by
    intro i
    by_cases hc : C i
    · rw [if_pos hc]
      have hq : M.TraceStep (f i) (F₂ (f i).1, (f i).2) := Or.inr (Or.inr ⟨hc, rfl⟩)
      have hback : M.TraceStep (f i) (f (i - 1)) := by
        have := hstep (i - 1)
        rw [sub_add_cancel] at this
        exact this.symm
      rcases TraceStep.eq_or_eq hq (hstep i) hback with e | e | e
      · have hnot : ¬ t (i - 1) := fun h => by
          have := hf (((hprev i).1 h).2.trans e)
          omega
        simp only [T]
        rw [if_neg hnot, if_pos (show t i from ⟨hc, e.symm⟩), zero_add]
      · have hnot : ¬ t i := fun h => by
          have := hf (h.2.trans e)
          omega
        simp only [T]
        rw [if_pos ((hprev i).2 ⟨hc, e.symm⟩), if_neg hnot, add_zero]
      · exact absurd (hf e) (by omega)
    · simp only [T]
      rw [if_neg hc, if_neg fun h => hc ((hprev i).1 h).1, if_neg fun h : t i => hc h.1, add_zero]
  have hcs : ∀ ψ v, CrossesSide (translate k ψ) M.arc M.point v ↔
      CrossesSide ψ M.arc M.point v := fun ψ v => crossesKind_translate hκ k 2 (ψ, v)
  have hT : ∀ i, T (i + n) = T i := fun i => by
    have e : t (i + n) ↔ t i := by
      simp only [t, C, ← hshift, show i + n + 1 = i + 1 + n by ring]
      refine and_congr (hcs _ _) ?_
      rw [show (F₂ (translateRegion k (f i)).1, (translateRegion k (f i)).2) =
        translateRegion k (F₂ (f i).1, (f i).2) from
          Prod.ext (translate_sheetFlip hκ (hx := hx) k _) rfl]
      exact (translateRegion_injective k).eq_iff
    simp only [T, e]
  have hterm : ∀ i, s (f i).1 + s (f (i + 1)).1 = T i * (d (f i).1 + d (f (i + 1)).1) := by
    intro i
    by_cases ht : t i
    · simp only [T]
      rw [if_pos ht, one_mul, ht.2]
      exact (hd₂ _).symm
    · simp only [T]
      rw [if_neg ht, zero_mul]
      rcases hstep i with ⟨-, e⟩ | ⟨-, e⟩ | ⟨hc, e⟩
      · rw [e, hs₀]
        exact CharTwo.add_self_eq_zero _
      · rw [e, hs₁]
        exact CharTwo.add_self_eq_zero _
      · exact absurd ⟨hc, e⟩ ht
  have hfn : f n = translateRegion k (f 0) := by rw [hshift, zero_add]
  have hone : ∑ i ∈ Finset.range n, T i * (d (f i).1 + d (f ((i : ℤ) + 1)).1) = 1 := by
    rw [← Finset.sum_congr rfl fun (i : ℕ) _ => hterm i]
    have h := sum_neighbours_between (fun i : ℕ => s (f i).1) (Nat.zero_le n) le_rfl
    rw [Finset.sum_congr rfl fun (i : ℕ) hi => if_neg (by
      have := Finset.mem_range.1 hi
      omega)] at h
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h
    rw [h, hfn]
    show s (f 0).1 + s (translate k (f 0).1) = 1
    rw [hs, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  let P : ℕ → ZMod 2 := fun j => T ((j : ℤ) - 1) * d (f j).1
  have hP : ∑ i ∈ Finset.range n, P (i + 1) = ∑ i ∈ Finset.range n, P i := by
    have h := (Finset.sum_range_succ' P n).symm.trans (Finset.sum_range_succ P n)
    rw [show P n = P 0 by
      simp only [P, Nat.cast_zero, show (n : ℤ) - 1 = 0 - 1 + n by ring, hT, hfn]
      exact congrArg (_ * ·) (hd _)] at h
    exact add_right_cancel h
  refine Eq.trans ?_ hone
  simp only [mul_add, Finset.sum_add_distrib]
  simp only [P, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hP
  rw [hP, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hct i]
  ring

/-- **One periodic line is the boundary of no periodic side.** -/
theorem not_isPeriodicSide_line (hplaced : IsEdgePlaced g κ)
    {f : ℤ → CellFlag (liftCoordinates G x) × ℕ} (hf : Function.Injective f)
    (hstep : ∀ i, (N.lift hκ).TraceStep (f i) (f (i + 1))) {k : G} {n : ℤ} (hn : n ≠ 0)
    (hshift : ∀ i, translateRegion k (f i) = f (i + n))
    (U : CellFlag (liftCoordinates G x) × ℕ → Bool) :
    ¬ N.IsPeriodicSide hκ k (Set.range f) U := by
  classical
  intro hU
  wlog hpos : 0 < n generalizing f n
  · refine this (f := fun i => f (-i)) (n := -n) (hf.comp neg_injective) (fun i => ?_) (by omega)
      (fun i => ?_) ?_ (by omega)
    · have := hstep (-(i + 1))
      rw [show -(i + 1) + 1 = -i by ring] at this
      exact this.symm
    · rw [hshift]
      congr 1
      ring
    · exact hU.congr fun φ v _ => by
        rw [show (fun i => f (-i)) = f ∘ Neg.neg from rfl, neg_surjective.range_comp]
  obtain ⟨n, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
  have hn0 : 0 < n := by omega
  have hord : ∀ j : ℤ, k ^ j = 1 → j = 0 := fun j hj => by
    have := translateRegion_zpow_shift hshift j 0
    rw [hj, translateRegion_one, zero_add] at this
    exact (mul_eq_zero.1 (hf this).symm).resolve_right (by omega)
  obtain ⟨s, d, e, hs, hs₀, hs₁, hdk, hek, hd₀, he₁, h₂⟩ :=
    exists_colours (x := x) (hx := hx) hκ hplaced hord
  have hsum := N.sum_period hκ hf hstep hshift hs hs₀ hs₁
    (fun ψ => by simpa using hdk ψ 1) fun ψ => (h₂ ψ).1
  -- the regions of the side at arcs and at points
  let M := N.lift hκ
  let F₂ := (liftGluing g κ hκ).sheetFlip (lift_matching hκ hx)
  let mk : CellFlag (liftCoordinates G x) → Quotient (orbitSetoid (x := x) k) :=
    Quotient.mk (orbitSetoid k)
  let O := hU.finite.toFinset ∪ (Finset.range n).image fun i : ℕ => mk (f i).1
  let eA : CellFlag (liftCoordinates G x) → Bool := fun ψ => U (ψ, flagHeight M.arc ψ)
  let eQ : CellFlag (liftCoordinates G x) → Bool := fun ψ => U (ψ, flagHeight M.point ψ)
  have hO : ∀ ψ v, U (ψ, v) = true → mk ψ ∈ O := fun ψ v h =>
    Finset.mem_union_left _ (hU.finite.mem_toFinset.2 ⟨ψ, ⟨(ψ, v), h, rfl⟩, rfl⟩)
  have hUk : ∀ (r : Fin 3) ψ (m : ℤ),
      U (translate (k ^ m) ψ, flagHeight (M.names r) (translate (k ^ m) ψ)) =
        U (ψ, flagHeight (M.names r) ψ) := fun r ψ m => by
    rw [N.flagHeight_translate hκ]
    exact apply_translateRegion_zpow hU.periodic m (ψ, _)
  have hflip := fun ψ => apply_height_flip M hU.patch ψ
  have hfl := g.isFlagSurface hx
  have hA : ∑ o ∈ O with eA o.out = true, d o.out = 0 :=
    sum_orbits_eq_zero CellFlag.endFlip (fun _ _ => translate_endFlip _ _)
      ((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).invol₀
      (fun ψ => hfl.ne₀ (flagBelow ψ)) (e := eA) (fun ψ m => hUk 1 ψ m)
      (fun ψ => (hflip ψ).1) hdk hd₀ O fun ψ h => hO ψ _ h
  have hQe : ∑ o ∈ O with eQ o.out = true, e o.out = 0 :=
    sum_orbits_eq_zero CellFlag.sideFlip (fun _ _ => translate_sideFlip _ _)
      (fun ψ => ψ.sideFlip_sideFlip) (fun ψ => flagBelow_sideFlip ψ ▸ hfl.ne₁ (flagBelow ψ))
      (e := eQ) (fun ψ m => hUk 2 ψ m) (fun ψ => (hflip ψ).2.1) hek he₁ O fun ψ h => hO ψ _ h
  have hsame : ∀ p q r t : ZMod 2, p + q = r + t → q + t = p + r := by decide
  have hQde : ∑ o ∈ O with eQ o.out = true, (d o.out + e o.out) = 0 :=
    sum_orbits_eq_zero F₂ (fun _ _ => translate_sheetFlip hκ (hx := hx) _ _)
      ((liftGluing g κ hκ).sheetFlip_sheetFlip (lift_matching hκ hx))
      (fun ψ => hfl.ne₂ (flagBelow ψ)) (e := eQ) (fun ψ m => hUk 2 ψ m)
      (fun ψ => (hflip ψ).2.2) (D := fun ψ => d ψ + e ψ) (fun ψ m => by rw [hdk, hek])
      (fun ψ => hsame _ _ _ _ ((h₂ ψ).1.trans (h₂ ψ).2.symm)) O fun ψ h => hO ψ _ h
  have hQ : ∑ o ∈ O with eQ o.out = true, d o.out = 0 := by
    rwa [Finset.sum_add_distrib, hQe, add_zero] at hQde
  -- one period counted orbit by orbit
  refine one_ne_zero (α := ZMod 2) ?_
  rw [← hsum, ← Finset.sum_fiberwise_of_maps_to (g := fun i : ℕ => mk (f i).1) (t := O)
    fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i : ℕ => mk (f i).1) hi)]
  have horb : ∀ o : Quotient (orbitSetoid (x := x) k),
      ∑ i ∈ Finset.range n with mk (f (i : ℕ)).1 = o,
        (if CrossesSide (f (i : ℕ)).1 M.arc M.point (f (i : ℕ)).2 then (1 : ZMod 2) else 0) *
          d (f (i : ℕ)).1 =
        (if eA o.out = true then d o.out else 0) + if eQ o.out = true then d o.out else 0 := by
    intro o
    have hdo : ∀ i ∈ (Finset.range n).filter (fun i : ℕ => mk (f i).1 = o),
        (if CrossesSide (f (i : ℕ)).1 M.arc M.point (f (i : ℕ)).2 then (1 : ZMod 2) else 0) *
          d (f (i : ℕ)).1 =
        (if CrossesSide (f (i : ℕ)).1 M.arc M.point (f (i : ℕ)).2 then (1 : ZMod 2) else 0) *
          d o.out := fun i hi => by
      obtain ⟨m, hm⟩ := Quotient.exact ((Quotient.out_eq o).trans (Finset.mem_filter.1 hi).2.symm)
      rw [← hm, hdk]
    rw [Finset.sum_congr rfl hdo, ← Finset.sum_mul]
    have hcount := N.sum_crossings hκ hf hshift hn0 hU o.out
    rw [Quotient.out_eq] at hcount
    simp only [eA, eQ, M, mk]
    rw [hcount, add_mul, ite_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl fun o _ => horb o, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, hA, hQ, add_zero]

end Naming

end NormalSurfaces.Haken
