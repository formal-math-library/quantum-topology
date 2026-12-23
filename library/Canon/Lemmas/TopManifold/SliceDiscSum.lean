/-
Two capped slice discs folded onto half-balls make a slice disc.
-/
import Canon.Lemmas.TopManifold.SliceDiscHalf
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# The boundary connected sum of two slice discs

Two circles of the sphere that run along the great circle `y₂ = y₃ = 0` near opposite hemispheres
and bound locally flat discs in the ball give one: the discs are folded onto the two half-balls,
where they meet in a segment of the flat face.  Charts of the two discs that take the same values
on the face glue along it, in the interior of the segment to a flat chart and at its two ends, by
the fold of the quadrant, to a boundary chart.

## Main results

* `TopManifold.IsCappedSliceDisc.isTopologicallySliceKnot_halves`: the sum bounds a disc.

This file contains lemmas and auxiliary definitions for them only.
-/

open Set Metric Topology
open scoped NNReal

noncomputable section

namespace TopManifold

variable {σ : ℝ}

/-- The closed half-ball `σ y₀ ≤ 0`. -/
abbrev halfBall (σ : ℝ) : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {z | σ * (z : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0}

/-- A half-ball is closed. -/
theorem isClosed_halfBall (σ : ℝ) : IsClosed (halfBall σ) :=
  isClosed_le (by fun_prop) continuous_const

/-- The two half-balls cover the ball. -/
theorem halfBall_union : halfBall 1 ∪ halfBall (-1) = univ :=
  eq_univ_of_forall fun z => (le_total ((z : EuclideanSpace ℝ (Fin 4)) 0) 0).imp
    (fun h => (by linarith : (1 : ℝ) * (z : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0))
    fun h => (by linarith : (-1 : ℝ) * (z : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0)

/-- One side of the two-sided model, `(a, u) ↦ (-σ a, u)`. -/
def sideModel (hσ : σ * σ = 1) :
    ℝ≥0 × (Fin 3 → ℝ) ≃ₜ {v : ℝ × (Fin 3 → ℝ) | σ * v.1 ≤ 0} where
  toFun w := ⟨(-σ * w.1, w.2), by
    show σ * (-σ * (w.1 : ℝ)) ≤ 0
    rw [← mul_assoc, mul_neg, hσ]
    simp⟩
  invFun v := (Real.toNNReal (-σ * v.1.1), v.1.2)
  left_inv w := Prod.ext (NNReal.eq (by
    show ((Real.toNNReal (-σ * (-σ * (w.1 : ℝ))) : ℝ≥0) : ℝ) = (w.1 : ℝ)
    rw [← mul_assoc, neg_mul_neg, hσ, one_mul, Real.coe_toNNReal _ w.1.coe_nonneg])) rfl
  right_inv v := Subtype.ext (Prod.ext (by
    have hv : σ * v.1.1 ≤ 0 := v.2
    show -σ * ((Real.toNNReal (-σ * v.1.1) : ℝ≥0) : ℝ) = v.1.1
    rw [Real.coe_toNNReal _ (by linarith), ← mul_assoc, neg_mul_neg, hσ, one_mul]) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- One side of the model at the ends of the segment: the half-space, with the hyperplane cut by
`u₀ = 0`, folded onto the quarter `σ v₁ ≤ 0` of the half-space. -/
def cornerModel (hσ : σ * σ = 1) :
    ℝ≥0 × (Fin 3 → ℝ) ≃ₜ {v : ℝ≥0 × (Fin 3 → ℝ) | σ * v.2 0 ≤ 0} where
  toFun w := ⟨(⟨cornerFst w.1 (σ * w.2 0), cornerFst_nonneg _ _⟩,
    ![-σ * cornerSnd w.1 (σ * w.2 0), w.2 1, w.2 2]), by
    show σ * (-σ * cornerSnd w.1 (σ * w.2 0)) ≤ 0
    rw [← mul_assoc, mul_neg, hσ]
    linarith [cornerSnd_nonneg (w.1 : ℝ) (σ * w.2 0)]⟩
  invFun v := (Real.toNNReal (2 * v.1.1 * (-σ * v.1.2 0)),
    ![σ * ((v.1.1 : ℝ) ^ 2 - v.1.2 0 ^ 2), v.1.2 1, v.1.2 2])
  left_inv w := Prod.ext (NNReal.eq (by
    show ((Real.toNNReal (2 * cornerFst w.1 (σ * w.2 0) *
      (-σ * (-σ * cornerSnd w.1 (σ * w.2 0))))) : ℝ) = w.1
    rw [← mul_assoc (-σ), neg_mul_neg, hσ, one_mul, two_mul_cornerFst_mul_cornerSnd w.1.coe_nonneg,
      Real.coe_toNNReal _ w.1.coe_nonneg])) (funext fun j => by
    fin_cases j
    · show σ * (cornerFst w.1 (σ * w.2 0) ^ 2 - (-σ * cornerSnd w.1 (σ * w.2 0)) ^ 2) = w.2 0
      rw [mul_pow, neg_sq, sq σ, hσ, one_mul, cornerFst_sq_sub_cornerSnd_sq, ← mul_assoc, hσ,
        one_mul]
    all_goals rfl)
  right_inv v := by
    have hv : σ * v.1.2 0 ≤ 0 := v.2
    have hb : 0 ≤ -σ * v.1.2 0 := by linarith
    have hbv : -σ * (-σ * v.1.2 0) = v.1.2 0 := by rw [← mul_assoc, neg_mul_neg, hσ, one_mul]
    have h1 : ((Real.toNNReal (2 * v.1.1 * (-σ * v.1.2 0)) : ℝ≥0) : ℝ) =
        2 * v.1.1 * (-σ * v.1.2 0) := Real.coe_toNNReal _ (mul_nonneg (by positivity) hb)
    have h2 : σ * (σ * ((v.1.1 : ℝ) ^ 2 - v.1.2 0 ^ 2)) =
        (v.1.1 : ℝ) ^ 2 - (-σ * v.1.2 0) ^ 2 := by
      rw [← mul_assoc, hσ, one_mul, mul_pow, neg_sq, sq σ, hσ, one_mul]
    refine Subtype.ext (Prod.ext (NNReal.eq ?_) (funext fun j => ?_))
    · show cornerFst _ (σ * (σ * ((v.1.1 : ℝ) ^ 2 - v.1.2 0 ^ 2))) = v.1.1
      rw [h1, h2, cornerFst_fold v.1.1.coe_nonneg]
    · fin_cases j
      · show -σ * cornerSnd _ (σ * (σ * ((v.1.1 : ℝ) ^ 2 - v.1.2 0 ^ 2))) = v.1.2 0
        rw [h1, h2, cornerSnd_fold hb, hbv]
      all_goals rfl
  continuous_toFun := by
    have hc : Continuous fun w : ℝ≥0 × (Fin 3 → ℝ) => ((w.1 : ℝ), σ * w.2 0) := by fun_prop
    exact Continuous.subtype_mk (((continuous_cornerFst.comp hc).subtype_mk _).prodMk
      (continuous_pi fun j => by
        fin_cases j
        · exact continuous_const.mul (continuous_cornerSnd.comp hc)
        · show Continuous fun w : ℝ≥0 × (Fin 3 → ℝ) => w.2 1
          fun_prop
        · show Continuous fun w : ℝ≥0 × (Fin 3 → ℝ) => w.2 2
          fun_prop)) _
  continuous_invFun := by
    refine Continuous.prodMk (by fun_prop) (continuous_pi fun j => ?_)
    fin_cases j
    · show Continuous fun v : {v : ℝ≥0 × (Fin 3 → ℝ) | σ * v.2 0 ≤ 0} =>
        σ * ((v.1.1 : ℝ) ^ 2 - v.1.2 0 ^ 2)
      fun_prop
    · show Continuous fun v : {v : ℝ≥0 × (Fin 3 → ℝ) | σ * v.2 0 ≤ 0} => v.1.2 1
      fun_prop
    · show Continuous fun v : {v : ℝ≥0 × (Fin 3 → ℝ) | σ * v.2 0 ≤ 0} => v.1.2 2
      fun_prop

namespace IsCappedSliceDisc

variable {D D' : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {f f' : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {W W' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A chart of the disc at a point of the cap with the values of a projection on the sphere. -/
theorem exists_side_chart (h : IsCappedSliceDisc σ D f W) {i : Fin 4} (hi : (i : ℕ) < 2) {τ : ℝ}
    (hτ : τ * τ = 1) {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hqW : q ∈ W)
    (hqi : 0 < τ * (q : EuclideanSpace ℝ (Fin 4)) i) (hq : OnGreatCircle q) :
    ∃ e : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (ℝ≥0 × (Fin 3 → ℝ)),
      ballInclusion q ∈ e.source ∧ (∀ y ∈ e.source, y ∈ D ↔ OnAxis (e y).2) ∧
      (∀ y ∈ e.source, (e y).1 = 0 ↔ ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1) ∧
      ∀ s, ballInclusion s ∈ e.source → 0 < τ * (s : EuclideanSpace ℝ (Fin 4)) i ∧
        e (ballInclusion s) = (0, hemisphereChart i hτ s) := by
  have hK : ballInclusion q ∈ ballInclusion '' range f := ⟨q, (h.flat q hqW).2 hq, rfl⟩
  obtain ⟨e, he, heD, heF, heS⟩ := exists_chart_of_face
    ((h.disc.mem_boundary_iff_hasBoundaryChartAt (h.disc.subset hK)).1 hK)
    ((hemisphereChart i hτ).restrOpen W h.isOpen) ⟨hqi, hqW⟩
    (fun s hs => (h.mem_iff_of_sphere s).trans
      ((h.flat s hs.2).trans (onAxis_hemisphereChart_iff hi hτ s).symm))
  exact ⟨e, he, heD, heF, fun s hs => ⟨(heS s hs).1.1, (heS s hs).2⟩⟩

/-- A chart of the disc, carried to the half-ball and into a model of that side. -/
def sidePiece (h : IsCappedSliceDisc σ D f W) {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    (e : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℝ≥0 × (Fin 3 → ℝ)))
    (m : ℝ≥0 × (Fin 3 → ℝ) ≃ₜ B) : OpenPartialHomeomorph (halfBall σ) B :=
  ((halfBallFold h.sign).symm.toOpenPartialHomeomorph.trans e).transHomeomorph m

/-- The domain of a carried chart. -/
theorem mem_sidePiece_source (h : IsCappedSliceDisc σ D f W) {Y : Type*} [TopologicalSpace Y]
    {B : Set Y} (e : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℝ≥0 × (Fin 3 → ℝ)))
    (m : ℝ≥0 × (Fin 3 → ℝ) ≃ₜ B) (a : halfBall σ) :
    a ∈ (h.sidePiece e m).source ↔ (halfBallFold h.sign).symm a ∈ e.source :=
  ⟨fun ha => ha.2, fun ha => ⟨trivial, ha⟩⟩

/-- The values of a carried chart. -/
theorem sidePiece_apply (h : IsCappedSliceDisc σ D f W) {Y : Type*} [TopologicalSpace Y]
    {B : Set Y} (e : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℝ≥0 × (Fin 3 → ℝ)))
    (m : ℝ≥0 × (Fin 3 → ℝ) ≃ₜ B) (a : halfBall σ) :
    h.sidePiece e m a = m (e ((halfBallFold h.sign).symm a)) :=
  rfl

/-- A point of the flat face comes from a point of the sphere with the same coordinates. -/
theorem exists_sphere_of_face (h : IsCappedSliceDisc σ D f W) (a : halfBall σ)
    (ha : (a.1 : EuclideanSpace ℝ (Fin 4)) 0 = 0) :
    ∃ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (halfBallFold h.sign).symm a = ballInclusion s ∧
        0 ≤ σ * (s : EuclideanSpace ℝ (Fin 4)) 0 ∧
        ∀ i : Fin 4, i ≠ 0 →
          (s : EuclideanSpace ℝ (Fin 4)) i = (a.1 : EuclideanSpace ℝ (Fin 4)) i := by
  set y := (halfBallFold h.sign).symm a with hy
  have hya : (halfBallFold h.sign y).1 = a.1 := by rw [hy, Homeomorph.apply_symm_apply]
  obtain ⟨h1, h0⟩ := (halfBallFold_apply_zero_eq_zero_iff h.sign y).1 (by rw [hya, ha])
  exact ⟨⟨y.1, mem_sphere_zero_iff_norm.2 h1⟩, Subtype.ext rfl, h0, fun i hi => by
    rw [← hya, halfBallFold_apply_of_ne _ _ hi]⟩

variable (h₁ : IsCappedSliceDisc 1 D f W) (h₂ : IsCappedSliceDisc (-1) D' f' W')

include h₁ h₂

/-- On the left half-ball the folded discs are the first one. -/
theorem mem_union_iff_left {z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hz : z ∈ halfBall 1) : z ∈ h₁.piece ∪ h₂.piece ↔ z ∈ h₁.piece := by
  refine ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
  have hz' : (1 : ℝ) * (z : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 := hz
  have h0 : (z : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by linarith [h₂.piece_subset h']
  exact (h₁.mem_piece_iff_of_face h0).2 ((h₂.mem_piece_iff_of_face h0).1 h')

/-- On the right half-ball the folded discs are the second one. -/
theorem mem_union_iff_right {z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hz : z ∈ halfBall (-1)) : z ∈ h₁.piece ∪ h₂.piece ↔ z ∈ h₂.piece := by
  refine ⟨fun h => h.elim (fun h' => ?_) id, Or.inr⟩
  have hz' : (-1 : ℝ) * (z : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 := hz
  have h0 : (z : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by linarith [h₁.piece_subset h']
  exact (h₂.mem_piece_iff_of_face h0).2 ((h₁.mem_piece_iff_of_face h0).1 h')

/-- Charts of the two discs that agree on the face glue to a chart of the folded discs. -/
theorem exists_glued_chart {Y : Type*} [TopologicalSpace Y] [Nonempty Y] {B₁ B₂ : Set Y}
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hB : B₁ ∪ B₂ = univ) (P : Y → Prop)
    (e₁ e₂ : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℝ≥0 × (Fin 3 → ℝ)))
    (m₁ : ℝ≥0 × (Fin 3 → ℝ) ≃ₜ B₁) (m₂ : ℝ≥0 × (Fin 3 → ℝ) ≃ₜ B₂)
    (hP₁ : ∀ w, P (m₁ w).1 ↔ OnAxis w.2) (hP₂ : ∀ w, P (m₂ w).1 ↔ OnAxis w.2)
    (hD₁ : ∀ y ∈ e₁.source, y ∈ D ↔ OnAxis (e₁ y).2)
    (hD₂ : ∀ y ∈ e₂.source, y ∈ D' ↔ OnAxis (e₂ y).2)
    (hval : ∀ s t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      0 ≤ (s : EuclideanSpace ℝ (Fin 4)) 0 →
      (t : EuclideanSpace ℝ (Fin 4)) 0 = -(s : EuclideanSpace ℝ (Fin 4)) 0 →
      (∀ i : Fin 4, i ≠ 0 → (t : EuclideanSpace ℝ (Fin 4)) i = (s : EuclideanSpace ℝ (Fin 4)) i) →
      ballInclusion s ∈ e₁.source → ballInclusion t ∈ e₂.source →
      (m₁ (e₁ (ballInclusion s))).1 = (m₂ (e₂ (ballInclusion t))).1)
    (hf₁ : ∀ y ∈ e₁.source, (m₁ (e₁ y)).1 ∈ B₂ →
      ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 ∧ 0 ≤ (y : EuclideanSpace ℝ (Fin 4)) 0)
    (hf₂ : ∀ y ∈ e₂.source, (m₂ (e₂ y)).1 ∈ B₁ →
      ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 ∧ (y : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0)
    (a : halfBall 1) (b : halfBall (-1)) (hab : a.1 = b.1)
    (ha : (halfBallFold h₁.sign).symm a ∈ e₁.source)
    (hb : (halfBallFold h₂.sign).symm b ∈ e₂.source) :
    ∃ Φ : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) Y,
      a.1 ∈ Φ.source ∧ (∀ z ∈ Φ.source, z ∈ h₁.piece ∪ h₂.piece ↔ P (Φ z)) ∧
        Φ a.1 = (m₁ (e₁ ((halfBallFold h₁.sign).symm a))).1 := by
  have : Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨a.1⟩
  obtain ⟨Φ, hs, hΦ₁, hΦ₂⟩ := exists_glued_openPartialHomeomorph_of_eqOn (isClosed_halfBall 1)
    (isClosed_halfBall (-1)) halfBall_union hB₁ hB₂ hB (h₁.sidePiece e₁ m₁)
    (h₂.sidePiece e₂ m₂)
    (fun a b hab ha hb => by
      have a0 : (1 : ℝ) * (a.1 : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 := a.2
      have b0 : (-1 : ℝ) * (b.1 : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 := b.2
      have hz : (a.1 : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by rw [← hab] at b0; linarith
      obtain ⟨s, hs, hs0, hsc⟩ := h₁.exists_sphere_of_face a hz
      obtain ⟨t, ht, ht0, htc⟩ := h₂.exists_sphere_of_face b (hab ▸ hz)
      have hc : ∀ i : Fin 4, i ≠ 0 →
          (t : EuclideanSpace ℝ (Fin 4)) i = (s : EuclideanSpace ℝ (Fin 4)) i :=
        fun i hi => by rw [htc i hi, hsc i hi, hab]
      rw [mem_sidePiece_source, hs] at ha
      rw [mem_sidePiece_source, ht] at hb
      rw [sidePiece_apply, sidePiece_apply, hs, ht]
      refine hval s t (by linarith) ?_ hc ha hb
      have hn := sum_succAbove_sq 0 s
      have hn' := sum_succAbove_sq 0 t
      rw [Finset.sum_congr rfl fun j _ => by rw [hc _ (Fin.succAbove_ne 0 j)]] at hn'
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (t : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 =
        (s : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 by linarith) with h | h
      · linarith
      · exact h)
    (fun a ha hm => by
      obtain ⟨h1, h0⟩ := hf₁ _ ((h₁.mem_sidePiece_source e₁ m₁ a).1 ha) hm
      have hz := (halfBallFold_apply_zero_eq_zero_iff h₁.sign _).2 ⟨h1, by rwa [one_mul]⟩
      rw [Homeomorph.apply_symm_apply] at hz
      show (-1 : ℝ) * (a.1 : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0
      rw [hz, mul_zero])
    (fun b hb hm => by
      obtain ⟨h1, h0⟩ := hf₂ _ ((h₂.mem_sidePiece_source e₂ m₂ b).1 hb) hm
      have hz := (halfBallFold_apply_zero_eq_zero_iff h₂.sign _).2 ⟨h1, by linarith⟩
      rw [Homeomorph.apply_symm_apply] at hz
      show (1 : ℝ) * (b.1 : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0
      rw [hz, mul_zero])
  have haΦ : a.1 ∈ Φ.source := (hs _).2
    ⟨fun _ => (h₁.mem_sidePiece_source e₁ m₁ _).2 ha,
      fun hb' => (Subtype.ext hab : (⟨a.1, hb'⟩ : halfBall (-1)) = b) ▸
        (h₂.mem_sidePiece_source e₂ m₂ b).2 hb⟩
  refine ⟨Φ, haΦ, fun z hz => ?_, by rw [hΦ₁ a haΦ, sidePiece_apply]⟩
  obtain ⟨k₁, k₂⟩ := (hs z).1 hz
  rcases (halfBall_union.symm ▸ mem_univ z : z ∈ halfBall 1 ∪ halfBall (-1)) with hA | hA
  · rw [mem_union_iff_left h₁ h₂ hA, h₁.mem_piece_iff z hA, hΦ₁ ⟨z, hA⟩ hz, sidePiece_apply,
      hP₁]
    exact hD₁ _ ((h₁.mem_sidePiece_source e₁ m₁ _).1 (k₁ hA))
  · rw [mem_union_iff_right h₁ h₂ hA, h₂.mem_piece_iff z hA, hΦ₂ ⟨z, hA⟩ hz, sidePiece_apply,
      hP₂]
    exact hD₂ _ ((h₂.mem_sidePiece_source e₂ m₂ _).1 (k₂ hA))

/-- In the interior of the segment the folded discs are flat. -/
theorem hasFlatChartAt_face {z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h0 : (z : EuclideanSpace ℝ (Fin 4)) 0 = 0) (h2 : (z : EuclideanSpace ℝ (Fin 4)) 2 = 0)
    (h3 : (z : EuclideanSpace ℝ (Fin 4)) 3 = 0) (hn : ‖(z : EuclideanSpace ℝ (Fin 4))‖ ≠ 1) :
    HasFlatChartAt 4 2 (h₁.piece ∪ h₂.piece) z := by
  have m1 : z ∈ halfBall 1 := show (1 : ℝ) * _ ≤ 0 by rw [h0, mul_zero]
  have m2 : z ∈ halfBall (-1) := show (-1 : ℝ) * _ ≤ 0 by rw [h0, mul_zero]
  obtain ⟨s, hs, hs0, hsc⟩ := h₁.exists_sphere_of_face ⟨z, m1⟩ h0
  obtain ⟨t, ht, ht0, htc⟩ := h₂.exists_sphere_of_face ⟨z, m2⟩ h0
  have hne : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i : Fin 4, i ≠ 0 → (u : EuclideanSpace ℝ (Fin 4)) i = z.1 i) →
      (u : EuclideanSpace ℝ (Fin 4)) 0 ≠ 0 := fun u hu h => hn (by
    rw [show (z : EuclideanSpace ℝ (Fin 4)) = u from PiLp.ext fun i => by
      rcases eq_or_ne i 0 with rfl | hi
      · rw [h0, h]
      · exact (hu i hi).symm]
    exact mem_sphere_zero_iff_norm.1 u.2)
  obtain ⟨e₁, he₁, hD₁, hF₁, hS₁⟩ := h₁.exists_side_chart (i := 0) (by decide) (τ := 1)
    (by norm_num) (h₁.hemisphere s hs0) (lt_of_le_of_ne hs0 (by simpa [eq_comm] using hne s hsc))
    ⟨by rw [hsc 2 (by decide), h2], by rw [hsc 3 (by decide), h3]⟩
  obtain ⟨e₂, he₂, hD₂, hF₂, hS₂⟩ := h₂.exists_side_chart (i := 0) (by decide) (τ := -1)
    (by norm_num) (h₂.hemisphere t ht0) (lt_of_le_of_ne ht0 (by simpa [eq_comm] using hne t htc))
    ⟨by rw [htc 2 (by decide), h2], by rw [htc 3 (by decide), h3]⟩
  have hface : ∀ (e : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℝ≥0 × (Fin 3 → ℝ))) (ρ : ℝ),
      (∀ y ∈ e.source, (e y).1 = 0 ↔ ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1) →
      (∀ s, ballInclusion s ∈ e.source → 0 < ρ * (s : EuclideanSpace ℝ (Fin 4)) 0) →
      ∀ y ∈ e.source, ((e y).1 : ℝ) ≤ 0 →
        ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 ∧ 0 ≤ ρ * (y : EuclideanSpace ℝ (Fin 4)) 0 := by
    intro e ρ hF hS y hy hle
    have h1 := (hF y hy).1 (NNReal.eq (le_antisymm hle (e y).1.coe_nonneg))
    exact ⟨h1, (hS ⟨y.1, mem_sphere_zero_iff_norm.2 h1⟩ hy).le⟩
  obtain ⟨Φ, hΦs, hΦD, -⟩ := exists_glued_chart h₁ h₂
    (B₁ := {v : ℝ × (Fin 3 → ℝ) | (1 : ℝ) * v.1 ≤ 0})
    (B₂ := {v : ℝ × (Fin 3 → ℝ) | (-1 : ℝ) * v.1 ≤ 0})
    (isClosed_le (by fun_prop) continuous_const) (isClosed_le (by fun_prop) continuous_const)
    (eq_univ_of_forall fun v => (le_total v.1 0).imp
      (fun h => (by linarith : (1 : ℝ) * v.1 ≤ 0)) fun h => (by linarith : (-1 : ℝ) * v.1 ≤ 0))
    (fun v => OnAxis v.2) e₁ e₂ (sideModel h₁.sign) (sideModel h₂.sign) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) hD₁ hD₂
    (fun u v _ _ huv hu hv => by
      rw [(hS₁ u hu).2, (hS₂ v hv).2]
      refine Prod.ext (by simp [sideModel]) (funext fun j => ?_)
      exact (huv _ (Fin.succAbove_ne 0 j)).symm)
    (fun y hy hm => by
      have hm' : (-1 : ℝ) * (-1 * ((e₁ y).1 : ℝ)) ≤ 0 := hm
      simpa using hface e₁ 1 hF₁ (fun s hs => (hS₁ s hs).1) y hy (by linarith))
    (fun y hy hm => by
      have hm' : (1 : ℝ) * (-(-1) * ((e₂ y).1 : ℝ)) ≤ 0 := hm
      obtain ⟨k1, k0⟩ := hface e₂ (-1) hF₂ (fun s hs => (hS₂ s hs).1) y hy (by linarith)
      exact ⟨k1, by linarith⟩)
    ⟨z, m1⟩ ⟨z, m2⟩ rfl (hs ▸ he₁) (ht ▸ he₂)
  refine ⟨Φ.transHomeomorph fullSplit.symm, hΦs,
    image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
  rw [mem_coordPlane_iff_onAxis, OpenPartialHomeomorph.transHomeomorph_apply,
    Function.comp_apply, Homeomorph.apply_symm_apply]
  exact hΦD y hy

/-- At the ends of the segment the folded discs have boundary charts. -/
theorem hasBoundaryChartAt_face {z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h0 : (z : EuclideanSpace ℝ (Fin 4)) 0 = 0) (h2 : (z : EuclideanSpace ℝ (Fin 4)) 2 = 0)
    (h3 : (z : EuclideanSpace ℝ (Fin 4)) 3 = 0) (hn : ‖(z : EuclideanSpace ℝ (Fin 4))‖ = 1) :
    HasBoundaryChartAt 4 2 (h₁.piece ∪ h₂.piece) z := by
  have m1 : z ∈ halfBall 1 := show (1 : ℝ) * _ ≤ 0 by rw [h0, mul_zero]
  have m2 : z ∈ halfBall (-1) := show (-1 : ℝ) * _ ≤ 0 by rw [h0, mul_zero]
  set s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨z.1, mem_sphere_zero_iff_norm.2 hn⟩
  have hfix : ∀ {ρ : ℝ} (hρ : ρ * ρ = 1) (m : z ∈ halfBall ρ),
      (halfBallFold hρ).symm ⟨z, m⟩ = ballInclusion s := fun {ρ} hρ m =>
    (halfBallFold hρ).injective <| by
      rw [Homeomorph.apply_symm_apply]
      exact Subtype.ext
        (halfBallFold_of_norm_eq_one hρ (y := ballInclusion s) hn (le_of_le_of_eq m rfl)).symm
  obtain ⟨τ, hτ, hτs⟩ : ∃ τ : ℝ, τ * τ = 1 ∧ 0 < τ * (s : EuclideanSpace ℝ (Fin 4)) 1 := by
    have := EuclideanSpace.real_norm_sq_eq (z : EuclideanSpace ℝ (Fin 4))
    rw [hn, Fin.sum_univ_four, h0, h2, h3] at this
    rcases lt_trichotomy ((z : EuclideanSpace ℝ (Fin 4)) 1) 0 with h | h | h
    · exact ⟨-1, by norm_num, show (0 : ℝ) < -1 * z.1 1 by linarith⟩
    · rw [h] at this
      norm_num at this
    · exact ⟨1, by norm_num, show (0 : ℝ) < 1 * z.1 1 by linarith⟩
  have hsW : ∀ ρ : ℝ, (0 : ℝ) ≤ ρ * (s : EuclideanSpace ℝ (Fin 4)) 0 := fun ρ => by
    show (0 : ℝ) ≤ ρ * z.1 0
    rw [h0, mul_zero]
  obtain ⟨e₁, he₁, hD₁, hF₁, hS₁⟩ := h₁.exists_side_chart (i := 1) (by decide) hτ
    (h₁.hemisphere s (hsW _)) hτs ⟨h2, h3⟩
  obtain ⟨e₂, he₂, hD₂, hF₂, hS₂⟩ := h₂.exists_side_chart (i := 1) (by decide) hτ
    (h₂.hemisphere s (hsW _)) hτs ⟨h2, h3⟩
  have hface : ∀ (e : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℝ≥0 × (Fin 3 → ℝ))) (ρ : ℝ),
      (∀ y ∈ e.source, (e y).1 = 0 ↔ ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1) →
      (∀ u, ballInclusion u ∈ e.source →
        e (ballInclusion u) = (0, hemisphereChart 1 hτ u)) →
      ∀ y ∈ e.source, cornerSnd (e y).1 (ρ * (e y).2 0) = 0 →
        ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 ∧ 0 ≤ ρ * (y : EuclideanSpace ℝ (Fin 4)) 0 := by
    intro e ρ hF hS y hy hc
    have ha : ((e y).1 : ℝ) = 0 := by
      rw [← two_mul_cornerFst_mul_cornerSnd (e y).1.coe_nonneg (ρ * (e y).2 0), hc, mul_zero]
    have hb : 0 ≤ ρ * (e y).2 0 := by
      rw [← cornerFst_sq_sub_cornerSnd_sq (e y).1 (ρ * (e y).2 0), hc]
      simpa using sq_nonneg (cornerFst ((e y).1 : ℝ) (ρ * (e y).2 0))
    have h1 := (hF y hy).1 (NNReal.eq ha)
    have he := hS ⟨y.1, mem_sphere_zero_iff_norm.2 h1⟩ hy
    rw [show ballInclusion ⟨y.1, mem_sphere_zero_iff_norm.2 h1⟩ = y from Subtype.ext rfl] at he
    rw [he] at hb
    exact ⟨h1, hb⟩
  obtain ⟨Φ, hΦs, hΦD, hΦz⟩ := exists_glued_chart h₁ h₂
    (B₁ := {v : ℝ≥0 × (Fin 3 → ℝ) | (1 : ℝ) * v.2 0 ≤ 0})
    (B₂ := {v : ℝ≥0 × (Fin 3 → ℝ) | (-1 : ℝ) * v.2 0 ≤ 0})
    (isClosed_le (by fun_prop) continuous_const) (isClosed_le (by fun_prop) continuous_const)
    (eq_univ_of_forall fun v => (le_total (v.2 0) 0).imp
      (fun h => (by linarith : (1 : ℝ) * v.2 0 ≤ 0))
      fun h => (by linarith : (-1 : ℝ) * v.2 0 ≤ 0))
    (fun v => OnAxis v.2) e₁ e₂ (cornerModel h₁.sign) (cornerModel h₂.sign) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) hD₁ hD₂
    (fun u v hu0 hv0 huv hu hv => by
      rw [(hS₁ u hu).2, (hS₂ v hv).2]
      have hc : (-1 : ℝ) * hemisphereChart 1 hτ v 0 = 1 * hemisphereChart 1 hτ u 0 := by
        show (-1 : ℝ) * (v : EuclideanSpace ℝ (Fin 4)) 0 = 1 * (u : EuclideanSpace ℝ (Fin 4)) 0
        rw [hv0]
        ring
      have hu1 : (0 : ℝ) ≤ 1 * hemisphereChart 1 hτ u 0 := by
        show (0 : ℝ) ≤ 1 * (u : EuclideanSpace ℝ (Fin 4)) 0
        linarith
      have hsnd : cornerSnd 0 (1 * hemisphereChart 1 hτ u 0) = 0 := by
        rw [cornerSnd, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hu1]
        simp
      refine Prod.ext (NNReal.eq ?_) (funext fun j => ?_)
      · show cornerFst _ _ = cornerFst _ _
        rw [hc]
      · fin_cases j
        · show -1 * cornerSnd _ _ = -(-1) * cornerSnd _ _
          rw [hc, NNReal.coe_zero, hsnd, mul_zero, mul_zero]
        all_goals exact (huv _ (by decide)).symm)
    (fun y hy hm => by
      have hm' : (-1 : ℝ) * (-1 * cornerSnd (e₁ y).1 (1 * (e₁ y).2 0)) ≤ 0 := hm
      obtain ⟨k1, k0⟩ := hface e₁ 1 hF₁ (fun u hu => (hS₁ u hu).2) y hy
        (le_antisymm (by linarith) (cornerSnd_nonneg _ _))
      exact ⟨k1, by linarith⟩)
    (fun y hy hm => by
      have hm' : (1 : ℝ) * (-(-1) * cornerSnd (e₂ y).1 (-1 * (e₂ y).2 0)) ≤ 0 := hm
      obtain ⟨k1, k0⟩ := hface e₂ (-1) hF₂ (fun u hu => (hS₂ u hu).2) y hy
        (le_antisymm (by linarith) (cornerSnd_nonneg _ _))
      exact ⟨k1, by linarith⟩)
    ⟨z, m1⟩ ⟨z, m2⟩ rfl ((hfix h₁.sign m1).symm ▸ he₁) ((hfix h₂.sign m2).symm ▸ he₂)
  refine ⟨two_pos, Φ.transHomeomorph halfSplit.symm, hΦs, ?_,
    image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
  · show ((Φ z).1 : ℝ) = 0
    rw [hΦz, hfix h₁.sign m1, (hS₁ s he₁).2]
    show cornerFst 0 (1 * z.1 0) = 0
    rw [h0, mul_zero, cornerFst]
    simp
  · show _ ↔ (halfSplit.symm (Φ y)).1 ∈ coordPlane 4 2
    rw [mem_coordPlane_iff_onAxis, show (fullSplit (halfSplit.symm (Φ y)).1).2 = (Φ y).2 from
      congrArg Prod.snd (halfSplit.apply_symm_apply (Φ y))]
    exact hΦD y hy

omit h₁ h₂

/-- The fold on the complement of the hemisphere `σ y₀ ≥ 0`, onto the open half-ball. -/
def openFold (hσ : σ * σ = 1) :
    OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun y := (halfBallFold hσ y).1
  invFun z :=
    if hz : σ * (z : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 then (halfBallFold hσ).symm ⟨z, hz⟩ else z
  source := {y | σ * ((halfBallFold hσ y).1 : EuclideanSpace ℝ (Fin 4)) 0 < 0}
  target := {z | σ * (z : EuclideanSpace ℝ (Fin 4)) 0 < 0}
  map_source' _ hy := hy
  map_target' z hz := by
    have hz' : σ * (z : EuclideanSpace ℝ (Fin 4)) 0 < 0 := hz
    show σ * _ < 0
    rw [dif_pos hz'.le, Homeomorph.apply_symm_apply]
    exact hz'
  left_inv' y hy := by
    have hy' : σ * ((halfBallFold hσ y).1 : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 := (halfBallFold hσ y).2
    rw [dif_pos hy']
    exact (halfBallFold hσ).symm_apply_apply y
  right_inv' z hz := by
    have hz' : σ * (z : EuclideanSpace ℝ (Fin 4)) 0 < 0 := hz
    rw [dif_pos hz'.le, Homeomorph.apply_symm_apply]
  open_source := (isOpen_lt (f := fun z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      σ * (z : EuclideanSpace ℝ (Fin 4)) 0) (by fun_prop) continuous_const).preimage
    (continuous_subtype_val.comp (halfBallFold hσ).continuous)
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := (continuous_subtype_val.comp (halfBallFold hσ).continuous).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((halfBallFold hσ).symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun z => ?_)).congr fun z => ?_
    · have hz : σ * (z.1 : EuclideanSpace ℝ (Fin 4)) 0 < 0 := z.2
      exact hz.le
    · have hz : σ * (z.1 : EuclideanSpace ℝ (Fin 4)) 0 < 0 := z.2
      rw [Set.domRestrict_apply, dif_pos hz.le, Function.comp_apply]

/-- Off the flat face the charts of a disc give charts of the folded discs. -/
theorem hasChartAt_off_face {ρ : ℝ} (h : IsCappedSliceDisc ρ D f W)
    {S : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS : ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ρ * (z : EuclideanSpace ℝ (Fin 4)) 0 < 0 → (z ∈ S ↔ z ∈ h.piece))
    {z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} (hz : z ∈ h.piece)
    (h0 : ρ * (z : EuclideanSpace ℝ (Fin 4)) 0 < 0) :
    HasFlatChartAt 4 2 S z ∨ HasBoundaryChartAt 4 2 S z := by
  set F := openFold h.sign
  have hmem : ∀ w ∈ F.target, w ∈ S ↔ F.symm w ∈ D := fun w hw => by
    have hw' : ρ * (w : EuclideanSpace ℝ (Fin 4)) 0 < 0 := hw
    rw [hS w hw', h.mem_piece_iff w hw'.le]
    refine iff_of_eq (congrArg (· ∈ D) ?_)
    simp [F, openFold, hw'.le]
  rcases h.disc.isProperSubmanifold.2.2 (F.symm z) ((hmem z h0).1 ((hS z h0).2 hz)) with
    ⟨Φ, hx, hΦ⟩ | ⟨hk, Φ, hx, hx0, hΦ⟩
  · exact Or.inl ⟨F.symm.trans Φ, ⟨h0, hx⟩, image_source_inter_eq_of_mem_iff _ _ _ fun w hw =>
      (hmem w hw.1).trans (mem_iff_of_image_source_inter_eq Φ hΦ hw.2)⟩
  · exact Or.inr ⟨hk, F.symm.trans Φ, ⟨h0, hx⟩, hx0,
      image_source_inter_eq_of_mem_iff _ _ _ fun w hw =>
        (hmem w hw.1).trans (mem_iff_of_image_source_inter_eq Φ hΦ hw.2)⟩

include h₁ h₂

/-- The folded discs form a proper surface. -/
theorem isProperSubmanifold_union : IsProperSubmanifold 4 2 (h₁.piece ∪ h₂.piece) := by
  refine ⟨by norm_num, (h₁.isCompact_piece.union h₂.isCompact_piece).isClosed, fun z hz => ?_⟩
  rcases lt_trichotomy ((z : EuclideanSpace ℝ (Fin 4)) 0) 0 with hlt | heq | hgt
  · refine h₁.hasChartAt_off_face (fun w hw => mem_union_iff_left h₁ h₂ (le_of_lt hw)) ?_
      (by linarith)
    exact (mem_union_iff_left h₁ h₂ (show (1 : ℝ) * _ ≤ 0 by linarith)).1 hz
  · obtain ⟨h2, h3⟩ := hz.elim (h₁.mem_piece_iff_of_face heq).1 (h₂.mem_piece_iff_of_face heq).1
    by_cases hn : ‖(z : EuclideanSpace ℝ (Fin 4))‖ = 1
    · exact Or.inr (hasBoundaryChartAt_face h₁ h₂ heq h2 h3 hn)
    · exact Or.inl (hasFlatChartAt_face h₁ h₂ heq h2 h3 hn)
  · refine h₂.hasChartAt_off_face (fun w hw => mem_union_iff_right h₁ h₂ (le_of_lt hw)) ?_
      (by linarith)
    exact (mem_union_iff_right h₁ h₂ (show (-1 : ℝ) * _ ≤ 0 by linarith)).1 hz

/-- **The sum of two capped slice circles is topologically slice.** -/
theorem isTopologicallySliceKnot_halves :
    IsTopologicallySliceKnot
      (f '' {p | (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0} ∪
        f' '' {p | 0 ≤ (p : EuclideanSpace ℝ (Fin 2)) 0}) := by
  classical
  obtain ⟨P₁, P₁c, P₁i, P₁r, P₁d, P₁f, P₁S⟩ := h₁.exists_param
  obtain ⟨P₂, P₂c, P₂i, P₂r, P₂d, P₂f, P₂S⟩ := h₂.exists_param
  have hm : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ¬ (1 : ℝ) * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 →
      (-1 : ℝ) * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 := fun p hp => by linarith
  set E : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    if hp : (1 : ℝ) * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 then P₁ ⟨p, hp⟩
    else P₂ ⟨p, hm p hp⟩ with hE
  have E₁ : ∀ p, E p.1 = P₁ p := fun p => dif_pos p.2
  have E₂ : ∀ p, E p.1 = P₂ p := fun p => by
    by_cases hp : (1 : ℝ) * (p.1 : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0
    · have hp' : (-1 : ℝ) * (p.1 : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 := p.2
      have h0 : (p.1 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by linarith
      rw [hE]
      simp only [dif_pos hp]
      exact Subtype.ext ((P₁d ⟨p.1, hp⟩ h0).trans (P₂d p h0).symm)
    · exact dif_neg hp
  have hEc : Continuous E := by
    rw [← continuousOn_univ, ← show {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        (1 : ℝ) * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0} ∪
        {p | (-1 : ℝ) * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0} = univ from
      eq_univ_of_forall fun p => (em _).imp id (hm p)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le (by fun_prop) continuous_const)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact P₁c.congr fun p => (E₁ p).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact P₂c.congr fun p => (E₂ p).symm
  have hside : ∀ p₁ p₂, P₁ p₁ = P₂ p₂ → p₁.1 = p₂.1 := fun p₁ p₂ he => by
    have hr₁ : P₁ p₁ ∈ h₁.piece := P₁r ▸ mem_range_self p₁
    have hr₂ : P₁ p₁ ∈ h₂.piece := he ▸ P₂r ▸ mem_range_self p₂
    have h0 : (P₁ p₁ : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
      linarith [h₁.piece_subset hr₁, h₂.piece_subset hr₂]
    have a0 := P₁f p₁ h0
    have b0 := P₂f p₂ (he ▸ h0)
    have hv := congrArg Subtype.val he
    rw [P₁d p₁ a0, P₂d p₂ b0] at hv
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact a0.trans b0.symm
    · simpa using congrFun (congrArg WithLp.ofLp hv) 1
  have hEi : Function.Injective E := fun p q he => by
    by_cases hp : (1 : ℝ) * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 <;>
      by_cases hq : (1 : ℝ) * (q : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0
    · exact congrArg Subtype.val (P₁i ((E₁ ⟨p, hp⟩).symm.trans (he.trans (E₁ ⟨q, hq⟩))))
    · exact hside ⟨p, hp⟩ ⟨q, hm q hq⟩
        ((E₁ ⟨p, hp⟩).symm.trans (he.trans (E₂ ⟨q, hm q hq⟩)))
    · exact (hside ⟨q, hq⟩ ⟨p, hm p hp⟩
        ((E₁ ⟨q, hq⟩).symm.trans (he.symm.trans (E₂ ⟨p, hm p hp⟩)))).symm
    · exact congrArg Subtype.val
        (P₂i ((E₂ ⟨p, hm p hp⟩).symm.trans (he.trans (E₂ ⟨q, hm q hq⟩))))
  have hEr : range E = h₁.piece ∪ h₂.piece := by
    ext z
    rw [← P₁r, ← P₂r]
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : (1 : ℝ) * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0
      · exact Or.inl ⟨⟨p, hp⟩, (E₁ ⟨p, hp⟩).symm⟩
      · exact Or.inr ⟨⟨p, hm p hp⟩, (E₂ ⟨p, hm p hp⟩).symm⟩
    · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
      exacts [⟨p.1, E₁ p⟩, ⟨p.1, E₂ p⟩]
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨range E, hEr ▸ isProperSubmanifold_union h₁ h₂,
    (hEc.isClosedEmbedding hEi).isEmbedding.toHomeomorph, ?_⟩
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    set t : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩
    by_cases hp0 : (1 : ℝ) * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0
    · refine ⟨f t, Or.inl ⟨t, show p.1 0 ≤ 0 by linarith, rfl⟩, ?_⟩
      show _ = (E p : EuclideanSpace ℝ (Fin 4))
      rw [show E p = _ from E₁ ⟨p, hp0⟩, P₁S ⟨p, hp0⟩ t (Subtype.ext rfl)]
    · have hp1 := hm p hp0
      refine ⟨f' t, Or.inr ⟨t, show 0 ≤ p.1 0 by linarith, rfl⟩, ?_⟩
      show _ = (E p : EuclideanSpace ℝ (Fin 4))
      rw [show E p = _ from E₂ ⟨p, hp1⟩, P₂S ⟨p, hp1⟩ t (Subtype.ext rfl)]
  · rintro ⟨q, (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩), hq⟩
    · refine ⟨ballInclusion t, mem_sphere_zero_iff_norm.1 t.2, Subtype.ext ?_⟩
      have ht' : (t : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 := ht
      have hm1 : (1 : ℝ) * ((ballInclusion t : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
          EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 := show (1 : ℝ) * t.1 0 ≤ 0 by linarith
      show (E (ballInclusion t) : EuclideanSpace ℝ (Fin 4)) = _
      rw [show E (ballInclusion t) = _ from E₁ ⟨_, hm1⟩, P₁S ⟨_, hm1⟩ t rfl]
      exact hq
    · refine ⟨ballInclusion t, mem_sphere_zero_iff_norm.1 t.2, Subtype.ext ?_⟩
      have ht' : 0 ≤ (t : EuclideanSpace ℝ (Fin 2)) 0 := ht
      have hm2 : (-1 : ℝ) * ((ballInclusion t : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
          EuclideanSpace ℝ (Fin 2)) 0 ≤ 0 := show (-1 : ℝ) * t.1 0 ≤ 0 by linarith
      show (E (ballInclusion t) : EuclideanSpace ℝ (Fin 4)) = _
      rw [show E (ballInclusion t) = _ from E₂ ⟨_, hm2⟩, P₂S ⟨_, hm2⟩ t rfl]
      exact hq

end IsCappedSliceDisc

end TopManifold
