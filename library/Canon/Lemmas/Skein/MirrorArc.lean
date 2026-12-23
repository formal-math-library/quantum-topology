/-
The reflection of the closed half-plane in the line `x₁ = 0`, which reverses its orientation, and
the mirror image of the standard trivial arc of the thickened half-plane as a stated tangle.
-/
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Surface.PlaneMaps

/-!
# The mirror image of the standard trivial arc

The reflection `(x₀, x₁) ↦ (x₀, -x₁)` maps the closed half-plane `{x₀ ≥ 0}` onto itself and keeps
its boundary line; it is smooth and reverses every constant orientation.  It carries the standard
trivial arc of the thickened half-plane, the vertical ribbon over the arc of parabola
`4 x₀ = 1 - x₁²` with middle line at height `(1 - x₁) / 2`, to the ribbon over the same arc with
middle line at height `(1 + x₁) / 2`, whose higher end stands over the boundary point `(0, 1)` and
whose lower end stands over `(0, -1)`.

The sets are written out, as in `Canon/Lemmas/Skein/ReturnArc.lean`, so that the statements can
be read against the standard pictures of the boundary relations of stated skein modules without
importing them.

## Main definitions and statements

* `Manifold.Orientation.preserves_ofModel_neg_of_mfderiv_eq`: a self-map of a model space all of
  whose differentials have negative determinant reverses a constant orientation.
* `Skein.mirror`: the reflection `(x₀, x₁) ↦ (x₀, -x₁)` of the closed half-plane;
  `Skein.contMDiff_mirror`, `Skein.preserves_neg_mirror`, `Skein.mirror_mem_boundary_iff`.
* `Skein.mirrorTangle μ ν`: the mirror image of the standard trivial arc as a stated tangle, with
  the label `μ` on its higher end and the label `ν` on its lower end;
  `Skein.mirrorTangle_bands`, `Skein.mem_mirrorTangle_ends`.
* `Skein.image_mirror_returnArc`, `Skein.image_mirror_upperEnd`, `Skein.image_mirror_lowerEnd`:
  the reflection carries the standard trivial arc and its two ends to this tangle and its ends.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A self-map `f` of a model space whose differential at each point `x` is `D x`, of negative
determinant, carries a constant orientation of the model space to the opposite one. -/
theorem Orientation.preserves_ofModel_neg_of_mfderiv_eq [FiniteDimensional ℝ E]
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) {f : H → H} {D : H → E →L[ℝ] E}
    (hD : ∀ x, mfderiv I I f x = D x) (hdet : ∀ x : H, LinearMap.det (D x : E →ₗ[ℝ] E) < 0) :
    (Orientation.ofModel I w).Preserves (-(Orientation.ofModel I w)) f := by
  rw [Orientation.preserves_iff]
  intro x
  have hcard : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
  have hu : IsUnit (LinearMap.det (D x : E →ₗ[ℝ] E)) := (hdet x).ne.isUnit
  let A' : E ≃ₗ[ℝ] E := LinearMap.equivOfIsUnitDet hu
  refine ⟨A', fun v => ?_, ?_⟩
  · exact (LinearMap.equivOfIsUnitDet_apply hu v).trans
      (congrArg (fun L : E →L[ℝ] E => L v) (hD x)).symm
  · refine (_root_.Orientation.map_eq_neg_iff_det_neg w A' hcard).2 ?_
    rw [LinearMap.coe_equivOfIsUnitDet]
    exact hdet x

end Manifold

namespace Skein

/-! ### The reflection of the half-plane -/

/-- The linear reflection `(x₀, x₁) ↦ (x₀, -x₁)` of the plane. -/
def mirrorLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
    (2 : ℝ) • (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The first coordinate of `(x₀, -x₁)`. -/
theorem mirrorLin_apply_zero (z : EuclideanSpace ℝ (Fin 2)) : mirrorLin z 0 = z 0 := by
  simp [mirrorLin]

/-- The second coordinate of `(x₀, -x₁)`. -/
theorem mirrorLin_apply_one (z : EuclideanSpace ℝ (Fin 2)) : mirrorLin z 1 = -z 1 := by
  simp [mirrorLin]
  ring

/-- The determinant of the reflection `(x₀, x₁) ↦ (x₀, -x₁)` is `-1`. -/
theorem det_mirrorLin :
    LinearMap.det (mirrorLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, mirrorLin_apply_zero, mirrorLin_apply_one]

/-- The reflection `(x₀, x₁) ↦ (x₀, -x₁)` of the closed half-plane. -/
def mirror (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨mirrorLin x.1, by rw [mirrorLin_apply_zero]; exact x.2⟩

/-- The first coordinate of the mirror image of a point. -/
theorem mirror_val_zero (x : EuclideanHalfSpace 2) : (mirror x).1 0 = x.1 0 :=
  mirrorLin_apply_zero x.1

/-- The second coordinate of the mirror image of a point. -/
theorem mirror_val_one (x : EuclideanHalfSpace 2) : (mirror x).1 1 = -x.1 1 :=
  mirrorLin_apply_one x.1

/-- The reflection of the half-plane is an involution. -/
theorem mirror_mirror (x : EuclideanHalfSpace 2) : mirror (mirror x) = x := by
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · change (mirror (mirror x)).1 0 = x.1 0
    rw [mirror_val_zero, mirror_val_zero]
  · change (mirror (mirror x)).1 1 = x.1 1
    rw [mirror_val_one, mirror_val_one, neg_neg]

/-- The reflection of the half-plane is injective. -/
theorem mirror_injective : Function.Injective mirror :=
  Function.LeftInverse.injective mirror_mirror

/-- Read through the model, the reflection of the half-plane is the linear reflection of the
plane. -/
theorem model_mirror {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ range (𝓡∂ 2)) :
    (𝓡∂ 2) (mirror ((𝓡∂ 2).symm y)) = mirrorLin y := by
  obtain ⟨x, rfl⟩ := hy
  rw [(𝓡∂ 2).left_inv]
  rfl

/-- The reflection of the half-plane is continuous. -/
theorem continuous_mirror : Continuous mirror :=
  (mirrorLin.continuous.comp continuous_subtype_val).subtype_mk _

/-- The reflection of the half-plane is smooth. -/
theorem contMDiff_mirror : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ mirror := by
  rw [Manifold.contMDiff_modelSpace_iff]
  exact mirrorLin.contDiff.contDiffOn.congr fun y hy => model_mirror hy

/-- The reflection of the half-plane carries every constant orientation to the opposite one. -/
theorem preserves_neg_mirror
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves
      (-(Manifold.Orientation.ofModel (𝓡∂ 2) w)) mirror := by
  refine Manifold.Orientation.preserves_ofModel_neg_of_mfderiv_eq w (D := fun _ => mirrorLin)
    (fun x => ?_) fun _ => ?_
  · rw [(Manifold.mfderiv_modelSpace_of_eqOn continuous_mirror.continuousAt
      (mirrorLin.differentiableAt) fun y hy => model_mirror hy).2]
    exact mirrorLin.fderiv
  · rw [det_mirrorLin]
    norm_num

/-- The reflection of the half-plane keeps the boundary line and the open half-plane. -/
theorem mirror_mem_boundary_iff (x : EuclideanHalfSpace 2) :
    mirror x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0 := by
  rw [Surface.HalfSpace.mem_boundary_iff, mirror_val_zero]

/-- The image of a set of the thickened half-plane under the reflection, the heights being kept,
is its preimage. -/
theorem image_prodMap_mirror (A : Set (EuclideanHalfSpace 2 × ℝ)) :
    Prod.map mirror id '' A = {p | (mirror p.1, p.2) ∈ A} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change (mirror (mirror q.1), q.2) ∈ A
    rw [mirror_mirror]
    exact hq
  · intro hp
    refine ⟨(mirror p.1, p.2), hp, ?_⟩
    change (mirror (mirror p.1), p.2) = p
    rw [mirror_mirror]

/-! ### The mirror image of the standard trivial arc -/

/-- The vertical band over the parabola `t ↦ (t (1 - t), 1 - 2 t)`, with heights going from `1`
to `0` and half-width `1/4`, is a boundary tangle of the thickened half-plane. -/
theorem isTangleParam_mirrorArc :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 =>
        verticalBand (arch fun t => 1 - 2 * t) (fun t => 1 + (0 - 1) * t) (1 / 4)) := by
  refine isTangleParam_arch (g := fun t => 1 - 2 * t) (by fun_prop) ?_ (by norm_num)
    (by norm_num) (fun t _ t' _ e => Or.inl ?_) _
  · have h : deriv (fun t : ℝ => 1 - 2 * t) (1 / 2) = -2 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-(2 * 1)) (1 / 2) :=
        ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).const_sub 1
      rw [mul_one] at h1
      exact h1.deriv
    rw [h]
    norm_num
  · have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
    simp only [arch_val_one] at this
    linarith

variable {L : Type*}

/-- The mirror image of the standard trivial arc of the thickened half-plane as a stated tangle:
the vertical ribbon of half-width `1/4` over the arc of parabola `4 x₀ = 1 - x₁²`, with the label
`μ` on its end over the boundary point `(0, 1)`, at height `1`, and the label `ν` on its end over
the boundary point `(0, -1)`, at height `0`. -/
def mirrorTangle (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle isTangleParam_mirrorArc μ ν

/-- The bands of the mirror image of the standard trivial arc: the points over the parabola
`4 x₀ = 1 - x₁²` whose height differs from `(1 + x₁) / 2` by at most `1/4`. -/
theorem mirrorTangle_bands (μ ν : L) :
    (mirrorTangle μ ν).1.1 =
      {p | 4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧ |p.2 - (1 + p.1.1 1) / 2| ≤ 1 / 4} := by
  rw [mirrorTangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  ext p
  constructor
  · rintro ⟨t, ht, e, hp⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have e0 : p.1.1 0 = t * (1 - t) := by
      rw [e, arch_val_zero, max_eq_left h0]
    have e1 : p.1.1 1 = 1 - 2 * t := by
      rw [e, arch_val_one]
    refine ⟨by rw [e0, e1]; ring, ?_⟩
    have e2 : (1 + p.1.1 1) / 2 = 1 + (0 - 1) * t := by
      rw [e1]
      ring
    rw [e2]
    exact hp
  · rintro ⟨h1, h2⟩
    have hx : 0 ≤ p.1.1 0 := p.1.2
    have hb := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : p.1.1 1 * p.1.1 1 ≤ 1)
    rw [abs_le] at hb
    have ht : (1 - p.1.1 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    refine ⟨(1 - p.1.1 1) / 2, ht, ?_, ?_⟩
    · refine Subtype.ext ?_
      ext i
      fin_cases i
      · have h0 : 0 ≤ (1 - p.1.1 1) / 2 * (1 - (1 - p.1.1 1) / 2) :=
          mul_nonneg ht.1 (by linarith [ht.2])
        change p.1.1 0 = (arch (fun t => 1 - 2 * t) ((1 - p.1.1 1) / 2)).val 0
        rw [arch_val_zero, max_eq_left h0]
        linarith
      · change p.1.1 1 = (arch (fun t => 1 - 2 * t) ((1 - p.1.1 1) / 2)).val 1
        rw [arch_val_one]
        ring
    · have e2 : 1 + (0 - 1) * ((1 - p.1.1 1) / 2) = (1 + p.1.1 1) / 2 := by ring
      rw [e2]
      exact h2

/-- The ends of the mirror image of the standard trivial arc with a given label: the vertical
segment of heights `[3/4, 5/4]` over the boundary point `(0, 1)` if the label is `μ`, and the
vertical segment of heights `[-1/4, 1/4]` over the boundary point `(0, -1)` if the label is
`ν`. -/
theorem mem_mirrorTangle_ends (μ ν l : L) (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (mirrorTangle μ ν).1.2 l ↔
      (p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2 - 1| ≤ 1 / 4) ∧ μ = l ∨
        (p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2| ≤ 1 / 4) ∧ ν = l := by
  rw [mirrorTangle, mem_arcTangle_ends]
  have hpt : ∀ (q : EuclideanHalfSpace 2) (a b : ℝ), q.1 0 = a → q.1 1 = b →
      ∀ q' : EuclideanHalfSpace 2, q'.1 0 = a → q'.1 1 = b → q = q' := by
    intro q a b h0 h1 q' h0' h1'
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact h0.trans h0'.symm
    · exact h1.trans h1'.symm
  have a0 : (arch (fun t => 1 - 2 * t) 0).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have a1 : (arch (fun t => 1 - 2 * t) 0).val 1 = 1 := by
    rw [arch_val_one]
    norm_num
  have b0 : (arch (fun t => 1 - 2 * t) 1).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have b1 : (arch (fun t => 1 - 2 * t) 1).val 1 = -1 := by
    rw [arch_val_one]
    norm_num
  constructor
  · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · refine Or.inl ⟨⟨a0, a1, ?_⟩, hl⟩
      simp only [verticalBand_apply]
      rw [abs_le] at *
      constructor <;> linarith [hs.1, hs.2]
    · refine Or.inr ⟨⟨b0, b1, ?_⟩, hl⟩
      simp only [verticalBand_apply]
      rw [abs_le] at *
      constructor <;> linarith [hs.1, hs.2]
  · rintro (⟨⟨h0, h1, h2⟩, hl⟩ | ⟨⟨h0, h1, h2⟩, hl⟩)
    · rw [abs_le] at h2
      refine ⟨4 * (p.2 - 1), ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inl ⟨hl, ?_⟩⟩
      refine Prod.ext (hpt _ _ _ a0 a1 _ h0 h1) ?_
      simp only [verticalBand_apply]
      ring
    · rw [abs_le] at h2
      refine ⟨4 * p.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inr ⟨hl, ?_⟩⟩
      refine Prod.ext (hpt _ _ _ b0 b1 _ h0 h1) ?_
      simp only [verticalBand_apply]
      ring

/-- The reflection of the half-plane carries the standard trivial arc, the ribbon over the
parabola `4 x₀ = 1 - x₁²` with middle line at height `(1 - x₁) / 2`, to the bands of its mirror
image. -/
theorem image_mirror_returnArc (μ ν : L) :
    Prod.map mirror id '' {p : EuclideanHalfSpace 2 × ℝ |
        4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧ |p.2 - (1 - p.1.1 1) / 2| ≤ 1 / 4} =
      (mirrorTangle μ ν).1.1 := by
  rw [image_prodMap_mirror, mirrorTangle_bands]
  ext p
  simp only [mem_ofPred_eq, mirror_val_zero, mirror_val_one, neg_sq, sub_neg_eq_add]

/-- The reflection of the half-plane carries the vertical segment of heights `[3/4, 5/4]` over
the boundary point `(0, -1)` to the segment of the same heights over `(0, 1)`. -/
theorem image_mirror_upperEnd :
    Prod.map mirror id '' {p : EuclideanHalfSpace 2 × ℝ |
        p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 1| ≤ 1 / 4} =
      {p | p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2 - 1| ≤ 1 / 4} := by
  rw [image_prodMap_mirror]
  ext p
  simp only [mem_ofPred_eq, mirror_val_zero, mirror_val_one, neg_inj]

/-- The reflection of the half-plane carries the vertical segment of heights `[-1/4, 1/4]` over
the boundary point `(0, 1)` to the segment of the same heights over `(0, -1)`. -/
theorem image_mirror_lowerEnd :
    Prod.map mirror id '' {p : EuclideanHalfSpace 2 × ℝ |
        p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4} =
      {p | p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2| ≤ 1 / 4} := by
  rw [image_prodMap_mirror]
  ext p
  simp only [mem_ofPred_eq, mirror_val_zero, mirror_val_one, neg_eq_iff_eq_neg]

end Skein
