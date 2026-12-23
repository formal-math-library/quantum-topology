/-
The Lagrangian of a family of words as an immersed germ at each of its points.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.PolarisationFamily
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# The values of words as a submanifold

When words `w` undo words `v`, the values of `v` at tuples of determinant one form an immersed
submanifold: near each of its points they are the values at the translates of the tuple by the
chart at `1`, and its tangent vectors are exactly the values of the differential.

## Main definitions

* `FarTopology.SkeinFloer.wordImage`: the values.
* `FarTopology.SkeinFloer.wordGerm`: the germ at a point.

## Main results

* `FarTopology.SkeinFloer.nhdsWithin_wordImage_le`: the germ fills a neighbourhood.
* `FarTopology.SkeinFloer.exists_fderiv_wordGerm_eq`: tangent vectors come from the germ.
-/

open Matrix Filter Topology Set

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ} (v : Fin g ⊕ Fin g → FreeGroup (Fin g)) (w : Fin g → FreeGroup (Fin g ⊕ Fin g))

/-- The values of the words at tuples of determinant one. -/
def wordImage : Set (SurfaceTuple g) :=
  wordMap v '' {y | ∀ j, (Matrix.of (y j)).det = 1}

/-- The values of the words at the translates of the tuple of a point. -/
def wordGerm (x : SurfaceTuple g) (b : Fin (g * 3) → ℂ) : SurfaceTuple g :=
  wordMap v (translate (wordMap w x) (blockEquiv g b))

/-- The differential of the germ at a point, in left coordinates. -/
def wordTangent (x : SurfaceTuple g) : (Fin (g * 3) → ℂ) →L[ℂ] Fin g ⊕ Fin g → Fin 3 → ℂ :=
  (wordDifferential v (wordMap w x)).comp (blockEquiv g).toContinuousLinearMap

variable {v w} (hw : ∀ j, FreeGroup.lift v (w j) = FreeGroup.of j)

include hw in
/-- The inverse words give back the tuple of determinant one of a value. -/
theorem det_wordMap_of_mem {x : SurfaceTuple g} (hx : x ∈ wordImage v) :
    (∀ j, (Matrix.of (wordMap w x j)).det = 1) ∧ wordMap v (wordMap w x) = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [wordMap_wordMap hw hy]
  exact ⟨hy, rfl⟩

include hw in
/-- The germ starts at the point. -/
theorem wordGerm_zero {x : SurfaceTuple g} (hx : x ∈ wordImage v) : wordGerm v w x 0 = x := by
  simp [wordGerm, (det_wordMap_of_mem hw hx).2]

include hw in
/-- The germ consists of values. -/
theorem eventually_wordGerm_mem {x : SurfaceTuple g} (hx : x ∈ wordImage v) :
    ∀ᶠ b in 𝓝 0, wordGerm v w x b ∈ wordImage v :=
  (eventually_det_translate (y := fun _ : Fin (g * 3) → ℂ => wordMap w x)
    (a := fun b => blockEquiv g b) (blockEquiv g).continuous.continuousAt (map_zero _)
    (Eventually.of_forall fun _ => (det_wordMap_of_mem hw hx).1)).mono
    fun _ hb => mem_image_of_mem _ hb

variable (v w) in
/-- The germ is holomorphic. -/
theorem analyticAt_wordGerm (x : SurfaceTuple g) : AnalyticAt ℂ (wordGerm v w x) 0 :=
  (analyticAt_wordMap v _).comp (analyticAt_translate analyticAt_const
    ((blockEquiv g).toContinuousLinearMap.analyticAt _) (by simp))

include hw in
/-- The derivative of the germ. -/
theorem fderiv_wordGerm {x : SurfaceTuple g} (hx : x ∈ wordImage v) (b : Fin (g * 3) → ℂ) :
    fderiv ℂ (wordGerm v w x) 0 b = leftTangent x (wordTangent v w x b) := by
  obtain ⟨hdet, hx'⟩ := det_wordMap_of_mem hw hx
  have h := HasFDerivAt.comp (g := fun b => wordMap v (translate (wordMap w x) b))
    (0 : Fin (g * 3) → ℂ)
    ((map_zero (blockEquiv g)).symm ▸ hasFDerivAt_wordMap_translate (v := v) hdet :
      HasFDerivAt _ _ (blockEquiv g (0 : Fin (g * 3) → ℂ))) (blockEquiv g).hasFDerivAt
  rw [(h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) :
    HasFDerivAt (wordGerm v w x) _ 0).fderiv]
  simp [wordTangent, hx']

/-- The coordinates in the chart at a tuple of a nearby tuple. -/
def translateCoord (y₀ y : Fin g → Fin 2 → Fin 2 → ℂ) : Fin (g * 3) → ℂ :=
  (blockEquiv g).symm fun j => tracelessCoord
    ((((Matrix.of (y₀ j)).adjugate * Matrix.of (y j)).trace / 2)⁻¹ •
      ((Matrix.of (y₀ j)).adjugate * Matrix.of (y j)) - 1)

/-- The coordinates are differentiable at the tuple and vanish there. -/
theorem differentiableAt_translateCoord {y₀ : Fin g → Fin 2 → Fin 2 → ℂ}
    (h₀ : ∀ j, (Matrix.of (y₀ j)).det = 1) :
    DifferentiableAt ℂ (translateCoord y₀) y₀ ∧ translateCoord y₀ y₀ = 0 := by
  have hone : ∀ j, (Matrix.of (y₀ j)).adjugate * Matrix.of (y₀ j) = 1 := fun j => by
    rw [adjugate_mul, h₀ j, one_smul]
  constructor
  · refine (blockEquiv g).symm.differentiableAt.comp y₀ (differentiableAt_pi.2 fun j => ?_)
    let l : (Fin g → Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      LinearMap.mulLeft ℂ (Matrix.of (y₀ j)).adjugate ∘ₗ
        (Matrix.ofLinearEquiv ℂ).toLinearMap ∘ₗ LinearMap.proj j
    have hc : DifferentiableAt ℂ (fun y : Fin g → Fin 2 → Fin 2 → ℂ =>
        (((Matrix.of (y₀ j)).adjugate * Matrix.of (y j)).trace / 2)⁻¹) y₀ := by
      have hl : DifferentiableAt ℂ (fun y : Fin g → Fin 2 → Fin 2 → ℂ =>
          ((Matrix.of (y₀ j)).adjugate * Matrix.of (y j)).trace) y₀ :=
        (Matrix.traceLinearMap (Fin 2) ℂ ℂ ∘ₗ l).toContinuousLinearMap.differentiableAt
      refine (hl.mul_const (2 : ℂ)⁻¹).inv ?_
      change ((Matrix.of (y₀ j)).adjugate * Matrix.of (y₀ j)).trace / 2 ≠ 0
      rw [hone, Matrix.trace_one]
      norm_num
    have he : (fun y : Fin g → Fin 2 → Fin 2 → ℂ => tracelessCoord
        ((((Matrix.of (y₀ j)).adjugate * Matrix.of (y j)).trace / 2)⁻¹ •
          ((Matrix.of (y₀ j)).adjugate * Matrix.of (y j)) - 1)) =
        fun y => (((Matrix.of (y₀ j)).adjugate * Matrix.of (y j)).trace / 2)⁻¹ •
          (tracelessCoord ∘ₗ l) y - tracelessCoord 1 := by
      funext y
      rw [map_sub, map_smul]
      rfl
    rw [he]
    exact (hc.smul (tracelessCoord ∘ₗ l).toContinuousLinearMap.differentiableAt).sub_const _
  · refine (blockEquiv g).symm.map_eq_zero_iff.2 (funext fun j => ?_)
    rw [hone, Matrix.trace_one]
    simp

/-- Near a tuple the tuples of determinant one are its translates by their coordinates. -/
theorem eventually_translate_translateCoord {y₀ : Fin g → Fin 2 → Fin 2 → ℂ}
    (h₀ : ∀ j, (Matrix.of (y₀ j)).det = 1) :
    ∀ᶠ y in 𝓝 y₀, (∀ j, (Matrix.of (y j)).det = 1) →
      translate y₀ (blockEquiv g (translateCoord y₀ y)) = y := by
  let c : Fin g → (Fin g → Fin 2 → Fin 2 → ℂ) → ℂ := fun j y =>
    ((Matrix.of (y₀ j)).adjugate * Matrix.of (y j)).trace / 2
  have hc0 : ∀ j, c j y₀ = 1 := fun j => by
    simp only [c]
    rw [adjugate_mul, h₀ j, one_smul, Matrix.trace_one]
    norm_num
  have hroot : ∀ᶠ z : ℂ in 𝓝 1, z ≠ 0 ∧ (z⁻¹ ^ 2) ^ (-(1 / 2) : ℂ) = z := by
    have hct : ContinuousAt (fun z : ℂ => (z⁻¹ ^ 2) ^ (-(1 / 2) : ℂ) + z) 1 := by
      refine ContinuousAt.add (ContinuousAt.cpow ?_ continuousAt_const (Or.inl (by simp)))
        continuousAt_id
      exact (continuousAt_inv₀ one_ne_zero).pow 2
    filter_upwards [hct.eventually_ne (by simp : ((1 : ℂ)⁻¹ ^ 2) ^ (-(1 / 2) : ℂ) + 1 ≠ 0),
      eventually_ne_nhds one_ne_zero] with z hz hz0
    refine ⟨hz0, ?_⟩
    have h := cpow_neg_half_sq (z := z⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hz0))
    generalize (z⁻¹ ^ 2) ^ (-(1 / 2) : ℂ) = s at h hz
    have h' : (s - z) * (s + z) = 0 := by
      field_simp at h
      linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hz)
  have hc : ∀ j, Tendsto (c j) (𝓝 y₀) (𝓝 1) := fun j =>
    Continuous.tendsto' (by fun_prop) _ _ (hc0 j)
  filter_upwards [eventually_all.2 fun j => (hc j).eventually hroot] with y hy hdet
  refine funext fun j => Matrix.of.injective ?_
  obtain ⟨hcne, hcr⟩ := hy j
  set M := (Matrix.of (y₀ j)).adjugate * Matrix.of (y j) with hM
  set z := M.trace / 2 with hz
  replace hcne : z ≠ 0 := hcne
  replace hcr : (z⁻¹ ^ 2) ^ (-(1 / 2) : ℂ) = z := hcr
  have hMdet : M.det = 1 := by rw [hM, det_mul, det_adjugate, h₀ j, hdet j]; simp
  have htr : (z⁻¹ • M - 1).trace = 0 := by
    rw [trace_sub, trace_smul, Matrix.trace_one, show M.trace = 2 * z by rw [hz]; ring]
    rw [smul_eq_mul, inv_mul_eq_div, mul_div_assoc, div_self hcne]
    simp
  have hcoord : blockEquiv g (translateCoord y₀ y) j = tracelessCoord (z⁻¹ • M - 1) := by
    simp [translateCoord, hz, hM]
  have hv : Matrix.of (Matrix.of.symm 1 + tracelessArray (tracelessCoord (z⁻¹ • M - 1))) =
      z⁻¹ • M := by
    change 1 + Matrix.of (tracelessArray (tracelessCoord (z⁻¹ • M - 1))) = _
    rw [tracelessArray_tracelessCoord htr, add_sub_cancel]
  have hchart : Matrix.of (sl2Chart (tracelessCoord (z⁻¹ • M - 1))) = M := by
    rw [sl2Chart, detNormalise, hv, det_smul, hMdet, Fintype.card_fin, mul_one, hcr]
    change z • Matrix.of (Matrix.of.symm 1 + tracelessArray (tracelessCoord (z⁻¹ • M - 1))) = M
    rw [hv, smul_inv_smul₀ hcne]
  rw [translate, Equiv.apply_symm_apply, hcoord, hchart, hM, ← Matrix.mul_assoc, mul_adjugate,
    h₀ j, one_smul, Matrix.one_mul]

include hw in
/-- Near a point the values are the germ at their coordinates. -/
theorem eventually_wordGerm_translateCoord {x : SurfaceTuple g} (hx : x ∈ wordImage v) :
    ∀ᶠ z in 𝓝[wordImage v] x,
      wordGerm v w x (translateCoord (wordMap w x) (wordMap w z)) = z := by
  obtain ⟨hdet, -⟩ := det_wordMap_of_mem hw hx
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((analyticAt_wordMap w x).continuousAt.eventually (eventually_translate_translateCoord hdet))]
    with z hz hzev
  obtain ⟨hzdet, hz'⟩ := det_wordMap_of_mem hw hz
  rw [wordGerm, hzev hzdet, hz']

include hw in
/-- **The germ fills a neighbourhood of the point among the values.** -/
theorem nhdsWithin_wordImage_le {x : SurfaceTuple g} (hx : x ∈ wordImage v) :
    𝓝[wordImage v] x ≤ map (wordGerm v w x) (𝓝 0) := by
  obtain ⟨hdiff, hzero⟩ := differentiableAt_translateCoord (det_wordMap_of_mem hw hx).1
  refine fun A hA => mem_of_superset ?_ (fun z hz => hz.2 ▸ hz.1 :
    {z | wordGerm v w x (translateCoord (wordMap w x) (wordMap w z)) ∈ A ∧
      wordGerm v w x (translateCoord (wordMap w x) (wordMap w z)) = z} ⊆ A)
  have ht : Tendsto (fun z => translateCoord (wordMap w x) (wordMap w z)) (𝓝[wordImage v] x)
      (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    rw [← hzero]
    exact (hdiff.continuousAt.comp_of_eq (analyticAt_wordMap w x).continuousAt rfl).tendsto
  exact (ht.eventually (Filter.mem_map.1 hA)).and (eventually_wordGerm_translateCoord hw hx)

include hw in
/-- **A tangent vector of the values is a derivative of the germ.** -/
theorem exists_fderiv_wordGerm_eq {x : SurfaceTuple g} (hx : x ∈ wordImage v) {u : SurfaceTuple g}
    (hu : u ∈ tangentConeAt ℂ (wordImage v) x) : ∃ b, fderiv ℂ (wordGerm v w x) 0 b = u := by
  obtain ⟨hdiff, hzero⟩ := differentiableAt_translateCoord (det_wordMap_of_mem hw hx).1
  have hF : HasFDerivAt (fun z => wordGerm v w x (translateCoord (wordMap w x) (wordMap w z)))
      ((fderiv ℂ (wordGerm v w x) 0).comp ((fderiv ℂ (translateCoord (wordMap w x)) (wordMap w x)
        ).comp (fderiv ℂ (wordMap w) x))) x :=
    HasFDerivAt.comp (g := wordGerm v w x) x
      (hzero.symm ▸ (analyticAt_wordGerm v w x).differentiableAt.hasFDerivAt :
        HasFDerivAt (wordGerm v w x) (fderiv ℂ (wordGerm v w x) 0)
          (translateCoord (wordMap w x) (wordMap w x)))
      (hdiff.hasFDerivAt.comp x (analyticAt_wordMap w x).differentiableAt.hasFDerivAt)
  have hid : HasFDerivWithinAt id
      ((fderiv ℂ (wordGerm v w x) 0).comp ((fderiv ℂ (translateCoord (wordMap w x)) (wordMap w x)
        ).comp (fderiv ℂ (wordMap w) x))) (wordImage v) x :=
    hF.hasFDerivWithinAt.congr_of_eventuallyEq
      ((eventually_wordGerm_translateCoord hw hx).mono fun z hz => hz.symm)
      (by simp [hzero, wordGerm_zero hw hx])
  have h := hid.unique_on (hasFDerivWithinAt_id x _) hu
  exact ⟨_, h⟩

end FarTopology.SkeinFloer

end
