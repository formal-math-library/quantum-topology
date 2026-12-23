/-
A chart at the boundary shrunk along the first coordinate of the half-plane.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.EndWeightBoundary

/-!
# A chart at the boundary shrunk along the first coordinate

The standard pictures of the thickened half-plane (the two strands ending on the boundary, the
cap) coincide where `x₀ ≥ 2`.  For an increasing smooth function `g` of the line which is the
identity on `(-∞, 41/20]` the map `(x₀, x₁) ↦ (g x₀, x₁)` of the half-plane carries each of
these pictures to itself, and a chart at the boundary composed with it is a chart at the
boundary with the same pictures in a smaller half-ball: the part `x₀ ≤ g 3` of the old one.

## Main definitions

* `Skein.KRel.halfPlaneStretch g`: the map `(x₀, x₁) ↦ (g x₀, x₁)` of the half-plane.

## Main statements

* `Skein.KRel.exists_chartStretch`: a function `g` with `g 3 = 5/2`.
* `Skein.IsOrientedHalfDisc.comp_halfPlaneStretch`: the composed chart.
* `Skein.KRel.image_comp_halfPlaneStretch_standardHalfBall`,
  `Skein.KRel.image_comp_halfPlaneStretch_endStrands`,
  `Skein.KRel.image_comp_halfPlaneStretch_endCap`,
  `Skein.KRel.image_comp_halfPlaneStretch_ends`: the pictures of the composed chart.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

namespace KRel

/-- The map `(x₀, x₁) ↦ (g x₀, x₁)` of the half-plane. -/
def halfPlaneStretch (g : ℝ → ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  halfPlanePt (g (x.1 0)) (x.1 1)

/-- An increasing smooth function which is the identity on `(-∞, 41/20]` and maps `3` to
`5/2`. -/
theorem exists_chartStretch : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧
    (∀ x ≤ 41 / 20, g x = x) ∧ g 3 = 5 / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 5 / 2 + (x - 3) / 10) (1 / 10) t := fun t => by
    simpa using (((hasDerivAt_id t).sub_const 3).div_const 10).const_add (5 / 2)
  obtain ⟨g, hg, hg', hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 41 / 20) (b := 9 / 4) (by norm_num) (f₀ := id) (f₁ := fun x => 5 / 2 + (x - 3) / 10)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) contDiff_id.contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => 5 / 2 + (x - 3) / 10).contDiffOn
    (fun t _ => by simp) (fun t _ => by rw [(hd t).deriv]; norm_num)
    (fun t ht => by simp only [id]; linarith [ht.2])
  exact ⟨g, hg, hg', fun x hx => hl x hx, by rw [hr 3 (by norm_num)]; norm_num⟩

section Stretch

variable {g : ℝ → ℝ}

/-- The second coordinate of the image of a point under the stretch. -/
theorem halfPlaneStretch_val_one (g : ℝ → ℝ) (x : EuclideanHalfSpace 2) :
    (halfPlaneStretch g x).val 1 = x.val 1 :=
  rfl

/-- The first coordinate of the image of a point under the stretch by an increasing function
which fixes `0`. -/
theorem halfPlaneStretch_val_zero (hg' : ∀ x, 0 < deriv g x) (hg0 : g 0 = 0)
    (x : EuclideanHalfSpace 2) : (halfPlaneStretch g x).val 0 = g (x.val 0) := by
  have h := (strictMono_of_deriv_pos hg').monotone x.2
  rw [hg0] at h
  exact max_eq_left h

/-- The stretch of the plane: the map `(y₀, y₁) ↦ (g y₀, y₁)`. -/
def planeStretch (g : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[g (y 0), y 1]

/-- The stretch of the plane by a smooth function is smooth. -/
theorem contDiff_planeStretch (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (planeStretch g) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact hg.comp (contDiff_euclidean.1 contDiff_id 0)
  · exact contDiff_euclidean.1 contDiff_id 1

/-- The first coordinate of the derivative of the stretch of the plane. -/
theorem fderiv_planeStretch_apply_zero (hg : ContDiff ℝ ∞ g) (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (planeStretch g) z v 0 = deriv g (z 0) * v 0 := by
  have hd : DifferentiableAt ℝ (planeStretch g) z :=
    (contDiff_planeStretch hg).differentiable (by simp) z
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt 0).hasFDerivAt Filter.univ_mem
  have hl : HasDerivAt g (deriv g (z 0)) (z 0) := (hg.differentiable (by simp) (z 0)).hasDerivAt
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h2 := hl.comp_hasFDerivAt z hp
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) h3
  simpa [mul_comm] using h4

/-- The second coordinate of the derivative of the stretch of the plane. -/
theorem fderiv_planeStretch_apply_one (hg : ContDiff ℝ ∞ g) (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (planeStretch g) z v 1 = v 1 := by
  have hd : DifferentiableAt ℝ (planeStretch g) z :=
    (contDiff_planeStretch hg).differentiable (by simp) z
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt 1).hasFDerivAt Filter.univ_mem
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 1)
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h3 := h1.unique hp
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) h3
  simpa using h4

/-- The derivative of the stretch of the plane by an increasing function has positive
determinant. -/
theorem det_fderiv_planeStretch_pos (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x)
    (z : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ (planeStretch g) z :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [HalfPlaneBoundary.det_eq, fderiv_planeStretch_apply_zero hg,
    fderiv_planeStretch_apply_zero hg, fderiv_planeStretch_apply_one hg,
    fderiv_planeStretch_apply_one hg]
  simpa using hg' (z 0)

/-- Read through the model, the stretch of the half-plane is the stretch of the plane. -/
theorem model_halfPlaneStretch (hg' : ∀ x, 0 < deriv g x) (hg0 : g 0 = 0)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ range (𝓡∂ 2)) :
    (𝓡∂ 2) (halfPlaneStretch g ((𝓡∂ 2).symm y)) = planeStretch g y := by
  obtain ⟨x, rfl⟩ := hy
  rw [(𝓡∂ 2).left_inv]
  ext k
  fin_cases k
  · exact halfPlaneStretch_val_zero hg' hg0 x
  · rfl

/-- The stretch of the half-plane by a continuous function is continuous. -/
theorem continuous_halfPlaneStretch (hg : Continuous g) : Continuous (halfPlaneStretch g) :=
  continuous_halfPlanePt.comp
    ((hg.comp ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)).prodMk
      ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val))

/-- The stretch of the half-plane by a smooth increasing function which fixes `0` is smooth. -/
theorem contMDiff_halfPlaneStretch (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x)
    (hg0 : g 0 = 0) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (halfPlaneStretch g) := by
  rw [Manifold.contMDiff_modelSpace_iff]
  exact (contDiff_planeStretch hg).contDiffOn.congr fun y hy => model_halfPlaneStretch hg' hg0 hy

/-- The stretch of the half-plane by a smooth increasing function which fixes `0` preserves the
standard orientation. -/
theorem preserves_halfPlaneStretch (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x)
    (hg0 : g 0 = 0) : halfPlaneOrientation.Preserves halfPlaneOrientation (halfPlaneStretch g) :=
  (Manifold.Orientation.preserves_ofModel_iff _ (continuous_halfPlaneStretch hg.continuous)
    ((contDiff_planeStretch hg).differentiable (by simp))
    fun _ hy => model_halfPlaneStretch hg' hg0 hy).2 fun _ => det_fderiv_planeStretch_pos hg hg' _

/-- The stretch of the half-plane by an increasing function which fixes `0` is injective. -/
theorem injective_halfPlaneStretch (hg' : ∀ x, 0 < deriv g x) (hg0 : g 0 = 0) :
    Function.Injective (halfPlaneStretch g) := by
  intro x y hxy
  have h0 : (halfPlaneStretch g x).val 0 = (halfPlaneStretch g y).val 0 := by rw [hxy]
  have h1 : (halfPlaneStretch g x).val 1 = (halfPlaneStretch g y).val 1 := by rw [hxy]
  rw [halfPlaneStretch_val_zero hg' hg0, halfPlaneStretch_val_zero hg' hg0] at h0
  exact halfPlane_ext ((strictMono_of_deriv_pos hg').injective h0) h1

/-- The stretch of the half-plane by an increasing function which fixes `0` sends exactly the
boundary points to boundary points. -/
theorem halfPlaneStretch_val_zero_eq_zero_iff (hg' : ∀ x, 0 < deriv g x) (hg0 : g 0 = 0)
    (x : EuclideanHalfSpace 2) : (halfPlaneStretch g x).val 0 = 0 ↔ x.val 0 = 0 := by
  rw [halfPlaneStretch_val_zero hg' hg0]
  constructor
  · intro h
    exact (strictMono_of_deriv_pos hg').injective (h.trans hg0.symm)
  · intro h
    rw [h, hg0]

/-- The stretch of the half-plane by an increasing function with `g 0 = 0` and `g 3 ≤ 3` maps
the standard half-disc into its part `x₀ ≤ g 3`. -/
theorem halfPlaneStretch_mem_standardHalfDisc (hg' : ∀ x, 0 < deriv g x) (hg0 : g 0 = 0)
    (hg3 : g 3 ≤ 3) {x : EuclideanHalfSpace 2} (hx : x ∈ standardHalfDisc) :
    halfPlaneStretch g x ∈ standardHalfDisc ∧ (halfPlaneStretch g x).val 0 ≤ g 3 := by
  have hmono := (strictMono_of_deriv_pos hg').monotone
  have h3 : g (x.val 0) ≤ g 3 := hmono (le_of_abs_le (hx 0))
  have h0 : 0 ≤ g (x.val 0) := by
    have h := hmono x.2
    rwa [hg0] at h
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · change |(halfPlaneStretch g x).val 0| ≤ 3
      rw [halfPlaneStretch_val_zero hg' hg0, abs_of_nonneg h0]
      exact h3.trans hg3
    · exact hx 1
  · rw [halfPlaneStretch_val_zero hg' hg0]
    exact h3

/-- Every point of the part `x₀ ≤ g 3` of the standard half-disc is the image of a point of
the standard half-disc under the stretch. -/
theorem exists_halfPlaneStretch_eq (hg : Continuous g) (hg' : ∀ x, 0 < deriv g x)
    (hg0 : g 0 = 0) {y : EuclideanHalfSpace 2} (hy : y ∈ standardHalfDisc)
    (hy3 : y.val 0 ≤ g 3) : ∃ x ∈ standardHalfDisc, halfPlaneStretch g x = y := by
  obtain ⟨t, ht, hgt⟩ : y.val 0 ∈ g '' Icc (0 : ℝ) 3 :=
    intermediate_value_Icc (by norm_num) hg.continuousOn ⟨by rw [hg0]; exact y.2, hy3⟩
  refine ⟨halfPlanePt t (y.val 1), halfPlanePt_mem_standardHalfDisc ht.2 (hy 1), ?_⟩
  refine halfPlane_ext ?_ rfl
  rw [halfPlaneStretch_val_zero hg' hg0, halfPlanePt_val_zero, max_eq_left ht.1, hgt]

/-- The image under the stretch of the part in the standard half-ball of a set of the thickened
half-plane which the stretch carries to itself: its part `x₀ ≤ g 3`. -/
theorem image_halfPlaneStretch_inter_standardHalfBall (hg : Continuous g)
    (hg' : ∀ x, 0 < deriv g x) (hg0 : g 0 = 0) (hg3 : g 3 ≤ 3)
    {A : Set (EuclideanHalfSpace 2 × ℝ)}
    (hA : ∀ x h, (halfPlaneStretch g x, h) ∈ A ↔ (x, h) ∈ A) :
    Prod.map (halfPlaneStretch g) id '' (A ∩ standardHalfBall) =
      A ∩ standardHalfBall ∩ {p | p.1.1 0 ≤ g 3} := by
  ext ⟨y, h⟩
  constructor
  · rintro ⟨⟨x, h'⟩, ⟨hxA, hx, hh⟩, hxy⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    have hmem := halfPlaneStretch_mem_standardHalfDisc hg' hg0 hg3 hx
    exact ⟨⟨(hA x h').2 hxA, hmem.1, hh⟩, hmem.2⟩
  · rintro ⟨⟨hyA, hy, hh⟩, hy3⟩
    obtain ⟨x, hx, rfl⟩ := exists_halfPlaneStretch_eq hg hg' hg0 hy hy3
    exact ⟨(x, h), ⟨(hA x h).1 hyA, hx, hh⟩, rfl⟩

omit [TopologicalSpace S] in
/-- The image of a set under a chart composed with the stretch, with a change of heights. -/
theorem image_comp_halfPlaneStretch (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (g : ℝ → ℝ)
    (A : Set (EuclideanHalfSpace 2 × ℝ)) :
    Prod.map (ψ ∘ halfPlaneStretch g) f '' A =
      Prod.map ψ f '' (Prod.map (halfPlaneStretch g) id '' A) := by
  rw [← image_comp]
  rfl

/-- For an increasing function `g` which is the identity on `(-∞, 41/20]`, the profile of the
standard pictures from the level `c ≤ 2` does not see `g`. -/
theorem smoothTransition_sub_chartStretch (hg' : ∀ x, 0 < deriv g x)
    (hgid : ∀ x ≤ 41 / 20, g x = x) {c : ℝ} (hc : c ≤ 2) (t : ℝ) :
    Real.smoothTransition (c - g t) = Real.smoothTransition (c - t) := by
  rcases le_or_gt t (41 / 20) with ht | ht
  · rw [hgid t ht]
  · have h := strictMono_of_deriv_pos hg' ht
    rw [hgid _ le_rfl] at h
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]

end Stretch

omit [FiniteDimensional ℝ E] in
/-- A chart at the boundary composed with a stretch of the coordinate `x₀` which keeps the
half-disc in itself is a chart at the boundary. -/
theorem _root_.Skein.IsOrientedHalfDisc.comp_halfPlaneStretch {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x) (hg0 : g 0 = 0) (hg3 : g 3 ≤ 3) :
    IsOrientedHalfDisc o (ψ ∘ halfPlaneStretch g) := by
  obtain ⟨h1, h2, h3, h4⟩ := hψ
  refine ⟨h1.comp (contMDiff_halfPlaneStretch hg hg' hg0), fun x => ?_, ?_,
    fun x => (h4 _).trans (halfPlaneStretch_val_zero_eq_zero_iff hg' hg0 x)⟩
  · exact (h2 (halfPlaneStretch g x)).comp (preserves_halfPlaneStretch hg hg' hg0 x)
      (h1.mdifferentiableAt (by simp))
      ((contMDiff_halfPlaneStretch hg hg' hg0).mdifferentiableAt (by simp))
  · intro x hx y hy hxy
    exact injective_halfPlaneStretch hg' hg0
      (h3 (halfPlaneStretch_mem_standardHalfDisc hg' hg0 hg3 hx).1
        (halfPlaneStretch_mem_standardHalfDisc hg' hg0 hg3 hy).1 hxy)

omit [TopologicalSpace S] in
/-- The half-ball of the stretched chart: the part `x₀ ≤ g 3` of the half-ball. -/
theorem image_comp_halfPlaneStretch_standardHalfBall {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x) (hg0 : g 0 = 0)
    (hg3 : g 3 ≤ 3) :
    Prod.map (ψ ∘ halfPlaneStretch g) f '' standardHalfBall =
      Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ g 3}) := by
  have h := image_halfPlaneStretch_inter_standardHalfBall hg.continuous hg' hg0 hg3
    (A := univ) fun _ _ => Iff.rfl
  rw [univ_inter] at h
  rw [image_comp_halfPlaneStretch, h]

omit [TopologicalSpace S] in
/-- The strands in the stretched chart. -/
theorem image_comp_halfPlaneStretch_endStrands {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x)
    (hgid : ∀ x ≤ 41 / 20, g x = x) (hg3 : g 3 ≤ 3) :
    Prod.map (ψ ∘ halfPlaneStretch g) f '' (endStrands ∩ standardHalfBall) =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall ∩ {p | p.1.1 0 ≤ g 3}) := by
  have hg0 : g 0 = 0 := hgid 0 (by norm_num)
  rw [image_comp_halfPlaneStretch,
    image_halfPlaneStretch_inter_standardHalfBall hg.continuous hg' hg0 hg3]
  intro x h
  change ((halfPlaneStretch g x).val 1 = -1 ∧
      |h - Real.smoothTransition (1 - (halfPlaneStretch g x).val 0)| ≤ 1 / 4) ∨
      ((halfPlaneStretch g x).val 1 = 1 ∧ |h| ≤ 1 / 4) ↔
    (x.val 1 = -1 ∧ |h - Real.smoothTransition (1 - x.val 0)| ≤ 1 / 4) ∨
      (x.val 1 = 1 ∧ |h| ≤ 1 / 4)
  rw [halfPlaneStretch_val_zero hg' hg0, halfPlaneStretch_val_one,
    smoothTransition_sub_chartStretch hg' hgid (by norm_num)]

omit [TopologicalSpace S] in
/-- The cap in the stretched chart. -/
theorem image_comp_halfPlaneStretch_endCap {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x)
    (hgid : ∀ x ≤ 41 / 20, g x = x) (hg3 : g 3 ≤ 3) :
    Prod.map (ψ ∘ halfPlaneStretch g) f '' (endCap ∩ standardHalfBall) =
      Prod.map ψ f '' (endCap ∩ standardHalfBall ∩ {p | p.1.1 0 ≤ g 3}) := by
  have hg0 : g 0 = 0 := hgid 0 (by norm_num)
  rw [image_comp_halfPlaneStretch,
    image_halfPlaneStretch_inter_standardHalfBall hg.continuous hg' hg0 hg3]
  intro x h
  change ((halfPlaneStretch g x).val 1 * (halfPlaneStretch g x).val 1 +
      2 * Real.smoothTransition (2 - (halfPlaneStretch g x).val 0) = 1 ∧ |h| ≤ 1 / 4) ↔
    (x.val 1 * x.val 1 + 2 * Real.smoothTransition (2 - x.val 0) = 1 ∧ |h| ≤ 1 / 4)
  rw [halfPlaneStretch_val_zero hg' hg0, halfPlaneStretch_val_one,
    smoothTransition_sub_chartStretch hg' hgid le_rfl]

omit [TopologicalSpace S] in
/-- The two ends in the stretched chart. -/
theorem image_comp_halfPlaneStretch_ends {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    Prod.map (ψ ∘ halfPlaneStretch g) f '' upperEnd = Prod.map ψ f '' upperEnd ∧
      Prod.map (ψ ∘ halfPlaneStretch g) f '' lowerEnd = Prod.map ψ f '' lowerEnd ∧
      (ψ ∘ halfPlaneStretch g) 0 = ψ 0 := by
  have key : ∀ x : EuclideanHalfSpace 2, x.val 0 = 0 → halfPlaneStretch g x = x := fun x hx => by
    refine halfPlane_ext ?_ rfl
    change max (g (x.val 0)) 0 = x.val 0
    rw [hx, hg0, max_self]
  refine ⟨image_congr fun p hp => ?_, image_congr fun p hp => ?_, ?_⟩
  · exact Prod.ext (congrArg ψ (key p.1 hp.1)) rfl
  · exact Prod.ext (congrArg ψ (key p.1 hp.1)) rfl
  · exact congrArg ψ (key 0 rfl)

end KRel

end Skein
