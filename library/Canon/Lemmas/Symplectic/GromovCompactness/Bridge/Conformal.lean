/-
Holomorphic discs and spheres read on the plane and the half plane through conformal maps.
-/
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Structures
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Energy
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Conformal readings

A holomorphic map `g` of a part of the plane carries curves between the two descriptions: maps of
a part of `ℂ` that commute with the structures, and solutions of `v_s + J v_t = 0` on a side of
`ℝ × ℝ`.  The identification `ℂ ≃ ℝ × ℝ` is `Complex.equivRealProdCLM`.

## Main results

* `Symplectic.GromovCompactness.isHolomorphicOn_comp_conformal`: from `ℂ` to the plane.
* `Symplectic.GromovCompactness.IsHolomorphicOn.comp_conformal_complex`: from the plane to `ℂ`.
* `Symplectic.GromovCompactness.jHolomorphic_of_equation_interior`: the equation extends to the
  boundary.
-/

open Set Function Filter FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

/-- A real linear map of the plane that intertwines `i` with `A` on `1` does so everywhere. -/
theorem apply_I_mul_of_apply_I {E : Type*} [AddCommGroup E] [Module ℝ E] {T : ℂ →ₗ[ℝ] E}
    {A : E →ₗ[ℝ] E} (hA : ∀ v, A (A v) = -v) (h : T Complex.I = A (T 1)) (c : ℂ) :
    T (Complex.I * c) = A (T c) := by
  have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by simp
  have hI : Complex.I * c = c.re • Complex.I + (-c.im) • (1 : ℂ) := by
    apply Complex.ext <;> simp
  rw [hI]
  nth_rewrite 3 [hc]
  simp only [map_add, map_smul, h, hA, neg_smul, smul_neg, map_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- The derivative of a map after a conformal map and the identification of `ℂ` with `ℝ × ℝ`. -/
theorem hasFDerivAt_comp_equivRealProd_symm {g : ℂ → ℂ} {z : ℝ × ℝ}
    (hg : DifferentiableAt ℂ g (Complex.equivRealProdCLM.symm z)) :
    HasFDerivAt (g ∘ Complex.equivRealProdCLM.symm)
      ((((ContinuousLinearMap.toSpanSingleton ℂ
          (deriv g (Complex.equivRealProdCLM.symm z))).restrictScalars ℝ)).comp
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) z :=
  (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt

/-- A map differentiable over `ℂ` on an open set is smooth there over `ℝ`. -/
theorem contDiffOn_real_of_differentiableOn {g : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hg : DifferentiableOn ℂ g O) : ContDiffOn ℝ ∞ g O :=
  (hg.contDiffOn hO).restrict_scalars ℝ

variable [IsManifold 𝓘(ℝ, E) ∞ M] {L : Set M}
  {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **From `ℂ` to a side.**  A map holomorphic on `C`, after a conformal map that carries the part
of the side in `D` into `C`, the interior into the interior and the edge to points sent into `L`,
is a curve on `D`. -/
theorem isHolomorphicOn_comp_conformal {u : ℂ → M} {C : Set ℂ}
    (hu : JHolomorphic.IsHolomorphicOn J u C)
    (hJ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x), J x (J x ξ) = -ξ)
    {S D : Set (ℝ × ℝ)} (hD : IsOpen D) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Complex.equivRealProdCLM ⁻¹' D))
    (hmaps : MapsTo (g ∘ Complex.equivRealProdCLM.symm) (D ∩ S) C)
    (hint : MapsTo (g ∘ Complex.equivRealProdCLM.symm) (D ∩ interior S) (interior C))
    (hedge : ∀ z ∈ D ∩ S, z ∉ interior S → u (g (Complex.equivRealProdCLM.symm z)) ∈ L) :
    IsHolomorphicOn L J S D (u ∘ g ∘ Complex.equivRealProdCLM.symm) := by
  have hDo : IsOpen (Complex.equivRealProdCLM ⁻¹' D) :=
    hD.preimage Complex.equivRealProdCLM.continuous
  have hin : ∀ z ∈ D, Complex.equivRealProdCLM.symm z ∈ Complex.equivRealProdCLM ⁻¹' D :=
    fun z hz => by simpa using hz
  refine ⟨hD, hu.1.comp ?_ hmaps, fun z hz => ?_, hedge⟩
  · exact ((contDiffOn_real_of_differentiableOn hDo hg).comp
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.contDiffOn
      fun z hz => hin z hz.1).contMDiffOn
  set w := g (Complex.equivRealProdCLM.symm z)
  have hw : C ∈ 𝓝 w := mem_interior_iff_mem_nhds.1 (hint hz)
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w :=
    (hu.1.contMDiffAt hw).mdifferentiableAt (by simp)
  have hgz := hasFDerivAt_comp_equivRealProd_symm (hg.differentiableAt
    (hDo.mem_nhds (hin z hz.1)))
  rw [mfderiv_comp z hd hgz.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hgz.fderiv]
  set c := deriv g (Complex.equivRealProdCLM.symm z)
  show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (Complex.equivRealProdCLM.symm (1, 0) * c) +
    J (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (Complex.equivRealProdCLM.symm (0, 1) * c)) = 0
  have h1 := hu.apply_one (z := w) (interior_subset (hint hz))
  rw [mfderivWithin_of_mem_nhds hw] at h1
  have h2 := apply_I_mul_of_apply_I
    (T := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w).toLinearMap) (A := (J (u w)).toLinearMap) (hJ _) h1 c
  simp only [Complex.equivRealProdCLM_symm_apply, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, add_zero, one_mul, zero_add]
  erw [h2, hJ]
  exact add_neg_cancel _

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **From a side to `ℂ`.**  A curve after a conformal map is smooth, and holomorphic at interior
points. -/
theorem IsHolomorphicOn.comp_conformal_complex {S D : Set (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : IsHolomorphicOn L J S D v)
    (hJ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x), J x (J x ξ) = -ξ) {O C : Set ℂ} (hO : IsOpen O)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g O)
    (hmaps : MapsTo (Complex.equivRealProdCLM ∘ g) (C ∩ O) (D ∩ S))
    (hint : MapsTo (Complex.equivRealProdCLM ∘ g) (interior C ∩ O) (interior S)) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (v ∘ Complex.equivRealProdCLM ∘ g) (C ∩ O) ∧
      ∀ w ∈ interior C ∩ O,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (v ∘ Complex.equivRealProdCLM ∘ g) w Complex.I =
          J (v (Complex.equivRealProdCLM (g w)))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (v ∘ Complex.equivRealProdCLM ∘ g) w (1 : ℂ)) := by
  refine ⟨hv.contMDiffOn.comp ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.comp_contDiffOn
    ((contDiffOn_real_of_differentiableOn hO hg).mono inter_subset_right)).contMDiffOn hmaps,
    fun w hw => ?_⟩
  set z := Complex.equivRealProdCLM (g w)
  have hz : z ∈ D ∩ interior S := ⟨(hmaps ⟨interior_subset hw.1, hw.2⟩).1, hint hw⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z :=
    (hv.contMDiffOn.contMDiffAt (inter_mem (hv.isOpen.mem_nhds hz.1)
      (mem_interior_iff_mem_nhds.1 hz.2))).mdifferentiableAt (by simp)
  have hgw : HasFDerivAt (Complex.equivRealProdCLM ∘ g)
      ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g w)).restrictScalars ℝ)) w :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp w
      ((hg.differentiableAt (hO.mem_nhds hw.2)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [mfderiv_comp w hd hgw.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hgw.fderiv]
  set dv := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z
  show dv (Complex.equivRealProdCLM (Complex.I * deriv g w)) =
    J (v z) (dv (Complex.equivRealProdCLM (1 * deriv g w)))
  rw [one_mul]
  refine apply_I_mul_of_apply_I
    (T := dv.toLinearMap.comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).toLinearMap)
    (A := (J (v z)).toLinearMap) (hJ _) ?_ (deriv g w)
  show dv (Complex.equivRealProdCLM Complex.I) = J (v z) (dv (Complex.equivRealProdCLM 1))
  have hone : Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by
    rw [Complex.equivRealProdCLM_apply]; simp
  have hI : Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) := by
    rw [Complex.equivRealProdCLM_apply]; simp
  rw [hone, hI]
  have heq := eq_neg_of_add_eq_zero_left (hv.equation z hz)
  refine ((congrArg (J (v z)) heq).trans ?_).symm
  rw [map_neg, hJ, neg_neg]

variable [FiniteDimensional ℝ E]

/-- A map smooth up to the boundary of a convex part of the plane that satisfies the equation
inside is holomorphic on the part. -/
theorem jHolomorphic_of_equation_interior (hJ : IsAlmostComplexStructure J) {u : ℂ → M}
    {C : Set ℂ} (hC : Convex ℝ C) (hne : (interior C).Nonempty)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u C)
    (heq : ∀ w ∈ interior C, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I =
      J (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ))) :
    JHolomorphic.IsHolomorphicOn J u C := by
  refine JHolomorphic.isHolomorphicOn_of_apply_one
    (fun x v => congrArg (· v) (hJ.comp_self x)) hu (uniqueDiffOn_convex hC hne) fun z hz => ?_
  set φ := chartAt E (u z)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas _
  obtain ⟨U, hU, hzU, hUC⟩ :=
    mem_nhdsWithin.1 (hu.continuousOn z hz (φ.open_source.mem_nhds (mem_chart_source E _)))
  have hsrc : ∀ w ∈ C ∩ U, u w ∈ φ.source := fun w hw => hUC ⟨hw.2, hw.1⟩
  have hd : UniqueDiffOn ℝ (C ∩ U) := (uniqueDiffOn_convex hC hne).inter hU
  set f : ℂ → E := φ ∘ u
  have hf : ContDiffOn ℝ ∞ f (C ∩ U) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hφ).comp
      (hu.mono inter_subset_left) hsrc)
  set A : E → E →L[ℝ] E := fun y => chartCoeff φ (fun _ => J) ((0, 0), y)
  have hA : ContinuousOn A φ.target := by
    refine ((contDiffOn_pathInChart (isAlmostComplexPath_const hJ) (u z)).continuousOn.comp
      (f := fun y : E => ((0 : ℝ), y)) (by fun_prop)
      fun y hy => ⟨⟨le_rfl, zero_le_one⟩, hy⟩).congr fun y hy => ?_
    exact chartCoeff_chartAt (fun _ : Unit => fun _ => J) () (u z) (0, 0) y
  have hfd := hf.continuousOn_fderivWithin hd (by simp)
  set G : ℂ → E := fun w =>
    fderivWithin ℝ f (C ∩ U) w Complex.I - A (f w) (fderivWithin ℝ f (C ∩ U) w 1)
  have hG : ContinuousOn G (C ∩ U) :=
    (hfd.clm_apply continuousOn_const).sub ((hA.comp hf.continuousOn fun w hw =>
      φ.map_source (hsrc w hw)).clm_apply (hfd.clm_apply continuousOn_const))
  have hder : ∀ w ∈ C ∩ U, ∀ x : ℂ, fderivWithin ℝ f (C ∩ U) w x =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u w) (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u C w x) := by
    intro w hw x
    have h1 : fderivWithin ℝ f (C ∩ U) w = fderivWithin ℝ f C w :=
      fderivWithin_inter (hU.mem_nhds hw.2)
    rw [h1, ← mfderivWithin_eq_fderivWithin, mfderiv_comp_mfderivWithin w
      ((contMDiffAt_of_mem_maximalAtlas hφ (hsrc w hw)).mdifferentiableAt (by simp))
      ((hu w hw.1).mdifferentiableWithinAt (by simp))
      ((uniqueDiffOn_convex hC hne) w hw.1).uniqueMDiffWithinAt]
    rfl
  have hcoeff : ∀ w ∈ C ∩ U, ∀ ξ : TangentSpace 𝓘(ℝ, E) (u w),
      A (f w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u w) ξ) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u w) (J (u w) ξ) := by
    intro w hw ξ
    have key : ∀ x : M, x = u w → ∀ a : E, a = ξ →
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (J x a) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u w) (J (u w) ξ) := by
      rintro x rfl a rfl
      rfl
    exact key _ (φ.left_inv (hsrc w hw)) _ (mfderiv_symm_apply_mfderiv hφ (hsrc w hw) ξ)
  have hzero : EqOn G 0 (interior C ∩ U) := fun w hw => by
    have hwC : w ∈ C ∩ U := ⟨interior_subset hw.1, hw.2⟩
    show fderivWithin ℝ f (C ∩ U) w Complex.I - A (f w) (fderivWithin ℝ f (C ∩ U) w 1) = 0
    rw [hder w hwC, hder w hwC, hcoeff w hwC,
      mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hw.1), heq w hw.1]
    exact sub_self _
  have hcl : C ∩ U ⊆ closure (interior C ∩ U) := fun w hw => by
    rw [inter_comm]
    exact hU.inter_closure ⟨hw.2, by
      rw [hC.closure_interior_eq_closure_of_nonempty_interior hne]; exact subset_closure hw.1⟩
  have hGz : G z = 0 :=
    (hzero.of_subset_closure hG continuousOn_const
      (inter_subset_inter_left U interior_subset) hcl) ⟨hz, hzU⟩
  have h1 := sub_eq_zero.1 hGz
  rw [hder z ⟨hz, hzU⟩, hder z ⟨hz, hzU⟩, hcoeff z ⟨hz, hzU⟩] at h1
  exact (mdifferentiable_of_mem_maximalAtlas hφ).mfderiv_injective (mem_chart_source E _) h1

end Symplectic.GromovCompactness
