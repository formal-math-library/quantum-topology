/-
The holomorphic structure of a symmetric product is determined by the quotient map.
-/
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.Lemmas.ComplementaryLemmas.Manifold.Pi
import Canon.Lemmas.FurtherNotions.HolomorphicInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Uniqueness of the holomorphic structure of a symmetric product

The complex structure of the symmetric product of a Riemann surface for which the quotient map is
holomorphic is unique: its charts are the homeomorphisms whose composites with the quotient map are
holomorphic.  For the proof the roots of a monic polynomial with distinct roots are ordered
holomorphically, and a continuous function that is holomorphic away from the discriminant is
holomorphic.

## Main results

* `SymmetricProductSpace.exists_contDiffAt_mk_eq`: a holomorphic order of distinct roots.
* `SymmetricProductSpace.HolomorphicStructure.mem_maximalAtlas_iff`: the charts of a structure.
* `SymmetricProductSpace.HolomorphicStructure.maximalAtlas_eq`: two structures have the same charts.
-/

open Filter Set Topology
open scoped Manifold ContDiff

universe u

namespace SymmetricProductSpace

variable {d : ℕ}

/-- Near the coefficients of a monic polynomial with distinct roots, the roots of a monic polynomial
have an order that depends holomorphically on the coefficients. -/
theorem exists_contDiffAt_mk_eq {e : Fin d → ℂ} (he : (monicPolynomial e).roots.Nodup) :
    ∃ r : (Fin d → ℂ) → Fin d → ℂ, ContDiffAt ℂ ω r e ∧
      ∀ᶠ z in 𝓝 e, mk (r z) = ofCoefficients (fun w : ℂ => w) z := by
  obtain ⟨w, hw⟩ := mk_surjective (ofCoefficients (fun w : ℂ => w) e)
  set V : (Fin d → ℂ) → Fin d → ℂ := fun w => coefficients (fun z : ℂ => z) (mk w)
  have hwi : Function.Injective w := by
    rw [← nodup_points_mk, hw, points_ofCoefficients, Multiset.map_id']
    exact he
  have hVe : V w = e :=
    (congrArg _ hw).trans (coefficients_ofCoefficients (fun z => z) (fun z => z) e fun _ _ => rfl)
  have hV : Differentiable ℂ V := fun x => differentiableAt_coefficients_id_mk differentiableAt_id
  have hVc : ContDiffAt ℂ ω V w := (StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn
    isOpen_univ hV.differentiableOn).contDiffAt univ_mem
  set A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) := (LinearEquiv.ofInjectiveEndo
    (fderiv ℂ V w : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ)
      (injective_fderiv_coefficients_id_mk hwi)).toContinuousLinearEquiv
  have hA : HasFDerivAt V (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) w := (hV w).hasFDerivAt
  rw [← hVe]
  refine ⟨hVc.localInverse hA (by simp), hVc.to_localInverse hA (by simp), ?_⟩
  filter_upwards [(hVc.hasStrictFDerivAt' hA (by simp)).eventually_right_inverse] with z hz
  conv_rhs => rw [← hz]
  exact ((ofCoefficients_coefficients _ _ _).trans (map_id' _)).symm

/-- A holomorphic homeomorphism between open sets of `ℂ^d` is a holomorphic change of charts. -/
theorem mem_contDiffGroupoid_of_differentiableOn
    {f : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)} (hf : DifferentiableOn ℂ f f.source) :
    f ∈ contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simpa [contDiffPregroupoid, Function.comp_def] using
    And.intro (StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn f.open_source hf)
      (StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn f.open_target
        (FurtherNotions.differentiableOn_symm f hf))

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- A homeomorphism between open sets of the symmetric product and of `ℂ^d` is holomorphic in the
polynomial coordinates of a chart of the surface if its composite with the quotient map is
holomorphic. -/
theorem differentiableOn_chart_symm_trans
    {e : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)}
    (he : MDifferentiableOn (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (e ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) (mk ⁻¹' e.source))
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    DifferentiableOn ℂ ((chart φ).symm ≫ₕ e) ((chart φ).symm ≫ₕ e).source := by
  refine differentiableOn_pi.2 fun i => ?_
  have : NeZero d := ⟨i.pos.ne'⟩
  refine differentiableOn_of_differentiableOn_nodup_roots ((chart φ).symm ≫ₕ e).open_source
    (continuousOn_pi.1 ((chart φ).symm ≫ₕ e).continuousOn i) fun z₀ hz₀ hn => ?_
  obtain ⟨r, hr, hmk⟩ := exists_contDiffAt_mk_eq hn
  have hmap : ∀ᶠ z in 𝓝 z₀, mk (fun k => φ.symm (r z k)) = (chart φ).symm z := by
    filter_upwards [hmk] with z hz
    exact ((map_mk φ.symm (r z)).symm.trans (congrArg _ hz)).trans (ofCoefficients_eq_map _ z).symm
  have hroot (k : Fin d) : r z₀ k ∈ φ.target := by
    refine hz₀.1 _ ?_
    have h := congrArg points hmk.self_of_nhds
    rw [points_ofCoefficients, Multiset.map_id'] at h
    exact h ▸ mem_points_mk.2 ⟨k, rfl⟩
  have hg : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) ω
      (fun z k => φ.symm (r z k)) z₀ := ComplementaryLemmas.contMDiffAt_pi.2 fun k =>
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (hroot k))).comp z₀ (contDiffAt_pi.1 hr k).contMDiffAt
  have hp : (fun k => φ.symm (r z₀ k)) ∈
      (mk : (Fin d → S) → SymmetricProductSpace S d) ⁻¹' e.source := by
    rw [mem_preimage, hmap.self_of_nhds]
    exact hz₀.2
  have h := ((he _ hp).mdifferentiableAt
    ((e.open_source.preimage mk.continuous).mem_nhds hp)).comp z₀ (hg.mdifferentiableAt (by simp))
  refine (differentiableAt_pi.1 (mdifferentiableAt_iff_differentiableAt.1 h)
    i).congr_of_eventuallyEq ?_
  filter_upwards [hmap] with z hz
  exact congrFun (congrArg e hz.symm) i

variable [Nonempty S]

/-- Two homeomorphisms between open sets of the symmetric product and of `ℂ^d` in which the quotient
map is holomorphic differ by a holomorphic change: each of them is a chart of the structure that the
polynomial coordinates give. -/
theorem compatible_of_comp_mk
    {e e' : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)}
    (he : MDifferentiableOn (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (e ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) (mk ⁻¹' e.source))
    (he' : MDifferentiableOn (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (e' ∘ (mk : (Fin d → S) → SymmetricProductSpace S d)) (mk ⁻¹' e'.source)) :
    e.symm ≫ₕ e' ∈ contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ) := by
  refine StructureGroupoid.compatible_of_mem_maximalAtlas ?_ ?_ <;> rintro _ ⟨φ, hφ, rfl⟩
  · have h := mem_contDiffGroupoid_of_differentiableOn (differentiableOn_chart_symm_trans he hφ)
    exact ⟨(contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)).symm h, h⟩
  · have h := mem_contDiffGroupoid_of_differentiableOn (differentiableOn_chart_symm_trans he' hφ)
    exact ⟨(contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)).symm h, h⟩

namespace HolomorphicStructure

/-- **The charts of a holomorphic structure of the symmetric product** for which the quotient map is
holomorphic are the homeomorphisms between open sets of the symmetric product and of `ℂ^d` whose
composites with the quotient map are holomorphic. -/
theorem mem_maximalAtlas_iff (A : HolomorphicStructure S d)
    (e : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)) :
    e ∈ @StructureGroupoid.maximalAtlas _ (SymmetricProductSpace S d) _ _ A.toChartedSpace
        (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)) ↔
      MDifferentiableOn (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (e ∘ (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d))
        (SymmetricProductSpace.mk ⁻¹' e.source) := by
  let _ := A.toChartedSpace
  have hM : IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d) := A.toIsManifold
  have hcomp (e) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)) :
      MDifferentiableOn (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (e ∘ (SymmetricProductSpace.mk : (Fin d → S) → _))
          (SymmetricProductSpace.mk ⁻¹' e.source) :=
    ((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp)).comp
      A.mdifferentiable_mk.mdifferentiableOn Subset.rfl
  refine ⟨hcomp e, fun he e' he' => ?_⟩
  have h' := hcomp e' (IsManifold.subset_maximalAtlas he')
  exact ⟨compatible_of_comp_mk he h', compatible_of_comp_mk h' he⟩

/-- **Uniqueness of the holomorphic structure of the symmetric product**: two structures for which
the quotient map is holomorphic have the same maximal atlas. -/
theorem maximalAtlas_eq (A B : HolomorphicStructure S d) :
    @StructureGroupoid.maximalAtlas (Fin d → ℂ) (SymmetricProductSpace S d) _ _ A.toChartedSpace
        (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)) =
      @StructureGroupoid.maximalAtlas (Fin d → ℂ) (SymmetricProductSpace S d) _ _ B.toChartedSpace
        (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)) :=
  Set.ext fun e => (A.mem_maximalAtlas_iff e).trans (B.mem_maximalAtlas_iff e).symm

end HolomorphicStructure

end SymmetricProductSpace
