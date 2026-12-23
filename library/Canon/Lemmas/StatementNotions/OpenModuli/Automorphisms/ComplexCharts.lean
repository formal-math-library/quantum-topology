/-
Complex coordinates of an almost complex structure on a surface with boundary.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.Coordinates
import Canon.Lemmas.Manifold.OverVectorSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex coordinates on a surface with boundary

A smooth almost complex structure on the tangent planes of a surface has isothermal coordinates
near every interior point.

## Main definitions

* `StatementNotions.OpenModuli.IsComplexChart`: coordinates that turn the structure into `i`.

## Main results

* `StatementNotions.OpenModuli.exists_planeChart`: isothermal coordinates in the plane.
* `StatementNotions.OpenModuli.exists_isComplexChart`: isothermal coordinates on a surface.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace StatementNotions.OpenModuli

/-- A complex structure of the plane is conjugate to `i`. -/
theorem exists_equiv_map_eq {A : ℂ →L[ℝ] ℂ} (hA : ∀ v, A (A v) = -v) :
    ∃ Λ : ℂ ≃L[ℝ] ℂ, ∀ v, Λ (A v) = Complex.I * Λ v := by
  let T : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun ζ => ζ.re • 1 + ζ.im • A 1
      map_add' := fun a b => by simp only [Complex.add_re, Complex.add_im, add_smul]; abel
      map_smul' := fun r a => by
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_smul, RingHom.id_apply,
          smul_add] }
  have hT : ∀ ζ, T ζ = ζ.re • 1 + ζ.im • A 1 := fun _ => rfl
  have hTI : ∀ ζ, T (Complex.I * ζ) = A (T ζ) := fun ζ => by
    rw [hT, hT, map_add, map_smul, map_smul, hA]
    simp [add_comm]
  have hi : Injective T := (injective_iff_map_eq_zero T).2 fun ζ h => by
    have h1 : (ζ.re ^ 2 + ζ.im ^ 2) • (1 : ℂ) = ζ.re • T ζ - ζ.im • A (T ζ) := by
      rw [hT, map_add, map_smul, map_smul, hA]
      module
    rw [h, map_zero, smul_zero, smul_zero, sub_zero, smul_eq_zero_iff_left one_ne_zero] at h1
    exact Complex.ext (by simp; nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im])
      (by simp; nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im])
  let Λ := (LinearEquiv.ofInjectiveEndo T hi).toContinuousLinearEquiv
  have hΛ : ∀ ζ, Λ ζ = T ζ := fun _ => rfl
  exact ⟨Λ.symm, fun v => by
    rw [Λ.symm_apply_eq, hΛ, hTI, ← hΛ, Λ.apply_symm_apply]⟩

/-- A real-linear map that turns a complex structure of the plane into `i` on one vector does so
on all vectors. -/
theorem map_eq_of_map_eq {A L : ℂ →L[ℝ] ℂ} (hA : ∀ v, A (A v) = -v) {u : ℂ} (hu : u ≠ 0)
    (h : L (A u) = Complex.I * L u) (v : ℂ) : L (A v) = Complex.I * L v := by
  obtain ⟨Λ, hΛ⟩ := exists_equiv_map_eq hA
  have hu' : Λ u ≠ 0 := fun h => hu (Λ.injective (h.trans (map_zero Λ).symm))
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, v = a • u + b • A u :=
    ⟨(Λ v / Λ u).re, (Λ v / Λ u).im, Λ.injective (by
      rw [map_add, map_smul, map_smul, hΛ, Complex.real_smul, Complex.real_smul]
      conv_lhs => rw [← div_mul_cancel₀ (Λ v) hu', ← Complex.re_add_im (Λ v / Λ u)]
      ring)⟩
  simp only [map_add, map_smul, hA, h, map_neg]
  simp only [Complex.real_smul]
  linear_combination -b * L u * Complex.I_mul_I

open FloerAnalysis.Beltrami in
/-- **Isothermal coordinates** of a smooth complex structure on a plane domain. -/
theorem exists_planeChart {A : ℂ → ℂ →L[ℝ] ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A U) (hA2 : ∀ z ∈ U, ∀ v, A z (A z v) = -v) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z₀ ∈ e.source ∧ e.source ⊆ U ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.source, ∀ v, fderiv ℝ e z (A z v) = Complex.I * fderiv ℝ e z v := by
  -- the structure is `i` at the point in a linear coordinate
  obtain ⟨Λ, hΛ⟩ := exists_equiv_map_eq (hA2 z₀ hz₀)
  set α : ℂ → ℂ := fun w => Λ (A (Λ.symm w) (Λ.symm 1)) with hα
  have hαs : ContDiffOn ℝ ∞ α (Λ.symm ⁻¹' U) := Λ.contDiff.comp_contDiffOn
    ((hA.comp Λ.symm.contDiff.contDiffOn fun w hw => hw).clm_apply contDiffOn_const)
  set O : Set ℂ := Λ.symm ⁻¹' U ∩ α ⁻¹' {w | 0 < w.im} with hO
  have hOo : IsOpen O := hαs.continuousOn.isOpen_inter_preimage (hU.preimage Λ.symm.continuous)
    (isOpen_lt continuous_const Complex.continuous_im)
  have hα₀ : α (Λ z₀) = Complex.I := by
    rw [hα]
    simp only [Λ.symm_apply_apply, hΛ, Λ.apply_symm_apply, mul_one]
  have hO₀ : Λ z₀ ∈ O := ⟨by rwa [mem_preimage, Λ.symm_apply_apply], by
    show 0 < (α (Λ z₀)).im
    rw [hα₀, Complex.I_im]
    exact one_pos⟩
  have hne : ∀ a : ℂ, 0 < a.im → conj a - Complex.I ≠ 0 := fun a ha h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  set μ : ℝ × ℂ → ℂ := fun q => (Complex.I - α q.2) / (conj (α q.2) - Complex.I) with hμ
  have hμs : ContDiffOn ℝ ∞ μ (univ ×ˢ O) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => α q.2) (univ ×ˢ O) :=
      (hαs.mono inter_subset_left).comp contDiff_snd.contDiffOn fun q hq => hq.2
    simp only [hμ, div_eq_mul_inv]
    exact (contDiffOn_const.sub h1).mul (((Complex.conjCLE.contDiff.comp_contDiffOn h1).sub
      contDiffOn_const).inv fun q hq => hne _ hq.2.2)
  obtain ⟨e, he₀, hesub, hes, hes', he⟩ := exists_isothermal (isOpen_univ.prod hOo) hμs
    (show ((0 : ℝ), Λ z₀) ∈ univ ×ˢ O from ⟨trivial, hO₀⟩) (by
      rw [hμ]
      simp only [hα₀, sub_self, zero_div, norm_zero, one_pos])
  -- the slice of the coordinates
  have hfst : ∀ w, ((0 : ℝ), w) ∈ e.source → e (0, w) = (0, (e (0, w)).2) := fun w hw =>
    Prod.ext (he _ hw).1 rfl
  have hfst' : ∀ w, ((0 : ℝ), w) ∈ e.target → e.symm (0, w) = (0, (e.symm (0, w)).2) :=
    fun w hw => Prod.ext (by
      rw [← (he _ (e.map_target hw)).1, e.right_inv hw]) rfl
  let σ : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := fun w => (e (0, w)).2
      invFun := fun w => (e.symm (0, w)).2
      source := {w | ((0 : ℝ), w) ∈ e.source}
      target := {w | ((0 : ℝ), w) ∈ e.target}
      map_source' := fun w hw => by
        show ((0 : ℝ), (e (0, w)).2) ∈ e.target
        rw [← hfst w hw]
        exact e.map_source hw
      map_target' := fun w hw => by
        show ((0 : ℝ), (e.symm (0, w)).2) ∈ e.source
        rw [← hfst' w hw]
        exact e.map_target hw
      left_inv' := fun w hw => by
        rw [← hfst w hw, e.left_inv hw]
      right_inv' := fun w hw => by
        rw [← hfst' w hw, e.right_inv hw]
      open_source := e.open_source.preimage (Continuous.prodMk_right 0)
      open_target := e.open_target.preimage (Continuous.prodMk_right 0)
      continuousOn_toFun := continuous_snd.comp_continuousOn
        (e.continuousOn.comp (Continuous.prodMk_right (0 : ℝ)).continuousOn fun w hw => hw)
      continuousOn_invFun := continuous_snd.comp_continuousOn
        (e.continuousOn_symm.comp (Continuous.prodMk_right (0 : ℝ)).continuousOn fun w hw => hw) }
  have hσ : ContDiffOn ℝ ∞ σ σ.source := contDiff_snd.comp_contDiffOn
    (hes.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun w hw => hw)
  have hσ' : ContDiffOn ℝ ∞ σ.symm σ.target := contDiff_snd.comp_contDiffOn
    (hes'.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun w hw => hw)
  have hmem : ∀ z, Λ z ∈ σ.source → z ∈ U ∧ 0 < (α (Λ z)).im := fun z hz => by
    have h1 := (hesub hz).2
    exact ⟨by simpa using h1.1, h1.2⟩
  refine ⟨Λ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ σ, ⟨trivial, he₀⟩, fun z hz => (hmem z hz.2).1,
    hσ.comp Λ.contDiff.contDiffOn fun z hz => hz.2,
    Λ.symm.contDiff.comp_contDiffOn (hσ'.mono fun z hz => hz.1), fun z hz v => ?_⟩
  obtain ⟨hzU, him⟩ := hmem z hz.2
  have hz' : ((0 : ℝ), Λ z) ∈ e.source := hz.2
  set a := dzAt (fun q => (e q).2) (0, Λ z)
  have hd : HasFDerivAt σ ((fderiv ℝ (fun q => (e q).2) (0, Λ z)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ)) (Λ z) :=
    ((hes.differentiableOn (by simp)).differentiableAt
      (e.open_source.mem_nhds hz')).snd.hasFDerivAt.comp (Λ z) (hasFDerivAt_prodMk_right 0 (Λ z))
  have hσd : ∀ ζ, fderiv ℝ σ (Λ z) ζ = a * (ζ + μ (0, Λ z) * conj ζ) := fun ζ => by
    rw [hd.fderiv]
    refine (fderiv_zero_apply _ _ ζ).trans ?_
    rw [(he _ hz').2.2.2]
    ring
  have hcomp : ∀ ζ, fderiv ℝ (Λ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ σ) z ζ =
      fderiv ℝ σ (Λ z) (Λ ζ) := fun ζ => by
    have h1 := (hd.differentiableAt.hasFDerivAt.comp z Λ.hasFDerivAt).fderiv
    exact DFunLike.congr_fun h1 ζ
  rw [hcomp, hcomp]
  have h2 := map_eq_of_map_eq (A := (Λ : ℂ →L[ℝ] ℂ).comp ((A z).comp (Λ.symm : ℂ →L[ℝ] ℂ)))
    (L := fderiv ℝ σ (Λ z)) (fun w => by simp [hA2 z hzU]) one_ne_zero (by
      have h3 : (Λ : ℂ →L[ℝ] ℂ).comp ((A z).comp (Λ.symm : ℂ →L[ℝ] ℂ)) 1 = α (Λ z) := by
        simp [hα]
      have h4 := hne _ him
      rw [h3, hσd, hσd, map_one]
      simp only [hμ]
      field_simp
      ring) (Λ v)
  simpa using h2

section Surface

open Bundle Manifold Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {J : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x}

/-- A smooth coordinate at interior points that turns the structure `J` into multiplication by
`i`. -/
structure IsComplexChart (J : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x)
    (e : OpenPartialHomeomorph S ℂ) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ e.symm e.target
  map_eq : ∀ x ∈ e.source, ∀ v, (show ℂ from mfderiv I 𝓘(ℝ, ℂ) e x (J x v)) =
    Complex.I * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) e x v)

variable [IsManifold I ∞ S]

/-- The structure read in a coordinate is smooth. -/
theorem contDiffOn_reading (hJ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x =>
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : S => TangentSpace I x →L[ℝ] TangentSpace I x)
        x (J x)) {e : OpenPartialHomeomorph S ℂ} (he : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ e.symm e.target) {A : ℂ → ℂ →L[ℝ] ℂ}
    (hA : ∀ z ∈ e.target, ∀ v : ℂ, A z v = mfderiv I 𝓘(ℝ, ℂ) e (e.symm z)
      (J (e.symm z) (mfderiv 𝓘(ℝ, ℂ) I e.symm z v))) : ContDiffOn ℝ ∞ A e.target := by
  rw [contDiffOn_clm_apply]
  intro v
  have h0 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      fun z => (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) I.tangent ∞
      (fun z => (⟨e.symm z, mfderiv 𝓘(ℝ, ℂ) I e.symm z v⟩ : TangentBundle I S)) e.target :=
    ((he'.contMDiffOn_tangentMapWithin (m := ∞) (by simp) e.open_target.uniqueMDiffOn).comp
      h0.contMDiffOn fun z hz => hz).congr fun z hz => by
        rw [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen e.open_target hz]
  have h2 := (hJ.comp_contMDiffOn he').clm_bundle_apply h1
  have h3 := (he.contMDiffOn_tangentMapWithin (m := ∞) (by simp) e.open_source.uniqueMDiffOn).comp
    h2 fun z hz => e.map_target hz
  have h4 := (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp_contMDiffOn h3
  exact (contMDiffOn_iff_contDiffOn.1 h4).congr fun z hz => (hA z hz v).trans
    (DFunLike.congr_fun (mfderivWithin_of_isOpen e.open_source (e.map_target hz)) _).symm

/-- **Isothermal coordinates** of a smooth structure on a surface near an interior point. -/
theorem exists_isComplexChart [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2)
    (hJ2 : ∀ x v, J x (J x v) = -v) (hJ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x =>
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : S => TangentSpace I x →L[ℝ] TangentSpace I x)
        x (J x)) {x₀ : S} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ e : OpenPartialHomeomorph S ℂ, x₀ ∈ e.source ∧ IsComplexChart J e := by
  -- any smooth coordinate
  let Λ : E ≃L[ℝ] ℂ := .ofFinrankEq (hE.trans Complex.finrank_real_complex.symm)
  let ψ : OpenPartialHomeomorph S ℂ :=
    (chartAt H x₀ ≫ₕ interiorModel I) ≫ₕ Λ.toHomeomorph.toOpenPartialHomeomorph
  have hψ₀ : x₀ ∈ ψ.source := ⟨⟨mem_chart_source H x₀, hx₀⟩, trivial⟩
  have hψ : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ ψ ψ.source := Λ.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_interiorModel I ∞).comp (contMDiffOn_chart.mono fun x hx => hx.1.1)
      fun x hx => hx.1.2)
  have hψ' : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ ψ.symm ψ.target :=
    contMDiffOn_chart_symm.comp ((contMDiffOn_interiorModel_symm I ∞).comp
      Λ.symm.contDiff.contMDiff.contMDiffOn fun z hz => hz.2.1) fun z hz => hz.2.2
  have hd : ψ.MDifferentiable I 𝓘(ℝ, ℂ) :=
    ⟨hψ.mdifferentiableOn (by simp), hψ'.mdifferentiableOn (by simp)⟩
  -- the structure in this coordinate
  let A : ℂ → ℂ →L[ℝ] ℂ := fun z => (mfderiv I 𝓘(ℝ, ℂ) ψ (ψ.symm z)).comp
    ((J (ψ.symm z)).comp (mfderiv 𝓘(ℝ, ℂ) I ψ.symm z))
  have hA : ContDiffOn ℝ ∞ A ψ.target := contDiffOn_reading hJ hψ hψ' fun _ _ _ => rfl
  have hAψ : ∀ x ∈ ψ.source, ∀ v, A (ψ x) (mfderiv I 𝓘(ℝ, ℂ) ψ x v) =
      mfderiv I 𝓘(ℝ, ℂ) ψ x (J x v) := fun x hx v => by
    have key : ∀ y, y = x → ∀ w : E, w = v →
        (mfderiv I 𝓘(ℝ, ℂ) ψ y (J y w) : ℂ) = mfderiv I 𝓘(ℝ, ℂ) ψ x (J x v) := by
      rintro _ rfl _ rfl
      rfl
    exact key _ (ψ.left_inv hx) _ (DFunLike.congr_fun (hd.symm_comp_deriv hx) v)
  have hA2 : ∀ z ∈ ψ.target, ∀ v, A z (A z v) = -v := fun z hz v => by
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ ψ.source, ψ x = z := ⟨ψ.symm z, ψ.map_target hz, ψ.right_inv hz⟩
    obtain ⟨u, rfl⟩ := (hd.mfderiv_bijective hx).2 v
    exact (congrArg (A (ψ x)) (hAψ x hx u)).trans ((hAψ x hx _).trans (by
      rw [hJ2]
      exact map_neg _ u))
  obtain ⟨e, he₀, -, hes, hes', he⟩ := exists_planeChart ψ.open_target hA hA2 (ψ.map_source hψ₀)
  refine ⟨ψ ≫ₕ e, ⟨hψ₀, he₀⟩, ?_, ?_, fun x hx v => ?_⟩
  · exact hes.contMDiffOn.comp (hψ.mono fun x hx => hx.1) fun x hx => hx.2
  · exact hψ'.comp (hes'.contMDiffOn.mono fun z hz => hz.1) fun z hz => hz.2
  · have h1 : ∀ w, (mfderiv I 𝓘(ℝ, ℂ) (ψ ≫ₕ e) x w : ℂ) =
        fderiv ℝ e (ψ x) (mfderiv I 𝓘(ℝ, ℂ) ψ x w) := fun w => by
      have h2 := mfderiv_comp x ((hes.differentiableOn (by simp)).differentiableAt
        (e.open_source.mem_nhds hx.2)).mdifferentiableAt (hd.mdifferentiableAt hx.1)
      rw [mfderiv_eq_fderiv] at h2
      exact DFunLike.congr_fun h2 w
    exact (h1 _).trans ((congrArg (fderiv ℝ e (ψ x)) (hAψ x hx.1 v).symm).trans
      ((he _ hx.2 _).trans (congrArg (Complex.I * ·) (h1 v).symm)))

end Surface

end StatementNotions.OpenModuli

end
