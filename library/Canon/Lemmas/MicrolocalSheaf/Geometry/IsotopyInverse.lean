/-
A homogeneous Hamiltonian isotopy and its inverse as families on the punctured cotangent bundle.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.CotangentFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The inverse of a homogeneous Hamiltonian isotopy

The inverse of an isotopy depends smoothly on time and covector together, by the inverse function
theorem, so it is again a family; so is the two-parameter family `Φ u ∘ (Φ v)⁻¹`.

## Main statements

* `MicrolocalSheaf.IsHomogeneousHamiltonianIsotopy.isCotangentFamily_isotopyInverse`.
* `MicrolocalSheaf.IsHomogeneousHamiltonianIsotopy.isCotangentFamily_transition`.
* `MicrolocalSheaf.IsHomogeneousHamiltonianIsotopy.timeCovariable_eq_neg_generatingHamiltonian`.
-/

open Filter Topology Set Function Bundle
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M]

/-- The inverse at each time of an isotopy of the non-zero covectors. -/
def isotopyInverse
    (Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M)
    (z : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M) : Manifold.CotangentBundle 𝓘(ℝ, E) M :=
  haveI : Nonempty (Manifold.CotangentBundle 𝓘(ℝ, E) M) := ⟨z.2⟩
  invFunOn (Φ z.1) (puncturedCotangent 𝓘(ℝ, E)) z.2

/-- The family `Φ u ∘ (Φ v)⁻¹` in the two times `(u, v)`. -/
def transition
    (Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M)
    (z : (ℝ × ℝ) × Manifold.CotangentBundle 𝓘(ℝ, E) M) : Manifold.CotangentBundle 𝓘(ℝ, E) M :=
  Φ z.1.1 (isotopyInverse Φ (z.1.2, z.2))

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A family along a linear change of the parameter. -/
theorem IsCotangentFamily.reparam {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {A : P × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M} {Ω : Set P}
    (h : IsCotangentFamily A Ω) (L : P' →L[ℝ] P) :
    IsCotangentFamily (fun z => A (L z.1, z.2)) (L ⁻¹' Ω) where
  isOpen := h.isOpen.preimage L.continuous
  smooth := h.smooth.comp ((L.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    fun _ hz => hz
  mapsTo p hp := h.mapsTo (L p) hp
  homogeneous p hp := h.homogeneous (L p) hp
  preservesLiouville p hp := h.preservesLiouville (L p) hp

namespace IsHomogeneousHamiltonianIsotopy

variable {J : Set ℝ}
  {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
  (hΦ : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J Φ)
include hΦ

/-- An isotopy is injective on the non-zero covectors at each time. -/
theorem injOn_puncturedCotangent {t : ℝ} (ht : t ∈ J) : InjOn (Φ t) (puncturedCotangent 𝓘(ℝ, E)) :=
  (hΦ.exists_inverse t ht).choose_spec.2.1.1.injOn

/-- The inverse maps non-zero covectors to non-zero covectors and is a right inverse. -/
theorem isotopyInverse_spec {t : ℝ} (ht : t ∈ J)
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    isotopyInverse Φ (t, q) ∈ puncturedCotangent 𝓘(ℝ, E) ∧ Φ t (isotopyInverse Φ (t, q)) = q := by
  obtain ⟨Ψ, hm, hinv, -⟩ := hΦ.exists_inverse t ht
  have : Nonempty (Manifold.CotangentBundle 𝓘(ℝ, E) M) := ⟨q⟩
  exact ⟨invFunOn_mem ⟨Ψ q, hm hq, hinv.2 hq⟩, invFunOn_eq ⟨Ψ q, hm hq, hinv.2 hq⟩⟩

/-- The inverse of an isotopy at the value of the isotopy. -/
theorem isotopyInverse_apply {t : ℝ} (ht : t ∈ J)
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    isotopyInverse Φ (t, Φ t q) = q :=
  hΦ.injOn_puncturedCotangent ht (hΦ.isotopyInverse_spec ht (hΦ.mapsTo t ht hq)).1 hq
    (hΦ.isotopyInverse_spec ht (hΦ.mapsTo t ht hq)).2

/-- At time zero the inverse is the identity. -/
theorem isotopyInverse_zero {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) : isotopyInverse Φ (0, q) = q := by
  have h := hΦ.isotopyInverse_apply hΦ.zero_mem hq
  rwa [hΦ.apply_zero q hq] at h

/-- The covariable of an isotopy is minus its generating function. -/
theorem timeCovariable_eq_neg_generatingHamiltonian {t : ℝ} (ht : t ∈ J)
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    timeCovariable (fun z => Φ z.1 z.2) (t, q) =
      -generatingHamiltonian 𝓘(ℝ, E) Φ t (Φ t q) := by
  have : Nonempty (Manifold.CotangentBundle 𝓘(ℝ, E) M) := ⟨Φ t q⟩
  simp only [timeCovariable, generatingHamiltonian]
  rw [show invFunOn (Φ t) (puncturedCotangent 𝓘(ℝ, E)) (Φ t q) = q from
    hΦ.isotopyInverse_apply ht hq]
  rfl

variable (hJ : IsOpen J)
include hJ

/-- An isotopy over an open set of times is a family. -/
theorem isCotangentFamily : IsCotangentFamily (fun z => Φ z.1 z.2) J where
  isOpen := hJ
  smooth := hΦ.contMDiffOn
  mapsTo t ht _ hq := hΦ.mapsTo t ht hq
  homogeneous t ht c hc q hq := hΦ.homogeneous t ht c hc q hq
  preservesLiouville t ht q hq := hΦ.preservesLiouville t ht q hq

variable [FiniteDimensional ℝ E]

/-- The inverse depends smoothly on time and covector. -/
theorem contMDiffAt_isotopyInverse {t₀ : ℝ} (ht : t₀ ∈ J)
    {q₀ : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q₀ ∈ puncturedCotangent 𝓘(ℝ, E)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (isotopyInverse Φ) (t₀, q₀) := by
  obtain ⟨Ψ, hm, hinv, hΨ⟩ := hΦ.exists_inverse t₀ ht
  set r₀ := Ψ q₀
  have hr₀ : r₀ ∈ puncturedCotangent 𝓘(ℝ, E) := hm hq
  have hΦr : Φ t₀ r₀ = q₀ := hinv.2 hq
  obtain ⟨e, he, hre⟩ := exists_isChartOntoModel (E := E) r₀.proj
  obtain ⟨e', he', hqe⟩ := exists_isChartOntoModel (E := E) q₀.proj
  set v₀ := cotangentCoord e r₀
  have hv₀ : cotangentCoordInv e v₀ = r₀ := he.cotangentCoordInv_cotangentCoord hre
  have hF := hΦ.isCotangentFamily hJ
  -- the isotopy in coordinates, with the time kept
  have hpair : ContMDiffAt 𝓘(ℝ, ℝ × E × E) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))) ∞
      (fun z : ℝ × E × E => (z.1, cotangentCoordInv e z.2)) (t₀, v₀) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      ((he.contMDiffAt_cotangentCoordInv _).comp _ contDiff_snd.contMDiff.contMDiffAt)
  have hmid : ContMDiffAt 𝓘(ℝ, ℝ × E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × E × E => Φ z.1 (cotangentCoordInv e z.2)) (t₀, v₀) := by
    have hA := hF.contMDiffAt (p := t₀) ht (q := r₀) hr₀
    rw [← hv₀] at hA
    exact hA.comp (t₀, v₀) hpair
  set f : ℝ × E × E → ℝ × E × E :=
    fun z => (z.1, cotangentCoord e' (Φ z.1 (cotangentCoordInv e z.2))) with hf
  have hΦv : Φ t₀ (cotangentCoordInv e v₀) = q₀ := by rw [hv₀, hΦr]
  have hfs : ContDiffAt ℝ ∞ f (t₀, v₀) :=
    contDiffAt_fst.prodMk (((he'.contMDiffAt_cotangentCoord
      (by rw [hΦv]; exact hqe)).comp _ hmid).contDiffAt)
  -- the derivative is injective, since the inverse at the fixed time is differentiable
  set D := fderiv ℝ f (t₀, v₀) with hD
  have hfd : HasFDerivAt f D (t₀, v₀) := (hfs.differentiableAt (by simp)).hasFDerivAt
  set g : E × E → E × E := fun w => cotangentCoord e (Ψ (cotangentCoordInv e' w)) with hg
  have hw₀ : cotangentCoordInv e' (f (t₀, v₀)).2 = q₀ := by
    simp only [hf, hΦv, he'.cotangentCoordInv_cotangentCoord hqe]
  have hgs : ContDiffAt ℝ ∞ g (f (t₀, v₀)).2 := by
    have h1 : ContMDiffAt 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun w => Ψ (cotangentCoordInv e' w)) (f (t₀, v₀)).2 :=
      (hΨ.contMDiffAt (isOpen_puncturedCotangent.mem_nhds (hw₀.symm ▸ hq))).comp _
        (he'.contMDiffAt_cotangentCoordInv _)
    exact ((he.contMDiffAt_cotangentCoord (by rw [hw₀]; exact hre)).comp _ h1).contDiffAt
  have hgf : (fun v => g (f (t₀, v)).2) =ᶠ[𝓝 v₀] id := by
    have h1 : ∀ᶠ v in 𝓝 v₀, (Φ t₀ (cotangentCoordInv e v)).proj ∈ e'.source :=
      ((FiberBundle.continuous_proj _ _).continuousAt.comp
        (hmid.continuousAt.comp (f := fun v => (t₀, v))
          (continuousAt_const.prodMk continuousAt_id))).eventually
        (e'.open_source.mem_nhds (show (Φ t₀ (cotangentCoordInv e v₀)).proj ∈ e'.source by
          rw [hΦv]; exact hqe))
    have h2 : ∀ᶠ v in 𝓝 v₀, (v : E × E).2 ≠ 0 :=
      continuousAt_snd.eventually_ne (he.cotangentCoord_snd_ne_zero hre hr₀)
    filter_upwards [h1, h2] with v hv hv2
    have h3 := he.cotangentCoordInv_snd_ne_zero hv2
    simp only [hg, hf, he'.cotangentCoordInv_cotangentCoord hv, id_eq]
    rw [hinv.1 h3, he.cotangentCoord_cotangentCoordInv]
  have hker : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun z hz => ?_
    have h1 : HasFDerivAt (fun w : ℝ × E × E => (f w).1) ((ContinuousLinearMap.fst ℝ ℝ _).comp D)
        (t₀, v₀) := hfd.fst
    have h2 := h1.unique (show HasFDerivAt (fun w : ℝ × E × E => (f w).1)
      (ContinuousLinearMap.fst ℝ ℝ (E × E)) (t₀, v₀) from hasFDerivAt_fst)
    have hz1 : z.1 = 0 := by
      have := DFunLike.congr_fun h2 z
      simpa [hz] using this.symm
    have h3 : HasFDerivAt (fun v => g (f (t₀, v)).2)
        ((fderiv ℝ g (f (t₀, v₀)).2).comp (((ContinuousLinearMap.snd ℝ ℝ _).comp D).comp
          (.inr ℝ ℝ (E × E)))) v₀ := by
      have h5 : HasFDerivAt g (fderiv ℝ g (f (t₀, v₀)).2) (f (t₀, v₀)).2 :=
        (hgs.differentiableAt (by simp)).hasFDerivAt
      have h6 : HasFDerivAt (fun v => (f (t₀, v)).2) (((ContinuousLinearMap.snd ℝ ℝ _).comp D).comp
          (.inr ℝ ℝ (E × E))) v₀ := hfd.snd.comp v₀ (hasFDerivAt_prodMk_right t₀ v₀)
      exact h5.comp v₀ h6
    have h4 := DFunLike.congr_fun ((h3.congr_of_eventuallyEq hgf.symm).unique (hasFDerivAt_id v₀)) z.2
    have hz' : ((0 : ℝ), z.2) = z := Prod.ext hz1.symm rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hz', hz,
      map_zero, ContinuousLinearMap.coe_id', id_eq] at h4
    exact Prod.ext hz1 h4.symm
  set D' : (ℝ × E × E) ≃L[ℝ] (ℝ × E × E) :=
    (LinearEquiv.ofInjectiveEndo (D : ℝ × E × E →ₗ[ℝ] ℝ × E × E)
      hker).toContinuousLinearEquiv with hD'
  have hD'f : HasFDerivAt f (D' : ℝ × E × E →L[ℝ] ℝ × E × E) (t₀, v₀) := by
    convert hfd using 1
    exact ContinuousLinearMap.ext fun _ => rfl
  set li := hfs.localInverse hD'f (by simp) with hli
  have hlis : ContDiffAt ℝ ∞ li (f (t₀, v₀)) := hfs.to_localInverse hD'f (by simp)
  have hright : ∀ᶠ y in 𝓝 (f (t₀, v₀)), f (li y) = y :=
    (hfs.hasStrictFDerivAt' hD'f (by simp)).eventually_right_inverse
  have hli0 : li (f (t₀, v₀)) = (t₀, v₀) := hfs.localInverse_apply_image hD'f (by simp)
  -- the candidate agrees with the inverse nearby
  set c : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → ℝ × E × E :=
    fun z => (z.1, cotangentCoord e' z.2) with hc
  have hcs : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ, ℝ × E × E) ∞ c
      (t₀, q₀) := he'.contMDiffAt_coordPair (P := ℝ) (z := (t₀, q₀)) hqe
  have hc0 : c (t₀, q₀) = f (t₀, v₀) := by simp only [hc, hf, hΦv]
  refine ((he.contMDiffAt_cotangentCoordInv _).comp (t₀, q₀) (contDiff_snd.contMDiff.contMDiffAt.comp
    (t₀, q₀) ((hc0 ▸ hlis).contMDiffAt.comp (t₀, q₀) hcs))).congr_of_eventuallyEq ?_
  have ht' : Tendsto (fun z => li (c z)) (𝓝 (t₀, q₀)) (𝓝 (t₀, v₀)) := by
    have h1 : ContinuousAt li (c (t₀, q₀)) := hc0 ▸ hlis.continuousAt
    have h2 := h1.comp hcs.continuousAt
    rwa [ContinuousAt, comp_apply, hc0, hli0] at h2
  have hgood : ∀ᶠ y in 𝓝 (t₀, v₀), (y : ℝ × E × E).2.2 ≠ 0 ∧
      (Φ y.1 (cotangentCoordInv e y.2)).proj ∈ e'.source := by
    refine ((continuousAt_snd.comp continuousAt_snd).eventually_ne
      (show ((t₀, v₀) : ℝ × E × E).2.2 ≠ 0 from he.cotangentCoord_snd_ne_zero hre hr₀)).and ?_
    exact ((FiberBundle.continuous_proj _ _).continuousAt.comp hmid.continuousAt).eventually
      (e'.open_source.mem_nhds (show (Φ t₀ (cotangentCoordInv e v₀)).proj ∈ e'.source by
        rw [hΦv]; exact hqe))
  filter_upwards [hcs.continuousAt.eventually (hc0 ▸ hright), ht'.eventually hgood,
    (hJ.preimage continuous_fst).mem_nhds (show ((t₀, q₀) : ℝ × _).1 ∈ J from ht),
    (e'.open_source.preimage ((FiberBundle.continuous_proj _ _).comp continuous_snd)).mem_nhds
      (show ((t₀, q₀) : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M).2.proj ∈ e'.source from hqe)]
    with z h1 h2 h3 h4
  have e1 : (li (c z)).1 = z.1 := congrArg Prod.fst h1
  have e2 : cotangentCoord e' (Φ z.1 (cotangentCoordInv e (li (c z)).2)) =
      cotangentCoord e' z.2 := by
    rw [← e1]; exact congrArg Prod.snd h1
  have h5 : (Φ z.1 (cotangentCoordInv e (li (c z)).2)).proj ∈ e'.source := e1 ▸ h2.2
  have e3 : Φ z.1 (cotangentCoordInv e (li (c z)).2) = z.2 := by
    rw [← he'.cotangentCoordInv_cotangentCoord h5, e2, he'.cotangentCoordInv_cotangentCoord h4]
  have h6 := hΦ.isotopyInverse_apply (t := z.1) h3
    (q := cotangentCoordInv e (li (c z)).2) (he.cotangentCoordInv_snd_ne_zero h2.1)
  rw [e3] at h6
  exact h6

/-- The inverse of an isotopy is a family. -/
theorem isCotangentFamily_isotopyInverse : IsCotangentFamily (isotopyInverse Φ) J where
  isOpen := hJ
  smooth z hz := (hΦ.contMDiffAt_isotopyInverse hJ hz.1 hz.2).contMDiffWithinAt
  mapsTo t ht q hq := (hΦ.isotopyInverse_spec ht hq).1
  homogeneous t ht c hc q hq := by
    obtain ⟨hr, hrq⟩ := hΦ.isotopyInverse_spec ht hq
    set r := isotopyInverse Φ (t, q)
    have hcr : (⟨r.proj, c • r.2⟩ : Manifold.CotangentBundle 𝓘(ℝ, E) M) ∈
        puncturedCotangent 𝓘(ℝ, E) := smul_ne_zero hc.ne' hr
    have h := hΦ.homogeneous t ht c hc r hr
    rw [hrq] at h
    rw [← h, hΦ.isotopyInverse_apply ht hcr]
  preservesLiouville t ht q hq := preservesLiouvilleAt_iff.2 fun X => by
    obtain ⟨hr, hrq⟩ := hΦ.isotopyInverse_spec ht hq
    have hF := hΦ.isCotangentFamily hJ
    have hd : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun r => isotopyInverse Φ (t, r)) q :=
      ((hΦ.contMDiffAt_isotopyInverse hJ ht hq).comp q
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp q ((contMDiffAt_proj (n := ∞) _).mdifferentiableAt (by simp)) hd
    have h2 := mfderiv_comp q ((hF.mdifferentiableAt_proj ht hr).comp (isotopyInverse Φ (t, q))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) hd
    have h3 : (fun r : Manifold.CotangentBundle 𝓘(ℝ, E) M =>
        (Φ t (isotopyInverse Φ (t, r))).proj) =ᶠ[𝓝 q] fun r => r.proj := by
      filter_upwards [isOpen_puncturedCotangent.mem_nhds hq] with r hr
      rw [(hΦ.isotopyInverse_spec ht hr).2]
    have h4 := preservesLiouvilleAt_iff.1 (hF.preservesLiouville t ht _ hr)
      (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun r => isotopyInverse Φ (t, r)) q X)
    refine (congrArg (covector (isotopyInverse Φ (t, q))) (DFunLike.congr_fun h1 X)).trans
      (h4.symm.trans ?_)
    refine (congrArg (covector (Φ t (isotopyInverse Φ (t, q))))
      (DFunLike.congr_fun h2 X)).symm.trans ?_
    exact (congrArg (covector (Φ t (isotopyInverse Φ (t, q))))
      (DFunLike.congr_fun h3.mfderiv_eq X)).trans (by rw [hrq])

/-- The two-parameter family of an isotopy. -/
theorem isCotangentFamily_transition : IsCotangentFamily (transition Φ) (J ×ˢ J) :=
  ((hΦ.isCotangentFamily hJ).reparam (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
    ((hΦ.isCotangentFamily_isotopyInverse hJ).reparam (ContinuousLinearMap.snd ℝ ℝ ℝ))

omit hJ [FiniteDimensional ℝ E] in
/-- On the diagonal the two-parameter family is the identity. -/
theorem transition_self {t : ℝ} (ht : t ∈ J) {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) : transition Φ ((t, t), q) = q :=
  (hΦ.isotopyInverse_spec ht hq).2

end IsHomogeneousHamiltonianIsotopy

end MicrolocalSheaf
