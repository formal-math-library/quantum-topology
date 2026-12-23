/-
Stokes' formula for simplices of class `C¹`.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.ClassChains
import Canon.Lemmas.Manifold.DeRhamPeriods.ValueForm
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Stokes' formula for simplices of class `C¹`

On a normed space the integrals over the mollifications of a map of class `C¹` tend to those over
the map, so Stokes' formula passes to simplices of class `C¹`.  Every smooth form on a compact
manifold is pulled back from a normed space, so the formula holds there too.

## Main results

* `Manifold.DeRhamPeriods.formIntegral_extDeriv`: Stokes' formula for chains of class `C¹`.
-/

open Set Filter Finsupp SingularSubdivision MeasureTheory
open scoped Manifold ContDiff Topology Convolution

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

section Euclidean

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {k l : ℕ}

/-- The singular simplex of a continuous map of the affine space. -/
def simplexMap (h : C(Fin k → ℝ, W)) : C(Splx k, W) :=
  h.comp ⟨fun t => Fin.tail t.1, continuous_pi fun j =>
    (continuous_apply j.succ).comp continuous_subtype_val⟩

/-- A simplex of a map of class `C^r` is of class `r`. -/
theorem simplexMap_mem {r : WithTop ℕ∞} {h : C(Fin k → ℝ, W)} (hh : ContDiff ℝ r h) :
    simplexMap h ∈ smoothMapsOfClass 𝓘(ℝ, W) W r k :=
  ⟨univ, fun t => h (Fin.tail t), isOpen_univ, subset_univ _,
    (hh.comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ j.succ)).contMDiff.contMDiffOn,
    fun _ => rfl⟩

/-- The integral over a map of the affine space composed with a differentiable map, by its
derivatives. -/
theorem formIntegral_eq_setIntegral (θ : W → W [⋀^Fin l]→L[ℝ] ℝ) {h : (Fin k → ℝ) → W}
    (hh : Differentiable ℝ h) {A : (Fin l → ℝ) → Fin k → ℝ} (hA : Differentiable ℝ A)
    {σ : C(Splx l, W)}
    (hσ : ∀ x (hx : x ∈ affineSimplex l), h (A x) = σ (affineSimplex.toStdSimplex ⟨x, hx⟩)) :
    formIntegral 𝓘(ℝ, W) θ (single σ 1) = ∫ x in affineSimplex l,
      θ (h (A x)) fun j => fderiv ℝ h (A x) (fderiv ℝ A x (Pi.single j (1 : ℝ))) := by
  rw [formIntegral_single θ 1 (f := h ∘ A) hσ, one_smul]
  refine setIntegral_congr_fun (AffineSimplex.isClosed l).measurableSet fun x hx => ?_
  refine congrArg (θ (h (A x))) (funext fun j => ?_)
  have e : mfderivWithin 𝓘(ℝ, Fin l → ℝ) 𝓘(ℝ, W) (h ∘ A) (affineSimplex l) x =
      (fderiv ℝ h (A x)).comp (fderiv ℝ A x) := by
    rw [mfderivWithin_eq_fderivWithin]
    exact (((hh _).comp x (hA x)).fderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1
      (AffineSimplex.uniqueMDiffWithinAt hx))).trans (fderiv_comp x (hh _) (hA x))
  exact congrArg (fun L : (Fin l → ℝ) →L[ℝ] W => L (Pi.single j 1)) e

variable [CompleteSpace W] {h : (Fin k → ℝ) → W} {φ : ℕ → ContDiffBump (0 : Fin k → ℝ)}

/-- The mollifications of a continuous map along a continuous map converge locally uniformly. -/
theorem tendsto_mollify (hh : Continuous h) (hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0))
    {A : (Fin l → ℝ) → Fin k → ℝ} (hA : Continuous A) (x₀ : Fin l → ℝ) :
    Tendsto (fun p : ℕ × (Fin l → ℝ) =>
      ((φ p.1).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) (A p.2))
      (atTop ×ˢ 𝓝 x₀) (𝓝 (h (A x₀))) :=
  ContDiffBump.convolution_tendsto_right (ι := ℕ × (Fin l → ℝ)) (φ := fun p => φ p.1)
    (g := fun _ => h) (k := fun p => A p.2) (hφ.comp tendsto_fst)
    (Eventually.of_forall fun _ => hh.aestronglyMeasurable)
    (Tendsto.comp (g := h) (hh.tendsto (A x₀)) tendsto_snd)
    (Tendsto.comp (g := A) (hA.tendsto x₀) tendsto_snd)

omit [CompleteSpace W] in
/-- Integrals over the affine simplex of continuous functions converging locally uniformly
converge. -/
theorem tendsto_setIntegral_of_tendsto_prod {F : ℕ → (Fin l → ℝ) → ℝ} {f : (Fin l → ℝ) → ℝ}
    (hF : ∀ m, Continuous (F m)) (hf : Continuous f)
    (hlim : ∀ x, Tendsto (fun p : ℕ × (Fin l → ℝ) => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto (fun m => ∫ x in affineSimplex l, F m x) atTop (𝓝 (∫ x in affineSimplex l, f x)) := by
  obtain ⟨C, hC⟩ := (AffineSimplex.isCompact l).exists_bound_of_continuousOn hf.continuousOn
  have hs : {p : ℕ × (Fin l → ℝ) | p.2 ∈ affineSimplex l → ‖F p.1 p.2‖ ≤ C + 1} ∈
      atTop ×ˢ 𝓝ˢ (affineSimplex l) := (AffineSimplex.isCompact l).mem_prod_nhdsSet_of_forall
    fun x₀ hx₀ => by
      filter_upwards [((hlim x₀).norm).eventually (eventually_le_nhds
        (show ‖f x₀‖ < C + 1 by linarith [hC x₀ hx₀]))] with p hp _ using hp
  obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := mem_prod_iff.1 hs
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C + 1)
    (Eventually.of_forall fun m => (hF m).aestronglyMeasurable) ?_
    (integrableOn_const (AffineSimplex.isCompact l).measure_lt_top.ne)
    (Eventually.of_forall fun x => (hlim x).comp (tendsto_id.prodMk tendsto_const_nhds))
  filter_upwards [hs₁] with m hm
  exact (ae_restrict_iff' (AffineSimplex.isClosed l).measurableSet).2
    (Eventually.of_forall fun x hx => hsub (mk_mem_prod hm (subset_of_mem_nhdsSet hs₂ hx)) hx)

/-- **The integrals over mollifications tend to the integral.** -/
theorem tendsto_setIntegral_mollify {θ : W → W [⋀^Fin l]→L[ℝ] ℝ} (hθ : Continuous θ)
    (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0)) {A : (Fin l → ℝ) → Fin k → ℝ}
    (hA : ContDiff ℝ 1 A) :
    Tendsto (fun m => ∫ x in affineSimplex l,
        θ (((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) (A x)) fun j =>
          fderiv ℝ ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) (A x)
            (fderiv ℝ A x (Pi.single j (1 : ℝ))))
      atTop (𝓝 (∫ x in affineSimplex l,
        θ (h (A x)) fun j => fderiv ℝ h (A x) (fderiv ℝ A x (Pi.single j (1 : ℝ))))) := by
  set hm := fun m => (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hder : ∀ m y, fderiv ℝ (hm m) y =
      ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ h) y := by
    intro m y
    rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ m).continuous_normed.locallyIntegrable hh y).fderiv]
    exact integral_congr_ae (Eventually.of_forall fun t => by ext v; simp)
  have hlim : ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {g : (Fin k → ℝ) → V}, Continuous g → ∀ x₀, Tendsto (fun p : ℕ × (Fin l → ℝ) =>
        ((φ p.1).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (A p.2))
        (atTop ×ˢ 𝓝 x₀) (𝓝 (g (A x₀))) := fun hg x₀ =>
    tendsto_mollify hg hφ hA.continuous x₀
  set Ψ : (Fin l → ℝ) × W × ((Fin k → ℝ) →L[ℝ] W) → ℝ := fun p =>
    θ p.2.1 fun j => p.2.2 (fderiv ℝ A p.1 (Pi.single j (1 : ℝ)))
  have hΨ : Continuous Ψ := continuous_eval.comp
    ((hθ.comp (continuous_fst.comp continuous_snd)).prodMk
    (continuous_pi fun j => (continuous_snd.comp continuous_snd).clm_apply
      (((hA.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_const)))
  set F : ℕ → (Fin l → ℝ) → ℝ := fun m x => Ψ (x, hm m (A x), fderiv ℝ (hm m) (A x))
  have hFlim : ∀ x₀, Tendsto (fun p : ℕ × (Fin l → ℝ) => F p.1 p.2) (atTop ×ˢ 𝓝 x₀)
      (𝓝 (Ψ (x₀, h (A x₀), fderiv ℝ h (A x₀)))) := fun x₀ => by
    simp only [F, hder]
    exact (hΨ.tendsto _).comp (tendsto_snd.prodMk_nhds
      ((hlim hh.continuous x₀).prodMk_nhds (hlim (hh.continuous_fderiv one_ne_zero) x₀)))
  refine tendsto_setIntegral_of_tendsto_prod (F := F) (fun m => ?_) ?_ hFlim
  · have hsm : ContDiff ℝ 1 (hm m) := (φ m).hasCompactSupport_normed.contDiff_convolution_left
      _ (φ m).contDiff_normed hh.continuous.locallyIntegrable
    exact hΨ.comp (continuous_id.prodMk ((hsm.continuous.comp hA.continuous).prodMk
      ((hsm.continuous_fderiv one_ne_zero).comp hA.continuous)))
  · exact hΨ.comp (continuous_id.prodMk ((hh.continuous.comp hA.continuous).prodMk
      ((hh.continuous_fderiv one_ne_zero).comp hA.continuous)))

/-- Stokes' formula for the simplex of a map of class `C¹` with compact support. -/
theorem formIntegral_extDeriv_simplexMap {θ : W → W [⋀^Fin k]→L[ℝ] ℝ} (hθ : ContDiff ℝ ∞ θ)
    {h : C(Fin (k + 1) → ℝ, W)} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    formIntegral 𝓘(ℝ, W) (extDeriv 𝓘(ℝ, W) θ) (single (simplexMap h) 1) =
      formIntegral 𝓘(ℝ, W) θ (sbdry W k (single (simplexMap h) 1)) := by
  set φ : ℕ → ContDiffBump (0 : Fin (k + 1) → ℝ) := fun m =>
    ⟨1 / (m + 2), 1 / (m + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set hm : ℕ → (Fin (k + 1) → ℝ) → W :=
    fun m => (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hsm : ∀ m, ContDiff ℝ ∞ (hm m) := fun m =>
    (φ m).hasCompactSupport_normed.contDiff_convolution_left _ (φ m).contDiff_normed
      hh.continuous.locallyIntegrable
  set τ : ℕ → C(Splx (k + 1), W) := fun m => simplexMap ⟨hm m, (hsm m).continuous⟩
  have hθs : IsSmoothForm 𝓘(ℝ, W) (M := W) θ := (isSmoothForm_self_iff θ).2 hθ
  have hdθ : Continuous (show W → W [⋀^Fin (k + 1)]→L[ℝ] ℝ from
      extDeriv 𝓘(ℝ, W) (M := W) θ) :=
    ((isSmoothForm_self_iff _).1 hθs.extDeriv).continuous
  have hstokes : ∀ m, formIntegral 𝓘(ℝ, W) (extDeriv 𝓘(ℝ, W) θ) (single (τ m) 1) =
      formIntegral 𝓘(ℝ, W) θ (sbdry W k (single (τ m) 1)) := by
    intro m
    have hτ : single (τ m) (1 : ℤ) ∈ smoothChains 𝓘(ℝ, W) W (k + 1) := by
      refine single_mem_supported ℤ 1 ?_
      exact ⟨univ, fun t => hm m (Fin.tail t), isOpen_univ, subset_univ _,
        ((hsm m).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ j.succ)).contMDiff.contMDiffOn,
        fun _ => rfl⟩
    refine (formIntegral_eq_schainIntegral _ hτ).trans
      (Eq.trans ?_ (formIntegral_eq_schainIntegral _ (sbdry_mem_smoothChains hτ)).symm)
    obtain ⟨d, hd⟩ := exists_toSChain_eq hτ
    rw [← hd, sbdry_toSChain]
    exact (schainIntegral_toSChain _ d).trans
      ((chainIntegral_extDeriv hθs d).trans (schainIntegral_toSChain _ _).symm)
  -- the two sides in coordinates
  set A : Fin (k + 2) → (Fin k → ℝ) → Fin (k + 1) → ℝ := fun i x =>
    Fin.tail (FunOnFinite.linearMap ℝ ℝ i.succAbove (Fin.cons (1 - ∑ j, x j) x : Fin (k + 1) → ℝ))
  have hA : ∀ i, ContDiff ℝ 1 (A i) := fun i =>
    (contDiff_pi.2 fun j : Fin (k + 1) => contDiff_apply ℝ ℝ j.succ).comp
      ((LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ i.succAbove)).contDiff.comp
        ((AffineSimplex.contDiff_cons k).of_le (WithTop.coe_le_coe.2 le_top)))
  have htop : ∀ {g : C(Fin (k + 1) → ℝ, W)}, Differentiable ℝ g →
      ∀ α : W → W [⋀^Fin (k + 1)]→L[ℝ] ℝ, formIntegral 𝓘(ℝ, W) α (single (simplexMap g) 1) =
        ∫ x in affineSimplex (k + 1),
          α (g (id x)) fun j => fderiv ℝ g (id x) (fderiv ℝ id x (Pi.single j (1 : ℝ))) :=
    fun {g} hg α => formIntegral_eq_setIntegral α hg differentiable_id fun x hx =>
      congrArg g (Fin.tail_cons (α := fun _ => ℝ) (1 - ∑ j, x j) x).symm
  have hbd : ∀ {g : C(Fin (k + 1) → ℝ, W)}, Differentiable ℝ g →
      formIntegral 𝓘(ℝ, W) θ (sbdry W k (single (simplexMap g) 1)) =
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • ∫ x in affineSimplex k,
          θ (g (A i x)) fun j => fderiv ℝ g (A i x) (fderiv ℝ (A i) x (Pi.single j (1 : ℝ))) := by
    intro g hg
    rw [sbdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (formIntegral_eq_setIntegral θ hg
      ((hA i).differentiable one_ne_zero) fun x hx => rfl)
  have hd : ∀ m, Differentiable ℝ (hm m) := fun m => (hsm m).differentiable (by simp)
  have hl := tendsto_setIntegral_mollify hdθ hh hc hφ (A := id) contDiff_id
  have hr := tendsto_finsetSum (Finset.univ : Finset (Fin (k + 2))) fun i _ =>
    (tendsto_setIntegral_mollify hθ.continuous hh hc hφ (hA i)).const_smul ((-1 : ℤ) ^ (i : ℕ))
  refine (htop (hh.differentiable one_ne_zero) _).trans
    ((tendsto_nhds_unique hl ((hr.congr fun m => ?_))).trans
      (hbd (hh.differentiable one_ne_zero)).symm)
  exact ((hbd (g := ⟨hm m, (hsm m).continuous⟩) (hd m)).symm.trans
    ((hstokes m).symm.trans (htop (g := ⟨hm m, (hsm m).continuous⟩) (hd m) _)))

end Euclidean

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

omit [IsManifold I ∞ M] in
/-- The simplices of the boundary of a simplex of class `r` are of class `r`. -/
theorem sbdry_single_mem_smoothMapsOfClass {r : WithTop ℕ∞} {σ : C(Splx (k + 1), M)}
    (hσ : σ ∈ smoothMapsOfClass I M r (k + 1)) :
    sbdry M k (single σ 1) ∈ supported ℤ ℤ (smoothMapsOfClass I M r k) := by
  rw [sbdry_single]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem_supported ℤ 1
    (face_eq_affine k i ▸ comp_affine_mem_smoothMapsOfClass hσ _))

/-- Stokes' formula on a simplex of class `C¹` for a form pulled back from a normed space. -/
theorem formIntegral_extDeriv_pullback {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {G : M → W} (hG : ContMDiff I 𝓘(ℝ, W) ∞ G)
    {θ : W → W [⋀^Fin k]→L[ℝ] ℝ} (hθ : ContDiff ℝ ∞ θ) {σ : C(Splx (k + 1), M)}
    (hσ : σ ∈ smoothMapsOfClass I M 1 (k + 1)) :
    formIntegral I (extDeriv I (Manifold.pullback I 𝓘(ℝ, W) G θ)) (single σ 1) =
      formIntegral I (Manifold.pullback I 𝓘(ℝ, W) G θ) (sbdry M k (single σ 1)) := by
  have hmem : single σ (1 : ℤ) ∈ supported ℤ ℤ (smoothMapsOfClass I M 1 (k + 1)) :=
    single_mem_supported ℤ 1 hσ
  have hfaces := sbdry_single_mem_smoothMapsOfClass hσ
  have hθs : IsSmoothForm 𝓘(ℝ, W) (M := W) θ := (isSmoothForm_self_iff θ).2 hθ
  have hGd : MDifferentiable I 𝓘(ℝ, W) G := hG.mdifferentiable (by simp)
  obtain ⟨U, g, hU, hsub, hg, hσg⟩ := hσ
  set c := fun x : Fin (k + 1) → ℝ => (Fin.cons (1 - ∑ j, x j) x : Fin (k + 2) → ℝ)
  have hcc : ContDiff ℝ 1 c := (AffineSimplex.contDiff_cons (k + 1)).of_le (by simp)
  have hUc : IsOpen (c ⁻¹' U) := hU.preimage hcc.continuous
  have hf : ContDiffOn ℝ 1 (G ∘ g ∘ c) (c ⁻¹' U) :=
    ((hG.of_le (by simp)).comp_contMDiffOn
      (hg.comp hcc.contMDiff.contMDiffOn fun _ h => h)).contDiffOn
  have hΔ : affineSimplex (k + 1) ⊆ c ⁻¹' U := fun x hx =>
    hsub (affineSimplex.toStdSimplex ⟨x, hx⟩).2
  obtain ⟨L, hL, hΔL, hLU⟩ := exists_compact_between (AffineSimplex.isCompact (k + 1)) hUc hΔ
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, Fin (k + 1) → ℝ) isOpen_interior.isClosed_compl
    (AffineSimplex.isClosed (k + 1)) (disjoint_left.2 fun x hx hx' => hx (hΔL hx'))
  have hχs : tsupport χ ⊆ L := hL.isClosed.closure_subset_iff.2 fun x hx => by
    by_contra hxL
    exact hx ((eventually_nhdsSet_iff_forall.1 hχ0 x fun h => hxL (interior_subset h)).self_of_nhds)
  have hh : ContDiff ℝ 1 fun x => χ x • (G ∘ g ∘ c) x := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · exact (χ.contMDiff.contDiff.of_le (by simp)).contDiffAt.smul
        (hf.contDiffAt (hUc.mem_nhds (hLU (hχs hx))))
    · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hx)] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  set h : C(Fin (k + 1) → ℝ, W) := ⟨_, hh.continuous⟩
  have hhc : HasCompactSupport h := hL.of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_smul_subset_left χ (G ∘ g ∘ c)).trans hχs)
  have hpush : push ⟨G, hG.continuous⟩ (k + 1) (single σ 1) = single (simplexMap h) (1 : ℤ) := by
    rw [push_single]
    refine congrArg (single · (1 : ℤ)) (ContinuousMap.ext fun t => ?_)
    have ht : c (Fin.tail t.1) = t.1 := barycentric_tail t.2.2
    have hmem : Fin.tail t.1 ∈ affineSimplex (k + 1) := by
      have h2 := t.2.2
      rw [Fin.sum_univ_succ] at h2
      exact ⟨fun j => t.2.1 j.succ, by
        simp only [Fin.tail]
        linarith [t.2.1 0]⟩
    show G (σ t) = χ (Fin.tail t.1) • G (g (c (Fin.tail t.1)))
    rw [(eventually_nhdsSet_iff_forall.1 hχ1 _ hmem).self_of_nhds, one_smul, ht]
    exact congrArg G (hσg t).symm
  rw [extDeriv_pullback hθs hG]
  refine (formIntegral_push (φ := ⟨G, hG.continuous⟩) one_ne_zero hGd _ hmem).symm.trans
    (Eq.trans ?_ (formIntegral_push (φ := ⟨G, hG.continuous⟩) one_ne_zero hGd _ hfaces))
  refine (congrArg _ hpush).trans ((formIntegral_extDeriv_simplexMap hθ hh hhc).trans ?_)
  exact congrArg _ (by rw [← hpush, push_sbdry])

/-- **Stokes' formula for chains of class `C¹`.** -/
theorem formIntegral_extDeriv [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    {c : SChain M (k + 1)} (hc : c ∈ supported ℤ ℤ (smoothMapsOfClass I M 1 (k + 1))) :
    formIntegral I (extDeriv I η) c = formIntegral I η (sbdry M k c) := by
  rw [supported_eq_span_single] at hc
  refine LinearMap.eqOn_span (f := formIntegral I (extDeriv I η))
    (g := formIntegral I η ∘ₗ sbdry M k) ?_ hc
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨s, G, hG, rfl⟩ := hη.exists_eq_pullback_valueForm
  exact formIntegral_extDeriv_pullback hG contDiff_valueForm hσ

end Manifold.DeRhamPeriods
