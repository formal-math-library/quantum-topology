/-
Configuration space integrals under orientation-preserving diffeomorphisms.
-/
import Canon.Jacobi.ConfigurationSeries
import Canon.Lemmas.Jacobi.ConfigurationPartition
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator
import Canon.Lemmas.Manifold3.KKT.Universality.RegionMap

/-!
# Configuration space integrals under diffeomorphisms

An orientation-preserving diffeomorphism `Φ : M → N` carries the configuration space integral of
a graph for a form on pairs of points of `M` to the integral of the same graph for the image
form on `N`: in products of charts the coordinate signs change by the signs of the Jacobian
determinants and the densities by the determinants.

## Main definitions

* `Manifold.mapOverlap Φ c c'`: where a product of charts of `N` meets one of `M`.
* `Manifold.mapChange Φ c c'`: the change between them.

## Main results

* `Manifold.isIntegralOverConfigurations_map`: the integral of a form of top degree is unchanged.
* `Manifold.isConfigurationIntegral_formImage`: the integral of a graph is unchanged.
* `Manifold.isConfigurationSeries_formImage`: so is the series.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Jacobi Jacobi.Diagram
open Jacobi.ConfigurationPartition hiding IsTopForm
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The density of the image form on a frame is the density of the form on its image by the
differential of the inverse. -/
theorem configurationDensity_formImage (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin m → N)
    (u : Fin m × Fin 3 → E₃) :
    D.configurationDensity η (fun v => Φ.symm (x v))
        (fun a => mfderiv (𝓡 3) (𝓡 3) Φ.symm (x a.1) (u a)) =
      D.configurationDensity (formImage Φ η) x u := by
  have e : ∀ t a, slotVector t (fun b => (mfderiv (𝓡 3) (𝓡 3) Φ.symm (x b.1) (u b) : E₃)) a =
      (mfderiv (𝓡 3) (𝓡 3) Φ.symm (x t) (slotVector t u a) : E₃) := by
    suffices h : ∀ (L : Fin m → E₃ →L[ℝ] E₃) t a,
        slotVector t (fun b => L b.1 (u b)) a = L t (slotVector t u a) from
      h fun t => mfderiv (𝓡 3) (𝓡 3) Φ.symm (x t)
    intro L t a
    unfold slotVector
    by_cases h : a.1 = t
    · subst h; simp
    · simp [h]
  simp only [configurationDensity, edgeWedge]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (Finset.prod_congr rfl fun h _ => ?_))
  refine (Eq.trans (formImage_apply Φ η _ _ _) ?_).symm
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> exact Prod.ext (e _ _).symm (e _ _).symm

/-- The part of the configurations in the charts at `c'` which `Φ⁻¹` takes into the charts at
`c`. -/
def mapOverlap (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : Fin m → M) (c' : Fin m → N) :
    Set (Fin m → E₃) :=
  configurationChartDomain c' ∩ {y | ∀ v, y v ∈ transitionDomain Φ (c v) (c' v)}

/-- The change from the charts at `c'` to those at `c`. -/
def mapChange (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : Fin m → M) (c' : Fin m → N) (y : Fin m → E₃) :
    Fin m → E₃ :=
  fun v => transition Φ (c v) (c' v) (y v)

/-- Its derivative. -/
def mapChangeDeriv (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : Fin m → M) (c' : Fin m → N) (y : Fin m → E₃) :
    (Fin m → E₃) →L[ℝ] Fin m → E₃ :=
  ContinuousLinearMap.pi fun v =>
    (transferDeriv Φ.symm (c' v) (c v) ((extChartAt (𝓡 3) (c' v)).symm (y v))).comp
      (ContinuousLinearMap.proj v)

/-- The derivative of the change. -/
theorem hasFDerivAt_mapChange (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) {c : Fin m → M} {c' : Fin m → N}
    {y : Fin m → E₃} (hy : ∀ v, y v ∈ transitionDomain Φ (c v) (c' v)) :
    HasFDerivAt (mapChange Φ c c') (mapChangeDeriv Φ c c' y) y :=
  hasFDerivAt_pi.2 fun v =>
    (hasFDerivAt_transfer Φ.symm.toPartialDiffeomorph (hy v).1 trivial (hy v).2).comp y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => E₃) v).hasFDerivAt

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem symm_mapChange (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) {c : Fin m → M} {c' : Fin m → N} {y : Fin m → E₃}
    (hy : y ∈ mapOverlap Φ c c') :
    (fun v => (extChartAt (𝓡 3) (c v)).symm (mapChange Φ c c' y v)) =
      fun v => Φ.symm ((extChartAt (𝓡 3) (c' v)).symm (y v)) :=
  funext fun v => symm_transition Φ (c v) (c' v) (hy.2 v)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem mapsTo_mapChange (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : Fin m → M) (c' : Fin m → N) :
    MapsTo (mapChange Φ c c') (mapOverlap Φ c c') (mapOverlap Φ.symm c' c) := by
  intro y hy
  refine ⟨⟨fun v => transition_mem_target Φ _ _ (hy.2 v), ?_⟩,
    fun v => ⟨transition_mem_target Φ _ _ (hy.2 v), ?_⟩⟩
  · rw [symm_mapChange Φ hy]
    exact Φ.symm.injective.comp hy.1.2
  · show Φ ((extChartAt (𝓡 3) (c v)).symm (mapChange Φ c c' y v)) ∈
      (extChartAt (𝓡 3) (c' v)).source
    rw [congrFun (symm_mapChange Φ hy) v, Φ.apply_symm_apply]
    exact (extChartAt (𝓡 3) (c' v)).map_target (hy.2 v).1

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem mapChange_symm_mapChange (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) {c : Fin m → M} {c' : Fin m → N}
    {y : Fin m → E₃} (hy : y ∈ mapOverlap Φ c c') :
    mapChange Φ.symm c' c (mapChange Φ c c' y) = y :=
  funext fun v => by
    show extChartAt (𝓡 3) (c' v)
      (Φ ((extChartAt (𝓡 3) (c v)).symm (mapChange Φ c c' y v))) = y v
    rw [congrFun (symm_mapChange Φ hy) v, Φ.apply_symm_apply]
    exact (extChartAt (𝓡 3) (c' v)).right_inv (hy.2 v).1

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem image_mapChange (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : Fin m → M) (c' : Fin m → N) :
    mapChange Φ c c' '' mapOverlap Φ c c' = mapOverlap Φ.symm c' c :=
  Subset.antisymm (mapsTo_mapChange Φ c c').image_subset fun y hy =>
    ⟨mapChange Φ.symm c' c y, mapsTo_mapChange Φ.symm c' c hy,
      mapChange_symm_mapChange Φ.symm hy⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem injOn_mapChange (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : Fin m → M) (c' : Fin m → N) :
    InjOn (mapChange Φ c c') (mapOverlap Φ c c') := fun y hy y' hy' h => by
  rw [← mapChange_symm_mapChange Φ hy, h, mapChange_symm_mapChange Φ hy']

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem isOpen_mapOverlap [T2Space N] (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : Fin m → M) (c' : Fin m → N) :
    IsOpen (mapOverlap Φ c c') := by
  refine (isOpen_configurationChartDomain c').inter ?_
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun v =>
    (isOpen_transitionDomain Φ (c v) (c' v)).preimage (continuous_apply v)

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {o : Orientation (𝓡 3) M} {o' : Orientation (𝓡 3) N}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Finitely many functions of a partition of unity are nonzero. -/
theorem exists_finset_index (ρ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ) :
    ∃ T : Finset M, (∀ i z, ρ i z ≠ 0 → i ∈ T) ∧
      ∀ x : Fin m → M, ∑ d ∈ Fintype.piFinset (fun _ : Fin m => T), ∏ v, ρ (d v) (x v) = 1 := by
  classical
  have hfin : {i : M | (Function.support (ρ i)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  have hT : ∀ i z, ρ i z ≠ 0 → i ∈ hfin.toFinset := fun i z hz => hfin.mem_toFinset.2 ⟨z, hz⟩
  refine ⟨hfin.toFinset, hT, fun x => ?_⟩
  rw [← Finset.prod_univ_sum (fun _ : Fin m => hfin.toFinset) fun v i => ρ i (x v)]
  refine Finset.prod_eq_one fun v _ => ?_
  rw [← finsum_eq_sum_of_support_subset _ fun i hi => hT i _ hi]
  exact ρ.sum_eq_one (mem_univ _)

omit [T2Space M] [CompactSpace M] in
/-- The sum of the integrals is a finite sum. -/
theorem finsum_integral_eq_sum (o : Orientation (𝓡 3) M)
    (F : (Fin m → M) → (Fin m × Fin 3 → E₃) → ℝ)
    (ρ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ) {T : Finset M}
    (hT : ∀ i z, ρ i z ≠ 0 → i ∈ T) :
    ∑ᶠ c : Fin m → M, ∫ y in configurationChartDomain c,
        weightedIntegrand o F (fun a b => ρ a b) c y =
      ∑ c ∈ Fintype.piFinset fun _ : Fin m => T, ∫ y in configurationChartDomain c,
        weightedIntegrand o F (fun a b => ρ a b) c y := by
  classical
  refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
  refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun v => ?_)
  by_contra hv
  refine hc ?_
  have h0 : ∀ z, ρ (c v) z = 0 := fun z => by_contra fun hz => hv (hT _ z hz)
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
  rw [weightedIntegrand, Finset.prod_eq_zero (Finset.mem_univ v) (h0 _), zero_mul, zero_mul]

omit [CompactSpace M] [CompactSpace N] [T2Space M] [T2Space N] in
/-- The integrands in two products of charts which correspond under `Φ`. -/
theorem weightedIntegrand_map (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o' Φ)
    {F : (Fin m → M) → (Fin m × Fin 3 → E₃) → ℝ} {F' : (Fin m → N) → (Fin m × Fin 3 → E₃) → ℝ}
    (hF : Diagram.IsLinearTopForm F)
    (hFF : ∀ x u, F (fun v => Φ.symm (x v))
      (fun a => mfderiv (𝓡 3) (𝓡 3) Φ.symm (x a.1) (u a)) = F' x u)
    (ρ : M → M → ℝ) (σ : N → N → ℝ) {c : Fin m → M}
    {c' : Fin m → N} {y : Fin m → E₃} (hy : y ∈ mapOverlap Φ c c') :
    (∏ v, ρ (c v) (Φ.symm ((extChartAt (𝓡 3) (c' v)).symm (y v)))) *
        weightedIntegrand o' F' σ c' y =
      |(mapChangeDeriv Φ c c' y).det| *
        ((∏ v, σ (c' v) (Φ ((extChartAt (𝓡 3) (c v)).symm (mapChange Φ c c' y v)))) *
          weightedIntegrand o F ρ c (mapChange Φ c c' y)) := by
  have hx := fun v => congrFun (symm_mapChange Φ hy) v
  set x : Fin m → N := fun v => (extChartAt (𝓡 3) (c' v)).symm (y v)
  have key := transfer_integrand (o := o') (o' := o) (f := fun _ => Φ.symm)
    (F := F') hF (c := c') (c' := c) (x := x)
    (fun v => (extChartAt (𝓡 3) (c' v)).map_target (hy.2 v).1) (fun v => (hy.2 v).2)
    (fun v => hΦ.diffeomorph_symm (x v)) (hFF x)
  have hdet : (mapChangeDeriv Φ c c' y).det =
      ∏ v, (transferDeriv Φ.symm (c' v) (c v) (x v)).det := ContinuousLinearMap.det_pi _
  simp only [weightedIntegrand, hx, Φ.apply_symm_apply, hdet]
  simp only [x] at key ⊢
  linear_combination (-(∏ v, ρ (c v) (Φ.symm ((extChartAt (𝓡 3) (c' v)).symm (y v)))) *
    ∏ v, σ (c' v) ((extChartAt (𝓡 3) (c' v)).symm (y v))) * key

/-- **The integral over configurations of a form of top degree is unchanged by an
orientation-preserving diffeomorphism** that carries it to another. -/
theorem isIntegralOverConfigurations_map (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o' Φ)
    {F : (Fin m → M) → (Fin m × Fin 3 → E₃) → ℝ} {F' : (Fin m → N) → (Fin m × Fin 3 → E₃) → ℝ}
    (hF : Diagram.IsLinearTopForm F)
    (hFF : ∀ x u, F (fun v => Φ.symm (x v))
      (fun a => mfderiv (𝓡 3) (𝓡 3) Φ.symm (x a.1) (u a)) = F' x u)
    {s : ℝ} (h : IsIntegralOverConfigurations o F s) : IsIntegralOverConfigurations o' F' s := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) M
  obtain ⟨hint, hsum⟩ := h ρ hρ
  intro σ hσ
  obtain ⟨T, hT, hT1⟩ := exists_finset_index (m := m) ρ
  obtain ⟨S, hS, hS1⟩ := exists_finset_index (m := m) σ
  let g : (Fin m → M) → (Fin m → N) → (Fin m → E₃) → ℝ := fun c c' z =>
    (∏ v, σ (c' v) (Φ ((extChartAt (𝓡 3) (c v)).symm (z v)))) *
      weightedIntegrand o F (fun a b => ρ a b) c z
  let g' : (Fin m → M) → (Fin m → N) → (Fin m → E₃) → ℝ := fun c c' y =>
    (∏ v, ρ (c v) (Φ.symm ((extChartAt (𝓡 3) (c' v)).symm (y v)))) *
      weightedIntegrand o' F' (fun a b => σ a b) c' y
  have hzero' : ∀ c c', ∀ y ∈ configurationChartDomain c' \ mapOverlap Φ c c', g' c c' y = 0 := by
    intro c c' y hy
    obtain ⟨v, hv⟩ : ∃ v, y v ∉ transitionDomain Φ (c v) (c' v) := by
      by_contra hcon
      push Not at hcon
      exact hy.2 ⟨hy.1, hcon⟩
    have h0 : ρ (c v) (Φ.symm ((extChartAt (𝓡 3) (c' v)).symm (y v))) = 0 := by
      by_contra hne
      refine hv ⟨hy.1.1 v, ?_⟩
      show Φ.symm ((extChartAt (𝓡 3) (c' v)).symm (y v)) ∈ (extChartAt (𝓡 3) (c v)).source
      rw [extChartAt_source]
      exact hρ (c v) (subset_tsupport _ hne)
    refine mul_eq_zero_of_left ?_ _
    exact Finset.prod_eq_zero (Finset.mem_univ v) h0
  have hzero : ∀ c c', ∀ z ∈ configurationChartDomain c \ mapOverlap Φ.symm c' c,
      g c c' z = 0 := by
    intro c c' z hz
    obtain ⟨v, hv⟩ : ∃ v, z v ∉ transitionDomain Φ.symm (c' v) (c v) := by
      by_contra hcon
      push Not at hcon
      exact hz.2 ⟨hz.1, hcon⟩
    have h0 : σ (c' v) (Φ ((extChartAt (𝓡 3) (c v)).symm (z v))) = 0 := by
      by_contra hne
      refine hv ⟨hz.1.1 v, ?_⟩
      show Φ ((extChartAt (𝓡 3) (c v)).symm (z v)) ∈ (extChartAt (𝓡 3) (c' v)).source
      rw [extChartAt_source]
      exact hσ (c' v) (subset_tsupport _ hne)
    refine mul_eq_zero_of_left ?_ _
    exact Finset.prod_eq_zero (Finset.mem_univ v) h0
  have hg : ∀ c c', IntegrableOn (g c c') (configurationChartDomain c) := fun c c' =>
    (hint c).bdd_mul (c := 1)
      ((continuousOn_finsetProd _ fun v _ => ((σ (c' v)).contMDiff.continuous.comp
        Φ.continuous).comp_continuousOn
          ((continuousOn_point c v).mono fun z hz => hz.1)).aestronglyMeasurable
        (isOpen_configurationChartDomain c).measurableSet)
      (Eventually.of_forall fun z =>
        abs_prod_weight_le σ c' fun v => Φ ((extChartAt (𝓡 3) (c v)).symm (z v)))
  have hchange : ∀ c c', ∀ y ∈ mapOverlap Φ c c', g' c c' y =
      |(mapChangeDeriv Φ c c' y).det| • g c c' (mapChange Φ c c' y) := fun c c' y hy =>
    weightedIntegrand_map Φ hΦ hF hFF (fun a b => ρ a b) (fun a b => σ a b) hy
  have hderiv : ∀ (c : Fin m → M) (c' : Fin m → N), ∀ y ∈ mapOverlap Φ c c',
      HasFDerivWithinAt (mapChange Φ c c') (mapChangeDeriv Φ c c' y) (mapOverlap Φ c c') y :=
    fun c c' y hy => (hasFDerivAt_mapChange Φ hy.2).hasFDerivWithinAt
  have hg' : ∀ c c', IntegrableOn (g' c c') (configurationChartDomain c') := by
    intro c c'
    have h1 : IntegrableOn (g c c') (mapChange Φ c c' '' mapOverlap Φ c c') := by
      rw [image_mapChange]
      exact (hg c c').mono_set inter_subset_left
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (isOpen_mapOverlap Φ c c').measurableSet (hderiv c c') (injOn_mapChange Φ c c')] at h1
    have h2 : IntegrableOn (g' c c') (configurationChartDomain c' \ mapOverlap Φ c c') :=
      integrableOn_zero.congr_fun (fun y hy => (hzero' c c' y hy).symm)
        ((isOpen_configurationChartDomain c').measurableSet.diff
          (isOpen_mapOverlap Φ c c').measurableSet)
    refine ((h1.congr_fun (fun y hy => (hchange c c' y hy).symm)
      (isOpen_mapOverlap Φ c c').measurableSet).union h2).mono_set fun y hy => ?_
    exact or_iff_not_imp_left.2 fun hn => ⟨hy, hn⟩
  have hpair : ∀ c c', ∫ y in configurationChartDomain c', g' c c' y =
      ∫ z in configurationChartDomain c, g c c' z := by
    intro c c'
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (isOpen_configurationChartDomain c').measurableSet
          (show mapOverlap Φ c c' ⊆ _ from inter_subset_left) (hzero' c c'),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (isOpen_configurationChartDomain c).measurableSet
          (show mapOverlap Φ.symm c' c ⊆ _ from inter_subset_left) (hzero c c'),
      show mapOverlap Φ.symm c' c = mapChange Φ c c' '' mapOverlap Φ c c' from
        (image_mapChange Φ c c').symm,
      integral_image_eq_integral_abs_det_fderiv_smul volume
        (isOpen_mapOverlap Φ c c').measurableSet (hderiv c c') (injOn_mapChange Φ c c')]
    exact setIntegral_congr_fun (isOpen_mapOverlap Φ c c').measurableSet (hchange c c')
  have hsplit : ∀ c', weightedIntegrand o' F' (fun a b => σ a b) c' =
      fun y => ∑ c ∈ Fintype.piFinset (fun _ : Fin m => T), g' c c' y := fun c' => funext fun y => by
    simp only [g', ← Finset.sum_mul, hT1, one_mul]
  refine ⟨fun c' => ?_, ?_⟩
  · rw [hsplit c']
    exact integrable_finsetSum _ fun c _ => hg' c c'
  · have hinner : ∀ c', ∫ y in configurationChartDomain c',
        weightedIntegrand o' F' (fun a b => σ a b) c' y =
          ∑ c ∈ Fintype.piFinset (fun _ : Fin m => T),
            ∫ z in configurationChartDomain c, g c c' z := by
      intro c'
      rw [hsplit c', integral_finsetSum _ fun c _ => hg' c c']
      exact Finset.sum_congr rfl fun c _ => hpair c c'
    rw [finsum_integral_eq_sum o' F' σ hS, Finset.sum_congr rfl fun c' _ => hinner c',
      Finset.sum_comm, ← hsum, finsum_integral_eq_sum o F ρ hT]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← integral_finsetSum _ fun c' _ => hg c c']
    simp only [g, ← Finset.sum_mul, hS1, one_mul]

/-- **The configuration space integral of a graph is unchanged by an orientation-preserving
diffeomorphism.** -/
theorem isConfigurationIntegral_formImage (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o' Φ)
    {D : Diagram (Fin m) Empty}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {s : ℝ}
    (h : D.IsConfigurationIntegral o η s) :
    D.IsConfigurationIntegral o' (formImage Φ η) s := by
  obtain ⟨⟨e, r, τ, hη⟩, hloop, h⟩ := h
  exact ⟨⟨_, _, _, hη.image Φ hΦ⟩, hloop, isIntegralOverConfigurations_map Φ hΦ
    (Diagram.isLinearTopForm_configurationDensity D η)
    (configurationDensity_formImage Φ D η) h⟩

/-- **The series of configuration space integrals is unchanged by an orientation-preserving
diffeomorphism.** -/
theorem isConfigurationSeries_formImage (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o' Φ)
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {Z : Space.Completed ℝ} (h : Space.IsConfigurationSeries o η Z) :
    Space.IsConfigurationSeries o' (formImage Φ η) Z := fun d => by
  obtain ⟨I, hI, hc⟩ := h d
  exact ⟨I, fun D hD => isConfigurationIntegral_formImage Φ hΦ (hI D hD), hc⟩

end Manifold

end
