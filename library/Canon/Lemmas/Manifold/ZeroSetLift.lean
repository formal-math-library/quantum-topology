/-
Immersions into the zero set of a submersion lift locally to each other.
-/
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Immersions into the zero set of a submersion

Two immersions into the regular zero set of a smooth map, from manifolds of the dimension of the
zero set, differ near a common value by a diffeomorphism.

## Main results

* `Manifold.exists_openPartialHomeomorph_of_bijective_mfderiv`: the inverse function theorem for a
  map from a manifold without boundary to a vector space.
* `Manifold.exists_lift_of_injective_mfderiv`: the diffeomorphism.
-/

open Function Module Set
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Inverse function theorem.** A smooth map from a manifold without boundary to a vector space
the derivative of which is bijective at one point is a diffeomorphism near this point. -/
theorem exists_openPartialHomeomorph_of_bijective_mfderiv [CompleteSpace E] [CompleteSpace F]
    {f : M → F} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f U) {p : M} (hp : p ∈ U)
    (hb : Bijective (mfderiv I 𝓘(ℝ, F) f p)) :
    ∃ e : OpenPartialHomeomorph M F, p ∈ e.source ∧ e.source ⊆ U ∧ EqOn e f e.source ∧
      ContMDiffOn I 𝓘(ℝ, F) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, F) I ∞ e.symm e.target := by
  let φ : OpenPartialHomeomorph M E := (chartAt H p).transHomeomorph I.toHomeomorph
  have hφ : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := contMDiffOn_extChartAt
  have hφ' : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm φ.target :=
    (contMDiffOn_extChartAt_symm p).mono fun y hy => by
      rw [extChartAt_target, I.range_eq_univ, inter_univ]
      exact hy
  have hpφ : p ∈ φ.source := mem_chart_source H p
  have hG : ContDiffOn ℝ ∞ (f ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp (hφ'.mono inter_subset_left) inter_subset_right)
  let A : E →L[ℝ] F := mfderiv I 𝓘(ℝ, F) f p
  have hA : HasFDerivAt (f ∘ φ.symm) A (φ p) := by
    have h : HasFDerivWithinAt (f ∘ φ.symm) A (range I) (φ p) :=
      ((hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rwa [I.range_eq_univ, hasFDerivWithinAt_univ] at h
  obtain ⟨Γ, h1, h2, h3, h4, h5⟩ := exists_openPartialHomeomorph_contDiffOn
    (φ.symm.isOpen_inter_preimage hU) (a := φ p)
    ⟨φ.map_source hpφ, by rwa [mem_preimage, φ.left_inv hpφ]⟩ hG
    (A := .ofBijective A (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)) hA
  refine ⟨φ.trans Γ, ⟨hpφ, h1⟩, fun y hy => ?_, fun y hy => ?_,
    h4.contMDiffOn.comp (hφ.mono inter_subset_left) inter_subset_right,
    hφ'.comp (h5.contMDiffOn.mono inter_subset_left) inter_subset_right⟩
  · exact φ.left_inv hy.1 ▸ (h2 hy.2).2
  · exact (h3 _).trans (congrArg f (φ.left_inv hy.1))

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The derivative of a map into a zero set. -/
private theorem apply_mfderiv_eq_zero {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {G : F → Q} {G' : F →L[ℝ] Q} {c : M → F} {p : M} (hG : HasFDerivAt G G' (c p))
    (hc : MDifferentiableAt I 𝓘(ℝ, F) c p) (h : ∀ᶠ y in 𝓝 p, G (c y) = 0) (v : TangentSpace I p) :
    G' (mfderiv I 𝓘(ℝ, F) c p v) = 0 :=
  congrArg (fun L : TangentSpace I p →L[ℝ] Q => L v)
    (hasMFDerivAt_unique (hG.hasMFDerivAt.comp p hc.hasMFDerivAt)
      ((hasMFDerivAt_const (0 : Q) p).congr_of_eventuallyEq h))

variable [FiniteDimensional ℝ E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [FiniteDimensional ℝ F] {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q]

/-- **Immersions into the zero set of a submersion.** Let the smooth maps `c` and `c'` go into the
zero set of `G`, which has the dimension of both manifolds. If they have a common value at which `G`
is regular, then they differ there by a diffeomorphism. -/
theorem exists_lift_of_injective_mfderiv {G : F → Q} {G' : F →L[ℝ] Q} {c : M → F} {c' : M' → F}
    {p : M} {p' : M'} (hG : HasStrictFDerivAt G G' (c p)) (hG' : Surjective G')
    (hE : finrank ℝ E + finrank ℝ Q = finrank ℝ F) (hE' : finrank ℝ E' = finrank ℝ E)
    {U : Set M} (hU : IsOpen U) (hc : ContMDiffOn I 𝓘(ℝ, F) ∞ c U) (hp : p ∈ U)
    (hi : Injective (mfderiv I 𝓘(ℝ, F) c p)) (hcG : ∀ y ∈ U, G (c y) = 0)
    {U' : Set M'} (hU' : IsOpen U') (hc' : ContMDiffOn I' 𝓘(ℝ, F) ∞ c' U') (hp' : p' ∈ U')
    (hi' : Injective (mfderiv I' 𝓘(ℝ, F) c' p')) (hcG' : ∀ y ∈ U', G (c' y) = 0)
    (hcc : c' p' = c p) :
    ∃ e : OpenPartialHomeomorph M' M, p' ∈ e.source ∧ e p' = p ∧ e.source ⊆ U' ∧ e.target ⊆ U ∧
      (∀ y ∈ e.source, c (e y) = c' y) ∧ ContMDiffOn I' I ∞ e e.source ∧
        ContMDiffOn I I' ∞ e.symm e.target := by
  let D : E →L[ℝ] F := mfderiv I 𝓘(ℝ, F) c p
  let D' : E' →L[ℝ] F := mfderiv I' 𝓘(ℝ, F) c' p'
  have hcp := (hc.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hcp' := (hc'.contMDiffAt (hU'.mem_nhds hp')).mdifferentiableAt (by simp)
  have hD : ∀ v, G' (D v) = 0 :=
    apply_mfderiv_eq_zero hG.hasFDerivAt hcp ((hU.eventually_mem hp).mono hcG)
  have hD' : ∀ v, G' (D' v) = 0 :=
    apply_mfderiv_eq_zero (hcc ▸ hG.hasFDerivAt) hcp' ((hU'.eventually_mem hp').mono hcG')
  have hr : D.range = G'.ker := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨v, rfl⟩; exact hD v) (by
      have h1 : finrank ℝ D.range = finrank ℝ E := LinearMap.finrank_range_of_inj hi
      have h2 := (G' : F →ₗ[ℝ] Q).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hG', finrank_top] at h2
      have h3 : finrank ℝ (G' : F →ₗ[ℝ] Q).ker = finrank ℝ G'.ker := rfl
      omega)
  obtain ⟨π₀, hπ₀⟩ := (D : E →ₗ[ℝ] F).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  let π : F →L[ℝ] E := π₀.toContinuousLinearMap
  have hπ : ∀ v, π (D v) = v := fun v => LinearMap.congr_fun hπ₀ v
  have hπG : ∀ v, π v = 0 → G' v = 0 → v = 0 := fun v h1 h2 => by
    obtain ⟨u, rfl⟩ : v ∈ D.range := hr ▸ h2
    exact (congrArg D ((hπ u).symm.trans h1)).trans D.map_zero
  -- near the common value a point of the zero set is determined by its image under `π`
  obtain ⟨K, hK, hKp, hKi⟩ : ∃ K, IsOpen K ∧ c p ∈ K ∧ InjOn (fun v => (π v, G v)) K := by
    let L : F ≃L[ℝ] E × Q := ((π.prod G').toLinearMap.linearEquivOfInjective
      ((injective_iff_map_eq_zero _).2 fun v hv => hπG v (congrArg Prod.fst hv)
        (congrArg Prod.snd hv)) (by rw [finrank_prod, hE])).toContinuousLinearEquiv
    have h : HasStrictFDerivAt (fun v => (π v, G v)) (L : F →L[ℝ] E × Q) (c p) :=
      π.hasStrictFDerivAt.prodMk hG
    exact ⟨_, (h.toOpenPartialHomeomorph _).open_source, h.mem_toOpenPartialHomeomorph_source,
      (h.toOpenPartialHomeomorph _).injOn⟩
  obtain ⟨e₁, h1, h2, h3, h4, h5⟩ := exists_openPartialHomeomorph_of_bijective_mfderiv
    (hc.continuousOn.isOpen_inter_preimage hU hK)
    (π.contMDiff.comp_contMDiffOn (hc.mono inter_subset_left)) ⟨hp, hKp⟩ (by
      have h : mfderiv I 𝓘(ℝ, E) (π ∘ c) p = π.comp D :=
        (π.hasMFDerivAt.comp p hcp.hasMFDerivAt).mfderiv
      rw [h]
      exact ⟨fun v w hvw => (hπ v).symm.trans (hvw.trans (hπ w)), fun v => ⟨v, hπ v⟩⟩)
  obtain ⟨e₂, k1, k2, k3, k4, k5⟩ := exists_openPartialHomeomorph_of_bijective_mfderiv
    (hc'.continuousOn.isOpen_inter_preimage hU' hK)
    (π.contMDiff.comp_contMDiffOn (hc'.mono inter_subset_left))
    ⟨hp', mem_preimage.2 (hcc ▸ hKp)⟩ (by
      have h : mfderiv I' 𝓘(ℝ, E) (π ∘ c') p' = π.comp D' :=
        (π.hasMFDerivAt.comp p' hcp'.hasMFDerivAt).mfderiv
      have hinj : Injective (π.comp D') := (injective_iff_map_eq_zero _).2 fun v hv =>
        (injective_iff_map_eq_zero D').1 hi' v (hπG _ hv (hD' v))
      rw [h]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hE').1 hinj⟩)
  have h12 : e₂ p' = e₁ p := (k3 k1).trans ((congrArg π hcc).trans (h3 h1).symm)
  refine ⟨e₂.trans e₁.symm, ⟨k1, mem_preimage.2 (h12.symm ▸ e₁.map_source h1 : e₂ p' ∈ e₁.target)⟩,
    (congrArg e₁.symm h12).trans (e₁.left_inv h1), fun y hy => (k2 hy.1).1,
    fun y hy => (h2 hy.1).1, fun y hy => ?_,
    h5.comp (k4.mono inter_subset_left) inter_subset_right,
    k5.comp (h4.mono inter_subset_left) inter_subset_right⟩
  have hy1 := e₁.map_target hy.2
  refine hKi (h2 hy1).2 (k2 hy.1).2
    (Prod.ext ?_ ((hcG _ (h2 hy1).1).trans (hcG' _ (k2 hy.1).1).symm))
  exact (h3 hy1).symm.trans ((e₁.right_inv hy.2).trans (k3 hy.1))

end Manifold
