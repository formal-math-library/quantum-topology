/-
Integrals of forms of top degree over products of measurable sets of points.
-/
import Canon.Lemmas.Jacobi.Vacuum.IntegralMul
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.KKT.Universality.RegionMap

/-!
# Integrals over products of measurable sets

The integral of a form of top degree on configurations over the configurations whose points lie
in given measurable sets is a sum over products of charts.  It is additive in the sets, does not
depend on the partition of unity, and is transported by partial diffeomorphisms of the factors.

## Main results

* `Jacobi.Diagram.regionSum_univ`, `Jacobi.Diagram.regionSum_iUnion`;
* `Jacobi.Diagram.regionSum_transport`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Diagram

/-- The model space of a three-manifold. -/
private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace 𝔼 M] [IsManifold (𝓡 3) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace 𝔼 M'] [IsManifold (𝓡 3) ∞ M']

/-- The coordinates in the chart at `c` of the points of a set. -/
def chartPiece (c : M) (A : Set M) : Set 𝔼 :=
  (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' A

/-- The coordinates in the charts at `c` of the families of points in the sets `A`. -/
def regionBox (c : Fin m → M) (A : Fin m → Set M) : Set (Fin m → 𝔼) :=
  univ.pi fun v => chartPiece (c v) (A v)

/-- The point with the given coordinates. -/
def chartPoint (c : Fin m → M) (y : Fin m → 𝔼) : Fin m → M :=
  fun v => (extChartAt (𝓡 3) (c v)).symm (y v)

omit [IsManifold (𝓡 3) ∞ M] in
theorem regionBox_mono (c : Fin m → M) {A B : Fin m → Set M} (h : ∀ v, A v ⊆ B v) :
    regionBox c A ⊆ regionBox c B :=
  Set.pi_mono fun v _ => inter_subset_inter_right _ (preimage_mono (h v))

omit [IsManifold (𝓡 3) ∞ M] in
theorem measurableSet_chartPiece [MeasurableSpace M] [BorelSpace M] (c : M) {A : Set M}
    (hA : MeasurableSet A) : MeasurableSet (chartPiece c A) := by
  set P := extChartAt (𝓡 3) c
  have hP : MeasurableSet P.target := (isOpen_extChartAt_target (I := 𝓡 3) c).measurableSet
  have hs : Measurable (fun z : P.target => P.symm z) :=
    (continuousOn_extChartAt_symm (I := 𝓡 3) c).domRestrict.measurable
  have h : chartPiece c A = Subtype.val '' ((fun z : P.target => P.symm z) ⁻¹' A) := by
    ext z
    constructor
    · exact fun hz => ⟨⟨z, hz.1⟩, hz.2, rfl⟩
    · rintro ⟨⟨w, hw⟩, hA, rfl⟩
      exact ⟨hw, hA⟩
  rw [h]
  exact (MeasurableEmbedding.subtype_coe hP).measurableSet_image.2 (hs hA)

omit [IsManifold (𝓡 3) ∞ M] in
theorem measurableSet_regionBox [MeasurableSpace M] [BorelSpace M] (c : Fin m → M)
    {A : Fin m → Set M} (hA : ∀ v, MeasurableSet (A v)) : MeasurableSet (regionBox c A) :=
  MeasurableSet.univ_pi fun v => measurableSet_chartPiece (c v) (hA v)

omit [IsManifold (𝓡 3) ∞ M] in
theorem isOpen_regionBox (c : Fin m → M) {U : Fin m → Set M} (hU : ∀ v, IsOpen (U v)) :
    IsOpen (regionBox c U) :=
  isOpen_set_pi finite_univ fun v _ =>
    (continuousOn_extChartAt_symm (I := 𝓡 3) (c v)).isOpen_inter_preimage
      (isOpen_extChartAt_target _) (hU v)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Almost all coordinates are those of distinct points. -/
theorem ae_injective_chartPoint (c : Fin m → M) :
    ∀ᵐ y : Fin m → 𝔼,
      (∀ v, y v ∈ (extChartAt (𝓡 3) (c v)).target) → Injective (chartPoint c y) := by
  refine ae_iff.2 (measure_mono_null (t := ⋃ p : {p : Fin m × Fin m // p.1 ≠ p.2},
    {y : Fin m → 𝔼 | y p.1.1 ∈ (extChartAt (𝓡 3) (c p.1.1)).target ∧
      y p.1.2 ∈ (extChartAt (𝓡 3) (c p.1.2)).target ∧
      (extChartAt (𝓡 3) (c p.1.1)).symm (y p.1.1) =
        (extChartAt (𝓡 3) (c p.1.2)).symm (y p.1.2)}) ?_
    (measure_iUnion_null fun p => Vacuum.volume_collision_eq_zero c p.2))
  intro y hy
  simp only [mem_ofPred_eq, Classical.not_imp, Injective, not_forall] at hy
  obtain ⟨hy, v, w, hvw, hne⟩ := hy
  exact mem_iUnion.2 ⟨⟨(v, w), hne⟩, hy v, hy w, hvw⟩

omit [IsManifold (𝓡 3) ∞ M] in
theorem configurationChartDomain_ae_eq_regionBox (c : Fin m → M) :
    configurationChartDomain c =ᵐ[volume] regionBox c (fun _ => univ) := by
  filter_upwards [ae_injective_chartPoint c] with y hy
  exact propext ⟨fun h v _ => ⟨h.1 v, trivial⟩,
    fun h => ⟨fun v => (h v trivial).1, hy fun v => (h v trivial).1⟩⟩

variable [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M']

/-- The indices of a partition of unity whose functions do not vanish identically. -/
def activeIndices (ρ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ) : Finset M :=
  ρ.locallyFinite.finite_nonempty_of_compact.toFinset

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem eq_zero_of_notMem_activeIndices {ρ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ} {c : M}
    (hc : c ∉ activeIndices ρ) (x : M) : ρ c x = 0 := by
  by_contra h
  exact hc (Set.Finite.mem_toFinset _ |>.2 ⟨x, h⟩)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem sum_activeIndices (ρ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ) (x : M) :
    ∑ c ∈ activeIndices ρ, ρ c x = 1 := by
  rw [← ρ.sum_eq_one (mem_univ x)]
  refine (finsum_eq_sum_of_support_subset _ fun c hc => ?_).symm
  by_contra h
  exact hc (eq_zero_of_notMem_activeIndices h x)

variable (o : Manifold.Orientation (𝓡 3) M)
  (F : (Fin m → M) → (Fin m × Fin 3 → 𝔼) → ℝ)
  (ρ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ)

/-- The integral of the form `F` of top degree over the configurations whose point at each
vertex `v` lies in `A v`, as a sum over products of charts. -/
def regionSum (A : Fin m → Set M) : ℝ :=
  ∑ᶠ c : Fin m → M, ∫ y in regionBox c A, weightedIntegrand o F (fun a b => ρ a b) c y

/-- The coefficients of the form in products of charts are integrable. -/
def IsIntegrableTop : Prop :=
  ∀ c : Fin m → M, IntegrableOn (weightedIntegrand o F (fun a b => ρ a b) c)
    (configurationChartDomain c)

variable {o F ρ}

omit [T2Space M] [CompactSpace M] in
theorem IsIntegrableTop.integrableOn (h : IsIntegrableTop o F ρ) (c : Fin m → M)
    (A : Fin m → Set M) :
    IntegrableOn (weightedIntegrand o F (fun a b => ρ a b) c) (regionBox c A) :=
  ((h c).congr_set_ae (configurationChartDomain_ae_eq_regionBox c).symm).mono_set
    (regionBox_mono c fun _ => subset_univ _)

omit [T2Space M] in
theorem regionSum_eq_sum (A : Fin m → Set M) :
    regionSum o F ρ A = ∑ c ∈ Fintype.piFinset (fun _ => activeIndices ρ),
      ∫ y in regionBox c A, weightedIntegrand o F (fun a b => ρ a b) c y := by
  refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
  by_contra h
  obtain ⟨v, hv⟩ : ∃ v, c v ∉ activeIndices ρ := by
    simpa [Fintype.mem_piFinset] using h
  refine hc (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_))
  change weightedIntegrand o F (fun a b => ρ a b) c y = 0
  rw [weightedIntegrand, Finset.prod_eq_zero (Finset.mem_univ v)
    (eq_zero_of_notMem_activeIndices hv _), zero_mul, zero_mul]

/-- The integral over all configurations is the configuration space integral. -/
theorem regionSum_univ {r : ℝ} (h : IsIntegralOverConfigurations o F r)
    (hρ : ρ.IsSubordinate fun c => (chartAt 𝔼 c).source) :
    regionSum o F ρ (fun _ => univ) = r := by
  rw [← (h ρ hρ).2]
  exact finsum_congr fun c =>
    setIntegral_congr_set (configurationChartDomain_ae_eq_regionBox c).symm

theorem isIntegrableTop_of_isIntegral {r : ℝ}
    (h : IsIntegralOverConfigurations o F r)
    (hρ : ρ.IsSubordinate fun c => (chartAt 𝔼 c).source) : IsIntegrableTop o F ρ :=
  (h ρ hρ).1

omit [T2Space M] in
/-- The integral is additive in the sets. -/
theorem regionSum_iUnion [MeasurableSpace M] [BorelSpace M] (h : IsIntegrableTop o F ρ)
    {J : Type*} [Fintype J] {P : Fin m → J → Set M} (hP : ∀ v j, MeasurableSet (P v j))
    (hd : ∀ v, Pairwise (Disjoint on P v)) :
    regionSum o F ρ (fun v => ⋃ j, P v j) =
      ∑ f : Fin m → J, regionSum o F ρ fun v => P v (f v) := by
  simp only [regionSum_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hU : regionBox c (fun v => ⋃ j, P v j) =
      ⋃ f : Fin m → J, regionBox c fun v => P v (f v) := by
    simp only [regionBox, chartPiece, preimage_iUnion, inter_iUnion]
    exact (Set.iUnion_univ_pi _).symm
  rw [hU]
  refine integral_iUnion_fintype (fun f => measurableSet_regionBox c fun v => hP v _) ?_
    fun f => h.integrableOn c _
  intro f g hfg
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ g v := Function.ne_iff.1 hfg
  exact Set.disjoint_univ_pi.2 ⟨v, ((hd v hv).preimage _).inter_left' _ |>.inter_right' _⟩

omit [T2Space M] [CompactSpace M] in
/-- The integral depends only on the form at the distinct points of the sets. -/
theorem regionSum_congr [MeasurableSpace M] [BorelSpace M]
    {G : (Fin m → M) → (Fin m × Fin 3 → 𝔼) → ℝ} {A : Fin m → Set M}
    (hA : ∀ v, MeasurableSet (A v))
    (h : ∀ x u, (∀ v, x v ∈ A v) → Injective x → F x u = G x u) :
    regionSum o F ρ A = regionSum o G ρ A := by
  refine finsum_congr fun c => setIntegral_congr_ae (measurableSet_regionBox c hA) ?_
  filter_upwards [ae_injective_chartPoint c] with y hy hA
  exact congrArg _ (h _ _ (fun v => (hA v trivial).2) (hy fun v => (hA v trivial).1))

omit [T2Space M] [CompactSpace M] in
/-- A set which is null in all charts may be left out of the sets. -/
theorem regionSum_sdiff_null {A : Fin m → Set M} {N : Set M}
    (hN : ∀ c, volume (chartPiece c N) = 0) :
    regionSum o F ρ (fun v => A v \ N) = regionSum o F ρ A := by
  refine finsum_congr fun c => setIntegral_congr_set ?_
  have h : ∀ᵐ y : Fin m → 𝔼, ∀ v, y v ∉ chartPiece (c v) N := ae_all_iff.2 fun v =>
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin m => (volume : Measure 𝔼)) v).ae
      (measure_eq_zero_iff_ae_notMem.1 (hN (c v)))
  filter_upwards [h] with y hy
  refine propext ⟨fun h v _ => ⟨(h v trivial).1, (h v trivial).2.1⟩, fun h v _ => ?_⟩
  exact ⟨(h v trivial).1, (h v trivial).2, fun e => hy v ⟨(h v trivial).1, e⟩⟩

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A countable union of null sets is null in all charts. -/
theorem volume_chartPiece_iUnion_eq_zero {ι : Sort*} [Countable ι] {N : ι → Set M}
    (hN : ∀ i c, volume (chartPiece c (N i)) = 0) (c : M) :
    volume (chartPiece c (⋃ i, N i)) = 0 := by
  rw [chartPiece, preimage_iUnion, inter_iUnion]
  exact measure_iUnion_null fun i => hN i c

omit [T2Space M] [CompactSpace M] in
/-- A smooth curve is null in all charts. -/
theorem volume_chartPiece_range_eq_zero {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) (c : M) :
    volume (chartPiece c (range γ)) = 0 := by
  set P := extChartAt (𝓡 3) c
  set L : Submodule ℝ 𝔼 := LinearMap.ker (EuclideanSpace.proj (1 : Fin 3) : 𝔼 →L[ℝ] ℝ).toLinearMap
  set s : Set 𝔼 := {y | y ∈ L ∧ γ (y 0) ∈ P.source} with hs
  have hL : L ≠ ⊤ := fun h => by
    have h1 : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ L := h ▸ Submodule.mem_top
    simp [L] at h1
  have hsub : chartPiece c (range γ) ⊆ (fun y : 𝔼 => P (γ (y 0))) '' s := by
    rintro z ⟨hz, t, ht⟩
    refine ⟨EuclideanSpace.single (0 : Fin 3) t, ⟨by simp [L], ?_⟩, ?_⟩
    · show γ (EuclideanSpace.single (0 : Fin 3) t 0) ∈ P.source
      rw [show EuclideanSpace.single (0 : Fin 3) t 0 = t by simp, ht]
      exact P.map_target hz
    · show P (γ (EuclideanSpace.single (0 : Fin 3) t 0)) = z
      rw [show EuclideanSpace.single (0 : Fin 3) t 0 = t by simp, ht]
      exact P.right_inv hz
  refine measure_mono_null hsub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume (fun y hy => ?_) (measure_mono_null (fun y hy => hy.1)
      (Measure.addHaar_submodule volume L hL)))
  have h1 : ContMDiffAt 𝓘(ℝ, 𝔼) (𝓡 3) ∞ (fun y : 𝔼 => γ (y 0)) y :=
    (hγ _).comp y (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contMDiff.contMDiffAt
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, 𝔼) ∞ P (γ (y 0)) :=
    (contMDiffOn_extChartAt (I := 𝓡 3) (x := c)).contMDiffAt
      ((chartAt 𝔼 c).open_source.mem_nhds (by simpa [P] using hy.2))
  exact ((h2.comp y h1).mdifferentiableAt (by simp)).differentiableAt.differentiableWithinAt

omit [T2Space M] [T2Space M'] [IsManifold (𝓡 3) ∞ M'] in
/-- Weights which add up to one on the sets split the integral. -/
theorem regionSum_eq_sum_sum [MeasurableSpace M] [BorelSpace M] (h : IsIntegrableTop o F ρ)
    {ρ' : SmoothPartitionOfUnity M' (𝓡 3) M' Set.univ}
    (hρ' : ρ'.IsSubordinate fun c => (chartAt 𝔼 c).source)
    (Φ : Fin m → PartialDiffeomorph (𝓡 3) (𝓡 3) M M' ∞) {A : Fin m → Set M}
    (hA : ∀ v, MeasurableSet (A v)) (hAs : ∀ v, A v ⊆ (Φ v).source) :
    regionSum o F ρ A = ∑ c ∈ Fintype.piFinset (fun _ => activeIndices ρ),
      ∑ c' ∈ Fintype.piFinset (fun _ => activeIndices ρ'),
        ∫ y in regionBox c (fun v => A v ∩
            ((Φ v).source ∩ Φ v ⁻¹' (extChartAt (𝓡 3) (c' v)).source)),
          weightedIntegrand o F (fun a b => ρ a b) c y *
            ∏ v, ρ' (c' v) (Φ v (chartPoint c y v)) := by
  rw [regionSum_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcont : ∀ c' : Fin m → M',
      ContinuousOn (fun y => ∏ v, ρ' (c' v) (Φ v (chartPoint c y v)))
        (regionBox c fun v => (Φ v).source) := fun c' => by
    refine continuousOn_finsetProd _ fun v _ => ?_
    have h1 : ContinuousOn (fun y => chartPoint c y v) (regionBox c fun v => (Φ v).source) :=
      (continuousOn_extChartAt_symm (I := 𝓡 3) (c v)).comp (continuous_apply v).continuousOn
        fun y hy => (hy v trivial).1
    exact (ρ' (c' v)).2.continuous.comp_continuousOn
      ((Φ v).contMDiffOn.continuousOn.comp h1 fun y hy => (hy v trivial).2)
  have hint : ∀ c' : Fin m → M', IntegrableOn (fun y =>
      weightedIntegrand o F (fun a b => ρ a b) c y * ∏ v, ρ' (c' v) (Φ v (chartPoint c y v)))
        (regionBox c A) := fun c' => by
    refine (h.integrableOn c A).mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((hcont c').aestronglyMeasurable
        (isOpen_regionBox c fun v => (Φ v).open_source).measurableSet).mono_set
          (regionBox_mono c hAs)
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_one (fun v _ => abs_nonneg _) fun v _ => ?_
      rw [abs_of_nonneg (ρ'.nonneg _ _)]
      exact ρ'.le_one _ _
  calc ∫ y in regionBox c A, weightedIntegrand o F (fun a b => ρ a b) c y
      = ∫ y in regionBox c A, ∑ c' ∈ Fintype.piFinset (fun _ => activeIndices ρ'),
          weightedIntegrand o F (fun a b => ρ a b) c y *
            ∏ v, ρ' (c' v) (Φ v (chartPoint c y v)) := by
        refine setIntegral_congr_fun (measurableSet_regionBox c hA) fun y _ => ?_
        rw [← Finset.mul_sum,
          ← Finset.prod_univ_sum (fun _ => activeIndices ρ')
            (fun v a => ρ' a (Φ v (chartPoint c y v)))]
        simp [sum_activeIndices]
    _ = ∑ c' ∈ Fintype.piFinset (fun _ => activeIndices ρ'), ∫ y in regionBox c A,
          weightedIntegrand o F (fun a b => ρ a b) c y *
            ∏ v, ρ' (c' v) (Φ v (chartPoint c y v)) :=
        integral_finsetSum _ fun c' _ => hint c'
    _ = _ := by
        refine Finset.sum_congr rfl fun c' _ => ?_
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_regionBox c hA)
          (regionBox_mono c fun v => inter_subset_left) fun y hy => ?_
        obtain ⟨hy, hy'⟩ := hy
        simp only [regionBox, mem_univ_pi, not_forall] at hy'
        obtain ⟨v, hv⟩ := hy'
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v) ?_)
        by_contra hne
        refine hv ⟨(hy v trivial).1, (hy v trivial).2, hAs v (hy v trivial).2, ?_⟩
        change Φ v (chartPoint c y v) ∈ (extChartAt (𝓡 3) (c' v)).source
        rw [extChartAt_source]
        exact hρ' _ (subset_tsupport _ hne)

omit [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M'] [IsManifold (𝓡 3) ∞ M]
  [IsManifold (𝓡 3) ∞ M'] in
/-- A partial diffeomorphism carries a piece in one chart to one in another. -/
theorem image_chartPiece (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M M' ∞) (c : M) (c' : M')
    {A : Set M} (hAs : A ⊆ Φ.source) :
    (extChartAt (𝓡 3) c' ∘ (Φ ∘ (extChartAt (𝓡 3) c).symm)) ''
        chartPiece c (A ∩ (Φ.source ∩ Φ ⁻¹' (extChartAt (𝓡 3) c').source)) =
      chartPiece c' (Φ '' A ∩ (Φ.symm.source ∩ Φ.symm ⁻¹' (extChartAt (𝓡 3) c).source)) := by
  set P := extChartAt (𝓡 3) c
  set Q := extChartAt (𝓡 3) c'
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hA, hs, hQ⟩, rfl⟩
    refine ⟨Q.map_source hQ, ?_⟩
    simp only [mem_preimage, Function.comp_apply, mem_inter_iff]
    rw [Q.left_inv hQ]
    refine ⟨⟨_, hA, rfl⟩, Φ.map_source hs, ?_⟩
    change Φ.invFun (Φ (P.symm z)) ∈ P.source
    rw [show Φ.invFun (Φ (P.symm z)) = P.symm z from Φ.left_inv hs]
    exact P.map_target hz
  · rintro ⟨hw, ⟨x, hx, hxw⟩, _, hP⟩
    have hs := hAs hx
    have h1 : Φ.invFun (Q.symm w) = x := by
      rw [← hxw]; exact Φ.left_inv hs
    change Φ.invFun (Q.symm w) ∈ P.source at hP
    rw [h1] at hP
    refine ⟨P x, ⟨P.map_source hP, ?_⟩, ?_⟩
    · simp only [mem_preimage, mem_inter_iff]
      rw [P.left_inv hP]
      refine ⟨hx, hs, ?_⟩
      rw [hxw]
      exact Q.map_target hw
    · simp only [Function.comp_apply]
      rw [P.left_inv hP, hxw, Q.right_inv hw]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] [T2Space M'] [CompactSpace M']
  [IsManifold (𝓡 3) ∞ M'] in
/-- A partial diffeomorphism maps measurable sets of its source to measurable sets. -/
theorem measurableSet_image [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M']
    [BorelSpace M'] (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M M' ∞) {A : Set M}
    (hA : MeasurableSet A) (hAs : A ⊆ Φ.source) : MeasurableSet (Φ '' A) := by
  have hm : Measurable (fun w : Φ.target => Φ.symm w) :=
    Φ.symm.contMDiffOn.continuousOn.domRestrict.measurable
  have h : Φ '' A = Subtype.val '' ((fun w : Φ.target => Φ.symm w) ⁻¹' A) := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨Φ x, Φ.map_source (hAs hx)⟩, ?_, rfl⟩
      change Φ.invFun (Φ x) ∈ A
      rwa [show Φ.invFun (Φ x) = x from Φ.left_inv (hAs hx)]
    · rintro ⟨⟨w, hw⟩, hA, rfl⟩
      exact ⟨Φ.invFun w, hA, Φ.right_inv hw⟩
  rw [h]
  exact (MeasurableEmbedding.subtype_coe Φ.open_target.measurableSet).measurableSet_image.2 (hm hA)

omit [T2Space M] [T2Space M'] in
/-- Orientation-preserving partial diffeomorphisms of the factors, defined near the sets, which
carry one form to another at the distinct points of the sets, carry the integral over the sets to
the integral over their images, for any partitions of unity. -/
theorem regionSum_transport [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M']
    [BorelSpace M'] {o' : Manifold.Orientation (𝓡 3) M'}
    {F' : (Fin m → M') → (Fin m × Fin 3 → 𝔼) → ℝ} (hF' : IsLinearTopForm F')
    {ρ' : SmoothPartitionOfUnity M' (𝓡 3) M' Set.univ}
    (hρ : ρ.IsSubordinate fun c => (chartAt 𝔼 c).source)
    (hρ' : ρ'.IsSubordinate fun c => (chartAt 𝔼 c).source)
    (h : IsIntegrableTop o F ρ) (h' : IsIntegrableTop o' F' ρ')
    (Φ : Fin m → PartialDiffeomorph (𝓡 3) (𝓡 3) M M' ∞) {A : Fin m → Set M}
    (hA : ∀ v, MeasurableSet (A v)) (hAs : ∀ v, A v ⊆ (Φ v).source)
    (ho : ∀ v, ∀ x ∈ (Φ v).source, o.PreservesAt o' (Φ v) x)
    (hFF : ∀ x : Fin m → M, (∀ v, x v ∈ A v) → Injective x → ∀ u : Fin m × Fin 3 → 𝔼,
      F' (fun v => Φ v (x v))
        (fun a => mfderiv (𝓡 3) (𝓡 3) (Φ a.1) (x a.1) (u a)) = F x u) :
    regionSum o' F' ρ' (fun v => Φ v '' A v) = regionSum o F ρ A := by
  rw [regionSum_eq_sum_sum h' hρ (fun v => (Φ v).symm)
      (fun v => measurableSet_image (Φ v) (hA v) (hAs v))
      (fun v => image_subset_iff.2 fun x hx => (Φ v).map_source (hAs v hx)),
    regionSum_eq_sum_sum h hρ' Φ hA hAs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  let g : (Fin m → 𝔼) → Fin m → 𝔼 :=
    Pi.map fun v => extChartAt (𝓡 3) (c' v) ∘ (Φ v ∘ (extChartAt (𝓡 3) (c v)).symm)
  set B : Set (Fin m → 𝔼) := regionBox c fun v =>
    A v ∩ ((Φ v).source ∩ Φ v ⁻¹' (extChartAt (𝓡 3) (c' v)).source)
  have hB : MeasurableSet B := by
    refine measurableSet_regionBox c fun v => (hA v).inter ?_
    exact ((Φ v).contMDiffOn.continuousOn.isOpen_inter_preimage (Φ v).open_source
      (isOpen_extChartAt_source _)).measurableSet
  let g' : (Fin m → 𝔼) → (Fin m → 𝔼) →L[ℝ] Fin m → 𝔼 := fun y => ContinuousLinearMap.pi fun v =>
    (transferDeriv (Φ v) (c v) (c' v) (chartPoint c y v)).comp (ContinuousLinearMap.proj v)
  have hg : ∀ y ∈ B, HasFDerivWithinAt g (g' y) B y := fun y hy =>
    (hasFDerivAt_pi.2 fun v => (hasFDerivAt_transfer (Φ v) (hy v trivial).1 (hy v trivial).2.2.1
      (hy v trivial).2.2.2).comp y (hasFDerivAt_apply v y)).hasFDerivWithinAt
  have hinj : InjOn g B := by
    intro y hy z hz hyz
    funext v
    obtain ⟨hy1, -, hy2, hy3⟩ := hy v trivial
    obtain ⟨hz1, -, hz2, hz3⟩ := hz v trivial
    have h1 := (extChartAt (𝓡 3) (c' v)).injOn hy3 hz3 (congrFun hyz v)
    exact (extChartAt (𝓡 3) (c v)).symm.injOn hy1 hz1 ((Φ v).injOn hy2 hz2 h1)
  have himg : g '' B = regionBox c' fun v => Φ v '' A v ∩
      ((Φ v).symm.source ∩ (Φ v).symm ⁻¹' (extChartAt (𝓡 3) (c v)).source) := by
    simp only [g, B, regionBox, Set.piMap_image_univ_pi]
    exact congrArg (Set.pi univ) (funext fun v => image_chartPiece (Φ v) (c v) (c' v) (hAs v))
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hB hg hinj]
  refine setIntegral_congr_ae hB ?_
  filter_upwards [ae_injective_chartPoint c] with y hy hyB
  have hpt : ∀ v, (extChartAt (𝓡 3) (c' v)).symm (g y v) = Φ v (chartPoint c y v) := fun v =>
    (extChartAt (𝓡 3) (c' v)).left_inv (hyB v trivial).2.2.2
  have hpt' : ∀ v, (Φ v).symm (chartPoint c' (g y) v) = chartPoint c y v := fun v => by
    change (Φ v).invFun ((extChartAt (𝓡 3) (c' v)).symm (g y v)) = _
    rw [hpt]
    exact (Φ v).left_inv (hyB v trivial).2.2.1
  have key := transfer_integrand (o := o) (o' := o') (f := fun v => (Φ v : M → M')) hF'
    (c := c) (c' := c') (x := chartPoint c y)
    (fun v => (extChartAt (𝓡 3) (c v)).map_target (hyB v trivial).1)
    (fun v => (hyB v trivial).2.2.2) (fun v => ho v _ (hyB v trivial).2.2.1)
    (hFF _ (fun v => (hyB v trivial).2.1) (hy fun v => (hyB v trivial).1))
  simp only [smul_eq_mul, weightedIntegrand, hpt, hpt', g', ContinuousLinearMap.det_pi]
  unfold chartPoint at key ⊢
  linear_combination ((∏ v, ρ (c v) ((extChartAt (𝓡 3) (c v)).symm (y v))) *
    ∏ v, ρ' (c' v) (Φ v ((extChartAt (𝓡 3) (c v)).symm (y v)))) * key

end Jacobi.Diagram
