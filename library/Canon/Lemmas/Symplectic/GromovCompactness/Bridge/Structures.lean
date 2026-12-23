/-
Tamed structures that converge smoothly form a family for compactness.
-/
import Canon.Geometry.Manifold.SmoothConvergence
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Target
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The family of a converging sequence of structures

A sequence of smooth almost complex structures that converges in `C^∞` is, with its limit, a
continuous family of constant paths indexed by the one-point compactification of `ℕ`, hence a
family for the compactness theory of holomorphic curves as soon as each member leaves no tangent
vector of the boundary set tangent.  For a Lagrangian submanifold this holds of tamed structures.

## Main definitions

* `Symplectic.GromovCompactness.structuresWithLimit J J'`: the family, indexed by `Option ℕ`.

## Main results

* `Symplectic.GromovCompactness.isStructureFamily_structuresWithLimit`: it is a family for
  compactness.
* `Symplectic.GromovCompactness.tendsto_chartCoeff_structuresWithLimit`: the coefficients converge.
-/

open Set Function Filter FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- The sequence `J` with its limit `J'`, indexed by `Option ℕ`, the limit being `none`. -/
def structuresWithLimit (J : ℕ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (J' : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : Option ℕ) :
    ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  i.elim J' J

/-- The sequence with its limit as constant paths, indexed by `ℕ ∪ {∞}`. -/
def constantPaths (J : ℕ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (J' : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : OnePoint ℕ) :
    HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) M :=
  fun _ => structuresWithLimit J J' i

variable [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : ℕ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The members of the family are almost complex structures. -/
theorem isAlmostComplexStructure_structuresWithLimit (hJ : ∀ n, IsAlmostComplexStructure (J n))
    (hJ' : IsAlmostComplexStructure J') :
    ∀ i, IsAlmostComplexStructure (structuresWithLimit J J' i)
  | none => hJ'
  | some n => hJ n

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A property of all members of the sequence and of the limit holds of the whole family. -/
theorem forall_structuresWithLimit
    {p : (∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) → Prop}
    (hJ : ∀ n, p (J n)) (hJ' : p J') : ∀ i, p (structuresWithLimit J J' i)
  | none => hJ'
  | some n => hJ n

/-- An almost complex structure is an almost complex path that does not depend on `s`. -/
theorem isAlmostComplexPath_const
    {A : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hA : IsAlmostComplexStructure A) :
    HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) fun _ => A := by
  refine ⟨fun _ _ p v => ?_, ?_⟩
  · exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p => L v)
      (hA.comp_self p)
  · have hpt : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
        (fun a : TangentBundle 𝓘(ℝ, E) M => a.1) := Bundle.contMDiff_proj _
    have h : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (fun a : TangentBundle 𝓘(ℝ, E) M => (⟨a.1, A a.1 a.2⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
      ContMDiff.clm_bundle_apply (hA.contMDiff.comp hpt) contMDiff_id
    exact (h.comp contMDiff_snd).contMDiffOn

/-- The coefficients of a field in a preferred chart, read as a function of the coordinates. -/
theorem pathInChart_const_eq
    (A : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x₀ : M) {p : ℝ × E}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    HeegaardFloer.pathInChart 𝓘(ℝ, E) (fun _ => A) x₀ p =
      inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id A x₀
        ((extChartAt 𝓘(ℝ, E) x₀).symm p.2) := by
  have h := (extChartAt 𝓘(ℝ, E) x₀).map_target hp
  rw [extChartAt_source] at h
  rw [inTangentCoordinates_eq_mfderiv_comp h h]
  simp only [id_eq, HeegaardFloer.pathInChart]
  rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hp]
  rfl

/-- A sequence that converges in `C^∞` is, with its limit, a continuous family of paths. -/
theorem continuous_constantPaths
    (hlim : Manifold.TendstoSmoothlyEndomorphism 𝓘(ℝ, E) J J' atTop) :
    Continuous (constantPaths J J') := by
  rw [OnePoint.continuous_iff_from_nat]
  simp only [nhds_iInf, Filter.tendsto_iInf, nhds_induced, Filter.tendsto_comap_iff]
  intro x₀ k
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  rintro K ⟨hK, hKT⟩
  set T := (extChartAt 𝓘(ℝ, E) x₀).target with hTdef
  have hTo : IsOpen T := isOpen_extChartAt_target x₀
  set S : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ T
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod hTo.uniqueDiffOn
  set g : (∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) → E → E →L[ℝ] E :=
    fun A y => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id A x₀
      ((extChartAt 𝓘(ℝ, E) x₀).symm y)
  set Λ : (E [×k]→L[ℝ] E →L[ℝ] E) → (ℝ × E) [×k]→L[ℝ] E →L[ℝ] E :=
    fun m => m.compContinuousLinearMap fun _ : Fin k => ContinuousLinearMap.snd ℝ ℝ E with hΛ
  have hΛle : ∀ a b, dist (Λ a) (Λ b) ≤ dist a b := fun a b => by
    have hsub : Λ a - Λ b = Λ (a - b) := by ext; simp [Λ]
    rw [dist_eq_norm (Λ a) (Λ b), dist_eq_norm a b, hsub]
    refine ((a - b).norm_compContinuousLinearMap_le _).trans (mul_le_of_le_one_right
      (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ?_))
    exact ContinuousLinearMap.norm_snd_le ℝ ℝ E
  obtain ⟨hg', hloc⟩ := hlim x₀
  have hsnd : ∀ A, ∀ p ∈ S, ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ (g A) T p.2 →
      iteratedFDerivWithin ℝ k (HeegaardFloer.pathInChart 𝓘(ℝ, E) (fun _ => A) x₀) S p =
        Λ (iteratedFDerivWithin ℝ k (g A) T p.2) := fun A p hp hA => by
    have heq : EqOn (HeegaardFloer.pathInChart 𝓘(ℝ, E) (fun _ => A) x₀)
        (g A ∘ ContinuousLinearMap.snd ℝ ℝ E) S := fun q hq => pathInChart_const_eq A x₀ hq.2
    rw [iteratedFDerivWithin_congr heq hp]
    have hA' : ContDiffWithinAt ℝ k (g A) T p.2 :=
      (contMDiffWithinAt_iff_contDiffWithinAt.1 hA).of_le (by exact_mod_cast le_top)
    obtain ⟨u, hu, hup, hcu⟩ := hA'.contDiffOn' le_rfl (by simp)
    rw [Set.insert_eq_of_mem hp.2] at hcu
    have hUo : IsOpen (T ∩ u) := hTo.inter hu
    have hmem : p ∈ S ∩ (univ ×ˢ u) := ⟨hp, mem_univ _, hup⟩
    rw [← iteratedFDerivWithin_inter_open (isOpen_univ.prod hu) hmem.2,
      ← iteratedFDerivWithin_inter_open hu hup]
    have hset : S ∩ (univ ×ˢ u) = Icc (0 : ℝ) 1 ×ˢ (T ∩ u) := by
      ext q; simp [S, and_assoc]
    rw [hset]
    set v : Set (ℝ × E) := univ ×ˢ (T ∩ u)
    have hv : IsOpen v := isOpen_univ.prod hUo
    have hsub : Icc (0 : ℝ) 1 ×ˢ (T ∩ u) ⊆ v := prod_mono (subset_univ _) Subset.rfl
    have hcd : ContDiffOn ℝ k (g A ∘ ContinuousLinearMap.snd ℝ ℝ E) v :=
      hcu.comp (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffOn fun q hq => hq.2
    rw [iteratedFDerivWithin_subset hsub ((uniqueDiffOn_Icc zero_lt_one).prod hUo.uniqueDiffOn)
      hv.uniqueDiffOn hcd (hset ▸ hmem), ← show (ContinuousLinearMap.snd ℝ ℝ E) ⁻¹' (T ∩ u) = v by
        ext q; simp [v]]
    exact (ContinuousLinearMap.snd ℝ ℝ E).iteratedFDerivWithin_comp_right hcu hUo.uniqueDiffOn
      (by rw [show (ContinuousLinearMap.snd ℝ ℝ E) ⁻¹' (T ∩ u) = v by ext q; simp [v]]
          exact hv.uniqueDiffOn) ⟨hp.2, hup⟩ le_rfl
  have hKT' : ∀ p ∈ K, p ∈ S := fun p hp => hKT hp
  have hC : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  rw [tendstoUniformlyOn_iff_tendsto]
  choose! N hN hNT _ hev hconv using hloc
  have hsub : Prod.snd '' K ⊆ T := by
    rintro _ ⟨p, hp, rfl⟩; exact (hKT hp).2
  obtain ⟨t, htC, hcov⟩ := hC.elim_nhds_subcover N fun y hy =>
    (hTo.nhdsWithin_eq (hsub hy)) ▸ hN y (hsub hy)
  rw [← tendstoUniformlyOn_iff_tendsto]
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hall : ∀ᶠ n in atTop, ∀ y ∈ t, (∀ z ∈ N y,
      ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ (g (J n)) T z) ∧
      ∀ z ∈ N y, dist (iteratedFDerivWithin ℝ k (g J') T z)
        (iteratedFDerivWithin ℝ k (g (J n)) T z) < ε := by
    refine (Filter.eventually_all_finset t).2 fun y hy => ?_
    have hc := Metric.tendstoUniformlyOn_iff.1 (hconv y (hsub (htC y hy)) k) ε hε
    have hid : ∀ f : E → E →L[ℝ] E,
        extChartAt 𝓘(ℝ, E →L[ℝ] E) ((fun z => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id J' x₀
          ((extChartAt 𝓘(ℝ, E) x₀).symm z)) y) ∘ f = f := fun f => by
      ext
      simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq]
      simp
    simp only [hid] at hc
    exact ((hev y (hsub (htC y hy))).mono fun n hn z hz => (hn z hz).2).and hc
  filter_upwards [hall] with n hn p hp
  obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hcov (mem_image_of_mem _ hp))
  change dist (iteratedFDerivWithin ℝ k
      (HeegaardFloer.pathInChart 𝓘(ℝ, E) (fun _ => J') x₀) S p)
    (iteratedFDerivWithin ℝ k (HeegaardFloer.pathInChart 𝓘(ℝ, E) (fun _ => J n) x₀) S p) < ε
  rw [hsnd J' p (hKT' p hp) (hg' _ (hKT' p hp).2), hsnd (J n) p (hKT' p hp) ((hn y hy).1 _ hpy)]
  exact (hΛle _ _).trans_lt ((hn y hy).2 _ hpy)

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
  [IsManifold 𝓘(ℝ, F) ∞ Y] {i : Y → M}

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
/-- The coefficients in a chart give the endomorphisms of the tangent spaces. -/
theorem mfderiv_symm_chartCoeff
    {A : ℝ × ℝ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {φ : OpenPartialHomeomorph M E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {y : E}
    (hy : y ∈ φ.target) (z : ℝ × ℝ) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y (chartCoeff φ A (z, y) v) =
      A z (φ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y v) := by
  have h1 := mfderiv_symm_apply_mfderiv hφ (φ.map_target hy)
  rw [φ.right_inv hy] at h1
  exact h1 _

/-- A structure that is tamed at a point of a straightened Lagrangian carries no nonzero vector of
the Lagrangian to the Lagrangian there. -/
theorem eq_zero_of_chartCoeff_mem {σ : SymplecticForm 𝓘(ℝ, E) M}
    (hi : σ.IsLagrangianEmbedding 𝓘(ℝ, F) i)
    {A : ℝ × ℝ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {φ : OpenPartialHomeomorph M E} {L : Submodule ℝ E} (hφ : IsStraightened φ L (range i))
    {y : E} (hy : y ∈ φ.target) (hyL : y ∈ L) {z : ℝ × ℝ}
    (hA : ∀ a : TangentSpace 𝓘(ℝ, E) (φ.symm y), a ≠ 0 →
      0 < σ.toFun (φ.symm y) ![a, A z (φ.symm y) a]) {v : E} (hv : v ∈ L)
    (hmem : chartCoeff φ A (z, y) v ∈ L) : v = 0 := by
  obtain ⟨a, w, ha, hw⟩ := exists_mfderiv_eq_of_isStraightened hi.1 hφ hy hyL hv
  obtain ⟨b, w', hb, hw'⟩ := exists_mfderiv_eq_of_isStraightened hi.1 hφ hy hyL hmem
  obtain rfl : a = b := hi.1.isEmbedding.injective (ha.trans hb.symm)
  have key : ∀ x : M, i a = x → ∀ p q : E, p = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i a w →
      q = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i a w' → σ.toFun x ![p, q] = 0 := by
    rintro x rfl p q rfl rfl
    exact hi.2.2 a w w'
  have h0 := key _ ha _ _ hw hw'
  rw [mfderiv_symm_chartCoeff hφ.1 hy] at h0
  by_contra hne
  refine (hA _ fun h => hne ?_).ne' h0
  rw [← mfderiv_apply_mfderiv_symm hφ.1 hy v, h]
  exact map_zero _

/-- **The family for compactness.**  Tamed almost complex structures that converge in `C^∞`
form, with their limit, a family for compactness relative to a Lagrangian submanifold. -/
theorem isStructureFamily_structuresWithLimit {σ : SymplecticForm 𝓘(ℝ, E) M}
    (hi : σ.IsLagrangianEmbedding 𝓘(ℝ, F) i) (hJ : ∀ n, IsAlmostComplexStructure (J n))
    (hJ' : IsAlmostComplexStructure J') (hJt : ∀ n, σ.IsTamed (J n)) (hJt' : σ.IsTamed J')
    (hlim : Manifold.TendstoSmoothlyEndomorphism 𝓘(ℝ, E) J J' atTop) :
    IsStructureFamily (range i) (∅ : Set M) fun k _ => structuresWithLimit J J' k := by
  refine isStructureFamily_pathFamily (continuous_constantPaths hlim)
    (fun k => isAlmostComplexPath_const
      (isAlmostComplexStructure_structuresWithLimit hJ hJ' k))
    (fun φ L hφ k y hy hyL v hv hmem => eq_zero_of_chartCoeff_mem hi hφ hy hyL
      (forall_structuresWithLimit (p := σ.IsTamed) hJt hJt' k _) hv hmem)
    fun φ L hφ k y hy hyL => absurd ((hφ.2 _ (φ.map_target hy)).2 ?_) (notMem_empty _)
  rw [φ.right_inv hy]
  exact hyL

/-- The coefficients in a preferred chart converge, uniformly near each of its points. -/
theorem tendsto_chartCoeff_structuresWithLimit (hJ : ∀ n, IsAlmostComplexStructure (J n))
    (hJ' : IsAlmostComplexStructure J')
    (hlim : Manifold.TendstoSmoothlyEndomorphism 𝓘(ℝ, E) J J' atTop) (x : M) {y : E}
    (hy : y ∈ (chartAt E x).target) :
    Tendsto
      (fun p : ℕ × E =>
        chartCoeff (chartAt E x) (fun _ => structuresWithLimit J J' (some p.1)) (0, p.2))
      (atTop ×ˢ 𝓝 y)
      (𝓝 (chartCoeff (chartAt E x) (fun _ => structuresWithLimit J J' none) (0, y))) := by
  have hc := continuousOn_chartCoeff_pathFamily (continuous_constantPaths hlim)
    (fun k => isAlmostComplexPath_const
      (isAlmostComplexStructure_structuresWithLimit hJ hJ' k))
    (IsManifold.chart_mem_maximalAtlas x) 0 (OnePoint.infty, ((0 : ℝ), y))
    ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, hy⟩
  refine hc.tendsto.comp (f := fun p : ℕ × E => ((p.1 : OnePoint ℕ), ((0 : ℝ), p.2))) ?_
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun n : ℕ => (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) :=
      OnePoint.tendsto_coe_infty.mono_left (by
        rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop])
    exact (h.comp tendsto_fst).prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  · filter_upwards [(tendsto_snd (f := atTop (α := ℕ)) (g := 𝓝 y)).eventually
      ((chartAt E x).open_target.mem_nhds hy)] with p hp
    exact ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, hp⟩

end Symplectic.GromovCompactness
