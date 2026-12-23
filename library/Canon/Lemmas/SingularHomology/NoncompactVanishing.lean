/-
The singular homology of a manifold with boundary vanishes above the dimension, and in the
dimension when the manifold is connected and not compact.
-/
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.DetectionSupport
import Canon.Lemmas.SingularHomology.PairAdditivity
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.Basic

/-!
# Vanishing of the homology of manifolds in high degrees

Let `Y` be a Hausdorff space in which every point has an open neighbourhood with an open
embedding into the closed half space of `ℝⁿ`: a topological `n`-manifold with (possibly empty)
boundary, compact or not, and let `R` be a commutative ring.

* `H_i(Y; R) = 0` for every `i > n`
  (`AlgebraicTopology.subsingleton_homology_univ_of_lt`).
* If `Y` is connected and not compact, then `H_n(Y; R) = 0`
  (`AlgebraicTopology.subsingleton_homology_univ_of_noncompactSpace`).

The two statements are also given for Mathlib's singular homology functor with coefficients in
a module isomorphic to the ring (`AlgebraicTopology.subsingleton_singularHomology_of_lt`,
`AlgebraicTopology.subsingleton_singularHomology_of_noncompactSpace`).

The proof is the classical one (Hatcher, Proposition 3.29).  A class `z` of `H_i(Y; R)` has
compact support (`AlgebraicTopology.exists_isCompact_forall_mem_range_inclusionHomologyMap`).
If the image of `z` in `H_i(Y | K; R) = H_i(Y, Y ∖ K; R)` vanishes for every compact `K` and
`H_{i+1}(Y | A; R) = 0` for every compact `A`, then `z = 0`
(`AlgebraicTopology.eq_zero_of_forall_isCompact_fromAbsolute_compl_eq_zero`): choose a compact
neighbourhood `K` of the support; `z` comes from the interior of `K` and from the complement of
`K`, these are disjoint open sets whose union has compact complement, and the homology of a
disjoint union of open sets is the direct sum.  The groups `H_i(Y | K; R)` of the compact
subsets of a manifold are those of `Canon.Lemmas.SingularHomology.Detection`: they vanish for
`i > n`, and in degree `n` their classes are detected by the points of `K`.  Finally a class of
a connected manifold that dies in the local homology at one point dies at every point
(`Canon.Lemmas.SingularHomology.DetectionPropagation`), and a class of a non-compact manifold
dies at the points outside its support.
-/

open CategoryTheory Limits Set Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y]

/-- The maps on homology of the inclusions of subsets `C ⊆ B ⊆ A` compose, on elements. -/
theorem inclusionHomologyMap_inclusionHomologyMap {A B C : Set Y} (h : B ⊆ A) (h' : C ⊆ B)
    (i : ℕ) (z : (singularChainComplexB R C).homology i) :
    (inclusionHomologyMap R A B h i).hom ((inclusionHomologyMap R B C h' i).hom z) =
      (inclusionHomologyMap R A C (h'.trans h) i).hom z := by
  have hc : inclusionChainMap R B C h' ≫ inclusionChainMap R A B h =
      inclusionChainMap R A C (h'.trans h) := by
    unfold inclusionChainMap
    rw [← singularChainMap_comp]
    rfl
  have hh : inclusionHomologyMap R B C h' i ≫ inclusionHomologyMap R A B h i =
      inclusionHomologyMap R A C (h'.trans h) i := by
    unfold inclusionHomologyMap
    rw [← HomologicalComplex.homologyMap_comp, hc]
  exact congrArg (fun f => f.hom z) hh

/-- In every degree the chain map of the inclusion of a subset is injective. -/
theorem inclusionChainMap_f_injective (A B : Set Y) (h : B ⊆ A) (k : ℕ) :
    Function.Injective ((inclusionChainMap R A B h).f k).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- **Homology classes have compact support.**  For every class `z` of `H_i(Y; R)` there is a
compact subset `C` of `Y` such that `z` comes from the homology of every subset that
contains `C`. -/
theorem exists_isCompact_forall_mem_range_inclusionHomologyMap (i : ℕ)
    (z : (singularChainComplexB R (univ : Set Y)).homology i) :
    ∃ C : Set Y, IsCompact C ∧ ∀ B : Set Y, C ⊆ B →
      ∃ w, (inclusionHomologyMap R (univ : Set Y) B (subset_univ B) i).hom w = z := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass R i z
  obtain ⟨C, hC, -, hCB⟩ := exists_isCompact_forall_mem_range_inclusionChainMap R
    (univ : Set Y) univ (subset_univ _) i x
  have hid : inclusionChainMap R (univ : Set Y) univ (subset_univ _) = 𝟙 _ :=
    singularChainMap_id R
  refine ⟨C, hC, fun B hB => ?_⟩
  obtain ⟨x', hx'⟩ := hCB B (subset_univ B) hB
  rw [hid] at hx'
  change ((inclusionChainMap R (univ : Set Y) B (subset_univ B)).f i).hom x' = x at hx'
  have hcyc : IsCycle R (singularChainComplexB R B) i x' := by
    cases i with
    | zero => exact isCycle_zero R x'
    | succ k =>
      rw [isCycle_succ_iff] at hx ⊢
      apply inclusionChainMap_f_injective R (univ : Set Y) B (subset_univ B) k
      have h2 := congrArg (fun f => f.hom x')
        ((inclusionChainMap R (univ : Set Y) B (subset_univ B)).comm (k + 1) k)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
      rw [map_zero, ← h2, hx', hx]
  refine ⟨cycleClass R _ i x', ?_⟩
  unfold inclusionHomologyMap
  rw [homologyMap_cycleClass R _ i x' hcyc, hx']

/-- A relative class of a pair `(Y, S)` vanishes when the homology of `Y` along the complement
of `S` vanishes. -/
theorem relativeHomology.eq_zero_of_homologyAlong_compl {S : Set Y} {i : ℕ}
    (hvan : ∀ α : homologyAlong R Sᶜ i, α = 0)
    (r : relativeHomology R (univ : Set Y) S (subset_univ S) i) : r = 0 := by
  have hSA : Set.MapsTo (ContinuousMap.id Y) S Sᶜᶜ := fun x hx => by rwa [compl_compl]
  have hAS : Set.MapsTo (ContinuousMap.id Y) Sᶜᶜ S := fun x hx => by rwa [compl_compl] at hx
  have h1 := (relativeHomology.map_id_comp_map_id R (subset_univ S) (subset_univ Sᶜᶜ)
    (subset_univ S) (mapsTo_univ _ _) hSA (mapsTo_univ _ _) hAS (mapsTo_univ _ _)
    (mapsTo_id S) i).trans
    (relativeHomology.map_id R (subset_univ S) (mapsTo_univ _ _) (mapsTo_id S) i)
  have h2 := congrArg (fun f => f.hom r) h1
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    at h2
  rw [← h2, hvan ((relativeHomology.map R (ContinuousMap.id Y) (subset_univ S)
    (subset_univ Sᶜᶜ) (mapsTo_univ _ _) hSA i).hom r), map_zero]

/-- **A class that dies along every compact set is zero.**  Let `Y` be a Hausdorff space in
which every point has a compact neighbourhood, and suppose that the homology of `Y` along every
compact subset vanishes in degree `i + 1`.  Then a class of `H_i(Y; R)` whose image in
`H_i(Y | K; R)` vanishes for every compact subset `K` is zero. -/
theorem eq_zero_of_forall_isCompact_fromAbsolute_compl_eq_zero [T2Space Y]
    [WeaklyLocallyCompactSpace Y] {i : ℕ}
    (hvan : ∀ A : Set Y, IsCompact A → ∀ α : homologyAlong R A (i + 1), α = 0)
    (z : (singularChainComplexB R (univ : Set Y)).homology i)
    (hz : ∀ K : Set Y, IsCompact K →
      (relativeHomology.fromAbsolute R (univ : Set Y) Kᶜ (subset_univ _) i).hom z = 0) :
    z = 0 := by
  obtain ⟨C, hC, hCz⟩ := exists_isCompact_forall_mem_range_inclusionHomologyMap R i z
  obtain ⟨K, hK, hCK⟩ := exists_compact_superset hC
  -- the interior of `K` and the complement of `K`
  let W : Bool → Set Y := fun b => cond b (interior K) Kᶜ
  have hWopen : ∀ b, IsOpen (W b) := fun b => by
    cases b
    · exact hK.isClosed.isOpen_compl
    · exact isOpen_interior
  have hdisj : Pairwise (Function.onFun Disjoint W) := by
    have h : Disjoint (interior K) Kᶜ :=
      disjoint_compl_right.mono_left interior_subset
    intro b b' hbb'
    cases b <;> cases b'
    · exact absurd rfl hbb'
    · exact h.symm
    · exact h
    · exact absurd rfl hbb'
  have hopen : ∀ b, ∃ O : Set Y, IsOpen O ∧ O ∩ ⋃ j, W j = W b := fun b =>
    ⟨W b, hWopen b, inter_eq_left.2 (subset_iUnion W b)⟩
  have hW := SingularHomology.isDisjointCover_iUnion W hdisj hopen
  -- the class comes from the interior of `K`, and from the complement of `K`
  obtain ⟨zU, hzU⟩ := hCz (W true) hCK
  obtain ⟨v, hv⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R (univ : Set Y) Kᶜ
    (subset_univ _) i z).1 (hz K hK)
  -- the difference of the two classes dies in `Y`, so it is a boundary of a class along the
  -- frontier of `K`, which is compact
  have hcomp : IsCompact (⋃ j, W j)ᶜ := by
    refine hK.of_isClosed_subset (isOpen_iUnion hWopen).isClosed_compl fun x hx => ?_
    by_contra hxK
    exact hx (mem_iUnion.2 ⟨false, hxK⟩)
  have hy : (inclusionHomologyMap R (univ : Set Y) (⋃ j, W j) (subset_univ _) i).hom
      ((inclusionHomologyMap R (⋃ j, W j) (W true) (subset_iUnion W true) i).hom zU -
        (inclusionHomologyMap R (⋃ j, W j) (W false) (subset_iUnion W false) i).hom v) = 0 := by
    rw [map_sub, inclusionHomologyMap_inclusionHomologyMap,
      inclusionHomologyMap_inclusionHomologyMap, sub_eq_zero]
    exact hzU.trans hv.symm
  obtain ⟨r, hr⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff R (univ : Set Y)
    (⋃ j, W j) (subset_univ _) i _).1 hy
  rw [relativeHomology.eq_zero_of_homologyAlong_compl R (hvan _ hcomp) r, map_zero] at hr
  -- project onto the chains of the interior of `K`
  have e1 : inclusionHomologyMap R (⋃ j, W j) (W true) (subset_iUnion W true) i ≫
      HomologicalComplex.homologyMap (iUnionProj R W hW true) i = 𝟙 _ := by
    unfold inclusionHomologyMap
    rw [← HomologicalComplex.homologyMap_comp]
    exact (congrArg (fun f => HomologicalComplex.homologyMap f i)
      (singularChainMap_comp_iUnionProj_self R W hW true)).trans
      (HomologicalComplex.homologyMap_id _ _)
  have e2 : inclusionHomologyMap R (⋃ j, W j) (W false) (subset_iUnion W false) i ≫
      HomologicalComplex.homologyMap (iUnionProj R W hW true) i = 0 := by
    unfold inclusionHomologyMap
    rw [← HomologicalComplex.homologyMap_comp]
    exact (congrArg (fun f => HomologicalComplex.homologyMap f i)
      (singularChainMap_comp_iUnionProj_of_ne R W hW (i := false) (i' := true)
        (by simp))).trans (HomologicalComplex.homologyMap_zero _ _ _)
  have h1 := congrArg (fun f => f.hom zU) e1
  have h2 := congrArg (fun f => f.hom v) e2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h1 h2
  have h3 := congrArg
    (fun w => (HomologicalComplex.homologyMap (iUnionProj R W hW true) i).hom w) hr
  simp only [map_sub, map_zero, h1, h2, sub_zero] at h3
  rw [← hzU, ← h3, map_zero]


section Charts

variable {n : ℕ} [NeZero n]

/-- A Hausdorff space with charts in the closed half space of `ℝⁿ` is locally compact: every
point has a compact neighbourhood, the part of a chart domain over a small closed ball. -/
theorem weaklyLocallyCompactSpace_of_charts
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ) : WeaklyLocallyCompactSpace Y := by
  refine ⟨fun y => ?_⟩
  obtain ⟨U, φ, hU, hyU, hφ⟩ := hY y
  obtain ⟨N, hN, hNy, -⟩ := exists_mem_chartConvexPieces_mem_nhds hU hφ ⟨y, hyU⟩ isOpen_univ
    (mem_univ _)
  exact ⟨N, isCompact_of_mem_chartConvexPieces hφ hN, hNy⟩

/-- **Homology above the dimension vanishes.**  Let `Y` be a Hausdorff space in which every point
has an open neighbourhood with an open embedding into the closed half space of `ℝⁿ`, compact or
not.  Then `H_i(Y; R) = 0` for every `i > n`. -/
theorem subsingleton_homology_univ_of_lt [T2Space Y]
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ) {i : ℕ} (hi : n < i) :
    Subsingleton ((singularChainComplexB R (univ : Set Y)).homology i) := by
  have := weaklyLocallyCompactSpace_of_charts hY
  have h0 : ∀ z : (singularChainComplexB R (univ : Set Y)).homology i, z = 0 := fun z =>
    eq_zero_of_forall_isCompact_fromAbsolute_compl_eq_zero R
      (fun A hA α => (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R hY hA).1
        (i + 1) (Nat.lt_succ_of_le hi.le) α) z
      (fun K hK => (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R hY hK).1
        i hi _)
  exact ⟨fun z z' => (h0 z).trans (h0 z').symm⟩

/-- A class that comes from a subset `B` dies in the local homology at every point outside
`B`. -/
theorem fromAbsolute_compl_singleton_inclusionHomologyMap {B : Set Y} {x : Y} (hx : x ∉ B)
    (i : ℕ) (w : (singularChainComplexB R B).homology i) :
    (relativeHomology.fromAbsolute R (univ : Set Y) {x}ᶜ (subset_univ _) i).hom
      ((inclusionHomologyMap R (univ : Set Y) B (subset_univ B) i).hom w) = 0 := by
  have hB : B ⊆ ({x}ᶜ : Set Y) := fun b hb hbx => hx ((show b = x from hbx) ▸ hb)
  rw [← inclusionHomologyMap_inclusionHomologyMap R (subset_univ ({x}ᶜ : Set Y)) hB i w]
  exact (relativeHomology.fromAbsolute_eq_zero_iff R (univ : Set Y) {x}ᶜ (subset_univ _) i _).2
    ⟨_, rfl⟩

/-- **The top homology of a connected non-compact manifold vanishes.**  Let `Y` be a connected
Hausdorff space which is not compact and in which every point has an open neighbourhood with an
open embedding into the closed half space of `ℝⁿ`, `n ≥ 1`.  Then `H_n(Y; R) = 0`: a class has
compact support, so it dies in the local homology at a point outside its support, hence at every
point, and a class that dies at every point is zero. -/
theorem subsingleton_homology_univ_of_noncompactSpace [T2Space Y] [PreconnectedSpace Y]
    [NoncompactSpace Y]
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ) :
    Subsingleton ((singularChainComplexB R (univ : Set Y)).homology n) := by
  have := weaklyLocallyCompactSpace_of_charts hY
  have h0 : ∀ z : (singularChainComplexB R (univ : Set Y)).homology n, z = 0 := by
    intro z
    obtain ⟨C, hC, hCz⟩ := exists_isCompact_forall_mem_range_inclusionHomologyMap R n z
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem C).1 hC.ne_univ
    obtain ⟨w, rfl⟩ := hCz C Subset.rfl
    have hall := forall_fromAbsolute_compl_singleton_eq_zero_of_forall_exists_mem_nhds R
      (fun y => exists_mem_nhds_forall_map_eq_zero_imp R hY y n) x _
      (fromAbsolute_compl_singleton_inclusionHomologyMap R hx n w)
    refine eq_zero_of_forall_isCompact_fromAbsolute_compl_eq_zero R
      (fun A hA α => (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R hY hA).1
        (n + 1) (Nat.lt_of_succ_le le_rfl) α) _ (fun K hK => ?_)
    refine (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R hY hK).2 _
      fun y hy => ?_
    have h := congrArg
      (fun f => f.hom ((inclusionHomologyMap R (univ : Set Y) C (subset_univ C) n).hom w))
      (relativeHomology.fromAbsolute_comp_map_id R (subset_univ (Kᶜ : Set Y))
        (subset_univ ({y}ᶜ : Set Y)) (mapsTo_id _)
        (fun _ hx => compl_subset_compl.2 (singleton_subset_iff.2 hy) hx) n)
    exact h.trans (hall y)
  exact ⟨fun z z' => (h0 z).trans (h0 z').symm⟩

/-- **Homology above the dimension vanishes**, for Mathlib's singular homology with coefficients
in a module of rank one.  Let `Y` be a Hausdorff space in which every point has an open
neighbourhood with an open embedding into the closed half space of `ℝⁿ`.  Then
`H_i(Y; M) = 0` for every `i > n` and every module `M` isomorphic to the ring. -/
theorem subsingleton_singularHomology_of_lt [T2Space Y]
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ) {i : ℕ} (hi : n < i)
    (M : ModuleCat.{max u v} R) (e : M ≃ₗ[R] R) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{max u v} R) i).obj M).obj
      (TopCat.of Y)) := by
  have h : Subsingleton (((singularHomologyFunctor (ModuleCat.{max u v} R) i).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of ↥(univ : Set Y))) :=
    subsingleton_homology_univ_of_lt R hY hi
  exact ((singularHomologyLinearEquivOfCoefficients
      (B := ModuleCat.of R (ULift.{u} R)) (e.trans ULift.moduleEquiv.symm) i Y).trans
    (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{u} R)) i
      (Homeomorph.Set.univ Y)).symm).toEquiv.subsingleton

/-- **The top homology of a connected non-compact manifold vanishes**, for Mathlib's singular
homology with coefficients in a module of rank one.  Let `Y` be a connected Hausdorff space
which is not compact and in which every point has an open neighbourhood with an open embedding
into the closed half space of `ℝⁿ`, `n ≥ 1`.  Then `H_n(Y; M) = 0` for every module `M`
isomorphic to the ring. -/
theorem subsingleton_singularHomology_of_noncompactSpace [T2Space Y] [PreconnectedSpace Y]
    [NoncompactSpace Y]
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ)
    (M : ModuleCat.{max u v} R) (e : M ≃ₗ[R] R) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{max u v} R) n).obj M).obj
      (TopCat.of Y)) := by
  have h : Subsingleton (((singularHomologyFunctor (ModuleCat.{max u v} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of ↥(univ : Set Y))) :=
    subsingleton_homology_univ_of_noncompactSpace R hY
  exact ((singularHomologyLinearEquivOfCoefficients
      (B := ModuleCat.of R (ULift.{u} R)) (e.trans ULift.moduleEquiv.symm) n Y).trans
    (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{u} R)) n
      (Homeomorph.Set.univ Y)).symm).toEquiv.subsingleton

end Charts

end AlgebraicTopology
