/-
Additivity of relative singular homology over a disjoint union of relatively open pieces.
-/
import Canon.Lemmas.SingularHomology.MayerVietoris
import Canon.Lemmas.SingularHomology.PairBoundary
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Additivity of relative singular homology

Let `W i` be pairwise disjoint subsets of a topological space, each relatively open in their
union, and let `V i ⊆ W i`.  A singular simplex of the union lies in exactly one piece, so the
singular chains of the union are the direct sum of the singular chains of the pieces, and the
relative homology of the pair of unions is the direct sum of the relative homologies of the
pieces.

## Main definitions

* `SingularHomology.IsDisjointCover J`: the maps `J i : S i ⟶ T` of simplicial sets exhibit `T`
  as the disjoint union of the `S i`.
* `SingularHomology.IsDisjointCover.proj`: the projection of the chain complex of `T` onto the
  chain complex of a piece.

## Main results

* `SingularHomology.isDisjointCover_iUnion`: the singular simplicial set of a union of pairwise
  disjoint relatively open subsets is the disjoint union of those of the subsets.
* `AlgebraicTopology.bijective_toModule_homologyMap`: the homology of a direct sum of chain
  complexes of modules is the direct sum of the homologies.
* `AlgebraicTopology.bijective_toModule_homologyMap_iUnion`: additivity of singular homology,
  `H_k(⋃ W i) = ⨁ H_k(W i)`.
* `AlgebraicTopology.relativeHomology.bijective_toModule_iUnion`: additivity of relative
  homology, `H_k(⋃ W i, ⋃ V i) = ⨁ H_k(W i, V i)`.
* `AlgebraicTopology.relativeHomology.subsingleton_iUnion`,
  `AlgebraicTopology.relativeHomology.linearIndependent_map_iUnion`,
  `AlgebraicTopology.relativeHomology.span_map_iUnion`: if all pieces have zero relative homology
  so has the union, and free generators of the pieces give a basis for the union.
-/

universe w v u

open CategoryTheory Limits Simplicial Opposite

namespace SingularHomology

/-- A family of maps of simplicial sets `J i : S i ⟶ T` exhibits `T` as the disjoint union of the
`S i`: each map is injective on simplices, every simplex of `T` comes from one of the `S i`, and
from one only. -/
structure IsDisjointCover {ι : Type*} {S : ι → SSet.{w}} {T : SSet.{w}} (J : ∀ i, S i ⟶ T) :
    Prop where
  /-- Each map is injective on simplices. -/
  injective (i : ι) (n : ℕ) : Function.Injective ((J i).app (op ⦋n⦌))
  /-- Every simplex comes from one of the pieces. -/
  exists_eq (n : ℕ) (t : T _⦋n⦌) : ∃ (i : ι) (s : S i _⦋n⦌), (J i).app (op ⦋n⦌) s = t
  /-- A simplex comes from one piece only. -/
  eq_of_eq (n : ℕ) (i j : ι) (s : S i _⦋n⦌) (s' : S j _⦋n⦌) :
    (J i).app (op ⦋n⦌) s = (J j).app (op ⦋n⦌) s' → i = j

namespace IsDisjointCover

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
variable {ι : Type*} {S : ι → SSet.{w}} {T : SSet.{w}} {J : ∀ i, S i ⟶ T}

/-- The faces of a simplex which does not come from the piece `i` do not come from it either. -/
theorem δ_ne (h : IsDisjointCover J) (i : ι) {n : ℕ} (t : T _⦋n + 1⦌)
    (ht : ∀ s : S i _⦋n + 1⦌, (J i).app (op ⦋n + 1⦌) s ≠ t) (k : Fin (n + 2))
    (s : S i _⦋n⦌) : (J i).app (op ⦋n⦌) s ≠ T.δ k t := by
  obtain ⟨j, s', rfl⟩ := h.exists_eq (n + 1) t
  intro hs
  have h1 : T.δ k ((J j).app (op ⦋n + 1⦌) s') = (J j).app (op ⦋n⦌) ((S j).δ k s') :=
    (SSet.δ_naturality_apply (J j) k s').symm
  rw [h1] at hs
  obtain rfl := h.eq_of_eq n i j s _ hs
  exact ht s' rfl

/-- The projection of the chains of `T` onto the chains of the piece `i` commutes with the
differential. -/
theorem ofPartialInv_comp_d (h : IsDisjointCover J) (i : ι) (n : ℕ) :
    ofPartialInv R (J i) (n + 1) ≫ ((S i).chainComplex R).d (n + 1) n =
      (T.chainComplex R).d (n + 1) n ≫ ofPartialInv R (J i) n := by
  refine SSet.chainComplex_hom_ext fun t => ?_
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
  by_cases ht : ∃ s : S i _⦋n + 1⦌, (J i).app (op ⦋n + 1⦌) s = t
  · obtain ⟨s, rfl⟩ := ht
    rw [ofPartialInv, ι_ofPartial_of_eq_some_assoc R (Function.partialInv_left (h.injective i _) s),
      SSet.ιChainComplex_d]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Preadditive.zsmul_comp, ← SSet.δ_naturality_apply, ofPartialInv,
      ι_ofPartial_of_eq_some R (Function.partialInv_left (h.injective i _) _)]
  · rw [ofPartialInv, ι_ofPartial_of_eq_none_assoc R
      (partialInv_eq_none (h.injective i _) fun s hs => ht ⟨s, hs⟩), zero_comp]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    rw [Preadditive.zsmul_comp, ofPartialInv, ι_ofPartial_of_eq_none R
      (partialInv_eq_none (h.injective i _) (h.δ_ne i t (fun s hs => ht ⟨s, hs⟩) k)), smul_zero]

/-- The projection of the chain complex of `T` onto the chain complex of the piece `i`: the
summand of a simplex of the piece `i` is sent to the summand of that simplex, and the summands of
the simplices of the other pieces are sent to zero. -/
noncomputable def proj (h : IsDisjointCover J) (i : ι) :
    T.chainComplex R ⟶ (S i).chainComplex R where
  f n := ofPartialInv R (J i) n
  comm' := by
    rintro _ n rfl
    exact h.ofPartialInv_comp_d R i n

/-- The projection onto a piece is, in each degree, the morphism going backwards along the map
of the piece. -/
@[simp]
theorem proj_f (h : IsDisjointCover J) (i : ι) (n : ℕ) :
    (h.proj R i).f n = ofPartialInv R (J i) n :=
  rfl

/-- The projection onto the piece `i` is a retraction of the chain map of the piece `i`. -/
@[reassoc]
theorem chainComplexMap_comp_proj_self (h : IsDisjointCover J) (i : ι) :
    SSet.chainComplexMap (J i) R ≫ h.proj R i = 𝟙 _ := by
  ext n : 1
  exact chainComplexMap_f_comp_ofPartialInv R (J i) n (h.injective i n)

/-- The projection onto the piece `j` kills the chains of the other pieces. -/
@[reassoc]
theorem chainComplexMap_comp_proj_of_ne (h : IsDisjointCover J) {i j : ι} (hij : i ≠ j) :
    SSet.chainComplexMap (J i) R ≫ h.proj R j = 0 := by
  ext n : 1
  refine SSet.chainComplex_hom_ext fun s => ?_
  rw [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc, HomologicalComplex.zero_f,
    comp_zero]
  exact ι_ofPartial_of_eq_none R (partialInv_eq_none (h.injective j n)
    fun s' hs' => hij (h.eq_of_eq n j i s' s hs').symm)

/-- The projections onto the pieces are compatible with a map between two disjoint unions that
respects the pieces. -/
theorem chainComplexMap_comp_proj {S' : ι → SSet.{w}} {T' : SSet.{w}} {J' : ∀ i, S' i ⟶ T'}
    (h : IsDisjointCover J) (h' : IsDisjointCover J') (a : ∀ i, S' i ⟶ S i) (b : T' ⟶ T)
    (hab : ∀ i, J' i ≫ b = a i ≫ J i) (i : ι) :
    SSet.chainComplexMap b R ≫ h.proj R i = h'.proj R i ≫ SSet.chainComplexMap (a i) R := by
  ext n : 1
  refine SSet.chainComplex_hom_ext fun t' => ?_
  obtain ⟨j, s', rfl⟩ := h'.exists_eq n t'
  have hb : b.app (op ⦋n⦌) ((J' j).app (op ⦋n⦌) s') = (J j).app (op ⦋n⦌) ((a j).app (op ⦋n⦌) s') :=
    congrArg (fun f => f.app (op ⦋n⦌) s') (hab j)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc, hb,
    proj_f, proj_f]
  by_cases hj : j = i
  · subst hj
    rw [ofPartialInv, ι_ofPartial_of_eq_some R (Function.partialInv_left (h.injective j n) _),
      ofPartialInv, ι_ofPartial_of_eq_some_assoc R
        (Function.partialInv_left (h'.injective j n) s'), SSet.ι_chainComplexMap_f]
  · rw [ofPartialInv, ι_ofPartial_of_eq_none R (partialInv_eq_none (h.injective i n)
        fun s hs => hj (h.eq_of_eq n i j s _ hs).symm),
      ofPartialInv, ι_ofPartial_of_eq_none_assoc R (partialInv_eq_none (h'.injective i n)
        fun s hs => hj (h'.eq_of_eq n i j s _ hs).symm), zero_comp]

end IsDisjointCover

namespace IsDisjointCover

variable {R : Type v} [Ring R] (A : ModuleCat.{max w u} R)
variable {ι : Type*} {S : ι → SSet.{w}} {T : SSet.{w}} {J : ∀ i, S i ⟶ T}

/-- Every chain of a disjoint union of simplicial sets, with coefficients in a module, is the sum
of its projections onto finitely many pieces. -/
theorem exists_finset_sum_proj (h : IsDisjointCover J) (n : ℕ) (c : (T.chainComplex A).X n) :
    ∃ s : Finset ι, c = ∑ i ∈ s,
      ((SSet.chainComplexMap (J i) A).f n).hom (((h.proj A i).f n).hom c) := by
  classical
  have horth : ∀ (i i' : ι) (y : ((S i).chainComplex A).X n), i ≠ i' →
      ((h.proj A i').f n).hom (((SSet.chainComplexMap (J i) A).f n).hom y) = 0 := fun i i' y hi =>
    congrArg (fun f => (f.f n).hom y) (h.chainComplexMap_comp_proj_of_ne A hi)
  have hext : ∀ (c : (T.chainComplex A).X n) (s s' : Finset ι), s ⊆ s' →
      c = ∑ i ∈ s, ((SSet.chainComplexMap (J i) A).f n).hom (((h.proj A i).f n).hom c) →
      c = ∑ i ∈ s', ((SSet.chainComplexMap (J i) A).f n).hom (((h.proj A i).f n).hom c) := by
    intro c s s' hss' hc
    refine hc.trans (Finset.sum_subset hss' fun i' _ hi' => ?_)
    have h0 : ((h.proj A i').f n).hom c = 0 := by
      rw [hc, map_sum]
      exact Finset.sum_eq_zero fun i hi => horth i i' _ fun hii' => hi' (hii' ▸ hi)
    rw [h0, map_zero]
  let M : Submodule R ((T.chainComplex A).X n) :=
    { carrier := {c | ∃ s : Finset ι, c = ∑ i ∈ s,
        ((SSet.chainComplexMap (J i) A).f n).hom (((h.proj A i).f n).hom c)}
      zero_mem' := ⟨∅, by simp⟩
      add_mem' := by
        rintro c c' ⟨s, hs⟩ ⟨s', hs'⟩
        refine ⟨s ∪ s', ?_⟩
        simp only [map_add, Finset.sum_add_distrib]
        rw [← hext c s (s ∪ s') Finset.subset_union_left hs,
          ← hext c' s' (s ∪ s') Finset.subset_union_right hs']
      smul_mem' := by
        rintro r c ⟨s, hs⟩
        refine ⟨s, ?_⟩
        simp only [map_smul, ← Finset.smul_sum]
        rw [← hs] }
  have hgen : ∀ (t : T _⦋n⦌) (a : A), ModuleCat.Hom.hom (T.ιChainComplex (R := A) t) a ∈ M := by
    intro t a
    obtain ⟨i, s, rfl⟩ := h.exists_eq n t
    refine ⟨{i}, ?_⟩
    rw [Finset.sum_singleton]
    have h1 : T.ιChainComplex (R := A) ((J i).app (op ⦋n⦌) s) ≫ (h.proj A i).f n =
        (S i).ιChainComplex s :=
      ι_ofPartial_of_eq_some A (Function.partialInv_left (h.injective i n) s)
    have h2 := SSet.ι_chainComplexMap_f _ _ (J i) A s
    have h1' := congrArg (fun f => f.hom a) h1
    have h2' := congrArg (fun f => f.hom a) h2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1' h2'
    rw [h1', h2']
  have hq : (ModuleCat.ofHom M.mkQ : (T.chainComplex A).X n ⟶ ModuleCat.of R (_ ⧸ M)) = 0 := by
    refine SSet.chainComplex_hom_ext fun t => ?_
    refine Eq.trans ?_ comp_zero.symm
    ext a
    exact (Submodule.Quotient.mk_eq_zero M).2 (hgen t a)
  have hc : M.mkQ c = 0 := congrArg (fun f => f.hom c) hq
  exact (Submodule.Quotient.mk_eq_zero M).1 hc

end IsDisjointCover

section Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type*} (W : ι → Set X)

/-- The identity map carries a member of a family of subsets into the union of the family. -/
theorem mapsTo_id_iUnion (i : ι) : Set.MapsTo (ContinuousMap.id X) (W i) (⋃ j, W j) :=
  fun _ hx => Set.mem_iUnion.2 ⟨i, hx⟩

/-- The inclusion of a member of a family of subsets into the union of the family, as a
morphism of topological spaces. -/
abbrev iUnionInclusion (i : ι) : TopCat.of (W i) ⟶ TopCat.of (⋃ j, W j) :=
  TopCat.ofHom (AlgebraicTopology.restrictPair (ContinuousMap.id X) (mapsTo_id_iUnion W i))

/-- A singular simplex of the union of a family of pairwise disjoint subsets, each relatively
open in the union, lies in one member of the family: the singular simplicial set of the union is
the disjoint union of the singular simplicial sets of the members. -/
theorem isDisjointCover_iUnion (hdisj : Pairwise (Function.onFun Disjoint W))
    (hopen : ∀ i, ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, W j = W i) :
    IsDisjointCover fun i => TopCat.toSSet.map (iUnionInclusion W i) := by
  refine ⟨fun i n => injective_toSSet_map_app _ (fun a b hab => ?_) _, fun n t => ?_,
    fun n i j s s' hss' => ?_⟩
  · exact Subtype.ext (congrArg (fun z : ↥(⋃ j, W j) => (z : X)) hab)
  · let σ := TopCat.toSSetObjEquiv (TopCat.of ↥(⋃ j, W j)) (op ⦋n⦌) t
    have hmem : ∀ x, ∃ i, (σ x : X) ∈ W i := fun x => Set.mem_iUnion.1 (σ x).2
    obtain ⟨x₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
    obtain ⟨i, hi⟩ := hmem x₀
    have hopen' : ∀ j, IsOpen {x | (σ x : X) ∈ W j} := by
      intro j
      obtain ⟨O, hO, hOW⟩ := hopen j
      have : {x | (σ x : X) ∈ W j} = (fun x => (σ x : X)) ⁻¹' O := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← hOW, Set.mem_inter_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, (σ x).2⟩⟩
      rw [this]
      exact hO.preimage (continuous_subtype_val.comp σ.continuous)
    have hclopen : IsClopen {x | (σ x : X) ∈ W i} := by
      refine ⟨?_, hopen' i⟩
      have : {x | (σ x : X) ∈ W i}ᶜ = ⋃ j ∈ {j | j ≠ i}, {x | (σ x : X) ∈ W j} := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        constructor
        · intro hx
          obtain ⟨j, hj⟩ := hmem x
          exact ⟨j, fun hji => hx (hji ▸ hj), hj⟩
        · rintro ⟨j, hji, hj⟩ hx
          exact Set.disjoint_left.1 (hdisj hji) hj hx
      rw [← isOpen_compl_iff, this]
      exact isOpen_biUnion fun j _ => hopen' j
    have huniv : ∀ x, (σ x : X) ∈ W i := fun x => by
      have := hclopen.eq_univ ⟨x₀, hi⟩
      exact (Set.eq_univ_iff_forall.1 this) x
    refine ⟨i, (TopCat.toSSetObjEquiv (TopCat.of (W i)) (op ⦋n⦌)).symm
      ⟨fun x => ⟨σ x, huniv x⟩, (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩, ?_⟩
    apply (TopCat.toSSetObjEquiv (TopCat.of ↥(⋃ j, W j)) (op ⦋n⦌)).injective
    rw [toSSetObjEquiv_map_app, Equiv.apply_symm_apply]
    rfl
  · have h' := congrArg (TopCat.toSSetObjEquiv (TopCat.of ↥(⋃ j, W j)) (op ⦋n⦌)) hss'
    rw [toSSetObjEquiv_map_app, toSSetObjEquiv_map_app] at h'
    obtain ⟨x₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
    have h'' := congrArg (fun z : ↥(⋃ j, W j) => (z : X)) (DFunLike.congr_fun h' x₀)
    by_contra hij
    exact Set.disjoint_left.1 (hdisj hij)
      (TopCat.toSSetObjEquiv (TopCat.of (W i)) (op ⦋n⦌) s x₀).2
      (h'' ▸ (TopCat.toSSetObjEquiv (TopCat.of (W j)) (op ⦋n⦌) s' x₀).2)

end Topology

end SingularHomology

namespace DirectSum

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {N : Type*} [AddCommGroup N] [Module R N]
  (φ : ∀ i, M i →ₗ[R] N) (hφ : Function.Bijective (DirectSum.toModule R ι N φ))
  (b : ∀ i, M i) (hb : ∀ i, Function.Bijective fun r : R => r • b i)

/-- Multiplication of scalars with a fixed element, as a linear map, is bijective when it is
bijective as a function. -/
theorem bijective_toSpanSingleton {M : Type*} [AddCommGroup M] [Module R M] (b : M)
    (hb : Function.Bijective fun r : R => r • b) :
    Function.Bijective (LinearMap.toSpanSingleton R M b) :=
  hb

/-- If a module `N` is the direct sum of modules `M i` along maps `φ i`, and each `M i` is free
of rank one generated by `b i`, then the elements `φ i (b i)` form a basis of `N`. -/
noncomputable def basisOfBijectiveToModule : Module.Basis ι R N :=
  Module.Basis.ofRepr
    (((finsuppLEquivDirectSum R R ι).trans
      ((DFinsupp.mapRange.linearEquiv fun i =>
        LinearEquiv.ofBijective (LinearMap.toSpanSingleton R (M i) (b i))
          (bijective_toSpanSingleton R (b i) (hb i))).trans
        (LinearEquiv.ofBijective _ hφ))).symm)

/-- The basis of a direct sum of modules of rank one consists of the images of the generators. -/
theorem basisOfBijectiveToModule_apply (i : ι) :
    basisOfBijectiveToModule R φ hφ b hb i = φ i (b i) := by
  unfold basisOfBijectiveToModule
  simp only [Module.Basis.coe_ofRepr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    finsuppLEquivDirectSum_single]
  rw [← DirectSum.single_eq_lof R, DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single,
    LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
    LinearMap.toSpanSingleton_apply, one_smul, DirectSum.single_eq_lof R, DirectSum.toModule_lof]

end DirectSum

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

section Sum

variable {K : ChainComplex (ModuleCat.{max u v} R) ℕ} (n : ℕ)

/-- A finite sum of cycles is a cycle. -/
theorem IsCycle.sum {ι : Type*} (s : Finset ι) (x : ι → K.X n)
    (hx : ∀ i ∈ s, IsCycle R K n (x i)) : IsCycle R K n (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCycle.zero R n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a s)).add R n
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

/-- The class of a finite sum of cycles is the sum of their classes. -/
theorem cycleClass_sum {ι : Type*} (s : Finset ι) (x : ι → K.X n)
    (hx : ∀ i ∈ s, IsCycle R K n (x i)) :
    cycleClass R K n (∑ i ∈ s, x i) = ∑ i ∈ s, cycleClass R K n (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cycleClass_zero R n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      cycleClass_add R n _ _ (hx a (Finset.mem_insert_self a s))
        (IsCycle.sum R n s x fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

end Sum

section Splitting

variable {ι : Type*} [DecidableEq ι] {Q : ChainComplex (ModuleCat.{max u v} R) ℕ}
  {P : ι → ChainComplex (ModuleCat.{max u v} R) ℕ} (j : ∀ i, P i ⟶ Q) (p : ∀ i, Q ⟶ P i)

/-- **Homology of a direct sum of complexes.**  Let a chain complex `Q` of modules be the direct
sum of complexes `P i`, in the sense that there are chain maps `j i : P i ⟶ Q` and
`p i : Q ⟶ P i` with `p i ∘ j i = 1`, `p i' ∘ j i = 0` for `i ≠ i'`, and every chain `x` of `Q`
is the sum of the chains `j i (p i x)` over a finite set of indices.  Then the homology of `Q` is
the direct sum of the homologies of the `P i`. -/
theorem bijective_toModule_homologyMap
    (hjp : ∀ i, j i ≫ p i = 𝟙 _) (hjp' : ∀ i i', i ≠ i' → j i ≫ p i' = 0)
    (hfin : ∀ (n : ℕ) (x : Q.X n), ∃ s : Finset ι,
      x = ∑ i ∈ s, ((j i).f n).hom (((p i).f n).hom x)) (k : ℕ) :
    Function.Bijective (DirectSum.toModule R ι (Q.homology k)
      (fun i => (HomologicalComplex.homologyMap (j i) k).hom)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have key : ∀ i', (HomologicalComplex.homologyMap (p i') k).hom ∘ₗ
        DirectSum.toModule R ι (Q.homology k)
          (fun i => (HomologicalComplex.homologyMap (j i) k).hom) =
        DirectSum.component R ι (fun i => (P i).homology k) i' := by
      intro i'
      refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun y => ?_
      have h1 : (HomologicalComplex.homologyMap (p i') k).hom
          ((HomologicalComplex.homologyMap (j i) k).hom y) =
          (HomologicalComplex.homologyMap (j i ≫ p i') k).hom y := by
        rw [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        DirectSum.toModule_lof, h1, DirectSum.component.of]
      by_cases hi : i = i'
      · subst hi
        rw [hjp, HomologicalComplex.homologyMap_id, dif_pos rfl]
        rfl
      · rw [hjp' i i' hi, HomologicalComplex.homologyMap_zero, dif_neg hi]
        rfl
    refine DirectSum.ext_component R fun i' => ?_
    rw [← key i', LinearMap.comp_apply, hx, map_zero, map_zero]
  · intro z
    obtain ⟨x, hx, rfl⟩ := exists_cycleClass R k z
    obtain ⟨s, hs⟩ := hfin k x
    have hcyc : ∀ i, IsCycle R (P i) k (((p i).f k).hom x) := fun i => isCycle_map R (p i) k x hx
    refine ⟨∑ i ∈ s, DirectSum.lof R ι (fun i => (P i).homology k) i
      (cycleClass R (P i) k (((p i).f k).hom x)), ?_⟩
    rw [map_sum]
    conv_rhs => rw [hs]
    rw [cycleClass_sum R k s _ fun i _ => isCycle_map R (j i) k _ (hcyc i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [DirectSum.toModule_lof, homologyMap_cycleClass R (j i) k _ (hcyc i)]

end Splitting

section Union

open SingularHomology

variable {X : Type u} [TopologicalSpace X] {ι : Type*} (W : ι → Set X)
  (hW : IsDisjointCover fun i => TopCat.toSSet.map (iUnionInclusion W i))

/-- The projection of the singular chain complex of a union of pairwise disjoint relatively open
subsets onto the singular chain complex of one of the subsets: it keeps the simplices that lie in
that subset and kills the others. -/
noncomputable def iUnionProj (i : ι) :
    singularChainComplexB R ↥(⋃ j, W j) ⟶ singularChainComplexB R (W i) :=
  hW.proj (ModuleCat.of R (ULift.{u} R)) i

/-- The projection onto a piece is a retraction of the chain map of the inclusion of the
piece. -/
@[reassoc]
theorem singularChainMap_comp_iUnionProj_self (i : ι) :
    singularChainMap R (restrictPair (ContinuousMap.id X) (mapsTo_id_iUnion W i)) ≫
      iUnionProj R W hW i = 𝟙 _ :=
  hW.chainComplexMap_comp_proj_self (ModuleCat.of R (ULift.{u} R)) i

/-- The projection onto a piece kills the chains of the other pieces. -/
@[reassoc]
theorem singularChainMap_comp_iUnionProj_of_ne {i i' : ι} (hi : i ≠ i') :
    singularChainMap R (restrictPair (ContinuousMap.id X) (mapsTo_id_iUnion W i)) ≫
      iUnionProj R W hW i' = 0 :=
  hW.chainComplexMap_comp_proj_of_ne (ModuleCat.of R (ULift.{u} R)) hi

/-- Every singular chain of the union is the sum of its projections onto finitely many
pieces. -/
theorem exists_finset_sum_iUnionProj (n : ℕ) (c : (singularChainComplexB R ↥(⋃ j, W j)).X n) :
    ∃ s : Finset ι, c = ∑ i ∈ s,
      ((singularChainMap R (restrictPair (ContinuousMap.id X) (mapsTo_id_iUnion W i))).f n).hom
        (((iUnionProj R W hW i).f n).hom c) :=
  hW.exists_finset_sum_proj (ModuleCat.of R (ULift.{u} R)) n c

/-- **Additivity of singular homology.**  Let `W i` be pairwise disjoint subsets of a topological
space, each relatively open in their union.  Then the singular homology of the union is the
direct sum of the singular homologies of the `W i`: the maps induced by the inclusions assemble to
a bijection `⨁ H_k(W i) → H_k(⋃ W i)`. -/
theorem bijective_toModule_homologyMap_iUnion [DecidableEq ι]
    (hdisj : Pairwise (Function.onFun Disjoint W))
    (hopen : ∀ i, ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, W j = W i) (k : ℕ) :
    Function.Bijective (DirectSum.toModule R ι ((singularChainComplexB R ↥(⋃ j, W j)).homology k)
      (fun i => (HomologicalComplex.homologyMap (singularChainMap R
        (restrictPair (ContinuousMap.id X) (mapsTo_id_iUnion W i))) k).hom)) :=
  bijective_toModule_homologyMap R _ (iUnionProj R W (isDisjointCover_iUnion W hdisj hopen))
    (singularChainMap_comp_iUnionProj_self R W _)
    (fun _ _ hi => singularChainMap_comp_iUnionProj_of_ne R W _ hi)
    (exists_finset_sum_iUnionProj R W _) k

variable (V : ι → Set X) (hV : IsDisjointCover fun i => TopCat.toSSet.map (iUnionInclusion V i))
  (hVW : ∀ i, V i ⊆ W i)

/-- The projections onto the pieces are compatible with the inclusion of a family of subsets of
the pieces. -/
@[reassoc]
theorem inclusionChainMap_comp_iUnionProj (i : ι) :
    inclusionChainMap R (⋃ i, W i) (⋃ i, V i) (Set.iUnion_mono hVW) ≫ iUnionProj R W hW i =
      iUnionProj R V hV i ≫ inclusionChainMap R (W i) (V i) (hVW i) :=
  hW.chainComplexMap_comp_proj (ModuleCat.of R (ULift.{u} R)) hV
    (fun i => TopCat.toSSet.map (TopCat.ofHom (restrictPair (ContinuousMap.id X)
      (fun _ hx => hVW i hx : Set.MapsTo (ContinuousMap.id X) (V i) (W i)))))
    (TopCat.toSSet.map (TopCat.ofHom (restrictPair (ContinuousMap.id X)
      (fun _ hx => Set.iUnion_mono hVW hx :
        Set.MapsTo (ContinuousMap.id X) (⋃ i, V i) (⋃ i, W i)))))
    (fun i => by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) i

end Union

namespace relativeHomology

open SingularHomology

variable {X : Type u} [TopologicalSpace X]

/-- Subsets of pairwise disjoint sets, each relatively open in the union, are relatively open in
their union. -/
theorem exists_isOpen_inter_iUnion_eq_of_subset {ι : Type*} (W V : ι → Set X)
    (hVW : ∀ i, V i ⊆ W i) (hdisj : Pairwise (Function.onFun Disjoint W))
    (hopen : ∀ i, ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, W j = W i) (i : ι) :
    ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, V j = V i := by
  obtain ⟨O, hO, hOW⟩ := hopen i
  refine ⟨O, hO, Set.Subset.antisymm ?_ fun x hx => ⟨?_, Set.mem_iUnion.2 ⟨i, hx⟩⟩⟩
  · rintro x ⟨hxO, hxV⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hxV
    have hxW : x ∈ W i := hOW ▸ ⟨hxO, Set.mem_iUnion.2 ⟨j, hVW j hj⟩⟩
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact (Set.disjoint_left.1 (hdisj hji) (hVW j hj) hxW).elim
  · exact (hOW ▸ hVW i hx : x ∈ O ∩ ⋃ j, W j).1

/-- The quotient map onto the relative chains is surjective in every degree. -/
theorem toRelativeChainComplex_f_surjective (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    Function.Surjective ((toRelativeChainComplex R A B h).f n).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- **Additivity of relative singular homology.**  Let `W i` be pairwise disjoint subsets of a
topological space, each relatively open in their union, and let `V i ⊆ W i`.  Then the relative
homology of the pair of unions is the direct sum of the relative homologies of the pairs
`(W i, V i)`: the maps induced by the inclusions assemble to a bijection
`⨁ H_k(W i, V i) → H_k(⋃ W i, ⋃ V i)`. -/
theorem bijective_toModule_iUnion {ι : Type*} [DecidableEq ι] (W V : ι → Set X)
    (hVW : ∀ i, V i ⊆ W i) (hdisj : Pairwise (Function.onFun Disjoint W))
    (hopen : ∀ i, ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, W j = W i) (k : ℕ) :
    Function.Bijective (DirectSum.toModule R ι
      (relativeHomology R (⋃ i, W i) (⋃ i, V i) (Set.iUnion_mono hVW) k)
      (fun i => (relativeHomology.map R (ContinuousMap.id X) (hVW i) (Set.iUnion_mono hVW)
        (fun _ hx => Set.mem_iUnion.2 ⟨i, hx⟩) (fun _ hx => Set.mem_iUnion.2 ⟨i, hx⟩) k).hom)) := by
  have hW := isDisjointCover_iUnion W hdisj hopen
  have hV := isDisjointCover_iUnion V (hdisj.mono fun i j hij => hij.mono (hVW i) (hVW j))
    (exists_isOpen_inter_iUnion_eq_of_subset W V hVW hdisj hopen)
  have hU : (⋃ i, V i) ⊆ ⋃ i, W i := Set.iUnion_mono hVW
  let j : ∀ i, relativeChainComplex R (W i) (V i) (hVW i) ⟶
      relativeChainComplex R (⋃ i, W i) (⋃ i, V i) hU := fun i =>
    relativeChainMap R (ContinuousMap.id X) (hVW i) hU (mapsTo_id_iUnion W i)
      (mapsTo_id_iUnion V i)
  let p : ∀ i, relativeChainComplex R (⋃ i, W i) (⋃ i, V i) hU ⟶
      relativeChainComplex R (W i) (V i) (hVW i) := fun i =>
    cokernel.map _ _ (iUnionProj R V hV i) (iUnionProj R W hW i)
      (inclusionChainMap_comp_iUnionProj R W hW V hV hVW i)
  have hπj : ∀ i, toRelativeChainComplex R (W i) (V i) (hVW i) ≫ j i =
      singularChainMap R (restrictPair (ContinuousMap.id X) (mapsTo_id_iUnion W i)) ≫
        toRelativeChainComplex R (⋃ i, W i) (⋃ i, V i) hU :=
    fun i => toRelativeChainComplex_relativeChainMap R (ContinuousMap.id X) (hVW i) hU
      (mapsTo_id_iUnion W i) (mapsTo_id_iUnion V i)
  have hπp : ∀ i, toRelativeChainComplex R (⋃ i, W i) (⋃ i, V i) hU ≫ p i =
      iUnionProj R W hW i ≫ toRelativeChainComplex R (W i) (V i) (hVW i) :=
    fun i => cokernel.π_desc _ _ _
  refine bijective_toModule_homologyMap R j p (fun i => ?_) (fun i i' hi => ?_)
    (fun n x => ?_) k
  · apply relativeChainComplex_hom_ext
    rw [← Category.assoc, hπj, Category.assoc, hπp, ← Category.assoc,
      singularChainMap_comp_iUnionProj_self, Category.id_comp, Category.comp_id]
  · apply relativeChainComplex_hom_ext
    rw [← Category.assoc, hπj, Category.assoc, hπp, ← Category.assoc,
      singularChainMap_comp_iUnionProj_of_ne R W hW hi, zero_comp, comp_zero]
  · obtain ⟨c, rfl⟩ := toRelativeChainComplex_f_surjective R _ _ hU n x
    obtain ⟨s, hs⟩ := exists_finset_sum_iUnionProj R W hW n c
    refine ⟨s, ?_⟩
    have h1 : ∀ i, ((p i).f n).hom (((toRelativeChainComplex R (⋃ i, W i) (⋃ i, V i) hU).f n).hom c)
        = ((toRelativeChainComplex R (W i) (V i) (hVW i)).f n).hom
          (((iUnionProj R W hW i).f n).hom c) := fun i =>
      congrArg (fun f => (f.f n).hom c) (hπp i)
    have h2 : ∀ (i : ι) (y : (singularChainComplexB R (W i)).X n),
        ((j i).f n).hom (((toRelativeChainComplex R (W i) (V i) (hVW i)).f n).hom y) =
          ((toRelativeChainComplex R (⋃ i, W i) (⋃ i, V i) hU).f n).hom
            (((singularChainMap R (restrictPair (ContinuousMap.id X)
              (mapsTo_id_iUnion W i))).f n).hom y) := fun i y =>
      congrArg (fun f => (f.f n).hom y) (hπj i)
    refine (congrArg _ hs).trans ((map_sum _ _ s).trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [h1, h2]

/-- If all the pairs `(W i, V i)` have zero relative homology in degree `k`, so has the pair of
their unions. -/
theorem subsingleton_iUnion {ι : Type*} (W V : ι → Set X) (hVW : ∀ i, V i ⊆ W i)
    (hdisj : Pairwise (Function.onFun Disjoint W))
    (hopen : ∀ i, ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, W j = W i) (k : ℕ)
    (h : ∀ i, Subsingleton (relativeHomology R (W i) (V i) (hVW i) k)) :
    Subsingleton (relativeHomology R (⋃ i, W i) (⋃ i, V i) (Set.iUnion_mono hVW) k) := by
  classical
  have : Subsingleton (DirectSum ι fun i => relativeHomology R (W i) (V i) (hVW i) k) :=
    ⟨fun x y => DirectSum.ext_component R fun i => Subsingleton.elim _ _⟩
  exact (bijective_toModule_iUnion R W V hVW hdisj hopen k).2.subsingleton

/-- If the relative homology of each pair `(W i, V i)` in degree `k` is free of rank one,
generated by `b i`, then the images of the classes `b i` form a basis of the relative homology of
the pair of unions. -/
noncomputable def iUnionBasis {ι : Type*} [DecidableEq ι] (W V : ι → Set X)
    (hVW : ∀ i, V i ⊆ W i) (hdisj : Pairwise (Function.onFun Disjoint W))
    (hopen : ∀ i, ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, W j = W i) (k : ℕ)
    (b : ∀ i, relativeHomology R (W i) (V i) (hVW i) k)
    (hb : ∀ i, Function.Bijective fun r : R => r • b i) :
    Module.Basis ι R (relativeHomology R (⋃ i, W i) (⋃ i, V i) (Set.iUnion_mono hVW) k) :=
  DirectSum.basisOfBijectiveToModule R _ (bijective_toModule_iUnion R W V hVW hdisj hopen k) b hb

/-- The basis of the relative homology of the pair of unions consists of the images of the
generators of the pieces. -/
theorem iUnionBasis_apply {ι : Type*} [DecidableEq ι] (W V : ι → Set X)
    (hVW : ∀ i, V i ⊆ W i) (hdisj : Pairwise (Function.onFun Disjoint W))
    (hopen : ∀ i, ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, W j = W i) (k : ℕ)
    (b : ∀ i, relativeHomology R (W i) (V i) (hVW i) k)
    (hb : ∀ i, Function.Bijective fun r : R => r • b i) (i : ι) :
    iUnionBasis R W V hVW hdisj hopen k b hb i =
      (relativeHomology.map R (ContinuousMap.id X) (hVW i) (Set.iUnion_mono hVW)
        (fun _ hx => Set.mem_iUnion.2 ⟨i, hx⟩) (fun _ hx => Set.mem_iUnion.2 ⟨i, hx⟩) k).hom
        (b i) :=
  DirectSum.basisOfBijectiveToModule_apply R _ _ b hb i

/-- If the relative homology of each pair `(W i, V i)` in degree `k` is free of rank one,
generated by `b i`, then the images of the classes `b i` in the relative homology of the pair of
unions are linearly independent. -/
theorem linearIndependent_map_iUnion {ι : Type*} (W V : ι → Set X)
    (hVW : ∀ i, V i ⊆ W i) (hdisj : Pairwise (Function.onFun Disjoint W))
    (hopen : ∀ i, ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, W j = W i) (k : ℕ)
    (b : ∀ i, relativeHomology R (W i) (V i) (hVW i) k)
    (hb : ∀ i, Function.Bijective fun r : R => r • b i) :
    LinearIndependent R fun i =>
      (relativeHomology.map R (ContinuousMap.id X) (hVW i) (Set.iUnion_mono hVW)
        (fun _ hx => Set.mem_iUnion.2 ⟨i, hx⟩) (fun _ hx => Set.mem_iUnion.2 ⟨i, hx⟩) k).hom
        (b i) := by
  classical
  have h := (iUnionBasis R W V hVW hdisj hopen k b hb).linearIndependent
  rwa [funext (iUnionBasis_apply R W V hVW hdisj hopen k b hb)] at h

/-- If the relative homology of each pair `(W i, V i)` in degree `k` is free of rank one,
generated by `b i`, then the images of the classes `b i` span the relative homology of the pair
of unions. -/
theorem span_map_iUnion {ι : Type*} (W V : ι → Set X)
    (hVW : ∀ i, V i ⊆ W i) (hdisj : Pairwise (Function.onFun Disjoint W))
    (hopen : ∀ i, ∃ O : Set X, IsOpen O ∧ O ∩ ⋃ j, W j = W i) (k : ℕ)
    (b : ∀ i, relativeHomology R (W i) (V i) (hVW i) k)
    (hb : ∀ i, Function.Bijective fun r : R => r • b i) :
    Submodule.span R (Set.range fun i =>
      (relativeHomology.map R (ContinuousMap.id X) (hVW i) (Set.iUnion_mono hVW)
        (fun _ hx => Set.mem_iUnion.2 ⟨i, hx⟩) (fun _ hx => Set.mem_iUnion.2 ⟨i, hx⟩) k).hom
        (b i)) = ⊤ := by
  classical
  have h := (iUnionBasis R W V hVW hdisj hopen k b hb).span_eq
  rwa [funext (iUnionBasis_apply R W V hVW hdisj hopen k b hb)] at h

end relativeHomology

end AlgebraicTopology
