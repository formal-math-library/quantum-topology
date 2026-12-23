import Canon.Lemmas.SingularHomology.AcyclicFactor
import Canon.Lemmas.SingularHomology.CoverSquareMap
import Canon.Lemmas.SingularHomology.PairAdditivity

/-!
# Maps that are bijective on homology over an open set

A continuous map `p : X → S` is bijective on homology over a subset `O` of `S` when its restriction
to the part of `X` over `O` is.  By the Mayer–Vietoris sequences of the two spaces this passes from
two open sets and their intersection to the union, and from the union and the intersection to each
of the two sets.

## Main definitions

* `SingularHomology.IsBijectiveOver p O`: the map `p` is bijective on integral homology over `O`.
* `SingularHomology.IsAcyclicProductOver p O`: over `O` the map `p` is the projection from the
  product with an acyclic space.

## Main results

* `SingularHomology.IsBijectiveOver.union`, `SingularHomology.IsBijectiveOver.of_union`.
* `SingularHomology.IsBijectiveOver.iUnion`: disjoint open sets.
* `SingularHomology.IsAcyclicProductOver.isBijectiveOver`: products with acyclic spaces.
-/

open CategoryTheory Limits AlgebraicTopology Function Set

noncomputable section

namespace SingularHomology

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {p : C(X, S)} {O O' : Set S}

/-- The map `p` is **bijective on integral homology over** the set `O`. -/
def IsBijectiveOver (p : C(X, S)) (O : Set S) : Prop :=
  ∀ k, Bijective (subspaceHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) p (mapsTo_preimage p O) k)

namespace IsBijectiveOver

/-- Two open sets and the sets over them. -/
theorem isCoverSquare (p : C(X, S)) (hO : IsOpen O) (hO' : IsOpen O') :
    IsCoverSquare (p ⁻¹' (O ∩ O')) (p ⁻¹' O) (p ⁻¹' O') (p ⁻¹' (O ∪ O')) :=
  ⟨hO.preimage p.continuous, hO'.preimage p.continuous, rfl, rfl⟩

/-- A map that is bijective on homology over two open sets and their intersection is so over the
union. -/
theorem union (hO : IsOpen O) (hO' : IsOpen O') (h : IsBijectiveOver p O)
    (h' : IsBijectiveOver p O') (hi : IsBijectiveOver p (O ∩ O')) : IsBijectiveOver p (O ∪ O') :=
  IsCoverSquare.bijective_map_union _ (isCoverSquare p hO hO') ⟨hO, hO', rfl, rfl⟩ p
    (mapsTo_preimage p O) (mapsTo_preimage p O') hi h h'

/-- A map that is bijective on homology over the union of two open sets and over their intersection
is so over each of the two. -/
theorem of_union (hO : IsOpen O) (hO' : IsOpen O') (h : IsBijectiveOver p (O ∪ O'))
    (hi : IsBijectiveOver p (O ∩ O')) : IsBijectiveOver p O :=
  IsCoverSquare.bijective_map_left _ (isCoverSquare p hO hO') ⟨hO, hO', rfl, rfl⟩ p
    (mapsTo_preimage p O) (mapsTo_preimage p O') hi h

/-- A map that is bijective on homology over each of a family of disjoint open sets is so over their
union. -/
theorem iUnion {ι : Type*} {O : ι → Set S} (hO : ∀ i, IsOpen (O i))
    (hd : Pairwise (Function.onFun Disjoint O)) (h : ∀ i, IsBijectiveOver p (O i)) :
    IsBijectiveOver p (⋃ i, O i) := by
  classical
  intro k
  have key : ∀ (A : Set X) (_ : A = ⋃ i, p ⁻¹' O i) (hm : MapsTo p A (⋃ i, O i)),
      Bijective (subspaceHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) p hm k) := by
    rintro _ rfl hm
    have h1 := bijective_toModule_homologyMap_iUnion ℤ (fun i => p ⁻¹' O i)
      (fun i j hij => (hd hij).preimage p) (fun i => ⟨p ⁻¹' O i, (hO i).preimage p.continuous,
        inter_eq_left.2 (subset_iUnion (fun i => p ⁻¹' O i) i)⟩) k
    have h2 := bijective_toModule_homologyMap_iUnion ℤ O hd
      (fun i => ⟨O i, hO i, inter_eq_left.2 (subset_iUnion O i)⟩) k
    let f := fun i => subspaceHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) p
      (mapsTo_preimage p (O i)) k
    have hf : Bijective (DirectSum.lmap f) :=
      ⟨(DirectSum.lmap_injective f).2 fun i => (h i k).1,
        (DirectSum.lmap_surjective f).2 fun i => (h i k).2⟩
    have e : subspaceHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) p hm k ∘ₗ
        DirectSum.toModule ℤ ι _ (fun i => subspaceHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (ContinuousMap.id X) (mapsTo_id_iUnion (fun i => p ⁻¹' O i) i) k) =
        DirectSum.toModule ℤ ι _ (fun i => subspaceHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (ContinuousMap.id S) (mapsTo_id_iUnion O i) k) ∘ₗ DirectSum.lmap f := by
      refine DirectSum.linearMap_ext ℤ fun i => LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof, DirectSum.lmap_lof, f]
      rw [subspaceHomologyMap_comp_apply, subspaceHomologyMap_comp_apply]
      rfl
    have h3 : Bijective (subspaceHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) p hm k ∘ₗ
        DirectSum.toModule ℤ ι _ (fun i => subspaceHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (ContinuousMap.id X) (mapsTo_id_iUnion (fun i => p ⁻¹' O i) i) k)) := by
      rw [e]
      exact h2.comp hf
    exact (Bijective.of_comp_iff _ h1).1 h3
  exact key _ preimage_iUnion _

end IsBijectiveOver

/-- Over the set `O` the map `p` is the projection from the product of `O` with an **acyclic**
space. -/
def IsAcyclicProductOver (p : C(X, S)) (O : Set S) : Prop :=
  ∃ (P : Type) (_ : TopologicalSpace P) (e : P × O ≃ₜ p ⁻¹' O), PathConnectedSpace P ∧
    (∀ k : ℕ, k ≠ 0 → IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of P))) ∧ ∀ x, p (e x) = x.2

namespace IsAcyclicProductOver

/-- Such a map is bijective on homology over the set. -/
theorem isBijectiveOver (h : IsAcyclicProductOver p O) : IsBijectiveOver p O := by
  obtain ⟨P, _, e, _, hP, he⟩ := h
  exact bijective_map_of_conj _ (restrictPair p (mapsTo_preimage p O))
    (ContinuousMap.snd : C(P × O, O)) e.symm (Homeomorph.refl O)
    (fun x => Subtype.ext ((he (e.symm x)).symm.trans (congrArg (fun z : p ⁻¹' O => p z)
      (e.apply_symm_apply x))))
    (bijective_map_snd ℤ ULift.moduleEquiv.toModuleIso P O hP)

/-- A product over a set is a product over every smaller set. -/
theorem mono (h : IsAcyclicProductOver p O) (hO : O' ⊆ O) : IsAcyclicProductOver p O' := by
  obtain ⟨P, _, e, hP, hk, he⟩ := h
  have hs (w : p ⁻¹' O) : (e.symm w).2 = (p w : S) :=
    (he (e.symm w)).symm.trans (congrArg (fun z : p ⁻¹' O => p z) (e.apply_symm_apply w))
  have hc : Continuous fun x : P × O' => e (x.1, inclusion hO x.2) :=
    e.continuous.comp (continuous_fst.prodMk ((continuous_inclusion hO).comp continuous_snd))
  have hm (x : P × O') : (e (x.1, inclusion hO x.2) : X) ∈ p ⁻¹' O' := by
    rw [mem_preimage, he]
    exact x.2.2
  refine ⟨P, inferInstance,
    { toFun x := ⟨e (x.1, inclusion hO x.2), hm x⟩
      invFun w := ((e.symm (inclusion (preimage_mono hO) w)).1, ⟨p w, w.2⟩)
      left_inv x := ?_
      right_inv w := ?_
      continuous_toFun := (continuous_subtype_val.comp hc).subtype_mk hm
      continuous_invFun := (continuous_fst.comp (e.symm.continuous.comp (continuous_inclusion
        (preimage_mono hO)))).prodMk ((p.continuous.comp continuous_subtype_val).subtype_mk _) },
    hP, hk, fun x => he _⟩
  · have h1 := congrArg Prod.fst (e.symm_apply_apply (x.1, inclusion hO x.2))
    exact Prod.ext h1 (Subtype.ext (he _))
  · have h1 : ((e.symm (inclusion (preimage_mono hO) w)).1, inclusion hO ⟨p w, w.2⟩) =
        e.symm (inclusion (preimage_mono hO) w) :=
      Prod.ext rfl (Subtype.ext (hs (inclusion (preimage_mono hO) w)).symm)
    have h2 := congrArg Subtype.val ((congrArg e h1).trans (e.apply_symm_apply _))
    exact Subtype.ext h2

end IsAcyclicProductOver

end SingularHomology

end
