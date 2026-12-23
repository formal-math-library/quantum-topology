/-
The disjoint union of two principal bundles.
-/
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Mathlib.Algebra.Group.Action.Sum

/-!
# The disjoint union of two principal bundles

The disjoint union of two principal bundles with the same group is a principal bundle over the
disjoint union of the bases: a local trivialisation of one of them is one of the union.

## Main definitions and results

* `FurtherTheory.exists_trivialization_extend`: a local trivialisation over an open subset.
* `FurtherTheory.sumBundle`: the disjoint union of two principal bundles.
-/

open Bundle MulOpposite Set Function Topology

noncomputable section

universe u

namespace FurtherTheory

section Extend

variable {F X X' B B' : Type*} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace B] [TopologicalSpace B'] {ρ : X → B} {σ : X' → B'} {f : X → X'} {φ : B → B'}

/-- A local trivialisation of the part of a map over an open subset of the base is one of the
map. -/
theorem exists_trivialization_extend (hf : IsOpenEmbedding f) (hφ : IsOpenEmbedding φ)
    (h : ∀ x, σ (f x) = φ (ρ x)) (hr : ∀ x b, σ x = φ b → x ∈ range f) [Nonempty X]
    (e : Trivialization F ρ) :
    ∃ e' : Trivialization F σ, e'.baseSet = φ '' e.baseSet ∧ e'.source = f '' e.source ∧
      e'.target = Prod.map φ id '' e.target ∧ (∀ x, e' (f x) = Prod.map φ id (e x)) ∧
      ∀ z, e'.toOpenPartialHomeomorph.symm (Prod.map φ id z) =
        f (e.toOpenPartialHomeomorph.symm z) := by
  have hι : IsOpenEmbedding (Prod.map φ (id : F → F)) := hφ.prodMap .id
  have : Nonempty X' := .map f ‹_›
  have : Nonempty (B × F) := .map e ‹_›
  have hs : f '' e.source = σ ⁻¹' (φ '' e.baseSet) := by
    rw [e.source_eq]
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ρ x, hx, (h x).symm⟩
    · rintro ⟨b, hb, hx⟩
      obtain ⟨x, rfl⟩ := hr x b hx.symm
      exact ⟨x, by rwa [mem_preimage, ← hφ.injective (hx.trans (h x))], rfl⟩
  refine ⟨
    { toOpenPartialHomeomorph := ((e.toOpenPartialHomeomorph.lift_openEmbedding hf).symm
        |>.lift_openEmbedding hι).symm
      baseSet := φ '' e.baseSet
      open_baseSet := hφ.isOpenMap _ e.open_baseSet
      source_eq := hs
      target_eq := ?_
      proj_toFun := ?_ }, rfl, rfl, rfl, fun x => ?_, fun z => ?_⟩
  · show Prod.map φ id '' e.target = _
    rw [e.target_eq, prodMap_image_prod, image_id]
  · rintro _ ⟨x, hx, rfl⟩
    show (Prod.map φ id (e.toOpenPartialHomeomorph.lift_openEmbedding hf (f x))).1 = _
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply, h]
    exact congrArg φ (e.coe_fst hx)
  · show Prod.map φ id (e.toOpenPartialHomeomorph.lift_openEmbedding hf (f x)) = _
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl
  · exact OpenPartialHomeomorph.lift_openEmbedding_apply _ hι

end Extend

variable {G : Type*} [TopologicalSpace G] [Group G] {B B' : Type*} [TopologicalSpace B]
  [TopologicalSpace B'] (P : PrincipalBundle.{u} G B) (P' : PrincipalBundle.{u} G B')

/-- The disjoint union of two principal bundles. -/
@[reducible] def sumBundle : PrincipalBundle.{u} G (B ⊕ B') where
  E := P.E ⊕ P'.E
  continuousSMul := ⟨by
    rw [← (Homeomorph.prodSumDistrib (X := Gᵐᵒᵖ) (Y := P.E) (Z := P'.E)).symm.comp_continuous_iff']
    refine continuous_sum_dom.2 ⟨?_, ?_⟩
    · exact continuous_inl.comp continuous_smul
    · exact continuous_inr.comp continuous_smul⟩
  proj := Sum.map P.proj P'.proj
  proj_smul := by
    rintro g (p | p)
    · exact congrArg Sum.inl (P.proj_smul g p)
    · exact congrArg Sum.inr (P'.proj_smul g p)
  exists_trivialization := by
    rintro (b | b)
    · obtain ⟨e, hb, he⟩ := P.exists_trivialization b
      have : Nonempty P.E := ⟨(P.surjective_proj b).choose⟩
      obtain ⟨e', h1, h2, -, h4, -⟩ := exists_trivialization_extend
        (σ := Sum.map P.proj P'.proj) IsOpenEmbedding.inl IsOpenEmbedding.inl (fun _ => rfl)
        (by rintro (q | q) b h <;> simp at h ⊢) e
      refine ⟨e', h1 ▸ mem_image_of_mem _ hb, fun p hp g => ?_⟩
      rw [h2] at hp
      obtain ⟨p, hp, rfl⟩ := hp
      rw [Sum.smul_inl, h4, h4]
      exact he p hp g
    · obtain ⟨e, hb, he⟩ := P'.exists_trivialization b
      have : Nonempty P'.E := ⟨(P'.surjective_proj b).choose⟩
      obtain ⟨e', h1, h2, -, h4, -⟩ := exists_trivialization_extend
        (σ := Sum.map P.proj P'.proj) IsOpenEmbedding.inr IsOpenEmbedding.inr (fun _ => rfl)
        (by rintro (q | q) b h <;> simp at h ⊢) e
      refine ⟨e', h1 ▸ mem_image_of_mem _ hb, fun p hp g => ?_⟩
      rw [h2] at hp
      obtain ⟨p, hp, rfl⟩ := hp
      rw [Sum.smul_inr, h4, h4]
      exact he p hp g

end FurtherTheory
