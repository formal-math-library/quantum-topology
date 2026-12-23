/-
Linear local trivializations with a fibre of finite dimension make a vector bundle.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.Basic

/-!
# Vector bundles from linear local trivializations

Let `E` be a family of vector spaces over a base `B`, with a topology on each fibre and on the
total space, and let the model fibre `F` have finite dimension.  If every fibre has the topology
of a subspace of the total space and every point of `B` has a neighbourhood over which there is
a trivialization that is linear on the fibres, then `E` is a vector bundle: the coordinate
changes between such trivializations are continuous maps into the space of continuous linear
maps of `F`, because on a space of finite dimension this follows from continuity on each vector.

## Main results

* `Bundle.Trivialization.continuousOn_coordChangeL_of_finiteDimensional`: the coordinate change
  of two linear trivializations is continuous.
* `Bundle.exists_vectorBundle_of_trivialization`: the vector bundle structure.
-/

open Bundle Set Topology

namespace Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {B : Type*}
  [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {E : B → Type*} [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- The coordinate change between two trivializations that are linear on the fibres, with a
model fibre of finite dimension, is continuous as a map into the continuous linear maps of the
fibre. -/
theorem Trivialization.continuousOn_coordChangeL_of_finiteDimensional
    (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜] :
    ContinuousOn (fun b ↦ (e.coordChangeL 𝕜 e' b : F →L[𝕜] F)) (e.baseSet ∩ e'.baseSet) := by
  rw [continuousOn_clm_apply]
  intro y
  have h : ContinuousOn (fun b ↦ (e' (TotalSpace.mk' F b (e.symm b y))).2)
      (e.baseSet ∩ e'.baseSet) := by
    refine (e'.continuousOn.comp (e.continuousOn_symm.comp
      (Continuous.prodMk_left y).continuousOn fun b hb ↦ ?_) fun b hb ↦ ?_).snd
    · exact mk_mem_prod hb.1 (mem_univ y)
    · exact e'.mem_source.2 hb.2
  refine h.congr fun b hb ↦ ?_
  exact e.coordChangeL_apply e' hb y

variable [∀ b, TopologicalSpace (E b)]

/-- A family of vector spaces with a topology on the total space is a vector bundle as soon as
every fibre has the topology of a subspace of the total space and every point of the base has a
neighbourhood with a trivialization that is linear on the fibres, provided that the model fibre
has finite dimension: the coordinate changes are then continuous. -/
theorem exists_vectorBundle_of_trivialization
    (hind : ∀ b, IsInducing (TotalSpace.mk b : E b → TotalSpace F E))
    (htriv : ∀ b, ∃ e : Trivialization F (π F E), b ∈ e.baseSet ∧ e.IsLinear 𝕜) :
    ∃ _ : FiberBundle F E, VectorBundle 𝕜 F E := by
  choose e he hlin using htriv
  let fb : FiberBundle F E :=
    { totalSpaceMk_isInducing' := hind
      trivializationAtlas' := {e | e.IsLinear 𝕜}
      trivializationAt' := e
      mem_baseSet_trivializationAt' := he
      trivialization_mem_atlas' := hlin }
  refine ⟨fb, ?_⟩
  exact
    { trivialization_linear' := fun e he ↦ he.out
      continuousOn_coordChange' := fun e e' he he' ↦ by
        have : e.IsLinear 𝕜 := he.out
        have : e'.IsLinear 𝕜 := he'.out
        exact e.continuousOn_coordChangeL_of_finiteDimensional e' }

end Bundle
