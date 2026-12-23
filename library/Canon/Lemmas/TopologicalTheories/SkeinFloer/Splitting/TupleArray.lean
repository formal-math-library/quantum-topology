/-
Tuples of elements of SL₂(ℂ) as arrays, and the tuples which factor through a homomorphism.
-/
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.StabilisedPrefix
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Tuples of matrices as arrays

The tuples of elements of `SL₂(ℂ)` form a closed subset of the arrays, those which kill the
relator lie in the twisted neighbourhood, and those which factor through a homomorphism onto a
free group are the values of words.

## Main results

* `FarTopology.SkeinFloer.factoringTuples_eq_range`
* `FarTopology.SkeinFloer.range_rep_eq_range_lift`
-/

open Set Topology Matrix
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ}

/-- A tuple of elements of `SL₂(ℂ)` as an array of numbers. -/
def tupleArray (z : Fin g ⊕ Fin g → SL(2, ℂ)) : SurfaceTuple g := fun s i j => (z s).1 i j

/-- The matrix at a generator of the array of a tuple is the element at it. -/
@[simp]
theorem matrixAt_tupleArray (z : Fin g ⊕ Fin g → SL(2, ℂ)) (s : Fin g ⊕ Fin g) :
    matrixAt (tupleArray z) s = (z s).1 := rfl

/-- The tuples of elements of `SL₂(ℂ)` form a closed subspace of the arrays. -/
theorem isClosedEmbedding_tupleArray :
    IsClosedEmbedding (tupleArray : (Fin g ⊕ Fin g → SL(2, ℂ)) → SurfaceTuple g) := by
  refine ⟨⟨IsInducing.piMap fun _ => IsInducing.subtypeVal, fun z w h => funext fun s =>
    Subtype.ext (congrFun h s)⟩, ?_⟩
  rw [show range (tupleArray : (Fin g ⊕ Fin g → SL(2, ℂ)) → SurfaceTuple g) =
      ⋂ s, (fun x : SurfaceTuple g => (matrixAt x s).det) ⁻¹' {1} from ?_]
  · exact isClosed_iInter fun s => isClosed_singleton.preimage
      (Continuous.matrix_det (continuous_apply s))
  · ext x
    simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨z, hz⟩ s => hz ▸ (z s).2, fun hx => ⟨fun s => ⟨matrixAt x s, hx s⟩, rfl⟩⟩

/-- The product of commutators of a tuple of elements of `SL₂(ℂ)` is the value of the relator. -/
theorem commutatorProduct_tupleArray (z : Fin g ⊕ Fin g → SL(2, ℂ)) :
    commutatorProduct (tupleArray z) = (FreeGroup.lift z (Surface.surfaceRelator g)).1 := by
  let c : SL(2, ℂ) →* Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun x => x.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  show _ = c _
  rw [Surface.surfaceRelator, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn,
    commutatorProduct, surfaceLetters, List.prod_flatten, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp [c, commutatorLetters, Matrix.mul_assoc]

/-- Tuples killing the relator lie in the twisted neighbourhood. -/
theorem tupleArray_mem_twistedNeighbourhood {z : Fin g ⊕ Fin g → SL(2, ℂ)}
    (hz : FreeGroup.lift z (Surface.surfaceRelator g) = 1) :
    tupleArray z ∈ twistedNeighbourhood g := by
  refine ⟨fun s => (z s).2, ?_⟩
  rw [commutatorProduct_tupleArray, hz]
  exact one_mem_sliceDomain

/-- The tuples factoring through a homomorphism are the values of the representations. -/
theorem factoringTuples_eq_range {π : Type*} [Group π]
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π) :
    factoringTuples ι =
      range fun (ρ : π →* SL(2, ℂ)) => tupleArray fun s => ρ (ι (PresentedGroup.of s)) := by
  ext x
  refine ⟨fun ⟨_, ρ, hρ⟩ => ⟨ρ, funext fun s => (hρ s).symm⟩, ?_⟩
  rintro ⟨ρ, rfl⟩
  refine ⟨tupleArray_mem_twistedNeighbourhood ?_, ρ, fun s => rfl⟩
  have h : (ρ.comp ι).comp (PresentedGroup.mk
      ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g)))) =
        FreeGroup.lift fun s => ρ (ι (PresentedGroup.of s)) :=
    FreeGroup.ext_hom _ _ fun s => by simp [PresentedGroup.of]
  rw [← h, MonoidHom.comp_apply, PresentedGroup.one_of_mem (mem_singleton _), map_one]

/-- The representations of a group identified with a free group are the values of a tuple. -/
theorem range_rep_eq_range_lift {π A : Type*} [Group π] [Group A] {κ ι : Type*}
    (φ : π ≃* FreeGroup κ) (s : ι → π) :
    (range fun (ρ : π →* A) (j : ι) => ρ (s j)) =
      range fun (y : κ → A) (j : ι) => FreeGroup.lift y (φ (s j)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨ρ, rfl⟩
    refine ⟨fun i => ρ (φ.symm (FreeGroup.of i)), funext fun j => ?_⟩
    dsimp only
    rw [show (FreeGroup.lift fun i => ρ (φ.symm (FreeGroup.of i))) = ρ.comp φ.symm.toMonoidHom from
      FreeGroup.ext_hom _ _ fun i => by simp, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
  · rintro _ ⟨y, rfl⟩
    exact ⟨(FreeGroup.lift y).comp φ.toMonoidHom, rfl⟩

end FarTopology.SkeinFloer
