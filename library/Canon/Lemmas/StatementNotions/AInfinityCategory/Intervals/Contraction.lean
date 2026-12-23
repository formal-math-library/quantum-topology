/-
The families of embeddings between two intervals are contractible.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Conjugation
import Canon.Lemmas.StatementNotions.OneBall.Contraction

/-!
# The embeddings between two intervals are contractible

The affine homeomorphisms of the unit interval to two others carry the contraction of its embeddings
in itself over to the embeddings between these intervals.

## Main definitions

* `PLBlob.intervalEmbeddings.contraction T J J'`: the contraction.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open StatementNotions.SimplicialMonoid

universe w u

noncomputable section

/-- A retract of a contractible simplicial set is contractible. -/
def SSet.Homotopy.retract {X Y : SSet.{u}} {v : X _⦋0⦌} (H : SSet.Homotopy (SSet.const v) (𝟙 X))
    (s : Y ⟶ X) (r : X ⟶ Y) (h : s ≫ r = 𝟙 Y) :
    SSet.Homotopy (SSet.const (r.app _ v)) (𝟙 Y) where
  h := s ▷ Δ[1] ≫ H.h ≫ r
  h₀ := by rw [SSet.ι₀_comp_assoc, H.h₀_assoc, SSet.const_comp, SSet.comp_const]; rfl
  h₁ := by rw [SSet.ι₁_comp_assoc, H.h₁_assoc, Category.id_comp, h]; rfl
  rel := by
    ext n x
    exact x.1.2.elim

namespace PLBlob.intervalEmbeddings

variable (T : Set (Icc (0 : ℝ) 1)) (J J' : OneBall)

/-- The families of embeddings of the unit interval in itself, carried over to `J` and `J'` by the
affine homeomorphisms. -/
def fromUnit : simplices.{0, w}.obj (embeddings T) ⟶ intervalEmbeddings.{w} T J J' where
  app _ := TypeCat.ofHom fun F => ULift.up
    ⟨fun p => (OneBall.param J').1 ∘ F.down.1 p ∘ (OneBall.param J).1.symm,
      (OneBall.param J').1.isPL.isPLFamily.comp
        (F.down.2.1.comp (OneBall.param J).1.symm.isPL.isPLFamily),
      fun p => ((OneBall.param J').2.strictMono_of_injective (EquivLike.injective _)).comp
        ((F.down.2.2.1 p).comp ((OneBall.monotone_symm _).strictMono_of_injective
          (EquivLike.injective (OneBall.param J).1.symm))),
      fun p t ht => congrArg (OneBall.param J').1 ((congrArg (F.down.1 p)
        ((OneBall.param J).1.symm_apply_apply t)).trans (F.down.2.2.2 p t ht))⟩

theorem toUnit_fromUnit : toUnit.{w} T J J' ≫ fromUnit T J J' = 𝟙 _ := by
  ext n F : 4
  refine ULift.ext _ _ (Subtype.ext (funext fun p => funext fun x => ?_))
  exact ((OneBall.param J').1.apply_symm_apply _).trans
    (congrArg (F.down.1 p) ((OneBall.param J).1.apply_symm_apply x))

/-- The simplicial set of embeddings of `J` in `J'` contracts to the affine homeomorphism. -/
def contraction : SSet.Homotopy (SSet.const ((fromUnit T J J').app _ (ULift.up 1)))
    (𝟙 (intervalEmbeddings.{w} T J J')) :=
  (embeddingsContraction T).retract (toUnit T J J') (fromUnit T J J') (toUnit_fromUnit T J J')

end PLBlob.intervalEmbeddings

end
