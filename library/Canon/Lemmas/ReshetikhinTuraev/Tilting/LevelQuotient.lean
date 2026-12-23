/-
The simple classes of the semisimple quotient of the tilting modules at a level.
-/
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.Tilting.General.Indecomposable
import Canon.Lemmas.Tilting.Modular.RootOfUnity
import Canon.RootSystem.Alcove
import Canon.RootSystem.LacingNumber
import Canon.RootSystem.LevelWeights
import Canon.TensorCat.Simples

/-!
# Indexing the simple classes at a level

A set of weights whose indecomposable tilting modules have simple, pairwise different images
exhausting the simple objects of a category indexes its simple classes, and the alcove at
`m (k + h^∨)`, for the lacing number `m`, is the set of weights of level `k`.

## Main statements

* `Tilting.exists_simpleClass_equiv_of_indexing`: the indexing of the simple classes.
* `Tilting.alcove_lacingNumber_mul_eq_levelWeights`: the alcove at `m (k + h^∨)` is `P_k`.
-/

open QuantumGroup CategoryTheory MonoidalCategory

namespace Tilting

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- If the indecomposable tilting modules of highest weight in `S` exist and have simple images in
a category, different weights give different images, and every simple object is one of the images,
then `S` indexes the simple classes of that category. -/
theorem exists_simpleClass_equiv_of_indexing (hC : C.IsFiniteType) {ζ : ℂˣ} {Q : Type*} [Category Q]
    [Limits.HasZeroMorphisms Q] (F : (isTilting C ζ).FullSubcategory ⥤ Q) (S : Set (I → ℤ))
    (h1 : ∀ x ∈ S,
      (∃ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj) ∧
      ∀ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj →
        Simple (F.obj T))
    (h2 : ∀ x ∈ S, ∀ y ∈ S, ∀ T T' : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj → IsIndecomposableTilting C ζ y T'.obj →
      Nonempty (F.obj T ≅ F.obj T') → x = y)
    (h3 : ∀ X : Q, Simple X → ∃ x ∈ S, ∃ T : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj ∧ Nonempty (X ≅ F.obj T)) :
    ∃ e : S ≃ TensorCat.SimpleClass Q, ∀ x : S, ∃ T : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ (x : I → ℤ) T.obj ∧ Nonempty ((e x).out ≅ F.obj T) := by
  choose T hT using fun x : S => (h1 x x.2).1
  have hs : ∀ x : S, Simple (F.obj (T x)) := fun x => (h1 x x.2).2 (T x) (hT x)
  let e : S → TensorCat.SimpleClass Q := fun x => @TensorCat.SimpleClass.mk _ _ _ _ (hs x)
  have hout : ∀ x, Nonempty ((e x).out ≅ F.obj (T x)) := fun x => by
    have h := Quotient.mk_out (s := TensorCat.simpleSetoid Q) ⟨F.obj (T x), hs x⟩
    exact h
  refine ⟨Equiv.ofBijective e ⟨fun x y hxy => ?_, fun a => ?_⟩, fun x => ⟨T x, hT x, hout x⟩⟩
  · exact Subtype.ext (h2 x x.2 y y.2 (T x) (T y) (hT x) (hT y)
      (Quotient.exact (s := TensorCat.simpleSetoid Q) hxy))
  · obtain ⟨x, hx, T', hT', ⟨i⟩⟩ := h3 a.out inferInstance
    obtain ⟨j⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ hC (hT ⟨x, hx⟩) hT'
    refine ⟨⟨x, hx⟩, ?_⟩
    rw [← Quotient.out_eq (s := TensorCat.simpleSetoid Q) a]
    exact Quotient.sound (s := TensorCat.simpleSetoid Q)
      ⟨F.mapIso ((isTilting C ζ).isoMk j) ≪≫ i.symm⟩

/-- The alcove at `m (k + h^∨)` is the set of weights of level `k`. -/
theorem alcove_lacingNumber_mul_eq_levelWeights (hC : C.IsSimple) (k : ℕ) :
    C.alcove (C.lacingNumber * (k + C.dualCoxeterNumber)) = C.levelWeights k := by
  rw [CartanDatum.alcove, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hC.lacingNumber_pos,
    CartanDatum.levelWeights_eq_alcoveLong, CartanDatum.alcoveLong]

end Tilting
