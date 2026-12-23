import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ContextEquivalences
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.SuperObject
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Dense

/-!
# Equivalences of the linear 3-categories of the Witt space

In the linear 3-categories of the Witt space every 1-morphism is up to retracts a factor of the
identity of any parallel one.  So their equivalences are dense embeddings.

## Main results

* `HigherFusion.WittObject.isDenseEmbedding`: this statement.
-/

universe w u

open CategoryTheory TensorCat FurtherNotions.MugerFibre
open FurtherProofs.MultifusionClassification (IsDenseEmbedding)

namespace HigherFusion.WittObject

variable {k : Type w} [Field k]

/-- The identity of a 1-morphism factors through any parallel one, up to retracts. -/
theorem exists_retract_id (Y : WittObject.{w, u} k) {i j : Y.index}
    (x z : Y.toCentralCat.toGrayCat.hom i j) :
    ∃ (l : z ⟶ x) (r : x ⟶ z), Nonempty (Retract (𝟙 z) (l ≫ r)) := by
  have := (Y.isMoritaSimplex.isFiniteSemisimple z x).1
  have := (Y.isMoritaSimplex.isFiniteSemisimple x z).1
  have h : (Y.toCentralCat.toGrayCat.hom i j).IsCondensate (fun _ : PUnit.{1} => x) z :=
    generates_single (E := (SuperVec k).1) (restrict (X := Y) ![i, j]) (i := 0) (j := 1) x z
  obtain ⟨l, r, s, t, h⟩ := ShortProofs.WeakEquivalence.isCondensate_const_iff.1 h
  exact ⟨l, r, ⟨⟨s, t, h⟩⟩⟩

/-- The equivalences of the linear 3-categories of the Witt space are dense embeddings. -/
theorem isDenseEmbedding {X Y : WittObject.{w, u} k} (f : X ⟶ Y) :
    IsDenseEmbedding f.toHom.functor := by
  have h (i j) (x y : X.toCentralCat.toGrayCat.hom i j) :
      ((f.toHom.functor.fn i j).map x y).IsEquivalence :=
    ShortProofs.HigherFusion.isEquivalence_map_of_endMap X.isMoritaSimplex.hasDuals
      (fun i => X.isMoritaSimplex.isFiniteSemisimple) X.isMoritaSimplex.generates_unit
      f.toHom.functor f.isWeakEquivalence i j x y
  refine ⟨fun x y => inferInstance, fun x y => inferInstance, fun {i j x y} g => ?_,
    fun {i j} z => ?_⟩
  · exact ⟨((f.toHom.functor.fn i j).map x y).objPreimage g, ⟨.ofIso
      (((f.toHom.functor.fn i j).map x y).objObjPreimageIso g).symm⟩⟩
  · obtain ⟨x⟩ := X.isMoritaSimplex.nonempty i j
    exact ⟨x, exists_retract_id Y (f.toHom.functor.obj i j x) z⟩

end HigherFusion.WittObject
