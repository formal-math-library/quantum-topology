import Canon.Lemmas.StatementNotions.Supercohomology.InvertibleContexts
import Canon.Lemmas.StatementNotions.Supercohomology.SuperCorners

/-!
# Contexts of super vector spaces with invertible morphisms

The connective cover of the Witt space is the superspace of the simplicial category of contexts all
of whose objects are copies of super vector spaces and in which any two objects are joined by an
invertible morphism.

## Main definitions

* `StatementNotions.invertibleContexts`: this simplicial category with its involution, the parity.

## Main results

* `StatementNotions.areEquivalent_invertibleContexts`: it is the connective cover.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherFusion
open FurtherProofs FurtherProofs.FiniteSets FurtherProofs.MultifusionClassification
open CobordismSingularities.Pullback SSet.modelCategoryQuillen

namespace FurtherProofs.MultifusionClassification.InvolutiveCat

/-- A weak equivalence restricts to components. -/
theorem isWeakEquivalence_fullMap {C D : InvolutiveCat.{u}} {P : ObjectProperty C.carrier}
    {Q : ObjectProperty D.carrier} {G : C ⟶ D} (hG : IsWeakEquivalence (nerveMap G.1))
    (h : ∀ x, P x ↔ Q (G.1.obj x)) (hQ : ∀ {x y : D.carrier}, (x ⟶ y) → (Q x ↔ Q y)) :
    IsWeakEquivalence (nerveMap (fullMap G fun x => (h x).1).1) := by
  let p : nerve (C.full P).carrier ⟶ nerve C.carrier := nerveMap P.ι
  let q : nerve (D.full Q).carrier ⟶ nerve D.carrier := nerveMap Q.ι
  have hp : IsComponentwiseMono p := isComponentwiseMono_nerveMap_ι fun f => by
    rw [h, h]
    exact hQ (G.1.map f)
  have hq : IsComponentwiseMono q := isComponentwiseMono_nerveMap_ι hQ
  have := fibration_of_isComponentwiseMono hq
  have sq := isPullback_of_isComponentwiseMono (a := nerveMap (fullMap G fun x => (h x).1).1)
    (g := nerveMap G.1) hq hp rfl fun y ⟨z, hz⟩ => ⟨P.lift y fun i => (h _).2 (by
      rw [Subsingleton.elim (α := Fin 1) i 0]
      exact (congrArg (fun g => Q (g.obj 0)) hz).mp (z.obj 0).2), rfl⟩
  exact ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ hG).1
    (isHomotopyPullback_of_fibration sq)).2

end FurtherProofs.MultifusionClassification.InvolutiveCat

namespace StatementNotions

open InvolutiveCat

/-- The contexts of invertible bimodules on finite sets with the parity. -/
noncomputable def bimoduleContexts : FiniteSetsᵒᵖ ⥤ InvolutiveCat.{1} where
  obj S :=
    { carrier := BimoduleContext ℂ S.unop.last
      involution := BimoduleContext.parityAction S.unop.last }
  map f := ⟨BimoduleContext.reindex f.unop, fun _ => rfl⟩
  map_id S := Subtype.ext (BimoduleContext.reindex_id S.unop.last)
  map_comp f g := Subtype.ext (BimoduleContext.reindex_comp g.unop f.unop)

/-- The contexts of super vector spaces, with zero objects. -/
noncomputable def superBimodules : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{1} :=
  fullDiagram (ofSimplex.op ⋙ bimoduleContexts)
    (fun n => BimoduleContext.isSuper (k := ℂ) (n := n.unop.len))
    fun _ _ f (_ : BimoduleContext ℂ _) h i => h (f.unop.toOrderHom i)

/-- The contexts of super vector spaces with an invertible morphism between any two objects, as a
simplicial category with an involution. -/
noncomputable def invertibleContexts : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{1} :=
  fullDiagram (ofSimplex.op ⋙ bimoduleContexts)
    (fun n => BimoduleContext.hasInvertible (k := ℂ) (n := n.unop.len))
    fun _ _ f (_ : BimoduleContext ℂ _) h => ⟨fun i => h.1 (f.unop.toOrderHom i),
      fun i j => h.2 (f.unop.toOrderHom i) (f.unop.toOrderHom j)⟩

/-- Strings of Witt equivalences between super vector spaces as contexts. -/
noncomputable def toSuperBimodules : superContexts ⟶ superBimodules where
  app n := fullMap (P := pointwise contexts isSuper (ofSimplex.op.obj n))
    (⟨BimoduleContext.ofWitt ℂ n.unop.len, fun _ => rfl⟩ :
      contexts.obj (ofSimplex.op.obj n) ⟶ bimoduleContexts.obj (ofSimplex.op.obj n)) fun _ h => h
  naturality _ _ _ := rfl

/-- The contexts with invertible morphisms among all. -/
noncomputable def invertibleContextsι : invertibleContexts ⟶ superBimodules where
  app n := fullMap (C := bimoduleContexts.obj (ofSimplex.op.obj n)) (𝟙 _) fun _ h => h.1
  naturality _ _ _ := rfl

theorem isEquivariantWeakEquivalence_invertibleContextsι : IsEquivariantWeakEquivalence
    (Superspace.diagonal.map (Functor.whiskerRight invertibleContextsι InvolutiveCat.superspace)) :=
  Superspace.isEquivariantWeakEquivalence_diagonal_map _ fun _ =>
    BimoduleContext.isWeakEquivalence_hasInvertible

theorem isEquivariantWeakEquivalence_toSuperBimodules : IsEquivariantWeakEquivalence
    (Superspace.diagonal.map (Functor.whiskerRight toSuperBimodules InvolutiveCat.superspace)) := by
  refine Superspace.isEquivariantWeakEquivalence_diagonal_map _ fun n => ?_
  have h := isWeakEquivalence_fullMap (P := pointwise contexts isSuper (ofSimplex.op.obj n))
    (Q := (BimoduleContext.isSuper : ObjectProperty (BimoduleContext ℂ n.unop.len)))
    (G := (⟨BimoduleContext.ofWitt ℂ n.unop.len, fun _ => rfl⟩ :
      contexts.obj (ofSimplex.op.obj n) ⟶ bimoduleContexts.obj (ofSimplex.op.obj n)))
    (BimoduleContext.isWeakEquivalence_ofWitt ℂ n.unop.len)
    (fun _ => Iff.rfl) fun f => forall_congr' fun i =>
      BimoduleContext.isEquivalence_central_iff (.of_hom f) i
  exact h

/-- **The contexts of super vector spaces with invertible morphisms** between any two objects are
the connective cover of the Witt space. -/
theorem areEquivalent_invertibleContexts : Superspace.AreEquivalent
    (Superspace.diagonal.obj (invertibleContexts ⋙ InvolutiveCat.superspace)) wittCover :=
  .trans _ _ _ (.rel _ _ ⟨_, isEquivariantWeakEquivalence_invertibleContextsι⟩) (.trans _ _ _
    (.symm _ _ (.rel _ _ ⟨_, isEquivariantWeakEquivalence_toSuperBimodules⟩))
      (.rel _ _ ⟨_, isEquivariantWeakEquivalence_toWittCover⟩))

end StatementNotions
