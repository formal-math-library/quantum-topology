import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BimoduleQuasiInverse
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdgeEnds

/-!
# Invertible morphisms of edges and composition of transformations

The morphism of collages of a bimodule functor has an inverse up to icons fixing the ends exactly
when the functor is an equivalence of bimodule categories, and any inverse at all, whatever its
ends, suffices. Horizontal composites of transformations are horizontal composites of icons.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction Simplicial

namespace Canon

universe w

namespace CollageHom

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}

/-- The components of morphisms and icons at a pair of points. -/
def componentFunctor (i j : P) (h : i ≤ j) : CollageHom B B' ⥤ (B.Cell i j h ⥤ B'.Cell i j h) where
  obj F := F.app i j h
  map η := η.app i j h

theorem eqToHom_component {F G : CollageHom B B'} (p : F = G) (i j : P) (h : i ≤ j) :
    (eqToHom p).app i j h = eqToHom (congrArg (fun K : CollageHom B B' ↦ K.app i j h) p) := by
  subst p
  rfl

/-- A morphism with a left and a right inverse up to icons consists of equivalences. -/
theorem isEquivalence_of_iso_id {F : CollageHom B B'} {G G' : CollageHom B' B}
    (u : F.comp G ≅ id B) (v : G'.comp F ≅ id B') (i j : P) (h : i ≤ j) :
    (F.app i j h).IsEquivalence := by
  have a : F.app i j h ⋙ G.app i j h ≅ 𝟭 _ := (componentFunctor i j h).mapIso u
  have b : G'.app i j h ⋙ F.app i j h ≅ 𝟭 _ := (componentFunctor i j h).mapIso v
  have c : G.app i j h ≅ G'.app i j h :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight b.symm (G.app i j h) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (G'.app i j h) a ≪≫
        Functor.rightUnitor _
  exact (CategoryTheory.Equivalence.mk (F.app i j h) (G.app i j h) a.symm
    (Functor.isoWhiskerRight c _ ≪≫ b)).isEquivalence_functor

theorem fixesEnds_conj {C C' : CollageData k ⦋1⦌} {F F' G G' : CollageHom C C'} (p : F = F')
    (q : G = G') {η : F' ⟶ G'} (hη : FixesEnds η) :
    FixesEnds (eqToHom p ≫ η ≫ eqToHom q.symm) := by
  subst p q
  simpa using hη

end CollageHom

variable {k : Type w} [Field k] {A B : FiniteCode k}
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : A.Obj, PreservesFiniteColimits (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : B.Obj, PreservesFiniteColimits (tensorRight X)]
  {M N R : FiniteCode k} [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj]
  [MonoidalLeftAction A.Obj N.Obj] [MonoidalRightAction B.Obj N.Obj]
  [BimoduleCategory k A.Obj B.Obj N.Obj]
  [MonoidalLeftAction A.Obj R.Obj] [MonoidalRightAction B.Obj R.Obj]
  [BimoduleCategory k A.Obj B.Obj R.Obj]

namespace Collage

/-- A bimodule functor whose morphism of edges has inverses on both sides, up to icons, is an
equivalence of bimodule categories. -/
theorem isBimoduleEquivalence_of_iso_id {F : BimoduleFunctor k A.Obj B.Obj M.Obj N.Obj}
    {G G' : CollageHom (edge A B N) (edge A B M)}
    (u : (edgeMap F).comp G ≅ CollageHom.id (edge A B M))
    (v : G'.comp (edgeMap F) ≅ CollageHom.id (edge A B N)) : F.IsBimoduleEquivalence :=
  have : F.toFunctor.IsEquivalence :=
    CollageHom.isEquivalence_of_iso_id u v 0 1 (by decide)
  F.isBimoduleEquivalence_of_isEquivalence

/-- An equivalence of bimodule categories has an inverse up to icons fixing the ends. -/
theorem exists_inverse {F : BimoduleFunctor k A.Obj B.Obj M.Obj N.Obj}
    (hF : F.IsBimoduleEquivalence) :
    ∃ (G : BimoduleFunctor k A.Obj B.Obj N.Obj M.Obj)
      (u : (edgeMap F).comp (edgeMap G) ≅ CollageHom.id (edge A B M))
      (v : (edgeMap G).comp (edgeMap F) ≅ CollageHom.id (edge A B N)),
      CollageHom.FixesEnds u.hom ∧ CollageHom.FixesEnds v.hom := by
  obtain ⟨G, ⟨a⟩, ⟨b⟩⟩ := hF
  exact ⟨G,
    eqToIso (edgeMap_comp F G).symm ≪≫ (edgeFunctor A B M M).mapIso a ≪≫ eqToIso edgeMap_id,
    eqToIso (edgeMap_comp G F).symm ≪≫ (edgeFunctor A B N N).mapIso b ≪≫ eqToIso edgeMap_id,
    CollageHom.fixesEnds_conj (edgeMap_comp F G).symm edgeMap_id.symm (edgeIcon_fixesEnds a.hom),
    CollageHom.fixesEnds_conj (edgeMap_comp G F).symm edgeMap_id.symm (edgeIcon_fixesEnds b.hom)⟩

/-- A bimodule functor is an equivalence of bimodule categories exactly when its morphism of
edges has inverses on both sides up to icons. -/
theorem isBimoduleEquivalence_iff (F : BimoduleFunctor k A.Obj B.Obj M.Obj N.Obj) :
    F.IsBimoduleEquivalence ↔ ∃ G G' : CollageHom (edge A B N) (edge A B M),
      Nonempty ((edgeMap F).comp G ≅ CollageHom.id (edge A B M)) ∧
        Nonempty (G'.comp (edgeMap F) ≅ CollageHom.id (edge A B N)) := by
  refine ⟨fun hF ↦ ?_, fun ⟨_, _, ⟨u⟩, ⟨v⟩⟩ ↦ isBimoduleEquivalence_of_iso_id u v⟩
  obtain ⟨G, u, v, -⟩ := exists_inverse hF
  exact ⟨_, _, ⟨u⟩, ⟨v⟩⟩

/-- A horizontal composite of transformations is the horizontal composite of their icons. -/
theorem edgeIcon_hcomp {F F' : BimoduleFunctor k A.Obj B.Obj M.Obj N.Obj}
    {G G' : BimoduleFunctor k A.Obj B.Obj N.Obj R.Obj} (η : F ⟶ F') (θ : G ⟶ G')
    (ζ : F.comp G ⟶ F'.comp G')
    (hζ : ∀ m : M.Obj, ζ.toNatTrans.app m =
      G.toFunctor.map (η.toNatTrans.app m) ≫ θ.toNatTrans.app (F'.toFunctor.obj m)) :
    edgeIcon ζ = eqToHom (edgeMap_comp F G) ≫
      CollageHom.hcomp (edgeIcon η) (edgeIcon θ) ≫ eqToHom (edgeMap_comp F' G').symm := by
  refine CollageHom.hom_ext fun i j h ↦ ?_
  change _ = (eqToHom (edgeMap_comp F G)).app i j h ≫
    ((CollageHom.hcomp (edgeIcon η) (edgeIcon θ)).app i j h ≫
      (eqToHom (edgeMap_comp F' G').symm).app i j h)
  rw [CollageHom.eqToHom_component, CollageHom.eqToHom_component]
  refine Eq.symm ?_
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  all_goals refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  · ext X
    exact Category.id_comp _
  · ext m
    exact ((θ.toNatTrans.naturality _).symm.trans rfl).trans (hζ m).symm
  · ext X
    exact Category.id_comp _

end Collage

end Canon

end
