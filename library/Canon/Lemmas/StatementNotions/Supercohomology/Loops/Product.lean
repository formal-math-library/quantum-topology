import Canon.Lemmas.HigherCat.LoopClasses
import Canon.Lemmas.StatementNotions.Supercohomology.SumMap

/-!
# Loops in a product

The maps of superspaces to a product are the pairs of maps.  So the loops in the space of these maps
are the pairs of loops.

## Main definitions

* `HigherFusion.Superspace.prodLift f g`: the map to a product with given components.

## Main results

* `HigherFusion.Superspace.bijective_mapSpace_prod`: the maps to a product are the pairs of maps.
* `StatementNotions.bijective_mapAut_prod`: the loops in a product of spaces are the pairs of loops.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace StatementNotions

section

variable {M A B : SSet.{u}} [SSet.Quasicategory M] [SSet.Quasicategory A] [SSet.Quasicategory B]
  {p : M ⟶ A} {q : M ⟶ B} (h : ∀ n, Function.Bijective fun s : M.obj n => (p.app n s, q.app n s))

include h

/-- The morphisms of the homotopy category of a product. -/
theorem bijective_hoMap_prod (x y : M _⦋0⦌) : Function.Bijective
    fun m : hoVertex x ⟶ hoVertex y => ((hoMap p).map m, (hoMap q).map m) := by
  have hδ {n : ℕ} {s : M _⦋n + 1⦌} {t : M _⦋n⦌} {j : Fin (n + 2)}
      (h1 : A.δ j (p.app _ s) = p.app _ t) (h2 : B.δ j (q.app _ s) = q.app _ t) : M.δ j s = t :=
    (h _).1 (Prod.ext ((NatTrans.naturality_apply p (SimplexCategory.δ j).op s).trans h1)
      ((NatTrans.naturality_apply q (SimplexCategory.δ j).op s).trans h2))
  constructor
  · intro m m' hm
    obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
    obtain ⟨e', rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m'
    have key {A : SSet.{u}} [SSet.Quasicategory A] (p : M ⟶ A)
        (h : edgeHom (e.map p) = edgeHom (e'.map p)) :
        Nonempty (SSet.Edge.CompStruct (e.map p) (.id _) (e'.map p)) :=
      (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).2
        ((congrArg (_ ≫ ·) (edgeHom_eq_id (.id _) rfl)).trans ((Category.comp_id _).trans h))
    obtain ⟨a⟩ := key p (congrArg Prod.fst hm)
    obtain ⟨b⟩ := key q (congrArg Prod.snd hm)
    obtain ⟨s, hs⟩ := (h _).2 (a.simplex, b.simplex)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hs
    have hid : edgeHom e = edgeHom e ≫ edgeHom (.id y) :=
      (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (edgeHom_eq_id (.id y) rfl).symm)
    refine hid.trans (edgeHom_comp_of_triangle s e (.id y) e' (hδ ?_ ?_) (hδ ?_ ?_) (hδ ?_ ?_))
    · exact (congrArg _ h1).trans a.d₂
    · exact (congrArg _ h2).trans b.d₂
    · exact (congrArg _ h1).trans (a.d₀.trans (NatTrans.naturality_apply p _ y).symm)
    · exact (congrArg _ h2).trans (b.d₀.trans (NatTrans.naturality_apply q _ y).symm)
    · exact (congrArg _ h1).trans a.d₁
    · exact (congrArg _ h2).trans b.d₁
  · rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq a
    obtain ⟨b, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq b
    obtain ⟨s, hs⟩ := (h _).2 (a.edge, b.edge)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hs
    refine ⟨edgeHom (SSet.Edge.mk s (hδ ?_ ?_) (hδ ?_ ?_)), ?_⟩
    · exact (congrArg _ h1).trans a.src_eq
    · exact (congrArg _ h2).trans b.src_eq
    · exact (congrArg _ h1).trans a.tgt_eq
    · exact (congrArg _ h2).trans b.tgt_eq
    · exact Prod.ext (congrArg edgeHom (SSet.Edge.ext h1)) (congrArg edgeHom (SSet.Edge.ext h2))

end

section

variable {M A B : SSet.{u}} [SSet.KanComplex M] [SSet.KanComplex A] [SSet.KanComplex B]
  {p : M ⟶ A} {q : M ⟶ B}

/-- The automorphisms of a point of a product. -/
theorem bijective_mapAut_prod
    (h : ∀ n, Function.Bijective fun s : M.obj n => (p.app n s, q.app n s)) (x : M _⦋0⦌) :
    Function.Bijective (((hoMap p).mapAut (hoVertex x)).prod ((hoMap q).mapAut (hoVertex x))) := by
  refine ⟨fun a b hab => Iso.ext ((bijective_hoMap_prod h x x).1 ?_), fun ⟨a, b⟩ => ?_⟩
  · exact Prod.ext (congrArg (fun c => c.1.hom) hab) (congrArg (fun c => c.2.hom) hab)
  · obtain ⟨m, hm⟩ := (bijective_hoMap_prod h x x).2 (a.hom, b.hom)
    have := isIso_of_kanComplex m
    exact ⟨asIso m, Prod.ext (Iso.ext (congrArg Prod.fst hm)) (Iso.ext (congrArg Prod.snd hm))⟩

end

end StatementNotions

namespace HigherFusion.Superspace

/-- The map of superspaces to a product with given components. -/
def prodLift {X Y Z : Superspace.{u}} (f : X ⟶ Y) (g : X ⟶ Z) : X ⟶ Y.prod Z where
  hom := CartesianMonoidalCategory.lift f.hom g.hom
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun n z x => Prod.ext
    ((isModHom_iff_smulApp _ _ _ _).1 f.isModHom n z x)
    ((isModHom_iff_smulApp _ _ _ _).1 g.isModHom n z x)

/-- The maps of superspaces to a product are the pairs of maps. -/
theorem bijective_mapSpace_prod (X Y Z : Superspace.{u}) [SSet.KanComplex Y.X]
    [SSet.KanComplex Z.X] (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun s : (mapSpace X (Y.prod Z)).obj n =>
      ((mapSpacePost X (prodFst Y Z)).app n s, (mapSpacePost X (prodSnd Y Z)).app n s) := by
  refine ⟨fun s t h => Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_)),
    fun s => ⟨pair s.1 s.2, rfl⟩⟩
  ext p
  exact Prod.ext (congrArg (fun r => r.1.1.app c b p) h) (congrArg (fun r => r.2.1.app c b p) h)

end HigherFusion.Superspace
