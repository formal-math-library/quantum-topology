import Canon.Lemmas.Tangle.Ribbon.UniquenessIso
import Canon.Published3.Tangle.StrandNatIso

/-!
# The natural isomorphism determined by an isomorphism at a strand

The natural isomorphism of functors on the presented ribbon category with a given component at a
strand is the official one, read along the isomorphism of this category with the category of framed
tangles.

## Main results

* `Published3.Links.StrandNatIso.isoNatIso_eq`: the two natural isomorphisms.
-/

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TangleB TangleB.RibbonCat

namespace Published3.Links.StrandNatIso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The natural isomorphism determined by an isomorphism at a strand.** -/
theorem isoNatIso_eq (F G : FT ⥤ C) [F.Braided] [G.Braided]
    (e : F.obj (FT.of [true]) ≅ G.obj (FT.of [true]))
    (he : F.map (FT.twist.hom.app (FT.of [true])) ≫ e.hom =
      e.hom ≫ G.map (FT.twist.hom.app (FT.of [true]))) (hF hG hθ) :
    isoNatIso (F := FT.classFunctor ⋙ F) (G := FT.classFunctor ⋙ G) e hF hG hθ =
      Functor.isoWhiskerLeft FT.classFunctor (strandNatIso true F G e he) := by
  obtain ⟨h', h⟩ := Classical.choose_spec (existsUnique_natIso true F G e he).exists
  have : NatTrans.IsMonoidal (strandNatIso true F G e he).hom := h'
  have := isoNatIso_isMonoidal (F := FT.classFunctor ⋙ F) (G := FT.classFunctor ⋙ G) e hF hG hθ
  have : NatTrans.IsMonoidal
      (Functor.isoWhiskerLeft FT.classFunctor (strandNatIso true F G e he)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerLeft FT.classFunctor (strandNatIso true F G e he).hom))
  exact Iso.ext (natTrans_ext_of_pt_true _ _ h.symm)

end Published3.Links.StrandNatIso
