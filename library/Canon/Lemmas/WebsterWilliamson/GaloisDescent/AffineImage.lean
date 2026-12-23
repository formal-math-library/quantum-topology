import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSmall
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.FixedSections
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# The inverse image of sheaves over the base field

Let `G` be a presheaf on the schemes over a quotient stack over a finite field `k`. The sections of
its inverse image on an affine scheme `X` are the sections of `G` on the schemes over `k` below `X`,
where two sections are equal if their restrictions to a larger scheme are.

## Main definitions

* `WebsterWilliamson.QuotientStack.affineImage G`: the inverse image.
* `WebsterWilliamson.QuotientStack.affineImage.mk`: the inverse images of sections.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {R : Type} [CommRing R]

instance (G : (LisseEtale S k)ᵒᵖ ⥤ ModuleCat.{0} R) :
    (toAffine S k).op.HasPointwiseLeftKanExtension G := fun X ↦
  have : HasColimitsOfShape (CostructuredArrow (toAffine S k).op X) (ModuleCat.{0} R) :=
    hasColimitsOfShape_of_essentiallySmall.{0, 0} _ _
  inferInstance

variable (S R) in
/-- The inverse image of a presheaf over `k` to the affine schemes. -/
abbrev affineImage :
    ((LisseEtale S k)ᵒᵖ ⥤ ModuleCat.{0} R) ⥤ (AffineScheme S)ᵒᵖ ⥤ ModuleCat.{0} R :=
  (toAffine S k).op.lan

namespace affineImage

variable {G G' : (LisseEtale S k)ᵒᵖ ⥤ ModuleCat.{0} R} {X Y : AffineScheme S} {q r : LisseEtale S k}

/-- The inverse image of a section. -/
def mk (G : (LisseEtale S k)ᵒᵖ ⥤ ModuleCat.{0} R) (a : X ⟶ (toAffine S k).obj q) :
    G.obj (op q) →ₗ[R] ((affineImage S R).obj G).obj (op X) :=
  (((toAffine S k).op.lanUnit.app G).app (op q) ≫ ((affineImage S R).obj G).map a.op).hom

theorem map_mk (f : Y ⟶ X) (a : X ⟶ (toAffine S k).obj q) (s : G.obj (op q)) :
    ((affineImage S R).obj G).map f.op (mk G a s) = mk G (f ≫ a) s :=
  congr($(((affineImage S R).obj G).map_comp a.op f.op)
    (((toAffine S k).op.lanUnit.app G).app (op q) s)).symm

theorem mk_map (a : X ⟶ (toAffine S k).obj q) (e : q ⟶ r) (s : G.obj (op r)) :
    mk G a (G.map e.op s) = mk G (a ≫ (toAffine S k).map e) s := by
  rw [← map_mk]
  exact congrArg (((affineImage S R).obj G).map a.op)
    congr($(((toAffine S k).op.lanUnit.app G).naturality e.op) s)

theorem app_mk (φ : G ⟶ G') (a : X ⟶ (toAffine S k).obj q) (s : G.obj (op q)) :
    ((affineImage S R).map φ).app (op X) (mk G a s) = mk G' a (φ.app (op q) s) :=
  (congr($(((affineImage S R).map φ).naturality a.op)
    (((toAffine S k).op.lanUnit.app G).app (op q) s))).trans
      (congrArg (((affineImage S R).obj G').map a.op)
        congr(($(((toAffine S k).op.lanUnit.naturality φ)).app (op q)) s).symm)

theorem hom_ext {N : ModuleCat.{0} R} {φ ψ : ((affineImage S R).obj G).obj (op X) ⟶ N}
    (h : ∀ (q : LisseEtale S k) (a : X ⟶ (toAffine S k).obj q) (s : G.obj (op q)),
      φ (mk G a s) = ψ (mk G a s)) : φ = ψ :=
  (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension ((affineImage S R).obj G)
    ((toAffine S k).op.lanUnit.app G) (op X)).hom_ext fun Y ↦
      ModuleCat.hom_ext (LinearMap.ext (h Y.left.unop Y.hom.unop))

/-- A map from the inverse image is given by compatible values at the inverse images of sections. -/
theorem exists_hom {N : ModuleCat.{0} R}
    (f : ∀ (q : LisseEtale S k) (_ : X ⟶ (toAffine S k).obj q), G.obj (op q) →ₗ[R] N)
    (hf : ∀ (q r : LisseEtale S k) (a : X ⟶ (toAffine S k).obj q) (e : q ⟶ r) (s : G.obj (op r)),
      f q a (G.map e.op s) = f r (a ≫ (toAffine S k).map e) s) :
    ∃ φ : ((affineImage S R).obj G).obj (op X) ⟶ N, ∀ q a s, φ (mk G a s) = f q a s := by
  let h := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension ((affineImage S R).obj G)
    ((toAffine S k).op.lanUnit.app G) (op X)
  let c : Cocone (CostructuredArrow.proj (toAffine S k).op (op X) ⋙ G) :=
    { pt := N
      ι :=
        { app Y := ModuleCat.ofHom (f Y.left.unop Y.hom.unop)
          naturality Y Z g := ModuleCat.hom_ext (LinearMap.ext fun s ↦
            (hf Z.left.unop Y.left.unop Z.hom.unop g.left.unop s).trans
              congr(f _ $(congrArg Quiver.Hom.unop (CostructuredArrow.w g)) s)) } }
  exact ⟨h.desc c, fun q a s ↦ congr($(h.fac c (.mk (Y := op q) a.op)) s)⟩

end affineImage

section Chart

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [S.IsAlgebraic]
  (P : Chart S F)

/-- The schemes over `k` below a chart are a filtered system. -/
instance : IsFiltered
    (CostructuredArrow (toAffine S k).op (op ((Chart.toAffine S F).obj P))) where
  nonempty := (Chart.nonempty_model P).map fun M ↦ .mk (Y := op M.scheme) M.hom.op
  cocone_objs Y Y' := by
    obtain ⟨M, e, e', he, he'⟩ := Chart.Model.exists_common Y.hom.unop Y'.hom.unop
    exact ⟨.mk (Y := op M.scheme) M.hom.op, CostructuredArrow.homMk e.op (Quiver.Hom.unop_inj he),
      CostructuredArrow.homMk e'.op (Quiver.Hom.unop_inj he'), trivial⟩
  cocone_maps Y Y' f g := by
    obtain ⟨M, e, -, he, -⟩ := Chart.Model.exists_common Y'.hom.unop Y'.hom.unop
    have h (f : Y ⟶ Y') : M.hom ≫ (toAffine S k).map (e ≫ f.left.unop) = Y.hom.unop := by
      rw [Functor.map_comp, ← Category.assoc, he]
      exact congrArg Quiver.Hom.unop (CostructuredArrow.w f)
    exact ⟨.mk (Y := op M.scheme) M.hom.op,
      CostructuredArrow.homMk e.op (Quiver.Hom.unop_inj he),
      CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (M.hom_ext ((h f).trans (h g).symm)))⟩

namespace affineImage

variable {P} {G : (LisseEtale S k)ᵒᵖ ⥤ ModuleCat.{0} R} {q : LisseEtale S k}

/-- The inverse image on a chart is a filtered colimit of sets. -/
instance : PreservesColimitsOfShape
    (CostructuredArrow (toAffine S k).op (op ((Chart.toAffine S F).obj P)))
      (forget (ModuleCat.{0} R)) :=
  have : IsFiltered (SmallModel.{0}
      (CostructuredArrow (toAffine S k).op (op ((Chart.toAffine S F).obj P)))) :=
    .of_equivalence (equivSmallModel _)
  preservesColimitsOfShape_of_equiv (equivSmallModel.{0} _).symm _

/-- Every section of the inverse image on a chart comes from a model of the chart. -/
theorem exists_mk_eq (x : ((affineImage S R).obj G).obj (op ((Chart.toAffine S F).obj P))) :
    ∃ (M : P.Model) (s : G.obj (op M.scheme)), mk G M.hom s = x := by
  have h := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension ((affineImage S R).obj G)
    ((toAffine S k).op.lanUnit.app G) (op ((Chart.toAffine S F).obj P))
  obtain ⟨Y, s, rfl⟩ := Concrete.isColimit_exists_rep _ h x
  obtain ⟨M, e, -, he, -⟩ := Chart.Model.exists_common Y.hom.unop Y.hom.unop
  let t : G.obj (op Y.left.unop) := s
  exact ⟨M, G.map e.op t, (mk_map M.hom e t).trans (congrArg (mk G · t) he)⟩

/-- If the inverse image of a section on a chart is zero, the section is zero on a model. -/
theorem exists_map_eq_zero {a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q}
    {s : G.obj (op q)} (hs : mk G a s = 0) : ∃ (M : P.Model) (e : M.scheme ⟶ q),
      M.hom ≫ (toAffine S k).map e = a ∧ G.map e.op s = 0 := by
  have h := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension ((affineImage S R).obj G)
    ((toAffine S k).op.lanUnit.app G) (op ((Chart.toAffine S F).obj P))
  let Y : CostructuredArrow (toAffine S k).op (op ((Chart.toAffine S F).obj P)) :=
    .mk (Y := op q) a.op
  obtain ⟨Z, f, g, hf⟩ := Concrete.isColimit_exists_of_rep_eq _ (i := Y) (j := Y) h s 0
    (hs.trans (map_zero _).symm)
  obtain ⟨M, e, -, he, -⟩ := Chart.Model.exists_common Z.hom.unop Z.hom.unop
  have h₁ : Z.hom.unop ≫ (toAffine S k).map f.left.unop = a :=
    congrArg Quiver.Hom.unop (CostructuredArrow.w f)
  have h₂ : G.map f.left s = 0 := hf.trans (map_zero _)
  refine ⟨M, e ≫ f.left.unop, by rw [Functor.map_comp, ← Category.assoc, he, h₁], ?_⟩
  refine (congr($(G.map_comp f.left e.op) s)).trans ?_
  exact (congrArg (G.map e.op) h₂).trans (map_zero _)

end affineImage

end Chart

end WebsterWilliamson.QuotientStack
