/-
Extensions charted over the same based data are equivalent.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Normalise
import Canon.Lemmas.TensorCat.GradedExtension.FrameEquiv

/-!
# Uniqueness of the extension of based data

A chart over data on `TensorCat.Loop G` is a frame of the extension, and a normalised one sees
`C` as the identity.  So two extensions with charts over the same based data are equivalent.

* `TensorCat.GradedExtension.Chart.frame`: the frame of a chart.
* `TensorCat.GradedExtension.isEquivalent_of_charts`: extensions charted over the same based data
  are equivalent.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal

open Loop

universe w

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {E E' : GradedExtension C G} {D : (brauerPicardClass k C).NerveData (Loop G)}

/-- The frame of a chart. -/
def Chart.frame (K : E.Chart Loop.degree D) :
    E.Frame (M := D.category) (fun {_ _ _} p => D.comp (loop_comp p)) where
  map g := K.map (loop g)
  full g := K.full (loop g)
  faithful g := K.faithful (loop g)
  essImage g := K.essImage (loop g)
  cmp p := K.cmp (loop_comp p)

/-- On a category equal to `C` with the unit composite there is one functor from `C` that every
identification equal to that of an extension carries to it, compatibly with the products. -/
theorem exists_unitComparison {X : (brauerPicardClass k C).Obj}
    (hX : X = (brauerPicardClass k C).unit)
    {c : FinBimodCat.Composite ((brauerPicardClass k C).toBimod X)
      ((brauerPicardClass k C).toBimod X) ((brauerPicardClass k C).toBimod X)}
    (hc : HEq c (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))) :
    ∃ (J : C.carrier ⥤ ((brauerPicardClass k C).toBimod X).carrier)
      (ν : ∀ a b : C.carrier, (c.functor.functor.obj (J.obj a)).obj (J.obj b) ≅ J.obj (a ⊗ b)),
      ∀ (E : GradedExtension C G) (q : (brauerPicardClass k C).toBimod X ⟶ E.toBimod)
        (κ : Comparison c q q q), HEq q E.unitMap → HEq κ E.unitComparison →
        ∃ θ : J ⋙ intoTotal q ≅ E.incl, ∀ a b : C.carrier,
          (intoTotal q).map (ν a b).hom ≫ θ.hom.app (a ⊗ b) =
            (κ.iso (J.obj a) (J.obj b)).hom ≫ (θ.hom.app a ⊗ₘ θ.hom.app b) ≫
              μ E.incl a b := by
  subst hX
  obtain rfl := eq_of_heq hc
  refine ⟨𝟭 C.carrier, fun _ _ => Iso.refl _, fun E q κ hq hκ => ?_⟩
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hκ
  refine ⟨Functor.leftUnitor E.incl, fun a b => ?_⟩
  change E.incl.map (𝟙 (a ⊗ b)) ≫ 𝟙 _ =
    Functor.OplaxMonoidal.δ E.incl a b ≫ (𝟙 (E.incl.obj a) ⊗ₘ 𝟙 (E.incl.obj b)) ≫ μ E.incl a b
  rw [id_tensorHom_id, Category.id_comp, Functor.Monoidal.δ_μ, Category.comp_id,
    CategoryTheory.Functor.map_id]

/-- Extensions charted over the same based data are equivalent. -/
theorem isEquivalent_of_charts [Finite G] (hD : D.IsBasedAt (SingleObj.star _))
    (K : E.Chart Loop.degree D) (K' : E'.Chart Loop.degree D) : E.IsEquivalent E' := by
  obtain ⟨L, hLm, hLc⟩ := K.exists_normalised hD
  obtain ⟨L', hLm', hLc'⟩ := K'.exists_normalised hD
  obtain ⟨J, ν, hJ⟩ := exists_unitComparison (G := G) hD.obj_id hD.comp_id
  obtain ⟨θ, hθ⟩ := hJ E _ _ hLm hLc
  obtain ⟨θ', hθ'⟩ := hJ E' _ _ hLm' hLc'
  exact Frame.isEquivalent (K := L.frame) (K' := L'.frame) (J := J) (ν := ν) ⟨θ, hθ⟩ ⟨θ', hθ'⟩
    fun p q p' q' u v r => congrArg Iso.hom
      ((L'.assocMap_eq (loop_comp p) (loop_comp q) (loop_comp p') (loop_comp q') u v r).trans
        (L.assocMap_eq (loop_comp p) (loop_comp q) (loop_comp p') (loop_comp q') u v r).symm)

end GradedExtension

end TensorCat

end
