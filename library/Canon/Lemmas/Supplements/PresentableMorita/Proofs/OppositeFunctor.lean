import Canon.Lemmas.InfinityCat.CatInftyCells
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopyComponents
import Canon.Lemmas.InfinityCat.CoherentNerveInclusion
import Canon.Lemmas.Supplements.PresentableMorita.Opposite

/-!
# Opposites of functors

A map of the infinity-category of infinity-categories that takes infinity-categories to their
opposites takes functors to their opposites.

## Main result

* `Supplements.IsOpposite.exists_functor`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace Supplements

open CoherentNerve (ofNerve)
open Straightening (arrowOfEdge)

/-- **Opposites of functors.** The map `T` takes functors to their opposites, up to equivalences of
its values with the opposite infinity-categories. -/
theorem IsOpposite.exists_functor {T : CatInfty.{u} ⟶ CatInfty.{u}} (hT : IsOpposite T) :
    ∃ ε : ∀ C, (CatInfty.obj (T.app _ C)).obj ⟶ SSet.opFunctor.obj (CatInfty.obj C).obj,
      (∀ C, InfinityCat.IsEquivalence (ε C)) ∧ ∀ {C D : CatInfty.{u} _⦋0⦌} (e : Edge C D),
        AreNaturallyEquivalent ((CatInfty.functor (e.map T)).hom ≫ ε D)
          (ε C ≫ SSet.opFunctor.map (CatInfty.functor e).hom) := by
  obtain ⟨H, h₀, h₁, hH⟩ := hT.areNaturallyEquivalent_ofNerve
  have hX (C : CatInfty.{u} _⦋0⦌) : (ofNerve CatObj.{u}).app (op ⦋0⦌)
      (nerveEquiv.symm (CatInfty.obj C : SSet.QCat.{u})) = C := CatInfty.bijective_obj.1 rfl
  let E (C : CatInfty.{u} _⦋0⦌) := (MapEdge.component H h₀ h₁
    (nerveEquiv.symm (CatInfty.obj C : SSet.QCat.{u}))).ofEq (congrArg (T.app _) (hX C)) rfl
  refine ⟨fun C => (CatInfty.functor (E C)).hom, fun C => CatTransfer.isEquivalence_functor
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH _)), fun {C D} e => ?_⟩
  let f : (CatInfty.obj C : SSet.QCat.{u}) ⟶ CatInfty.obj D := CatInfty.functor e
  refine CatInfty.areNaturallyEquivalent_square H (nerve.edgeMk (C := CatObj.{u}) f.hom) ?_ ?_
    (CatTransfer.arrowOfEdge_edge (E C)) (CatTransfer.arrowOfEdge_edge (E D))
  · rw [h₀]
    exact (congrArg (fun s => arrowOfEdge (T.app _ s)) (Straightening.ofNerve_mk₁_of_arrowOfEdge
      (CatTransfer.arrowOfEdge_edge e))).trans (CatTransfer.arrowOfEdge_edge (e.map T))
  · rw [h₁]
    exact CoherentNerve.arrowOfEdge_ofNerve (CatObj.strictOpposite.map f.hom)

end Supplements
