import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.SatakeTheory.Existence.ConservativeTransports

/-!
# Jointly conservative transports from associated functors

## Main results

* `SatakeTheory.areConservative_of_functors`: the transports along some arrows out of an object are
  jointly conservative when the functors associated to them are so on the fibre over it.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (isInvertibleEdge_app)

namespace SatakeTheory

variable {C : Type u} [Category.{0} C] {B : SSet.{u}} {q : B ⟶ nerve C}

/-- **Transports are jointly conservative** when the functors associated to the arrows are so. -/
theorem areConservative_of_functors (hq : InnerFibration q) {z : C} {ι : Type*} {w : ι → C}
    {g : ∀ i, z ⟶ w i}
    (h : ∀ {x y : (fibre q (nerveEquiv.symm z) : SSet.{u}) _⦋0⦌} (L : Edge x y),
      (∀ i (F : (fibre q (nerveEquiv.symm z) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm (w i))),
        IsAssociatedFunctor q (nerve.edgeMk (g i)) F → IsInvertibleEdge (L.map F)) →
          IsInvertibleEdge L) : AreConservative q g := by
  intro a b d hd hi
  have := hq
  have := quasicategory_of_innerFibration q
  have hmem : d.edge ∈ (fibre q (nerveEquiv.symm z)).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.σ 0, (nerve.σ₀_mk₀_eq z).trans hd.symm⟩
  let L : Edge ((fibre q (nerveEquiv.symm z) : SSet.{u}).δ 1 ⟨d.edge, hmem⟩)
    ((fibre q (nerveEquiv.symm z) : SSet.{u}).δ 0 ⟨d.edge, hmem⟩) := Edge.mk ⟨d.edge, hmem⟩ rfl rfl
  have hL := h L fun i F hF => by
    obtain ⟨c, e, e', he', hec, hec', ⟨t⟩⟩ := hi i
    refine hF.isInvertibleEdge_map L (l := d) (r := Edge.id c) hec hec' ?_ he' rfl ?_ ?_ ?_
    · exact (app_edge_of_compStruct t hd he').trans
        (congrArg ComposableArrows.mk₁ (Category.id_comp _))
    · refine (σ_naturality_apply q 0 c).trans (congrArg ((nerve C).σ 0) ?_)
      exact (e'.map q).tgt_eq.symm.trans ((congrArg ((nerve C).δ 0) he').trans
        (nerve.edgeMk (g i)).tgt_eq)
    · exact ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans
        ((TwoCells.nonempty_compStruct_iff d e' e).1 ⟨t⟩).symm
    · exact (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id c)
  have := quasicategory_fibre q (nerveEquiv.symm z)
  exact isCoCartesianEdge_of_isInvertibleEdge hq d
    (isInvertibleEdge_app (fibre q _).ι ((isInvertibleEdge_iff_edge L).1 hL))

end SatakeTheory
