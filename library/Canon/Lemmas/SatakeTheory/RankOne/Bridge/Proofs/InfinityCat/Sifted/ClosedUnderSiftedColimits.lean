import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Sifted
import Canon.Bridge.Proofs.InfinityCat.SiftedColimits
import Canon.InfinityCat.SiftedCocompletion
import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.OppositeProducts
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The sifted cocompletion is closed under sifted colimits

Colimits of presheaves are computed at each object, and a presheaf turns the coproduct of a finite
family into a product exactly when the edges of the coproduct go to a product in the homotopy
category of spaces. As sifted colimits of spaces commute with finite products, the presheaves
with this property are closed under small sifted colimits.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10 (4).
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Limits Opposite SSet
open CategoryTheory.CartesianMonoidalCategory (fst snd lift)
open InfinityCat.DiscreteDiagram (sset)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat
open InfinityCat.MapEdge (component)

section

variable {B : SSet.{w + 1}} [Quasicategory B] {S : Type (w + 1)}

/-- A cocone on a discrete diagram in the opposite of a quasicategory with its colimit is a
colimit cocone exactly when its edges, turned round, form a product in the homotopy category. -/
theorem isColimitCocone_iff_nonempty_isLimit_fan
    (hB : InfinityCat.HasColimitsOfShape (sset S) B.op) {c : sset S ⊗ Δ[1] ⟶ B.op}
    {z : B _⦋0⦌} (c₁ : ι₁ ≫ c = SSet.const (opObjEquiv.symm z)) {x : S → B _⦋0⦌}
    (e : ∀ s, SSet.Edge z (x s))
    (hx : ∀ s : (sset S) _⦋0⦌, (ι₀ ≫ c).app _ s = opObjEquiv.symm (x s))
    (he : ∀ s : (sset S) _⦋0⦌,
      (component c rfl rfl s).edge = (oppositeEdge (e s)).edge) :
    InfinityCat.IsColimitCocone c (opObjEquiv.symm z) ↔
      Nonempty (IsLimit (Fan.mk _ fun s => homotopyHom (e s))) := by
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  rw [nonempty_isLimit_fan_iff_oppositeEdge]
  have key : ∀ s : (sset S) _⦋0⦌, eqToHom (congrArg homotopyObj (hx s)).symm ≫
      homotopyHom (DiscreteDiagram.edgeAt c s (a := (ι₀ ≫ c).app _ s)
        (b := opObjEquiv.symm z) rfl (by rw [c₁, SSet.const_app_vertex])) =
        homotopyHom (oppositeEdge (e s)) := fun s => by
    have h := TwoCells.eqToHom_homMk_eqToHom (DiscreteDiagram.edgeAt c s
      (a := (ι₀ ≫ c).app _ s) (b := opObjEquiv.symm z) rfl
      (by rw [c₁, SSet.const_app_vertex])).toTruncated (oppositeEdge (e s)).toTruncated (he s)
      (congrArg homotopyObj (hx s)).symm rfl
    simpa using h
  let φ : Discrete.functor (fun s : (sset S) _⦋0⦌ => homotopyObj ((ι₀ ≫ c).app _ s)) ≅
      Discrete.functor fun s : S => homotopyObj (opObjEquiv.symm (x s)) :=
    Discrete.natIso fun s => eqToIso (congrArg homotopyObj (hx s.as))
  let L : Cofan fun s : (sset S) _⦋0⦌ => homotopyObj ((ι₀ ≫ c).app _ s) :=
    Cofan.mk _ fun s => homotopyHom (DiscreteDiagram.edgeAt c s (a := (ι₀ ≫ c).app _ s)
      (b := opObjEquiv.symm z) rfl (by rw [c₁, SSet.const_app_vertex]))
  let R := Cofan.mk _ fun s : S => homotopyHom (oppositeEdge (e s))
  have hLR : (Cocone.precompose φ.inv).obj L ≅ R :=
    Cocone.ext (Iso.refl _) fun ⟨s⟩ => (Category.comp_id _).trans (key s)
  constructor
  · intro hc
    obtain ⟨hL⟩ := DiscreteDiagram.nonempty_isColimit_cofan hc
    exact ⟨((IsColimit.precomposeInvEquiv φ L).symm hL).ofIsoColimit hLR⟩
  · rintro ⟨hR⟩
    obtain ⟨h, y, h₀, hh⟩ := hB (ι₀ ≫ c)
    refine DiscreteDiagram.isColimitCocone_of_isColimit_cofan hh h₀.symm c₁ ?_
    have gen : ∀ (r : sset S ⟶ B.op) (hr : r = ι₀ ≫ c),
        IsColimit (Cofan.mk (homotopyObj (opObjEquiv.symm z)) fun s : (sset S) _⦋0⦌ =>
          homotopyHom (DiscreteDiagram.edgeAt c s (a := r.app _ s)
            (b := opObjEquiv.symm z) (by rw [hr]) (by rw [c₁, SSet.const_app_vertex]))) := by
      intro r hr
      subst hr
      exact IsColimit.precomposeInvEquiv φ L (hR.ofIsoColimit hLR.symm)
    exact gen _ h₀

end

/-- The value at a vertex of a functor is the value of the evaluation. -/
theorem evalAt_app_eq_homOfVertex {D E : SSet.{w + 1}} (v : D _⦋0⦌)
    (t : ((ihom D).obj E) _⦋0⦌) : (SSet.evalAt E v).app _ t = (homOfVertex t).app _ v := by
  have h := congrArg SSet.yonedaEquiv (comp_evalAt (SSet.yonedaEquiv.symm t) v)
  have e : SSet.yonedaEquiv (SSet.yonedaEquiv.symm t ≫ SSet.evalAt E v) =
      (SSet.evalAt E v).app _ t :=
    congrArg ((SSet.evalAt E v).app _) (SSet.yonedaEquiv.apply_symm_apply t)
  refine e.symm.trans (h.trans ?_)
  refine congrArg ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm t)).app _) (Prod.ext ?_ ?_)
  · exact SSet.const_app_vertex v (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{w + 1})))
  · exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

end SatakeTheory.RankOne.InfinityCat

end
