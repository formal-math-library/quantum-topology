import Canon.CobordismLow.Structured.Proofs.Coproduct.Restriction
import Canon.CobordismProgram.Retract.Proofs.Formal.Collapse
import Canon.CobordismSingularities.NaturalHomotopy
import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Left

/-!
# Homotopic maps of diagrams and maps into a target

Homotopic maps of diagrams restrict the maps into the replacement of a target homotopically.  So
their composites with a given map are equivalences for the target together.

## Main results

* `CobordismProgram.Retract.mk_precomp_eq_of_homotopic`: homotopic maps restrict homotopically.
* `CobordismProgram.Retract.isEquivFor_comp_congr`: composites with homotopic maps.
* `CobordismProgram.Retract.isEquivFor_of_homotopic_id`: a map homotopic to the identity is an
  equivalence for every target.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
  CobordismLow.Local CobordismSingularities
open CartesianMonoidalCategory (fst)

noncomputable section

namespace CobordismProgram.Retract

variable {N : ℕ} {W X Y : Diagram N} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}

/-- Homotopic maps of diagrams restrict the maps into the replacement of a target
homotopically. -/
theorem mk_precomp_eq_of_homotopic (hC : IsTarget C) {f g : X ⟶ Y}
    (h : AreNaturallyHomotopic f g) :
    HomotopyClass.mk (Canon.mapSpace.precomp f (model C)) =
      HomotopyClass.mk (Canon.mapSpace.precomp g (model C)) := by
  induction h with
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'
  | rel f g h =>
    obtain ⟨H, hH⟩ := h
    let V : Diagram N := X ⋙ tensorRight Δ[1]
    let r : V ⟶ X := { app := fun d => fst (X.obj d) Δ[1] }
    let s : X ⟶ V := { app := fun d => SSet.ι₀ }
    let s' : X ⟶ V := { app := fun d => SSet.ι₁ }
    let η : V ⟶ Y := { app := fun d => (H d).h, naturality := fun _ _ a => hH a }
    have hs : s ≫ η = f := NatTrans.ext (funext fun d => (H d).h₀)
    have hs' : s' ≫ η = g := NatTrans.ext (funext fun d => (H d).h₁)
    rw [← hs, ← hs', Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp]
    exact HomotopyClass.mk_comp_congr_right _ (CobordismLow.Coproduct.mk_precomp_eq_of_sections hC
      (r := r) rfl rfl fun d =>
        FurtherNotions.HomotopyFunctionComplex.isWeakEquivalence_fst_stdSimplex (X.obj d) 1)

/-- The composites of one map with two homotopic maps are equivalences for a target together. -/
theorem isEquivFor_comp_congr (hC : IsTarget C) (k : W ⟶ X) {f g : X ⟶ Y}
    (h : AreNaturallyHomotopic f g) : IsEquivFor C (k ≫ f) ↔ IsEquivFor C (k ≫ g) := by
  have e := HomotopyClass.mk_comp_congr_left (mk_precomp_eq_of_homotopic hC h)
    (Canon.mapSpace.precomp k (model C))
  rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp] at e
  rw [IsEquivFor, IsEquivFor, HigherCat.Bridge.isWeakEquivalence_iff,
    HigherCat.Bridge.isWeakEquivalence_iff]
  exact forall₂_congr fun V _ => by rw [HomotopyClass.precomp_eq_of_mk_eq e]

/-- A map homotopic to the identity is an equivalence for every target. -/
theorem isEquivFor_of_homotopic_id (hC : IsTarget C) {f : X ⟶ X}
    (h : AreNaturallyHomotopic f (𝟙 X)) : IsEquivFor C f := by
  rw [← Category.id_comp f, isEquivFor_comp_congr hC _ h, Category.id_comp]
  exact .of_isLocal (isLocal_of_isIso _) hC

end CobordismProgram.Retract
