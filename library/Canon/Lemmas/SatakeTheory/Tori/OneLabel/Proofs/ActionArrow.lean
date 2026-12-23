import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.SectorSheaves
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Colours
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourSheaf
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ValueArrow

/-!
# The universal arrow of an action

Let one Hecke colour with one label act on a module.  A universal operator from a tuple of a colour
and a sheaf on the module is a universal arrow of sheaves on the chains over the action, from the
product of the two to pullback from the last bundle.  The sign of the first root fixes the product
when the colour and the sheaf are half-twisted.

## Main results

* `SatakeTheory.Tori.exists_chainArrow`: the arrow.
* `SatakeTheory.Tori.hoCentre_startHom_app_eq_id`: the sign.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open LanglandsTheory.HeckeAction (fibreSheaf)
open SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.Tori

section Positions

variable {s : ℕ} (e : Fin 1 → Fin s)

/-- The colour beside a module. -/
abbrev actingPosition (s : ℕ) : Fin (besideColour.{u} s).positions :=
  algebraEmbedding.toFun (besideColour.{u} s) (0 : Fin 1)

/-- The module beside it. -/
abbrev besidePosition (s : ℕ) : Fin (besideColour.{u} s).positions :=
  ModuleOperation.modulePosition (besideColour.{u} s)

/-- There are no other positions. -/
theorem eq_acting_or_beside (i : Fin (besideColour.{u} s).positions) :
    i = actingPosition.{u} s ∨ i = besidePosition.{u} s := by
  induction i using Fin.addCases with
  | left a => exact Or.inl (congrArg (Fin.castAdd _) (Subsingleton.elim (α := Fin 1) a _))
  | right b => exact Or.inr (congrArg (Fin.natAdd _) (Subsingleton.elim (α := Fin 1) b _))

/-- The colour comes first. -/
theorem strictMono_positions (s : ℕ) :
    StrictMono ![actingPosition.{u} s, besidePosition.{u} s] := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  obtain rfl := Subsingleton.elim i 0
  exact Nat.zero_lt_one

/-- Both go to the module. -/
theorem positionsMap_colourAction (i : Fin (besideColour.{u} s).positions) :
    positionsMap (colourAction.{u + 1} 0 e) i =
      some (ModuleOperation.modulePosition (moduleObject.{u + 1} s)) := by
  obtain rfl | rfl := eq_acting_or_beside.{u} i
  · exact (Fin.addCases_left _).trans (if_pos rfl)
  · exact ModuleOperation.positionsMap_modulePosition _

/-- The action as a chain of one morphism. -/
abbrev actionChain : ComposableArrows HeckeActionOperad.{u + 1} 1 :=
  ComposableArrows.mk₁ (colourAction.{u + 1} 0 e)

/-- What acts on the module. -/
abbrev actionStart : SubOperation toFinPtd.{u + 1} (actionChain.{u} e) :=
  startPart (π := toFinPtd.{u + 1}) (ModuleOperation.modulePosition (moduleObject.{u + 1} s))

/-- The module after the action. -/
abbrev actionEnd : SubOperation toFinPtd.{u + 1} (actionChain.{u} e) :=
  endPart (π := toFinPtd.{u + 1}) (ModuleOperation.modulePosition (moduleObject.{u + 1} s))

/-- The colour and the module act. -/
theorem card_leaves_actionStart : (actionStart.{u} e).leaves.card = 2 :=
  card_leaves_startPart (π := toFinPtd) (strictMono_positions.{u} s) fun i =>
    iff_of_true (positionsMap_colourAction.{u} e i) ((eq_acting_or_beside.{u} i).elim
      (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩)

/-- The colour and the module as what acts. -/
def actionInput (i : Fin 2) : {b // b ∈ (actionStart.{u} e).leaves} :=
  ⟨![actingPosition.{u} s, besidePosition.{u} s] i,
    SubOperation.mem_leaves.2 (positionsMap_colourAction.{u} e _)⟩

/-- They are in order. -/
theorem strictMono_actionInput : StrictMono (actionInput.{u} e) :=
  fun _ _ h => strictMono_positions.{u} s h

end Positions

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {v : partPoints (globalOperations χ hχ) (actionChain.{u} e) ⟶ moduleFamily k}
  (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
    (actionChain.{u} e) v)
  (hcurve : IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩))
  (hcolour : IsHalfTwisted
    ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩)))
  [Quasicategory (Prestack.QCoh (chainFibre hG (mapOperation (colourAction.{u + 1} 0 e))).deRham :
    SSet.{u + 1})]

include hcurve hcolour in
/-- **The sign of the first root fixes the product of the values at a colour and at the module.** -/
theorem hoCentre_startHom_app_eq_id
    {M : Prestack.qcohHo.obj (op (chainFibre hG (mapOperation (colourAction.{u + 1} 0 e))).deRham)}
    (w : (toFibre (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
        (leftFibrations_globalPoints hG) (actionStart.{u} e)).obj
      (valueObj hv (actionStart.{u} e)) ⟶ ((toSheafColours _).obj M).1)
    (hw : Operators.IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) w)
    (hw' : (sectionsIndex (moduleFamilyProj k) _).IsHomLift ((SubOperation.toFinPtd _).map
      (pushHom (π := toFinPtd.{u + 1}) (σ := actionChain.{u} e)
        (ModuleOperation.modulePosition (moduleObject.{u + 1} s)))) w) :
    ((chainFibre hG (mapOperation (colourAction.{u + 1} 0 e))).hoCentre
      (startHom χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) _ ⟨-1⟩)).app M = 𝟙 M := by
  have := quasicategory_dgAlgebra k
  let σ := actionChain.{u} e
  let out : Fin (toFinPtd.{u + 1}.obj (σ.obj 1)).card :=
    ModuleOperation.modulePosition (moduleObject.{u + 1} s)
  have hout : out = ModuleOperation.modulePosition (σ.obj 1) := rfl
  have : Subsingleton (Fin (σ.obj 0).points.index.card) := inferInstanceAs (Subsingleton (Fin 1))
  refine hoCentre_app_eq_id_of_iso (startHom χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) _) ⟨-1⟩ M (Iso.refl _) ?_
  have hleaf := fun i => (eq_acting_or_beside.{u} (inputLeaf (σ := σ) out i).root).elim
    (fun hi => exists_negating_sign_of_colour_leaf χ hχ (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) hv hcolour hout (0 : Fin 1) rfl i hi)
    (fun hi => exists_negating_sign_of_module_leaf χ hχ (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) hv hcurve hout i hi)
  choose ε hε hn hs hf hneg using hleaf
  refine sectionsCentre_app_eq_id_of_negated_leaves (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints hG) hv (isCoCartesianFamily_moduleFamilyProj k)
    (ULift.ext _ _ (by simp)) (card_leaves_actionStart.{u} e) _
    (leafPart (π := toFinPtd) (ρ := σ) out) (leafHom (π := toFinPtd) (ρ := σ) out) (fun _ => rfl)
    (fun i => card_leaves_eq_one (inputLeaf (σ := σ) out i) rfl)
    (leafHom_rho (π := toFinPtd) (ρ := σ) out)
    (fun i => signHom (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (ε i) (hε i) (hn i) (hs i))
    (fun i => transport_map_signHom (hn := fun φ => startSign_fibre_naturality χ hχ φ)
      (hn' := hn i) _ (hf i)) hneg
    (ψ := (SubOperation.toFinPtd _).map (pushHom (π := toFinPtd.{u + 1}) (σ := σ) out) ≫
      eqToHom (congrArg FinPtd.of (card_leaves_eq_one (actionEnd.{u} e) rfl)))
    (map_pushHom_apply (π := toFinPtd) (ρ := σ) out) ((toSheafColours _).obj M) w hw
    ((IsHomLift.lift_comp_eqToHom_iff _ _ _ _).2 hw')

include hcurve hcolour in
/-- **The universal arrow of an action** on the chains over it. -/
theorem exists_chainArrow (hu : IsUniversalGlobalEdge χ hχ ⟨_, v, hv⟩) :
    ∃ (m : (Prestack.QCoh (chainFibre hG (mapOperation (colourAction.{u + 1} 0 e))).deRham :
        SSet.{u + 1}) _⦋0⦌)
      (η : hoObj m ⟶ (Prestack.sheafPullback (ClassicalPrestack.deRhamMap
        (chainTransport hG (toEnd (colourAction.{u + 1} 0 e))))).obj
          (hoObj (fibreSheaf (hlift := exists_isHomLift_of_leftFibrations hG)
            (hfac := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
            (leftFibrations_globalPoints hG) hv (actionEnd.{u} e) (card_leaves_eq_one _ rfl)))),
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap
        (chainTransport hG (toEnd (colourAction.{u + 1} 0 e))))).IsUniversalArrowTo η ∧
      ((chainFibre hG (mapOperation (colourAction.{u + 1} 0 e))).hoCentre
        (startHom χ hχ (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG) _ ⟨-1⟩)).app (hoObj m) = 𝟙 (hoObj m) ∧
      Prestack.sheafClass m =
        inputClass (exists_isHomLift_of_leftFibrations hG)
            (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
            (leftFibrations_globalPoints hG) hv (actionInput.{u} e 0) *
          inputClass (exists_isHomLift_of_leftFibrations hG)
            (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
            (leftFibrations_globalPoints hG) hv (actionInput.{u} e 1) := by
  obtain ⟨m, w, η, hw, hw', hη, hm⟩ := exists_valueArrow (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints hG) hv (hu _) (strictMono_actionInput.{u} e)
    (card_leaves_actionStart.{u} e)
  exact ⟨m, η, hη, hoCentre_startHom_app_eq_id hG hv hcurve hcolour w hw hw', hm⟩

end SatakeTheory.Tori

end
