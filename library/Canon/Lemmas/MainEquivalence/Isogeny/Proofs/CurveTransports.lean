import Canon.Lemmas.MainEquivalence.Isogeny.CurveEmbedding
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ComposedTransports
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveFields
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ComposedLifts

/-!
# Last parts of chains of modifications on the curve

The chains of modifications on the curve over an operation map to those over its last part.  For a
reductive group this map is faithful and universally left adjointable, and finitely many functions
decide whether a map of last parts comes from a map of chains.

## Main results

* `MainEquivalence.isUniversallyLeftAdjointable_curveTransport_toLastPart`
* `MainEquivalence.hasClosedLifts_toLastPart`
* `MainEquivalence.curveTransport_map_injective`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry ModuleOperation
open LanglandsTheory LanglandsTheory.Hecke

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : ModuleOperation.{u + 1}}

include hH

variable (ρ) in
/-- **The map of chains on the curve to their last parts is universally left adjointable.** -/
theorem isUniversallyLeftAdjointable_curveTransport_toLastPart :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (curveTransport X (hopfGroup k H) (toLastPart ρ))) :=
  isUniversallyLeftAdjointable_curvePush_of_modifications hH
    (fun ho _ hN v A hA M => exists_stepModification_of_chains (v := v) hN.inputs_eq_empty
      hN.start_le (fun b _ S s => exists_chain_over_node ho hN b S s) A hA M) ρ.hom (toLastPart ρ)
        rfl rfl

/-- **Finitely many functions decide whether a map of parts comes from one of chains**, if the other
nodes have made no modification. -/
theorem hasClosedLifts_curveTransport {σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}
    (ho : IsNodeExtension o) {N : GlobalNode σ} (hN : IsLeastOverStart o N) :
    HasClosedLifts (curveTransport X (hopfGroup k H) o) := by
  obtain ⟨K⟩ := hH.nonempty_matrixModel
  refine hasClosedLifts_of_classified (fun d hd => exists_descended_curveFibre hH
    (fun ho _ hN v A hA M => exists_stepModification_of_chains (v := v) hN.inputs_eq_empty
      hN.start_le (fun b _ S s => exists_chain_over_node ho hN b S s) A hA M) σ d hd)
        fun v hv hv' => ?_
  exact ⟨modificationClasses (stepPoints N v) (stepBundle v).torsor,
    modificationClassesProj (stepPoints N v) (stepBundle v).torsor,
    fun w => stepClass hN.inputs_eq_empty hN.start_le w,
    isIndProjectiveOnAlgebras_modificationClassesProj _ _ K.isComatrix K.adjoin_eq_top K.isIntegral,
    fun φ => map_stepClass hN.inputs_eq_empty hN.start_le φ,
    fun e _ h => (existsUnique_hom_of_isPush_stepModification ho _ _ _ _ e
      (modificationClasses_map_mk_eq_iff.1 h)).exists⟩

/-- This is so for the last part if at most one colour acts. -/
theorem hasClosedLifts_curveTransport_toLastPart (hρ : (actingInputs ρ).Subsingleton) :
    HasClosedLifts (curveTransport X (hopfGroup k H) (toLastPart ρ)) :=
  hasClosedLifts_curveTransport hH (isNodeExtension_toLastPart ρ hρ)
    (isLeastOverStart_reachedNode ρ)

omit hH [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- **A map of chains on the curve is determined by that of their last parts.** -/
theorem curveTransport_map_injective {a b : (curveFibre X (hopfGroup k H) ρ).obj} :
    Function.Injective ((curveTransport X (hopfGroup k H) (toLastPart ρ)).map :
      (a ⟶ b) → _) := fun l l' h => by
  let p := curveBase X (hopfGroup k H)
  let t := transportHom p curveBase_exists_lift (toLastPart ρ) b
  have nat (l : a ⟶ b) : l.1 ≫ t = _ := (transportTransformation p curveBase_exists_lift
    curveBase_existsUnique_factor (toLastPart ρ)).naturality l
  have e := (nat l).trans ((congrArg (_ ≫ ·) (congrArg Subtype.val h)).trans (nat l').symm)
  have hb := map_transportHom p curveBase_exists_lift (toLastPart ρ) b
  have hs := transportObj_snd p curveBase_exists_lift (toLastPart ρ) b
  have hi : IsIso (GlobalChain.Hom.map t) := by
    rw [show GlobalChain.Hom.map t = eqToHom hs from congrArg Prod.snd hb]
    exact (eqToIso hs).isIso_hom
  exact Subtype.ext (eq_of_comp_globalPart (surjective_labelMap_of_lastPart b.2
    (transportObj _ _ _ b).2.symm (congrArg Prod.fst hb))
    ((hom_operation l).trans (hom_operation l').symm)
    ((cancel_mono (GlobalChain.Hom.map t)).1 (congrArg GlobalChain.Hom.map e)) e)

/-- **Finitely many functions decide whether a map of last parts comes from one of chains.** -/
theorem hasClosedLifts_toLastPart (ρ : ModuleOperation.{u + 1}) :
    HasClosedLifts (curveTransport X (hopfGroup k H) (toLastPart ρ)) := by
  induction n : (actingInputs ρ).ncard using Nat.strong_induction_on generalizing ρ with
  | _ n ih =>
    rcases (actingInputs ρ).eq_empty_or_nonempty with he | hne
    · exact hasClosedLifts_curveTransport_toLastPart hH (he ▸ Set.subsingleton_empty)
    obtain ⟨a, ha, hmin⟩ := exists_first_acting hne
    let θ := (PointArrows.transportComp (curveBase_exists_lift (X := X) (G := hopfGroup k H))
      curveBase_existsUnique_factor (toLater a ha hmin) (toLastPart (later a ha))).hom
    have e : toLater a ha hmin ≫ toLastPart (later a ha) = toLastPart ρ :=
      InfinityCat.Operation.Hom.ext (eraseFirst_laterHom a ha hmin) (Category.comp_id _)
    exact e ▸ ((hasClosedLifts_curveTransport hH (isNodeExtension_toLater a ha hmin)
      (isLeastOverStart_firstNode a ha hmin)).comp (ih _ (n ▸ Set.ncard_lt_ncard
        (actingInputs_later_ssubset a ha)) _ rfl) fun h => curveTransport_map_injective h).congr θ

end MainEquivalence
