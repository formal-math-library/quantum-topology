import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedInsertion
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.DroppedSteps

/-!
# Idle steps of framed chains

A step is attached after the step of a framed chain.  Maps between crystals on the framed chains
over the two steps that are supported where the attached step is idle are seen on the framed chains
over one step.

## Main definitions and results

* `SatakeTheory.keepsStart_attachStep`, `SatakeTheory.keepsStart_forgetStep`: the operators keep the
  start of the chains.
* `SatakeTheory.framedStep`: framed chains with an idle step after their step.
* `SatakeTheory.bijective_map_framedStep`: maps between crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke FactorisationOperad SatakeTheory.LocalHecke
open LanglandsTheory.Kashiwara (avoiding zeroCrystals CutOut)
open LanglandsStatement.FactorisationOperation

namespace SatakeTheory

/-- The preimage of a cut-out locus is cut out. -/
theorem cutOut_preimage_avoiding {k : Type u} [CommRing k] {T P : ClassicalPrestack k}
    (G : T.toBasedCategory ⥤ᵇ P.toBasedCategory) {S O : Set P.obj}
    (hS : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ S → b ∈ S) (h : CutOut P S O) :
    CutOut T {a | G.obj a ∈ S} (avoiding T {a | G.obj a ∈ S}) := by
  simpa using cutOut_forall (S := fun _ : Unit => {a | G.obj a ∈ S}) (fun _ _ _ φ => hS (G.map φ))
    fun _ => h.preimage G

section Operations

variable {c : FactorisationColour.{u + 1}} (hc : c.isHecke = true) (j : c.Label)

/-- An idle step is read as none. -/
theorem keepsStarts_attachReading (p : Equiv.Perm (Fin 2)) : (attachReading hc j p).KeepsStarts :=
  fun _ hn => (congrArg (· ∩ _) hn).trans (Set.empty_inter _)

/-- The first of two steps keeps the start. -/
theorem keepsStart_attachStep : KeepsStart (toInputIdentity
    (f := attachStep hc j (Equiv.swap 0 1)) (r := keptStep (single c) (0 : Fin 1)) rfl) where
  isHecke := hc
  mem_of_precedes {a b} hab hb := by
    obtain ⟨_, b', _, (h : some b = some b'), (h' : some b' = some _)⟩ := id hb
    obtain rfl : b = keptStep (single c) (0 : Fin 1) := Option.some_injective _ (h.trans h')
    revert hab
    refine Fin.cases (fun ⟨_, _, _, h⟩ => ?_) (fun x _ => ?_) a
    · exact absurd (show Equiv.swap (0 : Fin 2) 1 0 < Equiv.swap 0 1 1 from h) (by decide)
    · obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact hb

include hc in
/-- Forgetting a step keeps the start. -/
theorem keepsStart_forgetStep {s : Fin (single c).index.card}
    (h : InfinityCat.positionMap FactorisationOperad.toFinPtd (forgetStep (single c))
      (keptStep (single c) (0 : Fin 1)) = some s) : KeepsStart (toInputIdentity h) :=
  have h' : KeepsColours (forgetStep (single c)) :=
    forgetStep_single c ▸ keepsColours_positionMap (addStep (single c)) _
  (keepsFrames_of_keepsColours (f := toInputIdentity h) (keepsColours_id _) h').keepsStart hc

end Operations

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {c : FactorisationColour.{u + 1}} {hc : c.isHecke = true} {j : c.Label}
  (J : StepInsertion hL (follows_attachStep_output hc j (Equiv.swap 0 1))
    (follows_attachStep_input hc j (Equiv.swap 0 1)))

/-- **Framed chains with an idle step after their step.** -/
abbrev framedStep : (framedFibre hL (forgetOperation c)).toBasedCategory ⥤ᵇ (framedFibre hL
    (otherOperation (forgetOperation c) (attachStep hc j (Equiv.swap 0 1)))).toBasedCategory :=
  (J.framedTwice (keepsStarts_attachReading hc j _) hc).comp J.framedInsertion

/-- **Maps from a crystal supported on the framed chains with the attached step idle** are seen on
the framed chains with a step inserted, when the sign at this step negates both crystals. -/
theorem bijective_map_framedStep (hH : HopfAlgebra.IsReductive k H) {M N : HoCrystals (framedFibre
      hL (otherOperation (forgetOperation c) (attachStep hc j (Equiv.swap 0 1))))}
    (hM₀ : M.as.as ∈ zeroCrystals _ (avoiding _
      {b | (elementForget hL _ _).obj b ∈ idleLocus hL hc j (Equiv.swap 0 1)}))
    (hM : negatedCrystals (ClassicalPrestack.hoCentre _ (framedCentre
      (ρ := otherOperation (forgetOperation c) (attachStep hc j (Equiv.swap 0 1))) hL
        (a := newStep (single c)) rfl)) M)
    (hN : negatedCrystals (ClassicalPrestack.hoCentre _ (framedCentre
      (ρ := otherOperation (forgetOperation c) (attachStep hc j (Equiv.swap 0 1))) hL
        (a := newStep (single c)) rfl)) N) :
    Function.Bijective ((hoPullback (framedStep J)).map : (M ⟶ N) → _) := by
  have hk := (sends_forgetStep (X := single c) (0 : Fin 1) j).choose
  have : Subsingleton (RootSet (forgetOperation c)) :=
    (existsUnique_rootSet_forgetOperation hc j).elim fun _ h =>
      ⟨fun E E' => (h E).trans (h E').symm⟩
  have hJ (z) : Function.Bijective (J.insertFrame (keepsStarts_attachReading hc j _) z) :=
    J.bijective_insertFrame _ z (keepsFrames_of_post_eq_id _ rfl) (keepsFrames_of_post_eq_id _ rfl)
      hc
  exact (J.isSignCover_framedTwice hH (keepsStarts_attachReading hc j _) hc
    (a := keptStep (single c) (0 : Fin 1)) hc (c := newStep (single c)) rfl (map_attachedSign hH J)
      hk hJ).bijective_map_cutOut (cutOut_preimage_avoiding (elementForget hL (startFrames k H X) _)
        (fun φ => mem_agreeing_of_hom hL φ) (cutOut_agreeing hL _)) J.framedInsertion
          (fun z => J.mem_agreeing (fun _ => rfl) z.1)
            (J.bijective_map_framedInsertion (bijective_map_attachedStep hH J))
              (fun _ hw => J.exists_framedInsertion_hom (exists_attachedStep_hom hH J hw))
                (δ := fun _ => framedCentre hL rfl)
                  (fun _ z => (elementForget hL (startFrames k H X) _).toFunctor.map_injective
                    (map_attachedSign hH J z.1)) hM₀ (fun _ => hM) fun _ => hN

end SatakeTheory

end
