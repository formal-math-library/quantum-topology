import Canon.WFoam.Compatible
import Canon.Lemmas.WFoam.HorizontalAssociator
import Canon.Lemmas.KashiwaraVergne.LieEval
import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration

/-!
# The two sides of the associator equation

The associator equation is written with the logarithm `φ` of the series of horizontal chords.
Every solution satisfies the same equation with the value of the series itself at the derivations
of the infinitesimal braids, and for a horizontal chord associator that equation is enough.

## Main results

* `WFoamB.IsAssociatorSolution.opEval_eq`: the equation for the value of the series.
* `WFoamB.IsHorizontalChordAssociator.isAssociatorSolution_iff`: the two are equivalent for a
  horizontal chord associator.
-/

open GradedCompletion (component)
open FreeAlgebra (gradedPart)
open ChordDiagram.HorizontalAlgebra (chord)
open KV KV.Ass

namespace WFoamB

variable {K : Type*} [Field K]

namespace IsAssociatorSolution

/-- The tuples of the three infinitesimal braids on three strands. -/
theorem piAlpha_eq :
    piAlpha K = fun y => tupleDer ((![infBraid K 3 0 1, infBraid K 3 0 2, infBraid K 3 1 2] :
      Fin 3 → Fin 3 → Ass K (Fin 3)) y) := by
  funext y
  fin_cases y <;> rfl

/-- The three tuples are tangential derivations. -/
theorem infBraid_mem (y : Fin 3) :
    (![infBraid K 3 0 1, infBraid K 3 0 2, infBraid K 3 1 2] :
      Fin 3 → Fin 3 → Ass K (Fin 3)) y ∈ tder K 3 := by
  fin_cases y <;> exact infBraid_mem_tder (by decide)

/-- Each derivation commutes with the sum of the three. -/
theorem commute_piAlpha (a : Fin 3) :
    Commute (piAlpha K a) (piAlpha K 0 + piAlpha K 1 + piAlpha K 2) := by
  have key : ∀ {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l → Commute (tupleDer (infBraid K 3 i j))
      (tupleDer (infBraid K 3 i j) + (tupleDer (infBraid K 3 i l) + tupleDer (infBraid K 3 j l))) :=
    fun hij hil hjl => (Commute.refl _).add_right
      (tupleDer_add (K := K) _ _ ▸ commute_tupleDer_infBraid_add hij hil hjl)
  fin_cases a
  · simpa [piAlpha, add_assoc] using
      key (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
  · simpa [piAlpha, infBraid_comm 3 (2 : Fin 3) 1, add_comm, add_left_comm, add_assoc] using
      key (i := 0) (j := 2) (l := 1) (by decide) (by decide) (by decide)
  · simpa [piAlpha, infBraid_comm 3 (1 : Fin 3) 0, infBraid_comm 3 (2 : Fin 3) 0, add_comm,
      add_left_comm, add_assoc] using
      key (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide)

/-- Series with one class modulo the relations of horizontal chords have one value at the
derivations of the infinitesimal braids. -/
theorem opEval_eq_of_chordClass_eq {Φ Φ' : Ass K (Fin 3)}
    (h : ∀ d, chordClass d Φ = chordClass d Φ') :
    opEval Φ (piAlpha K) = opEval Φ' (piAlpha K) := by
  let f : ChordDiagram.Chord 3 → Module.End K (Ass K (Fin 3)) := fun c =>
    piAlpha K (Sym2.lift ⟨fun i j : Fin 3 =>
      if i = 0 ∨ j = 0 then (if i = 1 ∨ j = 1 then (0 : Fin 3) else 1) else 2,
      fun i j => by simp only [or_comm]⟩ c.1)
  have h4T : ∀ (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l),
      f (ChordDiagram.Chord.mk i j hij) *
          (f (ChordDiagram.Chord.mk i l hil) + f (ChordDiagram.Chord.mk j l hjl)) =
        (f (ChordDiagram.Chord.mk i l hil) + f (ChordDiagram.Chord.mk j l hjl)) *
          f (ChordDiagram.Chord.mk i j hij) := by
    intro i j l hij hil hjl
    have e : f (ChordDiagram.Chord.mk i l hil) + f (ChordDiagram.Chord.mk j l hjl) =
        piAlpha K 0 + piAlpha K 1 + piAlpha K 2 - f (ChordDiagram.Chord.mk i j hij) := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        first | exact absurd rfl hij | exact absurd rfl hil | exact absurd rfl hjl |
          (simp [f, ChordDiagram.Chord.mk] <;> abel)
    rw [e]
    exact (Commute.sub_right (R := Module.End K (Ass K (Fin 3))) (commute_piAlpha _)
      (Commute.refl _)).eq
  let g := ChordDiagram.HorizontalAlgebra.lift (k := K) f h4T
    fun i j l m hij hlm h1 h2 h3 h4 => absurd h4 (by revert hij hlm h1 h2 h3; decide +revert)
  have hg : g.comp (FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide),
      chord K (0 : Fin 3) 2 (by decide), chord K (1 : Fin 3) 2 (by decide)]) =
        FreeAlgebra.lift K (piAlpha K) :=
    FreeAlgebra.hom_ext (funext fun a => by fin_cases a <;> simp [g, f, ChordDiagram.Chord.mk])
  have hd : ∀ d, FreeAlgebra.lift K (piAlpha K) (component (gradedPart K (Fin 3)) d Φ) =
      FreeAlgebra.lift K (piAlpha K) (component (gradedPart K (Fin 3)) d Φ') := fun d => by
    rw [← hg, AlgHom.comp_apply, AlgHom.comp_apply]
    exact congrArg g (h d)
  simp only [opEval, hd]

variable [CharZero K] {Φ : Ass K (Fin 3)} {u : tder K 2}

attribute [local instance] LieRing.ofAssociativeRing in
/-- **A solution satisfies the equation for the value of the series** at the derivations of the
infinitesimal braids. -/
theorem opEval_eq (h : IsAssociatorSolution Φ u) :
    opEval Φ ![tupleDer (infBraid K 3 0 1), tupleDer (infBraid K 3 0 2),
        tupleDer (infBraid K 3 1 2)] =
      tanExp (-ins ![some 1, some 1, some 0] (u : Fin 2 → Ass K (Fin 2))) *
        tanExp (-ins ![some 1, some 0, none] (u : Fin 2 → Ass K (Fin 2))) *
        tanExp (ins ![none, some 1, some 0] (u : Fin 2 → Ass K (Fin 2))) *
        tanExp (ins ![some 1, some 0, some 0] (u : Fin 2 → Ass K (Fin 2))) := by
  obtain ⟨φ, hφ, D, hD, hclass, -, hDφ, hexp⟩ := h
  have hc : ∀ y, (![infBraid K 3 0 1, infBraid K 3 0 2, infBraid K 3 1 2] :
      Fin 3 → Fin 3 → Ass K (Fin 3)) y ∈ tupleDegGE K 3 1 :=
    fun y => tder_le_tupleDegGE_one _ (infBraid_mem y)
  have hD' : D = lieEval φ ![infBraid K 3 0 1, infBraid K 3 0 2, infBraid K 3 1 2] :=
    tupleDer_injOn_tder hD (lieEval_mem_tder φ infBraid_mem)
      (by rw [tupleDer_lieEval hφ hc, hDφ, piAlpha_eq])
  change opEval Φ (piAlpha K) = _
  rw [← opEval_eq_of_chordClass_eq hclass, ← hexp, hD', tanExp_lieEval hφ hc, piAlpha_eq]

end IsAssociatorSolution

attribute [local instance] LieRing.ofAssociativeRing in
/-- **For a horizontal chord associator** the associator equation is the equation for its value
at the derivations of the infinitesimal braids: it is the exponential of a Lie series in the
chords, and the logarithm of that value is a special derivation. -/
theorem IsHorizontalChordAssociator.isAssociatorSolution_iff [CharZero K] {Φ : Ass K (Fin 3)}
    (hA : IsHorizontalChordAssociator Φ) (u : tder K 2) :
    IsAssociatorSolution Φ u ↔
      opEval Φ ![tupleDer (infBraid K 3 0 1), tupleDer (infBraid K 3 0 2),
          tupleDer (infBraid K 3 1 2)] =
        tanExp (-ins ![some 1, some 1, some 0] (u : Fin 2 → Ass K (Fin 2))) *
          tanExp (-ins ![some 1, some 0, none] (u : Fin 2 → Ass K (Fin 2))) *
          tanExp (ins ![none, some 1, some 0] (u : Fin 2 → Ass K (Fin 2))) *
          tanExp (ins ![some 1, some 0, some 0] (u : Fin 2 → Ass K (Fin 2))) := by
  refine ⟨IsAssociatorSolution.opEval_eq, fun h => ?_⟩
  obtain ⟨Ψ, hΨ, hΦ⟩ := hA
  obtain ⟨h0, hlie⟩ := hΨ.log_mem_lie
  obtain ⟨ψ, hψ, hψT, -, hsp, -⟩ := exists_tder_assocAut hΨ
  have hgen : ∀ y : Fin 2, (![gen 0, gen 2] : Fin 2 → Ass K (Fin 3)) y ∈ lie K (Fin 3) :=
    fun y => by fin_cases y <;> exact gen_mem_lie _
  set φ : Ass K (Fin 3) := subst ![gen 0, gen 2] (GradedCompletion.log Ψ) with hφdef
  have hφ : φ ∈ lie K (Fin 3) := subst_mem_lie hgen hlie
  have hexp : GradedCompletion.exp φ = subst ![gen 0, gen 2] Ψ := by
    have e := (isFilteredAlgHom_subst (K := K) (![gen 0, gen 2] : Fin 2 → Ass K (Fin 3))).map_exp
      (f := GradedCompletion.log Ψ) (coeff_nil_of_mem_lie hlie)
    rw [GradedCompletion.exp_log h0] at e
    exact e.symm
  have hclass : ∀ d, IsAssociatorSolution.chordClass d (GradedCompletion.exp φ) =
      IsAssociatorSolution.chordClass d Φ := fun d => by
    rw [hexp]
    unfold IsAssociatorSolution.chordClass
    rw [hΦ d, show (![gen 0, gen 2] : Fin 2 → Ass K (Fin 3)) = fun y =>
        FreeAlgebra.lift K gen (FreeAlgebra.ι K ((![0, 2] : Fin 2 → Fin 3) y)) by
      funext y; fin_cases y <;> simp,
      component_subst_lift_gen fun y => KV.ι_mem_gradedPart_one _]
    exact AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun y => by fin_cases y <;> simp) :
      (FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide), chord K (0 : Fin 3) 2 (by decide),
          chord K (1 : Fin 3) 2 (by decide)]).comp
            (FreeAlgebra.lift K fun y => FreeAlgebra.ι K ((![0, 2] : Fin 2 → Fin 3) y)) =
        FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide),
          chord K (1 : Fin 3) 2 (by decide)]) _
  have hc : ∀ y, (![infBraid K 3 0 1, infBraid K 3 0 2, infBraid K 3 1 2] :
      Fin 3 → Fin 3 → Ass K (Fin 3)) y ∈ tupleDegGE K 3 1 :=
    fun y => tder_le_tupleDegGE_one _ (IsAssociatorSolution.infBraid_mem y)
  set D := lieEval φ ![infBraid K 3 0 1, infBraid K 3 0 2, infBraid K 3 1 2] with hDdef
  have hD : D ∈ tder K 3 := lieEval_mem_tder φ IsAssociatorSolution.infBraid_mem
  have hval : tanExp D = opEval Φ (IsAssociatorSolution.piAlpha K) := by
    rw [hDdef, tanExp_lieEval hφ hc, ← IsAssociatorSolution.piAlpha_eq,
      IsAssociatorSolution.opEval_eq_of_chordClass_eq hclass]
  have hψD : D = ψ := tanExp_injOn_tder hD hψ (by
    rw [hval, hψT]
    exact opEval_eq_assocAut_of_lift_chord_eq hΦ)
  refine ⟨φ, hφ, D, hD, hclass, hψD ▸ hsp, ?_, hval.trans h⟩
  rw [hDdef, tupleDer_lieEval hφ hc, IsAssociatorSolution.piAlpha_eq]

end WFoamB
