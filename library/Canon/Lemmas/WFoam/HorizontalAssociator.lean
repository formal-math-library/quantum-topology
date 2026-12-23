import Canon.WFoam.HorizontalAssociator
import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Lemmas.KashiwaraVergne.Associator

/-!
# Evaluating a horizontal chord associator

The relations of horizontal chords on three strands say that every chord commutes with the sum of
the three. So at elements with this property a horizontal chord associator takes the value of its
Drinfeld associator; the derivations of the infinitesimal braids are such elements.

## Main results

* `WFoamB.lift_chord_component_subst`: the terms of `Ψ(t¹², t²³)` modulo the relations.
* `WFoamB.IsHorizontalChordAssociator.of_subst`: `Ψ(t¹², t²³)` itself is one.
* `WFoamB.lift_eq_of_lift_chord_eq`: evaluation at elements that satisfy the relations.
* `WFoamB.opEval_eq_assocAut_of_lift_chord_eq`: the value `Ψ^{1,2,3}` at the derivations.
-/

namespace WFoamB

open GradedCompletion (component)
open FreeAlgebra (gradedPart)
open ChordDiagram.HorizontalAlgebra (chord)
open KV KV.Ass

variable {K : Type*} [Field K] {Φ : Ass K (Fin 3)} {Ψ : Ass K (Fin 2)}

/-- Modulo the relations of horizontal chords the term of degree `d` of `Ψ(t¹², t²³)` is the value
of that of `Ψ` at the two chords. -/
theorem lift_chord_component_subst (Ψ : Ass K (Fin 2)) (d : ℕ) :
    FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide), chord K (0 : Fin 3) 2 (by decide),
        chord K (1 : Fin 3) 2 (by decide)]
          (component (gradedPart K (Fin 3)) d (subst ![gen 0, gen 2] Ψ)) =
      FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide), chord K (1 : Fin 3) 2 (by decide)]
        (component (gradedPart K (Fin 2)) d Ψ) := by
  rw [show (![gen 0, gen 2] : Fin 2 → Ass K (Fin 3)) = fun y =>
      FreeAlgebra.lift K gen (FreeAlgebra.ι K ((![0, 2] : Fin 2 → Fin 3) y)) by
    funext y; fin_cases y <;> simp,
    component_subst_lift_gen fun y => KV.ι_mem_gradedPart_one _]
  exact AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun y => by fin_cases y <;> simp) :
    (FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide), chord K (0 : Fin 3) 2 (by decide),
        chord K (1 : Fin 3) 2 (by decide)]).comp
          (FreeAlgebra.lift K fun y => FreeAlgebra.ι K ((![0, 2] : Fin 2 → Fin 3) y)) =
      FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide),
        chord K (1 : Fin 3) 2 (by decide)]) _

/-- The series `Ψ(t¹², t²³)` of a Drinfeld associator is a horizontal chord associator. -/
theorem IsHorizontalChordAssociator.of_subst [CharZero K] (hΨ : IsDrinfeldAssociator Ψ) :
    IsHorizontalChordAssociator (subst ![gen 0, gen 2] Ψ : Ass K (Fin 3)) :=
  ⟨Ψ, hΨ, lift_chord_component_subst Ψ⟩

/-- Two series that agree modulo the relations of horizontal chords agree at any three elements
each of which commutes with their sum. -/
theorem lift_eq_of_lift_chord_eq (hΦ : ∀ d,
      FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide), chord K (0 : Fin 3) 2 (by decide),
          chord K (1 : Fin 3) 2 (by decide)] (component (gradedPart K (Fin 3)) d Φ) =
        FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide), chord K (1 : Fin 3) 2 (by decide)]
          (component (gradedPart K (Fin 2)) d Ψ))
    {A : Type*} [Ring A] [Algebra K A] {y : Fin 3 → A}
    (hy : ∀ a, Commute (y a) (y 0 + y 1 + y 2)) (d : ℕ) :
    FreeAlgebra.lift K y (component (gradedPart K (Fin 3)) d Φ) =
      FreeAlgebra.lift K ![y 0, y 2] (component (gradedPart K (Fin 2)) d Ψ) := by
  let f : ChordDiagram.Chord 3 → A := fun c =>
    y (Sym2.lift ⟨fun i j : Fin 3 =>
      if i = 0 ∨ j = 0 then (if i = 1 ∨ j = 1 then (0 : Fin 3) else 1) else 2,
      fun i j => by simp only [or_comm]⟩ c.1)
  have h4T : ∀ (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l),
      f (ChordDiagram.Chord.mk i j hij) *
          (f (ChordDiagram.Chord.mk i l hil) + f (ChordDiagram.Chord.mk j l hjl)) =
        (f (ChordDiagram.Chord.mk i l hil) + f (ChordDiagram.Chord.mk j l hjl)) *
          f (ChordDiagram.Chord.mk i j hij) := by
    intro i j l hij hil hjl
    have e : f (ChordDiagram.Chord.mk i l hil) + f (ChordDiagram.Chord.mk j l hjl) =
        y 0 + y 1 + y 2 - f (ChordDiagram.Chord.mk i j hij) := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        first | exact absurd rfl hij | exact absurd rfl hil | exact absurd rfl hjl |
          (simp [f, ChordDiagram.Chord.mk] <;> abel)
    rw [e]
    exact ((hy _).sub_right (Commute.refl _)).eq
  let g := ChordDiagram.HorizontalAlgebra.lift (k := K) f h4T
    fun i j l m hij hlm h1 h2 h3 h4 => absurd h4 (by revert hij hlm h1 h2 h3; decide +revert)
  have h3 : (g.comp (FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide),
      chord K (0 : Fin 3) 2 (by decide), chord K (1 : Fin 3) 2 (by decide)])) =
        FreeAlgebra.lift K y :=
    FreeAlgebra.hom_ext (funext fun a => by fin_cases a <;> simp [g, f, ChordDiagram.Chord.mk])
  have h2 : (g.comp (FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide),
      chord K (1 : Fin 3) 2 (by decide)])) = FreeAlgebra.lift K ![y 0, y 2] :=
    FreeAlgebra.hom_ext (funext fun a => by fin_cases a <;> simp [g, f, ChordDiagram.Chord.mk])
  rw [← h3, ← h2, AlgHom.comp_apply, AlgHom.comp_apply, hΦ d]

/-- At the derivations of the infinitesimal braids the value is `Ψ^{1,2,3}`. -/
theorem opEval_eq_assocAut_of_lift_chord_eq (hΦ : ∀ d,
      FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide), chord K (0 : Fin 3) 2 (by decide),
          chord K (1 : Fin 3) 2 (by decide)] (component (gradedPart K (Fin 3)) d Φ) =
        FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide), chord K (1 : Fin 3) 2 (by decide)]
          (component (gradedPart K (Fin 2)) d Ψ)) :
    opEval Φ ![tupleDer (infBraid K 3 0 1), tupleDer (infBraid K 3 0 2),
      tupleDer (infBraid K 3 1 2)] = assocAut Ψ 0 1 2 := by
  have key : ∀ {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l → Commute (tupleDer (infBraid K 3 i j))
      (tupleDer (infBraid K 3 i j) + (tupleDer (infBraid K 3 i l) + tupleDer (infBraid K 3 j l))) :=
    fun hij hil hjl => (Commute.refl _).add_right
      (tupleDer_add (K := K) _ _ ▸ commute_tupleDer_infBraid_add hij hil hjl)
  set y : Fin 3 → Module.End K (Ass K (Fin 3)) := ![tupleDer (infBraid K 3 0 1),
    tupleDer (infBraid K 3 0 2), tupleDer (infBraid K 3 1 2)] with hy
  have hy' : ∀ a, Commute (y a) (y 0 + y 1 + y 2) := fun a => by
    fin_cases a
    · simpa [hy, add_assoc] using key (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    · simpa [hy, infBraid_comm 3 (2 : Fin 3) 1, add_comm, add_left_comm, add_assoc] using
        key (i := 0) (j := 2) (l := 1) (by decide) (by decide) (by decide)
    · simpa [hy, infBraid_comm 3 (1 : Fin 3) 0, infBraid_comm 3 (2 : Fin 3) 0, add_comm,
        add_left_comm, add_assoc] using
        key (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide)
  simp only [assocAut, opEval,
    lift_eq_of_lift_chord_eq (A := Module.End K (Ass K (Fin 3))) hΦ (y := y) hy']
  rfl

end WFoamB
