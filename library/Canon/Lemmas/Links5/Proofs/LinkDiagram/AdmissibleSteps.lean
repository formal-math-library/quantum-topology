/-
The admissible steps between link diagrams are the admissible steps between their numberings.
-/
import Canon.Lemmas.FloerAnalysis.LINK.StepChain
import Canon.Lemmas.Links5.Proofs.LinkDiagram.Chains
import Canon.Published5.AdmissibleStep

/-!
# Admissible steps of link diagrams

Whether a diagram is admissible does not depend on the numbers of its basepoints.  So the steps of
`Published5.LinkDiagram.IsAdmissibleStep` are those of `FloerAnalysis.Link.IsAdmissibleStep`, up to
these numbers, and so are their chains from an admissible diagram.

## Main results

* `Links5.isAdmissibleStep_iff`: single steps agree.
* `Links5.reflTransGen_isAdmissibleStep_iff`: chains agree.
-/

open Relation FloerAnalysis FloerAnalysis.Link Published5

namespace Links5

variable {l : ℕ} {P Q : LinkDiagram l} {X Y : OnComponents l}

/-- A link diagram is admissible when its numberings are. -/
theorem IsNumbering.isAdmissible_iff (h : IsNumbering X P) :
    X.2.1.D.IsAdmissible ↔ P.IsAdmissible := by
  obtain ⟨σ, τ, e, -⟩ := h
  rw [e]
  rfl

/-- An admissible step between link diagrams is one from any numbering of the first to some
numbering of the second. -/
theorem exists_isAdmissibleStep (h : P.IsAdmissibleStep Q) (hX : IsNumbering X P) :
    ∃ Y, IsNumbering Y Q ∧ Link.IsAdmissibleStep X Y :=
  have ⟨Y, hY, hs⟩ := exists_isLinkStep h.1 hX
  ⟨Y, hY, hs, hY.isAdmissible_iff.2 h.2⟩

/-- An admissible step between numberings of two link diagrams is one between the diagrams. -/
theorem isAdmissibleStep_of_isNumbering (hX : IsNumbering X P) (hY : IsNumbering Y Q)
    (h : Link.IsAdmissibleStep X Y) : P.IsAdmissibleStep Q :=
  ⟨isStep_of_isLinkStep hX hY h.1, hY.isAdmissible_iff.1 h.2⟩

/-- **Admissible steps.**  The admissible steps between link diagrams are those between their
numberings. -/
theorem isAdmissibleStep_iff :
    P.IsAdmissibleStep Q ↔
      ∃ X Y, IsNumbering X P ∧ IsNumbering Y Q ∧ Link.IsAdmissibleStep X Y :=
  ⟨fun h => have ⟨Y, hY, hs⟩ := exists_isAdmissibleStep h (isNumbering_refl P)
    ⟨_, Y, isNumbering_refl P, hY, hs⟩,
    fun ⟨_, _, hX, hY, h⟩ => isAdmissibleStep_of_isNumbering hX hY h⟩

/-- **Chains of admissible steps** from an admissible link diagram are those between numberings. -/
theorem reflTransGen_isAdmissibleStep_iff (hP : P.IsAdmissible) :
    ReflTransGen LinkDiagram.IsAdmissibleStep P Q ↔
      ∃ X Y, IsNumbering X P ∧ IsNumbering Y Q ∧ ReflTransGen Link.IsAdmissibleStep X Y := by
  constructor
  · intro h
    suffices ∃ Y, IsNumbering Y Q ∧ ReflTransGen Link.IsAdmissibleStep
        ⟨P.k, numbered P (Equiv.refl _) (Equiv.refl _), P.component⟩ Y from
      have ⟨Y, hY, h'⟩ := this
      ⟨_, Y, isNumbering_refl P, hY, h'⟩
    induction h with
    | refl => exact ⟨_, isNumbering_refl P, .refl⟩
    | tail _ hs ih =>
      obtain ⟨Y, hY, h'⟩ := ih
      obtain ⟨Z, hZ, hs'⟩ := exists_isAdmissibleStep hs hY
      exact ⟨Z, hZ, h'.tail hs'⟩
  · rintro ⟨X, Y, hX, hY, h⟩
    obtain ⟨Q', hQ', hA, h'⟩ : ∃ Q', IsNumbering Y Q' ∧ Q'.IsAdmissible ∧
        ReflTransGen LinkDiagram.IsAdmissibleStep P Q' := by
      clear hY
      induction h with
      | refl => exact ⟨P, hX, hP, .refl⟩
      | tail _ hs ih =>
        obtain ⟨Q', hQ', -, h'⟩ := ih
        obtain ⟨Q'', hQ''⟩ := exists_isNumbering_of_isLinkStep hQ' hs.1
        have h'' := isAdmissibleStep_of_isNumbering hQ' hQ'' hs
        exact ⟨Q'', hQ'', h''.2, h'.tail h''⟩
    exact h'.tail (isAdmissibleStep_of_isNumbering hQ' hY
      ⟨isLinkStep_refl Y, hQ'.isAdmissible_iff.2 hA⟩)

end Links5
