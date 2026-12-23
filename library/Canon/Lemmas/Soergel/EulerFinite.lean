import Canon.Lemmas.Soergel.EulerSeries
import Canon.Lemmas.Soergel.RouquierModel

/-!
# Finiteness of the triply graded homology of a braid word

The Rouquier complex of a braid word is homotopy equivalent to a model whose pieces are
finite-dimensional and vanish in low polynomial degrees and outside finitely many homological
degrees.  So, over a field, every piece of the triply graded homology of a braid word is
finite-dimensional, for each polynomial degree only finitely many pieces are not zero, and the
polynomial degrees of the pieces that are not zero are bounded below.  This is what is needed for
the Euler characteristic of the triply graded homology to be a Laurent series.
-/

namespace Soergel

open BimoduleComplex

variable {K : Type} [Field K] {n : ℕ}

/-- **Finiteness of the triply graded homology of a braid word.**  Over a field, every piece of
the triply graded homology of the Rouquier complex of a braid word is finite-dimensional; for
each polynomial degree only finitely many pieces are not zero; and the polynomial degrees of the
pieces that are not zero are bounded below. -/
theorem finite_tripleHomology_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    (∀ i p b : ℤ, Module.Finite K (tripleHomology (rouquierEH K n w) i p b)) ∧
    (∀ p : ℤ, {x : ℤ × ℤ | Nontrivial (tripleHomology (rouquierEH K n w) x.1 p x.2)}.Finite) ∧
    BddBelow {p : ℤ | ∃ i b : ℤ, Nontrivial (tripleHomology (rouquierEH K n w) i p b)} := by
  have hb := pieceBound_rouquierModel (k := K) w
  obtain ⟨h1, h2, c, hc⟩ :=
    finite_tripleHomology_of_piece (rouquierModel K n w) w.length hb.finite hb.eq_bot
  have e : ∀ i p b : ℤ, Nonempty (tripleHomology (rouquierEH K n w) i p b ≃ₗ[K]
      tripleHomology (rouquierModel K n w) i p b) := fun i p b =>
    tripleHomology_equiv_of_homotopyEquivalent
      (rouquierEH_htpyEquiv_rouquierModel w).homotopyEquivalent i p b
  refine ⟨fun i p b => ?_, fun p => (h2 p).subset fun x hx => ?_, c, ?_⟩
  · obtain ⟨e⟩ := e i p b
    have := h1 i p b
    exact Module.Finite.equiv e.symm
  · obtain ⟨e⟩ := e x.1 p x.2
    have : Nontrivial (tripleHomology (rouquierEH K n w) x.1 p x.2) := hx
    exact e.symm.toEquiv.nontrivial
  · rintro p ⟨i, b, hx⟩
    obtain ⟨e⟩ := e i p b
    exact hc ⟨i, b, e.symm.toEquiv.nontrivial⟩

end Soergel
