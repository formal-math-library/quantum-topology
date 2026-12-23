import Canon.MelvinMorton.AlexanderConway
import Canon.MelvinMorton.HighestOrderPart
import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.Burau.Conway
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.MelvinMorton.HighestOrderPartMk
import Canon.Lemmas.MelvinMorton.Unnormalized

/-!
# The power series of the Melvin–Morton conjecture as invariants of knots

The highest order part of the coloured Jones polynomial and the Alexander–Conway power series
are defined on braid words. By the theorems of Alexander and Markov every link is the closure of
a braid word, and two words with the same closure have Markov equivalent braids; both series take
the same value on such words.

## Main results

* `Braid.exists_isClosure_mk`: every link in `ℝ³` is the closure of a braid word.
* `Braid.markovEquiv_of_isClosure`: two braid words with the same closure, a link with at least
  one component, have Markov equivalent braids.
* `MelvinMorton.highestOrderPart_eq_of_isClosure`,
  `MelvinMorton.alexanderConwaySeries_eq_of_isClosure_mk`: the two series on two words with the
  same closure.
* `MelvinMorton.highestOrderPart_mul_alexanderConwaySeries`: `MM · A = 1` on a word whose closure
  is a knot.
-/

open scoped Manifold

namespace Braid

variable {m : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- A braid with a closure that has at least one component has at least one strand. -/
theorem IsClosure.one_le_of_one_le {n : ℕ} {β : BraidGroup n} (h : IsClosure β L) (hm : 1 ≤ m) :
    1 ≤ n := by
  obtain ⟨w, L₀, -, ⟨g, -⟩, -⟩ := h
  exact Nat.one_le_iff_ne_zero.2 fun h0 => (h0 ▸ g ⟨0, hm⟩).elim0

/-- Every link in `ℝ³` is the closure of a braid word (Alexander's theorem). -/
theorem exists_isClosure_mk
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L := by
  obtain ⟨L₀, hiso, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := IsBraided.exists_isClosure (K := L₀) hbr
  obtain ⟨w, rfl⟩ := exists_mk_eq β
  exact ⟨n, w, hβ.of_isotopic hiso.symm⟩

/-- Two braids with the same closure, a link with at least one component, are Markov equivalent
(Markov's theorem). -/
theorem markovEquiv_of_isClosure (hm : 1 ≤ m) {n n' : ℕ} {β : BraidGroup n} {β' : BraidGroup n'}
    (h : IsClosure β L) (h' : IsClosure β' L) : MarkovEquiv ⟨n, β⟩ ⟨n', β'⟩ :=
  markovEquiv_of_equivalent_closures (h.one_le_of_one_le hm) (h'.one_le_of_one_le hm) h h'
    (Knot.Link.Equivalent.refl L)

end Braid

namespace MelvinMorton

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {n n' : ℕ}
  {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}

/-- The part of highest order of the coloured Jones polynomial is the same for two braid words with
Markov equivalent braids. -/
theorem highestOrderPart_eq_of_markovEquiv (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (n' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨n', Braid.BraidGroup.mk n' (FreeGroup.mk w')⟩) :
    highestOrderPart n w = highestOrderPart n' w' := by
  simp only [highestOrderPart, ColoredJones.unnormalized_eq_of_markovEquiv _ w w' h]

/-- The Alexander–Conway power series of the braid of a word is the same for two words with
Markov equivalent braids. -/
theorem alexanderConwaySeries_mk_eq_of_markovEquiv [NeZero n] [NeZero n']
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨n', Braid.BraidGroup.mk n' (FreeGroup.mk w')⟩) :
    alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      alexanderConwaySeries (Braid.BraidGroup.mk n' (FreeGroup.mk w')) := by
  rw [alexanderConwaySeries, alexanderConwaySeries, Burau.conwayPolynomial_spec.1 _ _ _ _ h]

/-- Two braid words whose closure is the same knot have the same highest order part of the
coloured Jones polynomial. -/
theorem highestOrderPart_eq_of_isClosure
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hw' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K) :
    highestOrderPart n w = highestOrderPart n' w' :=
  highestOrderPart_eq_of_markovEquiv w w' (Braid.markovEquiv_of_isClosure le_rfl hw hw')

/-- Two braid words whose closure is the same knot have the same Alexander–Conway power
series. -/
theorem alexanderConwaySeries_eq_of_isClosure_mk [NeZero n] [NeZero n']
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hw' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K) :
    alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      alexanderConwaySeries (Braid.BraidGroup.mk n' (FreeGroup.mk w')) :=
  alexanderConwaySeries_mk_eq_of_markovEquiv w w' (Braid.markovEquiv_of_isClosure le_rfl hw hw')

/-- **The Melvin–Morton conjecture on a braid word**: if the closure of the braid of `w` is a
knot, the highest order part of its coloured Jones polynomial is inverse to its Alexander–Conway
power series. -/
theorem highestOrderPart_mul_alexanderConwaySeries [NeZero n]
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K) :
    highestOrderPart n w * alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)) = 1 := by
  obtain ⟨b, hb, hMM⟩ := exists_coeff_unnormalized_of_isClosure w K hw
  rw [highestOrderPart_eq_mk hb, hMM]

end MelvinMorton
