import Canon.Other.Proofs.Lemmas.Knot.DoubleTwistDiagrams
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Diagram

/-!
# The growth of Kashaev's invariant of `5₂`

Every diagram of a knot `5₂`, of either hand and orientation, has at `exp (2π i / N)` a reduced
coloured Jones value of the modulus of Kashaev's double sum. So Kashaev's invariant of every braid
word that closes to such a knot is eventually non-zero and grows like the saddle value.

## Main results

* `Canon.FiveTwo.norm_reducedColoredJonesValue`
* `Canon.FiveTwo.eventually_ne_zero_and_tendsto_log_kashaevInvariant`
-/

noncomputable section

open Filter Topology LaurentPolynomial

namespace Canon.FiveTwo

open QuantumDilog (isPrimitiveRoot_root)
/-- The coloured Jones polynomials of a knot `5₂` are those of the closed word, or all of them
are those with the variable inverted. -/
theorem coloredJones_eq_or_eq_invert {K : Knot} (hK : K.IsFiveTwo) {D : LinkDiagram}
    (hD : D.Represents K.1) :
    (∀ n, D.coloredJones n = word.closureDiagram.coloredJones n) ∨
      ∀ n, D.coloredJones n = invert (word.closureDiagram.coloredJones n) := by
  have hk : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 K.2
  have key : ∀ D₀ : LinkDiagram, ∀ D' : UnorientedDiagram, D'.Represents K.1 →
      D₀.toUnorientedDiagram.IsIso D' → ∀ n, D.coloredJones n = D₀.coloredJones n := by
    intro D₀ D' h h₀ n
    rcases h.represents_or_represents_reverse K.2 h₀ with h | h
    · exact LinkDiagram.coloredJones_eq_of_isIsotopic hD h (Link.isIsotopic_refl _) hk n
    · rw [← LinkDiagram.coloredJones_reverse D]
      exact LinkDiagram.coloredJones_eq_of_isIsotopic hD.reverse h (Link.isIsotopic_refl _)
        (hD.reverse.isKnotDiagram_iff.2 K.2) n
  have hw : ∀ n, LinkDiagram.fiveTwo.coloredJones n = word.closureDiagram.coloredJones n :=
    fun n => (reidemeisterEquiv_word.coloredJones_eq word_isKnotDiagram n).symm
  rcases hK with h | h
  · exact .inl fun n => (key _ _ h fiveTwo_isIso_doubleTwistDiagram n).trans (hw n)
  · exact .inr fun n => (key _ _ h fiveTwo_mirror_isIso_doubleTwistDiagram n).trans
      ((LinkDiagram.coloredJones_mirror _ n).trans (congrArg invert (hw n)))

/-- Every diagram of a knot `5₂` has at `exp (2π i / N)` a reduced coloured Jones value of the
modulus of Kashaev's sum. -/
theorem norm_reducedColoredJonesValue {K : Knot} (hK : K.IsFiveTwo) {D : LinkDiagram}
    (hD : D.Represents K.1) {N : ℕ} (hN : 1 ≤ N) :
    ‖D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N)‖ = ‖kashaevSum N‖ := by
  have : NeZero N := ⟨by omega⟩
  set A := Kashaev.quarterRoot N with hA
  have hval : ∀ (E : LinkDiagram), E.IsKnotDiagram → ∀ p : ℤ[T;T⁻¹],
      E.coloredJones N = bracketQInt N * p →
      E.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N) =
        eval₂ (Int.castRingHom ℂ) A p := fun E hE p hp => by
    rw [LinkDiagram.reducedColoredJonesValue, LinkDiagram.reducedColoredJones, hp, map_mul,
      mul_div_cancel_left₀ _ (Kashaev.intLaurentToRatFunc_bracketQInt_ne_zero hN),
      show E.numComponents = 1 from hE,
      show Complex.exp (2 * Real.pi * Complex.I / N / 4) = (A : ℂ) by
        rw [hA, Kashaev.quarterRoot, Units.val_mk0]; congr 1; ring,
      MelvinMorton.eval_intLaurentToRatFunc]
    simp
  have hconj : ∀ p : ℤ[T;T⁻¹], eval₂ (Int.castRingHom ℂ) A (invert p) =
      starRingEnd ℂ (eval₂ (Int.castRingHom ℂ) A p) := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | C_mul_T n a =>
      have hc : starRingEnd ℂ (A : ℂ) = (A : ℂ)⁻¹ := by
        rw [hA, Kashaev.quarterRoot, Units.val_mk0, ← Complex.exp_conj, ← Complex.exp_neg]
        simp [neg_div, map_ofNat]
      simp [hc]
  obtain ⟨p, hp⟩ : ∃ p, word.closureDiagram.coloredJones N = bracketQInt N * p :=
    ⟨_, MelvinMorton.coloredJones_closureDiagram_of_isKnotDiagram (by norm_num : 2 ≤ 3)
      word_isKnotDiagram (⟨0, hN⟩ : Fin N)⟩
  have hsum := congrArg norm ((hval _ word_isKnotDiagram p hp).symm.trans
    reducedColoredJonesValue_word)
  rw [norm_mul, Complex.norm_conj, IsPrimitiveRoot.norm'_eq_one (isPrimitiveRoot_root (by omega))
    (by omega), one_mul] at hsum
  have hk : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 K.2
  rcases coloredJones_eq_or_eq_invert hK hD with h | h
  · rw [hval D hk p ((h N).trans hp), hsum]
  · rw [hval D hk (invert p) ((h N).trans (by rw [hp, map_mul, invert_bracketQInt])), hconj,
      Complex.norm_conj, hsum]

/-- Kashaev's invariant of a braid word whose closure is a knot `5₂` is eventually non-zero, and
`2π` times its logarithm grows like `N` times `2π` times the real part of the saddle value. -/
theorem eventually_ne_zero_and_tendsto_log_kashaevInvariant {t₀ u₀ : ℂ} (hs : IsSaddle t₀ u₀)
    {K : Knot} (hK : K.IsFiveTwo) {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.closureDiagram.Represents K.1) :
    (∀ᶠ N : ℕ in atTop, w.kashaevInvariant N ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * Real.pi * Real.log ‖w.kashaevInvariant N‖ / N) atTop
        (𝓝 (2 * Real.pi * (potential t₀ u₀).re)) := by
  have hk : w.closureDiagram.IsKnotDiagram := hw.isKnotDiagram_iff.2 K.2
  have he : ∀ N : ℕ, 1 ≤ N → ‖w.kashaevInvariant N‖ = ‖kashaevSum N‖ := fun N hN => by
    rw [Kashaev.kashaevInvariant_eq_closureDiagram hk hN, norm_reducedColoredJonesValue hK hw hN]
  obtain ⟨h₀, hlim⟩ := eventually_ne_zero_and_tendsto_log_kashaevSum hs
  refine ⟨?_, ?_⟩
  · filter_upwards [h₀, eventually_ge_atTop 1] with N h hN
    rwa [← norm_ne_zero_iff, he N hN, norm_ne_zero_iff]
  · refine (hlim.const_mul (2 * Real.pi)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [he N hN, mul_div_assoc]

end Canon.FiveTwo

end
