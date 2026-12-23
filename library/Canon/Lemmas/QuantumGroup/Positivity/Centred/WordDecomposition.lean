/-
Centred decompositions of weights from the mixed Hodge–Riemann property.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Assembly
import Canon.Lemmas.QuantumGroup.Positivity.Centred.CentreBound
import Canon.Lemmas.QuantumGroup.Positivity.Centred.WordPresentation

/-!
# Centred decompositions of weights

If the rings of the words of a weight in large blocks have centred decompositions over the spans
of `h` and the current coordinates, for example by the mixed Hodge–Riemann property, the weight
has a centred decomposition.  The size of the blocks only has to exceed a
bound from the degrees of a basis over the symmetric polynomials and the numbers of entries.

## Main results

* `QuantumGroup.PositivityRoute.hasCentredDecomposition_of_hasPolarizedBlocks`
* `QuantumGroup.PositivityRoute.hasCentredDecomposition_of_wordSpan`
* `QuantumGroup.PositivityRoute.hasCentredDecomposition_of_isMixedHR`
-/

open Finset MvPolynomial HodgeRiemann

noncomputable section

namespace QuantumGroup.PositivityRoute

attribute [local instance] fintype_word

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ} {N : ℕ}

/-- In blocks larger than the product of the differences of the levels the ring of a word is not
zero, so the dimension of its configuration is not negative. -/
theorem dimension_word_nonneg (hN : (levelVandermonde ν).totalDegree < N) (w : Word ν) :
    0 ≤ (Stage.tower ν N).config.dimension (wordArrows C w N) := by
  classical
  have hone : (1 : WordRing C w N) ≠ 0 := fun h => by
    obtain ⟨ι, _, _, U, e, c, hexp, hdual, hsym, hlin, -⟩ := exists_symmetric_basis ν
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
    · have := hexp 1
      rw [univ_eq_empty, sum_empty] at this
      exact zero_ne_one this
    have hz : wordSum C U (hN.trans_le' (Nat.zero_le _)) w (fun j => if j = j₀ then 1 else 0) = 0 :=
      (subsingleton_of_zero_eq_one h.symm).elim _ _
    have h1 := (wordSum_eq_zero_iff C _ hdual hsym hlin w _).1 hz j₀ 1 (by simp)
    have hdvd := Ideal.mem_span_singleton.1
      (mem_span_relation_of_mem_wordNull C w h1 one_mem_lineDegree (by simpa using hN))
    refine Polynomial.not_isUnit_of_natDegree_pos (relation C ν w) ?_ (isUnit_of_dvd_one hdvd)
    rw [(relation_monic_mem C w).2.2]
    exact Nat.succ_pos _
  have h := isValidWith_word C (N := N) w
  have : Nontrivial (WordRing C w N) := ⟨⟨1, 0, hone⟩⟩
  have := (wordLefschetz C w N).finite
  have hpos : 0 < Fintype.card ((Stage.tower ν N).config.Point (wordArrows C w N)) := by
    rw [← h.finrank_cohomologyRing]
    exact Module.finrank_pos
  have := Fintype.card_pos_iff.1 hpos
  exact h.dimension_nonneg

variable (ν) in
/-- If the rings of the words, as modules over the polynomials in `h` and the current coordinates,
have polarised centred blocks for one polynomial, the weight has a centred decomposition. -/
theorem hasCentredDecomposition_of_hasPolarizedBlocks
    (hgood : ∀ N, 0 < N → ∃ q₀ : Polynomial (Pol ν), ∀ w : Word ν,
      HasPolarizedBlocks (fun q => LinearMap.mulLeft ℝ (sideClass C N w q)) q₀
        (lefschetzWeights (wordLefschetz C w N))) :
    HasCentredDecomposition C ν := by
  classical
  obtain ⟨κ, _, _, U, e, c, hexp, hdual, hsym, hlin, hU, hdeg, hcount⟩ := exists_symmetric_basis ν
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, univ.filter (fun j => e j = 0) = {j₀} := by
    refine card_eq_one.1 ?_
    have h := hcount ℕ 0
    simp only [zero_pow_eq, sum_boole, Nat.cast_id] at h
    rw [h]
    refine prod_eq_one fun i _ => prod_eq_one fun r _ => ?_
    rw [filter_eq' (range (r + 1)) 0, if_pos (mem_range.2 (Nat.succ_pos r)), card_singleton]
  have hzero : ∀ j, e j = 0 ↔ j = j₀ := fun j => by
    simpa using congrArg (j ∈ ·) hj₀
  set E := univ.sup e
  set M := univ.sup fun w : Word ν => entryCount C w
  set N := (levelVandermonde ν).totalDegree + 2 * E + M + 2 with hNdef
  have hN : 0 < N := by omega
  obtain ⟨d₀, hd₀⟩ := exists_dimension_eq C ν N
  have hd : ∀ w : Word ν, ((wordLefschetz C w N).dim : ℤ) = entryCount C w + d₀ := fun w => by
    rw [← hd₀ w]
    exact Int.toNat_of_nonneg (dimension_word_nonneg C (by omega) w)
  choose p hp hfix hplin hpadj hpgr using fun w : Word ν => exists_wordRetraction C w (N := N)
  have hp2 : ∀ w x, p w (p w x) = p w x := fun w x => by
    obtain ⟨f, hf⟩ := hp w x
    rw [hf, hfix]
  have hpψ : ∀ w q x, p w (sideClass C N w q * x) = sideClass C N w q * p w x :=
    fun w q x => hplin w (sideLift ν q) x
  obtain ⟨q₀, hq₀⟩ := hgood N hN
  obtain ⟨ι, _, pk, z, g, hg, hgc, hgne, hgfib, hgsymm⟩ :=
    exists_family_retract (fun w => wordLefschetz C w N) (sideClass C N) p hq₀ hp2 hpgr hpψ hpadj
  have hz : ∀ a, |z a| ≤ (E : ℤ) := abs_centre_le_of_generators (fun w => wordLefschetz C w N)
    hp2 hpψ (e := e) (E := E) (γ := fun w j => lineMap C hN w (lineClass C w (Polynomial.C (U j))))
    (fun j => le_sup (mem_univ j))
    (fun w j => lineMap_mem_gr C hN w
      (C_mem_lineDegree (isHomogeneous_of_isWeightedHomogeneous_int (hU j))))
    (fun w j => by rw [lineMap_lineClass]; exact hfix w _)
    (fun w x => by
      obtain ⟨f, hf⟩ := hp w x
      rw [hf]
      exact exists_sideClass_generation C hN hexp hsym w f)
    hg hgc hgne hgfib hgsymm
  obtain ⟨Ψ, hP, hΨ⟩ := exists_presentation C hN hd p hp hfix hplin hexp hdual hsym hlin hU hdeg
    ((hzero j₀).2 rfl) (fun j hj => Nat.pos_of_ne_zero (mt (hzero j).1 hj))
    (gen := 2 * (E : ℤ) + M - d₀) (top := 4 * (E : ℤ) + M + 3 - d₀)
    (fun i => by
      have h1 : e i.2.1 ≤ E := le_sup (mem_univ _)
      have h2 := i.2.2.2
      have h3 : entryCount C i.1 ≤ M :=
        le_sup (f := fun w : Word ν => entryCount C w) (mem_univ _)
      push_cast
      omega)
    fun w n hn => by
      have h3 : entryCount C w ≤ M :=
        le_sup (f := fun w : Word ν => entryCount C w) (mem_univ _)
      omega
  exact hasCentredDecomposition_of_presentation hP
    (fun w => ⟨wordSum C U hN w, fun m => hΨ m w⟩) (D := 2 * (E : ℤ)) (by omega) (by omega)
    hg hgc hgne hgfib hgsymm fun a b => by
      have h1 := abs_le.1 (hz a)
      have h2 := abs_le.1 (hz b)
      omega

variable (ν) in
/-- Centred decompositions of the rings of the words over the spans of `h` and the current
coordinates, centred at the class of one polynomial, give a centred decomposition of the
weight. -/
theorem hasCentredDecomposition_of_wordSpan
    (hdec : ∀ N, 0 < N → ∃ q₀ : Polynomial (Pol ν), ∀ w : Word ν,
      sideClass C N w q₀ ∈ (wordLefschetz C w N).gr 1 ∧
        Nonempty (CentredDecomposition (wordLefschetz C w N) (wordSpan C N w)
          (sideClass C N w q₀))) :
    HasCentredDecomposition C ν :=
  hasCentredDecomposition_of_hasPolarizedBlocks C ν fun N hN => by
    obtain ⟨q₀, hq₀⟩ := hdec N hN
    exact ⟨q₀, fun w => hasPolarizedBlocks_of_centredDecomposition (hq₀ w).2.some (hq₀ w).1
      (sideClass C N w) (sideClass_mem_adjoin_wordSpan C w) rfl⟩

variable (ν) in
/-- The mixed Hodge–Riemann property of the configurations of the words of a weight gives a
centred decomposition of the weight. -/
theorem hasCentredDecomposition_of_isMixedHR
    (hHR : ∀ (N : ℕ) (w : Word ν), IsMixedHR (wordLefschetz C w N)
      ((Stage.tower ν N).config.ampleCone (wordArrows C w N)) 1 (wordLefschetz C w N).dim) :
    HasCentredDecomposition C ν :=
  hasCentredDecomposition_of_wordSpan C ν fun N hN => by
    obtain ⟨q₀, hq₀⟩ := exists_isRelInterior_sideClass C (ν := ν) (N := N) hN
    exact ⟨q₀, fun w => ⟨(hq₀ w).2.2.1.1, nonempty_centredDecomposition
      (isValidWith_word C w).isOpenCone_ampleCone (hHR N w) (hq₀ w)⟩⟩

end QuantumGroup.PositivityRoute
