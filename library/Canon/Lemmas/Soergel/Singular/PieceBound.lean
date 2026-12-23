import Canon.Lemmas.Soergel.Singular.PieceBound.Basic
import Canon.Soergel.Singular.Hochschild

/-!
# Finiteness of coloured triply graded homology

Over a field the homology of the termwise Hochschild homology of a complex with bounded and finitely
generated pieces is finite-dimensional, and vanishes in low degrees. So the coloured triply graded
homology of a word is finite-dimensional in every tridegree and lives in a region with finitely many
tridegrees of each weight.

## Main results

* `Soergel.GradedBimoduleComplex.PieceBound.finite_termwiseHomology`.
* `Soergel.Singular.finite_colouredHomology`.
* `Soergel.Singular.exists_bound_colouredHomology`.
-/

noncomputable section

namespace Soergel

namespace GradedBimoduleComplex

variable {K : Type} [Field K] {N : ℕ} {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
  {M : GradedBimoduleComplex K wl wr} {c : ℤ} (el : Fin N → ι) (er : Fin N → κ)

/-- Finitely generated pieces have finite-dimensional homology. -/
theorem PieceBound.finite_termwiseHomology (hM : M.PieceBound c) (l p b : ℤ) :
    Module.Finite K (M.termwiseHomology el er l p b) := by
  have hch : Module.Finite K (M.hochschildChains el l p b) := by
    refine Module.Finite.iff_fg.2 (Submodule.fg_pi fun I ↦ ?_)
    split_ifs
    · exact hM.fg _ _
    · exact Submodule.fg_bot
  have hcy : Module.Finite K (M.hochschildCycles el er l p b) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have : Module.Finite K (M.termHomology el er l p b) := Module.Finite.quotient _ _
  exact Module.Finite.quotient _ _

variable {el er} in
/-- There is no homology without chains. -/
theorem subsingleton_termwiseHomology_of_forall {l p b : ℤ}
    (h : ∀ f ∈ M.hochschildChains el l p b, f = 0) :
    Subsingleton (M.termwiseHomology el er l p b) := by
  have hs : Subsingleton (M.hochschildCycles el er l p b) :=
    Submodule.subsingleton_iff_eq_bot.2 (eq_bot_iff.2 fun f hf ↦ (Submodule.mem_bot K).2 (h f hf.1))
  have : Subsingleton (M.termHomology el er l p b) := (Submodule.mkQ_surjective _).subsingleton
  exact (Submodule.mkQ_surjective _).subsingleton

/-- The homology vanishes outside finitely many homological degrees and in low degrees. -/
theorem PieceBound.subsingleton_termwiseHomology (hM : M.PieceBound c) (hw : ∀ i, 0 ≤ wl i) (l : ℤ)
    {p b : ℤ} (h : p < -c ∨ b < -c ∨ c < b) : Subsingleton (M.termwiseHomology el er l p b) := by
  refine subsingleton_termwiseHomology_of_forall fun f hf ↦ funext fun I ↦ ?_
  obtain ⟨h₁, h₂⟩ := (M.mem_hochschildChains _).1 hf I
  by_cases hI : (I.card : ℤ) = l
  · have hs : 0 ≤ ∑ t ∈ I, wl (el t) := Finset.sum_nonneg fun t _ ↦ hw _
    have h₀ := h₁ hI
    rwa [hM.eq_bot _ _ (by omega), Submodule.mem_bot] at h₀
  · exact h₂ hI

variable (M) in
/-- The Hochschild degree lies between zero and the number of variables. -/
theorem subsingleton_termwiseHomology_of_lt {l : ℤ} (h : l < 0 ∨ N < l) (p b : ℤ) :
    Subsingleton (M.termwiseHomology el er l p b) := by
  refine subsingleton_termwiseHomology_of_forall fun f hf ↦ funext fun I ↦ ?_
  have hI : I.card ≤ N := (Finset.card_le_univ I).trans_eq (Fintype.card_fin N)
  exact ((M.mem_hochschildChains _).1 hf I).2 (by omega)

end GradedBimoduleComplex

namespace Singular

variable {n : ℕ} (K : Type) [Field K] (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool))

/-- Over a field every part of the coloured homology is finite-dimensional. -/
theorem finite_colouredHomology (h : endColours w μ = μ) (i j l : ℤ) :
    Module.Finite K (colouredHomology K μ w h i j l) := by
  obtain ⟨c, hc⟩ := exists_pieceBound_braidComplex K μ w
  exact hc.finite_termwiseHomology (colourVarAt μ) (endVarAt μ w h) l j i

/-- The parts that are not zero have Hochschild degree between `0` and the number of variables,
homological degree in an interval and weight bounded below. -/
theorem exists_bound_colouredHomology (h : endColours w μ = μ) :
    ∃ c : ℤ, ∀ i j l, Nontrivial (colouredHomology K μ w h i j l) →
      -c ≤ j ∧ -c ≤ i ∧ i ≤ c ∧ 0 ≤ l ∧ l ≤ (∑ s, μ s : ℕ) := by
  obtain ⟨c, hc⟩ := exists_pieceBound_braidComplex K μ w
  refine ⟨c, fun i j l hn ↦ ?_⟩
  by_contra hb
  refine not_subsingleton_iff_nontrivial.2 hn ?_
  by_cases hl : l < 0 ∨ (∑ s, μ s : ℕ) < l
  · exact (braidComplex K μ w).subsingleton_termwiseHomology_of_lt _ _ hl _ _
  · exact hc.subsingleton_termwiseHomology (colourVarAt μ) (endVarAt μ w h)
      (fun x ↦ (colourWeight_pos μ x).le) l (by omega)

end Singular

end Soergel
