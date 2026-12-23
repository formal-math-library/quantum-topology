import Canon.Lemmas.Subfactor.QuasiBasisNormalMap
import Canon.Lemmas.VonNeumann.ConjugateBimodule.Adjunction

/-!
# A bimodule of finite index is dualizable

A bimodule is dualizable when the algebra of its left action has finite minimal index in the
commutant of its right action, and more generally when an expectation between these has a finite
quasi-basis.  No bimodule has to be faithful.

## Main results

* `VonNeumannAlgebra.Bimodule.isDualizable_of_quasiBasis`: from a finite quasi-basis.
* `VonNeumannAlgebra.Bimodule.isDualizable_of_minimalIndex_ne_top`: from a finite minimal index.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- An expectation of the commutant of the right action onto the algebra of the left one with a
finite quasi-basis makes a bimodule dualizable. -/
theorem isDualizable_of_quasiBasis (S : StandardForm M) (T : StandardForm N) (X : Bimodule M N)
    {E : (X.space →L[ℂ] X.space) → X.space →L[ℂ] X.space}
    (hE : Subfactor.IsExpectation X.leftImage X.rightCommutant E) {κ : Type*} [Fintype κ]
    {b : κ → X.space →L[ℂ] X.space} (hb : Subfactor.IsQuasiBasis X.rightCommutant E b) :
    X.IsDualizable :=
  isDualizable_of_expectation S T X (C := ∑ k, ‖b k‖ ^ 2 + 1)
    (by positivity) hE (hb.isNormalMap hE) fun _ a ha v => hb.norm_sum_apply_sq_le hE a ha v

/-- **Finite minimal index implies dualizable.** -/
theorem isDualizable_of_minimalIndex_ne_top (S : StandardForm M) (T : StandardForm N)
    (X : Bimodule M N) (h : minimalIndex X.leftImage X.rightCommutant ≠ ⊤) : X.IsDualizable := by
  rw [minimalIndex, ne_eq, iInf_eq_top, not_forall] at h
  obtain ⟨E, hE⟩ := h
  rw [iInf_eq_top, not_forall] at hE
  obtain ⟨⟨hexp, -⟩, hfin⟩ := hE
  have hd : Nontrivial X.space ∧ X.leftImage.IsFactorB ∧ X.rightCommutant.IsFactorB ∧
      Subfactor.IsExpectation X.leftImage X.rightCommutant E := by
    by_contra hd
    exact hfin (iInf_neg hd)
  have := hd.1
  rw [Subfactor.kosakiIndex_eq_quasiBasisIndex hd.2.1 hd.2.2.1 hexp] at hfin
  obtain ⟨n, b, r, hb, -⟩ := Subfactor.exists_basis_of_quasiBasisIndex_ne_top hfin
  exact isDualizable_of_quasiBasis S T X hexp hb

end VonNeumannAlgebra.Bimodule
