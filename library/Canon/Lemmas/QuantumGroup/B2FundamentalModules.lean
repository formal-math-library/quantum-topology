import Canon.Lemmas.ComplementaryLemmas.QuantumFundamental.Uniqueness
import Canon.Lemmas.RootSystem.SmallRank
import Canon.QuantumGroup.RankTwoFundamental

/-!
# The fundamental modules of `U_q(sp_4)`

In each of the two modules the first basis vector has a fundamental weight and is killed by the
raising operators, and the module is irreducible.  So the modules are the simple modules of the two
fundamental weights.

## Main results

* `QuantumGroup.B2Fundamental.nonempty_V₁_equiv_simpleModule`
* `QuantumGroup.B2Fundamental.nonempty_V₂_equiv_simpleModule`
-/

namespace QuantumGroup.B2Fundamental

open Matrix

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- **The four-dimensional module is the simple quotient of the Verma module** whose highest weight
is the fundamental weight of the short root. -/
theorem nonempty_V₁_equiv_simpleModule :
    Nonempty (RepModule (V₁ q).ρ ≃ₗ[Uq K q (RootDatum.rootLattice CartanDatum.typeB2)]
      SimpleModule q (RootDatum.rootLattice CartanDatum.typeB2)
        (CartanDatum.typeB2.weight ![1, 0])) := by
  have hE (c : Fin 2) (w : Fin 4 → K) : (V₁ q).ρ (Uq.E K q _ c) w = B2Spin.E c *ᵥ w :=
    LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 4))
      (Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ c)) w
  have hF (c : Fin 2) (w : Fin 4 → K) : (V₁ q).ρ (Uq.F K q _ c) w = B2Spin.F c *ᵥ w :=
    LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 4))
      (Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ c)) w
  have hK (c : Fin 2) (w : Fin 4 → K) :
      (V₁ q).ρ (Uq.K K q _ (Finsupp.single c 1)) w = B2Spin.K q c *ᵥ w :=
    LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 4))
      (Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ c)) w
  have hv (c : Fin 2) : B2Spin.K q c *ᵥ (Pi.single 0 1 : Fin 4 → K) =
      ((q ^ ((CartanDatum.typeB2.d c : ℤ) * ![1, 0] c) : Kˣ) : K) •
        (Pi.single 0 1 : Fin 4 → K) := by
    ext i
    fin_cases c <;> fin_cases i <;> simp [B2Spin.K, CartanDatum.typeB2]
  refine ComplementaryLemmas.QuantumFundamental.nonempty_equiv_simpleModule hq.out
    CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1 (V₁ q) (fun W hne hW => ?_) ![1, 0]
    (v := (Pi.single 0 1 : Fin 4 → K)) (Pi.single_ne_zero_iff.2 one_ne_zero)
    (fun c => (hE c _).trans (?_ : _ = (0 : Fin 4 → K))) fun c => (hK c _).trans (hv c)
  · change Submodule K (Fin 4 → K) at W
    have hE {w : Fin 4 → K} (hw : w ∈ W) : ![w 1, 0, w 3, 0] ∈ W ∧ ![0, w 2, 0, 0] ∈ W := by
      have h0 : ![w 1, 0, w 3, 0] = B2Spin.E 0 *ᵥ w := by
        ext i
        fin_cases i <;> simp [B2Spin.E, Matrix.add_mulVec, Matrix.single_mulVec_eq]
      have h1 : ![0, w 2, 0, 0] = B2Spin.E 1 *ᵥ w := by
        ext i
        fin_cases i <;> simp [B2Spin.E, Matrix.single_mulVec_eq]
      rw [h0, h1, ← hE, ← hE]
      exact ⟨hW _ w hw, hW _ w hw⟩
    have hF {w : Fin 4 → K} (hw : w ∈ W) : ![0, w 0, 0, w 2] ∈ W ∧ ![0, 0, w 1, 0] ∈ W := by
      have h0 : ![0, w 0, 0, w 2] = B2Spin.F 0 *ᵥ w := by
        ext i
        fin_cases i <;> simp [B2Spin.F, Matrix.add_mulVec, Matrix.single_mulVec_eq]
      have h1 : ![0, 0, w 1, 0] = B2Spin.F 1 *ᵥ w := by
        ext i
        fin_cases i <;> simp [B2Spin.F, Matrix.single_mulVec_eq]
      rw [h0, h1, ← hF, ← hF]
      exact ⟨hW _ w hw, hW _ w hw⟩
    obtain ⟨t, ht, h0⟩ : ∃ t : K, t ≠ 0 ∧ ![t, 0, 0, 0] ∈ W := by
      obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.1 hne
      by_cases h3 : w 3 = 0
      swap
      · exact ⟨_, h3, by simpa using (hE (hE (hE hw).1).2).1⟩
      by_cases h2 : w 2 = 0
      swap
      · exact ⟨_, h2, by simpa using (hE (hE hw).2).1⟩
      by_cases h1 : w 1 = 0
      swap
      · exact ⟨_, h1, by simpa [h3] using (hE hw).1⟩
      have h : w = ![w 0, 0, 0, 0] := by
        ext i
        fin_cases i <;> simp [h1, h2, h3]
      exact ⟨w 0, fun h' => hw0 (by rw [h, h']; ext i; fin_cases i <;> rfl), h ▸ hw⟩
    have h1 : ![0, t, 0, 0] ∈ W := by simpa using (hF h0).1
    have h2 : ![0, 0, t, 0] ∈ W := by simpa using (hF h1).2
    have h3 : ![0, 0, 0, t] ∈ W := by simpa using (hF h2).1
    refine W.eq_top_iff'.2 fun x => ?_
    have hx : x = (x 0 / t) • ![t, 0, 0, 0] + (x 1 / t) • ![0, t, 0, 0] +
        (x 2 / t) • ![0, 0, t, 0] + (x 3 / t) • ![0, 0, 0, t] := by
      ext i
      fin_cases i <;> simp [ht]
    rw [hx]
    exact add_mem (add_mem (add_mem (W.smul_mem _ h0) (W.smul_mem _ h1)) (W.smul_mem _ h2))
      (W.smul_mem _ h3)
  · ext i
    fin_cases c <;> fin_cases i <;> simp [B2Spin.E]

/-- **The five-dimensional module is the simple quotient of the Verma module** whose highest weight
is the fundamental weight of the long root. -/
theorem nonempty_V₂_equiv_simpleModule :
    Nonempty (RepModule (V₂ q).ρ ≃ₗ[Uq K q (RootDatum.rootLattice CartanDatum.typeB2)]
      SimpleModule q (RootDatum.rootLattice CartanDatum.typeB2)
        (CartanDatum.typeB2.weight ![0, 1])) := by
  have hE (c : Fin 2) (w : Fin 5 → K) : (V₂ q).ρ (Uq.E K q _ c) w = e q c *ᵥ w :=
    LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 5))
      (Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ c)) w
  have hF (c : Fin 2) (w : Fin 5 → K) : (V₂ q).ρ (Uq.F K q _ c) w = f q c *ᵥ w :=
    LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 5))
      (Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ c)) w
  have hK (c : Fin 2) (w : Fin 5 → K) : (V₂ q).ρ (Uq.K K q _ (Finsupp.single c 1)) w =
      weightTorus CartanDatum.typeB2 q weight c *ᵥ w :=
    LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 5))
      (Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ c)) w
  have hc : qInt q 2 ≠ 0 := fun h => pow_sub_inv_pow_ne_zero q two_ne_zero (by
    rw [qInt_two_eq] at h
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at h ⊢
    linear_combination ((q : K) - (q : K)⁻¹) * h)
  have hv (c : Fin 2) : weightTorus CartanDatum.typeB2 q weight c *ᵥ (Pi.single 0 1 : Fin 5 → K) =
      ((q ^ ((CartanDatum.typeB2.d c : ℤ) * ![0, 1] c) : Kˣ) : K) •
        (Pi.single 0 1 : Fin 5 → K) := by
    ext i
    fin_cases c <;> fin_cases i <;> simp [weightTorus, weight, CartanDatum.typeB2]
  refine ComplementaryLemmas.QuantumFundamental.nonempty_equiv_simpleModule hq.out
    CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1 (V₂ q) (fun W hne hW => ?_) ![0, 1]
    (v := (Pi.single 0 1 : Fin 5 → K)) (Pi.single_ne_zero_iff.2 one_ne_zero)
    (fun c => (hE c _).trans (?_ : _ = (0 : Fin 5 → K))) fun c => (hK c _).trans (hv c)
  · change Submodule K (Fin 5 → K) at W
    have hE {w : Fin 5 → K} (hw : w ∈ W) :
        ![0, qInt q 2 * w 2, w 3, 0, 0] ∈ W ∧ ![w 1, 0, 0, w 4, 0] ∈ W := by
      have h0 : ![0, qInt q 2 * w 2, w 3, 0, 0] = e q 0 *ᵥ w := by
        ext i
        fin_cases i <;> simp [e, Matrix.add_mulVec, Matrix.single_mulVec_eq]
      have h1 : ![w 1, 0, 0, w 4, 0] = e q 1 *ᵥ w := by
        ext i
        fin_cases i <;> simp [e, Matrix.add_mulVec, Matrix.single_mulVec_eq]
      rw [h0, h1, ← hE, ← hE]
      exact ⟨hW _ w hw, hW _ w hw⟩
    have hF {w : Fin 5 → K} (hw : w ∈ W) :
        ![0, 0, w 1, qInt q 2 * w 2, 0] ∈ W ∧ ![0, w 0, 0, 0, w 3] ∈ W := by
      have h0 : ![0, 0, w 1, qInt q 2 * w 2, 0] = f q 0 *ᵥ w := by
        ext i
        fin_cases i <;> simp [f, Matrix.add_mulVec, Matrix.single_mulVec_eq]
      have h1 : ![0, w 0, 0, 0, w 3] = f q 1 *ᵥ w := by
        ext i
        fin_cases i <;> simp [f, Matrix.add_mulVec, Matrix.single_mulVec_eq]
      rw [h0, h1, ← hF, ← hF]
      exact ⟨hW _ w hw, hW _ w hw⟩
    obtain ⟨t, ht, h0⟩ : ∃ t : K, t ≠ 0 ∧ ![t, 0, 0, 0, 0] ∈ W := by
      obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.1 hne
      by_cases h4 : w 4 = 0
      swap
      · exact ⟨_, mul_ne_zero hc h4, by simpa using (hE (hE (hE (hE hw).2).1).1).2⟩
      by_cases h3 : w 3 = 0
      swap
      · exact ⟨_, mul_ne_zero hc h3, by simpa using (hE (hE (hE hw).1).1).2⟩
      by_cases h2 : w 2 = 0
      swap
      · exact ⟨_, mul_ne_zero hc h2, by simpa using (hE (hE hw).1).2⟩
      by_cases h1 : w 1 = 0
      swap
      · exact ⟨_, h1, by simpa [h4] using (hE hw).2⟩
      have h : w = ![w 0, 0, 0, 0, 0] := by
        ext i
        fin_cases i <;> simp [h1, h2, h3, h4]
      exact ⟨w 0, fun h' => hw0 (by rw [h, h']; ext i; fin_cases i <;> rfl), h ▸ hw⟩
    have h1 : ![0, t, 0, 0, 0] ∈ W := by simpa using (hF h0).2
    have h2 : ![0, 0, t, 0, 0] ∈ W := by simpa using (hF h1).1
    have h3 : ![0, 0, 0, qInt q 2 * t, 0] ∈ W := by simpa using (hF h2).1
    have h4 : ![0, 0, 0, 0, qInt q 2 * t] ∈ W := by simpa using (hF h3).2
    refine W.eq_top_iff'.2 fun x => ?_
    have hx : x = (x 0 / t) • ![t, 0, 0, 0, 0] + (x 1 / t) • ![0, t, 0, 0, 0] +
        (x 2 / t) • ![0, 0, t, 0, 0] + (x 3 / (qInt q 2 * t)) • ![0, 0, 0, qInt q 2 * t, 0] +
        (x 4 / (qInt q 2 * t)) • ![0, 0, 0, 0, qInt q 2 * t] := by
      ext i
      fin_cases i <;> simp [ht, hc]
    rw [hx]
    exact add_mem (add_mem (add_mem (add_mem (W.smul_mem _ h0) (W.smul_mem _ h1))
      (W.smul_mem _ h2)) (W.smul_mem _ h3)) (W.smul_mem _ h4)
  · ext i
    fin_cases c <;> fin_cases i <;> simp [e]

end QuantumGroup.B2Fundamental
