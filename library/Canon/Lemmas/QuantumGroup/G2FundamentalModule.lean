import Canon.Lemmas.ComplementaryLemmas.QuantumFundamental.Uniqueness
import Canon.Lemmas.FurtherNotions.G2Fundamental.LoopValue
import Canon.Lemmas.RootSystem.SmallRank

/-!
# The seven-dimensional fundamental module of `U_q(g_2)`

The first basis vector of the seven-dimensional module has the fundamental weight of the short root
and is killed by the raising operators, and the module is irreducible.  So the module is the simple
module of this highest weight.

## Main results

* `QuantumGroup.G2Fundamental.isIrreducible_V`
* `QuantumGroup.G2Fundamental.nonempty_equiv_simpleModule`
-/

namespace QuantumGroup.G2Fundamental

open Matrix FurtherNotions.G2Fundamental

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- **The seven-dimensional module is the simple module whose highest weight is the fundamental
weight of the short root.**  The raising operators kill the first basis vector, `K 0` multiplies it
by `q` and `K 1` by `1`, and an invariant subspace other than zero is the whole module. -/
theorem isIrreducible_V :
    (∃ v ≠ 0, (∀ c, (V q).ρ (Uq.E K q _ c) v = 0) ∧
      ∀ c, (V q).ρ (Uq.K K q _ (Finsupp.single c 1)) v = (![(q : K), 1] c) • v) ∧
    ∀ W : Submodule K (V q).V, (∀ a, ∀ w ∈ W, (V q).ρ a w ∈ W) → W ≠ ⊥ → W = ⊤ := by
  refine ⟨⟨(Pi.single 0 1 : Fin 7 → K), Pi.single_ne_zero_iff.2 one_ne_zero, fun c => ?_,
    fun c => ?_⟩, fun W hW hne => ?_⟩
  · rw [rho_E]
    fin_cases c
    exacts [e_zero_single 0, e_one_single 0]
  · rw [rho_K, weightTorus_single]
    refine congrArg (fun t : K => t • (Pi.single 0 1 : Fin 7 → K)) ?_
    fin_cases c <;> simp [weight, CartanDatum.typeG2]
  change Submodule K (Fin 7 → K) at W
  have h2 : qInt q 2 ≠ 0 := by simpa using qInt_two_ne_zero q one_ne_zero
  have hE {w : Fin 7 → K} (hw : w ∈ W) :
      ![w 1, 0, qInt q 2 * w 3, w 4, 0, w 6, 0] ∈ W ∧ ![0, w 2, 0, 0, w 5, 0, 0] ∈ W := by
    have h0 : ![w 1, 0, qInt q 2 * w 3, w 4, 0, w 6, 0] = e q 0 *ᵥ w := by
      ext i
      fin_cases i <;> simp [e, Matrix.add_mulVec, Matrix.single_mulVec_eq]
    have h1 : ![0, w 2, 0, 0, w 5, 0, 0] = e q 1 *ᵥ w := by
      ext i
      fin_cases i <;> simp [e, Matrix.add_mulVec, Matrix.single_mulVec_eq]
    rw [h0, h1, ← rho_E, ← rho_E]
    exact ⟨hW _ w hw, hW _ w hw⟩
  have hF {w : Fin 7 → K} (hw : w ∈ W) :
      ![0, w 0, 0, w 2, qInt q 2 * w 3, 0, w 5] ∈ W ∧ ![0, 0, w 1, 0, 0, w 4, 0] ∈ W := by
    have h0 : ![0, w 0, 0, w 2, qInt q 2 * w 3, 0, w 5] = f q 0 *ᵥ w := by
      ext i
      fin_cases i <;> simp [f, Matrix.add_mulVec, Matrix.single_mulVec_eq]
    have h1 : ![0, 0, w 1, 0, 0, w 4, 0] = f q 1 *ᵥ w := by
      ext i
      fin_cases i <;> simp [f, Matrix.add_mulVec, Matrix.single_mulVec_eq]
    have h (c : Fin 2) : (V q).ρ (Uq.F K q _ c) w = f q c *ᵥ w :=
      LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 7))
        (Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ c)) w
    rw [h0, h1, ← h, ← h]
    exact ⟨hW _ w hw, hW _ w hw⟩
  obtain ⟨t, ht, h0⟩ : ∃ t : K, t ≠ 0 ∧ ![t, 0, 0, 0, 0, 0, 0] ∈ W := by
    obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.1 hne
    by_cases h6 : w 6 = 0
    swap
    · exact ⟨_, mul_ne_zero h2 h6, by simpa using (hE (hE (hE (hE (hE (hE hw).1).2).1).1).2).1⟩
    by_cases h5 : w 5 = 0
    swap
    · exact ⟨_, mul_ne_zero h2 h5, by simpa using (hE (hE (hE (hE (hE hw).2).1).1).2).1⟩
    by_cases h4 : w 4 = 0
    swap
    · exact ⟨_, mul_ne_zero h2 h4, by simpa using (hE (hE (hE (hE hw).1).1).2).1⟩
    by_cases h3 : w 3 = 0
    swap
    · exact ⟨_, mul_ne_zero h2 h3, by simpa [h6] using (hE (hE (hE hw).1).2).1⟩
    by_cases h2' : w 2 = 0
    swap
    · exact ⟨_, h2', by simpa [h5] using (hE (hE hw).2).1⟩
    by_cases h1 : w 1 = 0
    swap
    · exact ⟨_, h1, by simpa [h3, h4, h6] using (hE hw).1⟩
    have h : w = ![w 0, 0, 0, 0, 0, 0, 0] := by
      ext i
      fin_cases i <;> simp [h1, h2', h3, h4, h5, h6]
    exact ⟨w 0, fun h' => hw0 (by rw [h, h']; ext i; fin_cases i <;> rfl), h ▸ hw⟩
  have h1 : ![0, t, 0, 0, 0, 0, 0] ∈ W := by simpa using (hF h0).1
  have h2' : ![0, 0, t, 0, 0, 0, 0] ∈ W := by simpa using (hF h1).2
  have h3 : ![0, 0, 0, t, 0, 0, 0] ∈ W := by simpa using (hF h2').1
  have h4 : ![0, 0, 0, 0, qInt q 2 * t, 0, 0] ∈ W := by simpa using (hF h3).1
  have h5 : ![0, 0, 0, 0, 0, qInt q 2 * t, 0] ∈ W := by simpa using (hF h4).2
  have h6 : ![0, 0, 0, 0, 0, 0, qInt q 2 * t] ∈ W := by simpa using (hF h5).1
  refine W.eq_top_iff'.2 fun x => ?_
  have hx : x = (x 0 / t) • ![t, 0, 0, 0, 0, 0, 0] + (x 1 / t) • ![0, t, 0, 0, 0, 0, 0] +
      (x 2 / t) • ![0, 0, t, 0, 0, 0, 0] + (x 3 / t) • ![0, 0, 0, t, 0, 0, 0] +
      (x 4 / (qInt q 2 * t)) • ![0, 0, 0, 0, qInt q 2 * t, 0, 0] +
      (x 5 / (qInt q 2 * t)) • ![0, 0, 0, 0, 0, qInt q 2 * t, 0] +
      (x 6 / (qInt q 2 * t)) • ![0, 0, 0, 0, 0, 0, qInt q 2 * t] := by
    ext i
    fin_cases i <;> simp [ht, h2]
  rw [hx]
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (W.smul_mem _ h0) (W.smul_mem _ h1))
    (W.smul_mem _ h2')) (W.smul_mem _ h3)) (W.smul_mem _ h4)) (W.smul_mem _ h5)) (W.smul_mem _ h6)

/-- **The seven-dimensional module is the simple quotient of the Verma module** whose highest weight
is the fundamental weight of the short root. -/
theorem nonempty_equiv_simpleModule :
    Nonempty (RepModule (V q).ρ ≃ₗ[Uq K q (RootDatum.rootLattice CartanDatum.typeG2)]
      SimpleModule q (RootDatum.rootLattice CartanDatum.typeG2)
        (CartanDatum.typeG2.weight ![1, 0])) := by
  obtain ⟨⟨v, hv, hE, hK⟩, h⟩ := isIrreducible_V q
  refine ComplementaryLemmas.QuantumFundamental.nonempty_equiv_simpleModule hq.out
    CartanDatum.typeG2_isFiniteType_and_isIndecomposable.1 (V q) (fun W hW h' => h W h' hW) ![1, 0]
    hv hE fun i => (hK i).trans ?_
  fin_cases i <;> simp [CartanDatum.typeG2]

end QuantumGroup.G2Fundamental
