/-
The differentiated master equation along a change of data.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Kernel
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFieldSquare

/-!
# The differentiated master equation

Let `M = Ω + E` be the master operator with a differential `L` of the residual coordinates,
`E = ħ² Δ + (-1)^d i ħ L`, and let `M ψ = 0`.  If the derivative `ψ'` of the state is
`τ ψ + c ψ + M ξ` and `Ω' ψ + M ψ' = 0`, then `(Ω' + Ω τ - τ Ω) ψ = 0`: the operator `τ` commutes
with `E`, as it does not see residual coordinates, and `M` squares to zero on `ξ`.

## Main results

* `QuantisationTheory.BVBFV.collapseField_residualLaplacian_of_even`
* `QuantisationTheory.BVBFV.collapseField_derivation_of_even`
* `QuantisationTheory.BVBFV.coeff_commutator_eq_zero_of_differentiated`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}
  {κ' τ : List ((G.boundaryData G.eta).variables ι).Point →
    List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
  (hτw : IsWordKernel (G.boundaryData G.eta) τ)
  (hτ : ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, IsEvenKernel τ g)
  {f : List (G.variables ι).Point → StateRing}
  (hf : f ∈ formalFunctionals (G.variables ι) StateRing)

include hτ hf in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **An extended field of degree zero commutes with the Laplacian.** -/
theorem collapseField_residualLaplacian_of_even [Fintype ι] (l : List (G.variables ι).Point) :
    collapseField (liftKernel G τ) (residualLaplacian G f) l =
      residualLaplacian G (collapseField (liftKernel G τ) f) l := by
  refine (collapseField_finset_sum _ _ _ l).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (collapseField_finset_sum _ _ _ l).trans (Finset.sum_congr rfl fun r _ => ?_)
  refine (congrFun (collapseField_smul _ _
    fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l).trans ?_
  rw [Pi.smul_apply, smul_eq_mul, collapseField_cons_cons_of_even hf (isEvenKernel_liftKernel hτ hf)
    (fun S => liftKernel_eq_nil_of_mem τ ⟨_, List.mem_cons_self, rfl⟩)
    (fun S => liftKernel_eq_nil_of_mem τ ⟨_, List.mem_cons_self, rfl⟩)]

include hτw hτ hf in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **An extended field of degree zero commutes with a field of the residual coordinates.** -/
theorem collapseField_derivation_of_even (L : GradedMap (G.variables ι) (G.variables ι) (-1))
    (hL : IsResidualField L) (l : List (G.variables ι).Point) :
    collapseField (liftKernel G τ) (derivation L f) l =
      derivation L (collapseField (liftKernel G τ) f) l := by
  have h := derivation_collapseField_of_even L (isEvenKernel_liftKernel hτ hf) l
  have h₁ : splitSum (fun S T => listKernelValue (liftKernel G τ S)
      (singleValue fun y => ((L.apply y).map fun z => f (z :: T)).sum)) l = 0 := by
    refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
    refine listKernelValue_eq_zero _ fun e he => ?_
    rcases isWordKernel_liftKernel hτw S e he with h | ⟨inA, J, q, α, h⟩ <;>
      simp only [h, singleValue]
    simp [hL.apply.2 (wordPoint inA J q α) (Option.some_ne_none _)]
  have h₂ : splitSum (fun S T => derivation L
      (fun S' => listKernelValue (liftKernel G τ S') fun m => f (m ++ T)) S) l = 0 := by
    refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
    exact derivation_eq_zero_of_marked (p := fun x => CompositeIndex.block? x.1 = none) L
      (fun x _ y hy => hL.apply.1 x y hy) (fun x hx => hL.apply.2 x hx)
      (fun m hm => by rw [liftKernel_eq_nil_of_mem τ hm, listKernelValue_nil]) S
  rw [h₁, h₂, add_zero, add_zero] at h
  exact h.symm

variable [Fintype ι] [T2Space N] [CompactSpace N] {V : Interaction n M ι}
  (hA : IsClopen G.aPart) {oN : Manifold.Orientation (𝓡 n) N} {K : ℕ} (hn : n ≠ 0)

include hτw hτ hn in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The differentiated master equation**: `(Ω' + Ω τ - τ Ω) ψ = 0` to the order, if `M ψ = 0`,
`ψ' = τ ψ + c ψ + M ξ` and `Ω' ψ + M ψ' = 0`. -/
theorem coeff_commutator_eq_zero_of_differentiated
    (L : GradedMap (G.variables ι) (G.variables ι) (-1)) (hL : IsResidualField L)
    (hLL : SquaresToZero L StateRing)
    {ψ ξ ψ' : List (G.variables ι).Point → StateRing} {c : StateRing}
    (hψ : ψ ∈ formalFunctionals (G.variables ι) StateRing)
    (hξ : ξ ∈ formalFunctionals (G.variables ι) StateRing)
    (hmaster : ∀ m, ∀ j ≤ K, PowerSeries.coeff j (masterOperator V G oN ψ m +
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * derivation L ψ m) = 0)
    (hsquare : ∀ m, ∀ j ≤ K,
      PowerSeries.coeff j (boundaryOperator V G oN (boundaryOperator V G oN ξ) m) = 0)
    (hpair : ∀ m, residualLaplacian G (derivation L ξ) m = -derivation L (residualLaplacian G ξ) m)
    (hvelocity : ∀ m, ∀ j ≤ K, PowerSeries.coeff j (ψ' m) =
      PowerSeries.coeff j (collapseField (liftKernel G τ) ψ m + c * ψ m +
        (masterOperator V G oN ξ m +
          constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * derivation L ξ m)))
    (hdiff : ∀ m, ∀ j ≤ K, PowerSeries.coeff j (collapseField (liftKernel G κ') ψ m +
      (masterOperator V G oN ψ' m +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * derivation L ψ' m)) = 0)
    (l : List (G.variables ι).Point) {j : ℕ} (hj : j ≤ K) :
    PowerSeries.coeff j (collapseField (liftKernel G κ') ψ l +
      truncatedOperator G V hA oN K (collapseField (liftKernel G τ) ψ) l -
        collapseField (liftKernel G τ) (truncatedOperator G V hA oN K ψ) l) = 0 := by
  set a : StateRing := constantCoefficient 1 2
  set b : StateRing := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set Ω := truncatedOperator G V hA oN K
  set E : (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing :=
    fun g => a • residualLaplacian G g + b • derivation L g
  have hΩ : ∀ g m, AgreeUpTo K (boundaryOperator V G oN g m) (Ω g m) :=
    agreeUpTo_boundaryOperator G hA V hn oN K
  have hM : ∀ g m, AgreeUpTo K (masterOperator V G oN g m + b * derivation L g m)
      (Ω g m + E g m) := fun g m i hi => by
    have h := hΩ g m i hi
    simp only [masterOperator, E, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add] at h ⊢
    linear_combination h
  have hΩadd : ∀ g g', Ω (g + g') = Ω g + Ω g' := fun g g' => by
    simpa using truncatedOperator_smul_add G V hA oN K 1 1 g g'
  have hΩsmul : ∀ (u : StateRing) g, Ω (u • g) = u • Ω g := fun u g => by
    simpa using truncatedOperator_smul_add G V hA oN K u 0 g g
  have hEadd : ∀ g g', E (g + g') = E g + E g' := fun g g' => by
    simp only [E, residualLaplacian_add, derivation_add, smul_add]
    abel
  have hEsmul : ∀ (u : StateRing) g, E (u • g) = u • E g := fun u g => by
    simp only [E, residualLaplacian_smul, derivation_smul, smul_add, smul_comm u]
  have hEagree : ∀ {g g' : List (G.variables ι).Point → StateRing},
      (∀ m, AgreeUpTo K (g m) (g' m)) → ∀ m, AgreeUpTo K (E g m) (E g' m) :=
    fun h m i hi => by
      simp only [E, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
      rw [(agreeUpTo_residualLaplacian h m).mul_left a i hi,
        (AgreeUpTo.derivation L h m).mul_left b i hi]
  -- `E` commutes with `τ`, anticommutes with `Ω` and squares to zero
  have hτE : ∀ m, collapseField (liftKernel G τ) (E ψ) m =
      E (collapseField (liftKernel G τ) ψ) m := fun m => by
    simp only [E, collapseField_add, collapseField_smul, Pi.add_apply, Pi.smul_apply,
      collapseField_residualLaplacian_of_even hτ hψ,
      collapseField_derivation_of_even hτw hτ hψ L hL]
  have hΩE : ∀ m, Ω (E ξ) m + E (Ω ξ) m = 0 := fun m => by
    have h₁ : Ω (residualLaplacian G ξ) m + residualLaplacian G (Ω ξ) m = 0 :=
      truncatedOperator_residualLaplacian V hA oN K hn hξ m
    have h₂ : Ω (derivation L ξ) m = -derivation L (Ω ξ) m :=
      truncatedOperator_derivation_eq_neg V hA oN K hn hξ L hL hLL m
    simp only [E, hΩadd, hΩsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * h₁ + b * h₂
  have hEE : ∀ m, E (E ξ) m = 0 := fun m => by
    have h := hpair m
    simp only [E, residualLaplacian_add, residualLaplacian_smul, derivation_add, derivation_smul,
      residualLaplacian_residualLaplacian hξ, derivation_derivation_eq_zero odd_neg_one hLL hξ,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination (a * b) * h
  -- the velocity
  set v := collapseField (liftKernel G τ) ψ + (c • ψ + (Ω ξ + E ξ))
  have hv : ∀ m, AgreeUpTo K (ψ' m) (v m) := fun m i hi => by
    have h := hM ξ m i hi
    rw [hvelocity m i hi]
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add] at h ⊢
    linear_combination h
  have h₀ : PowerSeries.coeff j (collapseField (liftKernel G κ') ψ l + (Ω v l + E v l)) = 0 := by
    rw [map_add, map_add, ← agreeUpTo_truncatedOperator G V hA oN K hv l j hj,
      ← hEagree hv l j hj, ← map_add (PowerSeries.coeff j) (Ω ψ' l), ← hM ψ' l j hj, ← map_add]
    exact hdiff l j hj
  have hψM : ∀ m, AgreeUpTo K (E ψ m) (((-1 : StateRing) • Ω ψ) m) := fun m i hi => by
    have h := (hM ψ m i hi).symm.trans (hmaster m i hi)
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, map_neg, map_add] at h ⊢
    linear_combination h
  have hτψ : AgreeUpTo K (E (collapseField (liftKernel G τ) ψ) l)
      (-collapseField (liftKernel G τ) (Ω ψ) l) := fun i hi => by
    rw [← hτE, AgreeUpTo.collapseField _ hψM l i hi, collapseField_smul]
    simp
  have hψ0 : AgreeUpTo K (Ω ψ l + E ψ l) 0 := fun i hi => by
    rw [map_zero, ← hM ψ l i hi]
    exact hmaster l i hi
  have hsq : AgreeUpTo K (Ω (Ω ξ) l) 0 := fun i hi => by
    rw [map_zero, ← hsquare l i hi, hΩ _ l i hi]
    exact (agreeUpTo_truncatedOperator G V hA oN K (hΩ ξ) l i hi).symm
  have e : Ω v l + E v l = Ω (collapseField (liftKernel G τ) ψ) l +
      E (collapseField (liftKernel G τ) ψ) l + c * (Ω ψ l + E ψ l) + Ω (Ω ξ) l +
        (Ω (E ξ) l + E (Ω ξ) l) + E (E ξ) l := by
    simp only [v, hΩadd, hΩsmul, hEadd, hEsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, hΩE, hEE, add_zero, add_zero] at h₀
  simp only [map_add, hτψ j hj, hsq j hj, hψ0.mul_left c j hj, mul_zero, map_zero, map_neg,
    add_zero] at h₀
  rw [map_sub, map_add]
  linear_combination h₀

end QuantisationTheory.BVBFV
