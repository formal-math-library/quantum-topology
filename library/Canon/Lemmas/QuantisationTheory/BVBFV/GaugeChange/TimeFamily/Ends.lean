/-
The ends of a family of functionals with exact velocities at natural times.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeAssembly
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Windows

/-!
# The ends of a family with exact velocities

If at each natural time the velocity of a family of functionals is `Z ψ + k ψ + M ξ`, with
primitives in one window that need not depend polynomially on the time, and `M` is transported by
`Z`, then a constant starting with one, the exponential of minus the integral of `k`, times the
value at time one differs from the transport of the initial value by a value of `M` at time one.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_of_velocities`
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} [Fintype ι] {V : Interaction n M ι} {G : GaugeData n M N}
  {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {oN : Manifold.Orientation (𝓡 n) N}
  {Z M' : (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
    PowerSeries (LaurentPolynomial ℂ)[X]]
    (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}

/-- **The ends of a family with exact velocities at the natural times.** -/
theorem exists_primitive_of_velocities (hn : n ≠ 0) (hZ : HasLowerRows Z)
    (hmem : ∀ F ∈ timeFunctionals ι G, Z F ∈ timeFunctionals ι G)
    (hdeg : ∀ F ∈ timeFunctionals ι G, HasDegree (-1) F → HasDegree (-1) (Z F))
    (hM : ∀ x ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G x →
      timeDeriv ∘ M' (constTime ∘ x) = Z (M' (constTime ∘ x)) - M' (Z (constTime ∘ x)))
    (hM₁ : ∀ x ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G x →
      evalTime 1 ∘ M' (constTime ∘ x) = masterOperator V { G with eta := η } oN x)
    {k : PowerSeries (LaurentPolynomial ℂ)[X]} (hk : PowerSeries.constantCoeff k = 0)
    {ψ : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (w : List (G.variables ι).Point → ℕ → Finset ℤ)
    (hψ : ∀ r : ℕ, ∃ ξ ∈ formalFunctionals (G.variables ι) StateRing,
      IsWordSymmetric G ξ ∧ HasDegree (-1) ξ ∧ HasWindow w ξ ∧
        evalTime (r : LaurentPolynomial ℂ) ∘ (timeDeriv ∘ ψ) =
          evalTime (r : LaurentPolynomial ℂ) ∘ (Z ψ + k • ψ + M' (constTime ∘ ξ))) :
    ∃ z : StateRing, PowerSeries.constantCoeff z = 1 ∧
      (∃ E, timeDeriv E = -k * E ∧ evalTime 0 E = 1 ∧ evalTime 1 E = z) ∧
      ∃ ζ ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G ζ ∧ HasDegree (-1) ζ ∧
        z • (evalTime 1 ∘ ψ) - pathExponential Z (evalTime 0 ∘ ψ) =
          masterOperator V { G with eta := η } oN ζ := by
  classical
  -- the constant part goes into a factor
  set E := flatSection (α := Unit) ((-k) • LinearMap.id) (1 : Unit → StateRing) ()
  have hku := constantCoeff_const_smul (α := Unit) (c := -k) (by simp [hk])
  have hE : timeDeriv E = -k * E := by
    simpa [E] using congrFun (timeDeriv_flatSection hku 1) ()
  have hE₀ : evalTime 0 E = 1 := congrFun (evalTime_zero_flatSection hku 1) ()
  have hE₁ : PowerSeries.constantCoeff (evalTime 1 E) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (coeff_zero_pathExponential hku 1 ()).trans (by simp)
  -- the windows after transports
  let step : (List (G.variables ι).Point → ℕ → Finset ℤ) →
      List (G.variables ι).Point → ℕ → Finset ℤ :=
    fun v l K => (exists_window_of_mem_timeRows (hZ (l, K)) v).choose
  let w₀ : List (G.variables ι).Point → ℕ → Finset ℤ :=
    fun l K => (exists_window_of_mem_timeRows (coordinate_mul_mem E (l, K)) w).choose
  let ws : ℕ → List (G.variables ι).Point → ℕ → Finset ℤ := fun j => step^[j] w₀
  let W : List (G.variables ι).Point → ℕ → Finset ℤ := fun l K =>
    (Finset.range (K + 1)).biUnion fun j => ws j l K
  let S : ℕ → Set (List (G.variables ι).Point → StateRing) := fun j => {x |
    x ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G x ∧ HasDegree (-1) x ∧
      HasWindow (ws j) x}
  have hS : ∀ j, ∀ x ∈ S j, ∀ r : ℕ,
      evalTime (r : LaurentPolynomial ℂ) ∘ Z (constTime ∘ x) ∈ S (j + 1) := by
    intro j x ⟨hx, hxw, hxd, hxwin⟩ r
    have hc := constTime_mem_timeFunctionals hx hxw
    have hZc := evalTime_mem (hmem _ hc) (r : LaurentPolynomial ℂ)
    refine ⟨hZc.1, hZc.2, fun l hl => ?_, fun l K e he => ?_⟩
    · have := hdeg _ hc (fun l hl => by simp [hxd l hl]) l hl
      simp [this]
    · rw [show ws (j + 1) = step (ws j) from Function.iterate_succ_apply' step j w₀] at he
      have h := (exists_window_of_mem_timeRows (hZ (l, K)) (ws j)).choose_spec x hxwin r e he
      rw [Function.comp_apply, seriesCoefficient, coeff_evalTime]
      exact h
  have hW : ∀ j, ∀ x ∈ S j, EqUpTo j x 0 → HasWindow W x := by
    intro j x hx hlow l K e he
    by_cases hK : j ≤ K
    · exact hx.2.2.2 l K e fun h => he (Finset.mem_biUnion.2
        ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hK), h⟩)
    · simp [seriesCoefficient, hlow l K (Nat.lt_of_not_le hK)]
  set y := evalTime 1 E • (evalTime 1 ∘ ψ) - pathExponential Z (evalTime 0 ∘ ψ) with hy
  suffices h : ∀ c : (List (G.variables ι).Point × ℕ × ℤ) →₀ ℂ,
      (∀ F ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G F →
          HasDegree (-1) F → HasWindow W F →
        (c.sum fun p x => x * seriesCoefficient p.2.1 p.2.2
          (masterOperator V { G with eta := η } oN F p.1)) = 0) →
      (c.sum fun p x => x * seriesCoefficient p.2.1 p.2.2 (y p.1)) = 0 by
    obtain ⟨ζ, h₁, h₂, h₃, -, hζ⟩ :=
      exists_primitive_of_combinations V { G with eta := η } oN hn W h
    exact ⟨evalTime 1 E, hE₁, ⟨E, hE, hE₀, rfl⟩, ζ, h₁, h₂, h₃, hζ.symm⟩
  intro c hc
  have hkill : ∀ j, ∀ x ∈ S j, EqUpTo j x 0 →
      hbarCoefficient 0 ((combinationRow c (M' (constTime ∘ x))).eval 1) = 0 := by
    intro j x hx hlow
    rw [hbarCoefficient_apply, coeff_eval_combinationRow]
    refine Eq.trans ?_ (hc x hx.1 hx.2.1 hx.2.2.1 (hW j x hx hlow))
    exact Finsupp.sum_congr fun p _ => by
      rw [← congrFun (hM₁ x hx.1 hx.2.1) p.1]
      rfl
  have hvel : ∀ r : ℕ, ∃ ξ ∈ S 0,
      evalTime (r : LaurentPolynomial ℂ) ∘ (timeDeriv ∘ (E • ψ) - Z (E • ψ)) =
        evalTime (r : LaurentPolynomial ℂ) ∘ M' (constTime ∘ ξ) := by
    intro r
    obtain ⟨ξ, hξ, hξw, hξd, hξwin, he⟩ := hψ r
    set a := evalTime (r : LaurentPolynomial ℂ) E
    refine ⟨a • ξ, ⟨Submodule.smul_mem _ a hξ, fun pre post inA u v x y q α =>
      (congrArg (a * ·) (hξw pre post inA u v x y q α)).trans (mul_left_comm a _ _),
      fun l hl => (congrArg (a * ·) (hξd l hl)).trans (mul_zero a), fun l K e hne => ?_⟩, ?_⟩
    · have h := (exists_window_of_mem_timeRows (coordinate_mul_mem E (l, K)) w).choose_spec ξ
        hξwin r e hne
      rw [seriesCoefficient, Pi.smul_apply, smul_eq_mul,
        show a * ξ l = evalTime (r : LaurentPolynomial ℂ) (E * constTime (ξ l)) by
          rw [map_mul, evalTime_constTime], coeff_evalTime]
      exact h
    · have hsmul : constTime ∘ (a • ξ) = constTime a • (constTime ∘ ξ) :=
        funext fun l => by simp
      funext l
      have hl := congrFun he l
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
        map_mul] at hl
      simp only [hsmul, map_smul, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        map_sub, timeDeriv_mul, hE, map_add, map_mul, map_neg, evalTime_constTime]
      rw [hl]
      ring
  have h := apply_eq_apply_flatSection (ev := hbarCoefficient 0) hZ hS
    (fun j x hx => hM x hx.1 hx.2.1) hkill (combinationRow_mem c) (derivative_combinationRow c) hvel
  have h0 : evalTime 0 ∘ (E • ψ) = evalTime 0 ∘ ψ := funext fun l => by simp [hE₀]
  rw [h0, hbarCoefficient_apply, hbarCoefficient_apply, coeff_eval_combinationRow,
    coeff_eval_combinationRow] at h
  have hsub : ∀ p : List (G.variables ι).Point × ℕ × ℤ,
      seriesCoefficient p.2.1 p.2.2 (y p.1) =
      seriesCoefficient p.2.1 p.2.2 (evalTime 1 ((E • ψ) p.1)) -
        seriesCoefficient p.2.1 p.2.2 (evalTime 1 (flatSection Z (evalTime 0 ∘ ψ) p.1)) := fun p => by
    rw [← (isLinearMap_seriesCoefficient p.2.1 p.2.2).map_sub, hy]
    simp [pathExponential]
  simp only [hsub, mul_sub, Finsupp.sum_sub]
  exact sub_eq_zero.2 h

end QuantisationTheory.BVBFV

end
