import Canon.Lemmas.Checks.CombinatorialMapHomology
import Canon.Lemmas.Checks.ToricCode.PauliError
import Canon.Lemmas.FerromagneticPoint.NishimoriOrder

/-!
# Order on the Nishimori line and the nontrivial cycles

The chains of errors with the same syndrome as a chain `E` are the chains `E + D` for the cycles
`D`.  Recovery from `E` succeeds if it is known that `D` bounds.  The random-bond Ising model on the
Nishimori line is ordered if and only if this is so on large tori: the probability, given the
syndrome, that `D` is nontrivial tends to zero.

## Main results

* `ToricCode.isNishimoriOrdered_iff_nontrivialCycles`: order in terms of the nontrivial cycles.
-/

open ComparisonTheorems.RandomBond CombinatorialMapB EdgeTrail Filter Finset Topology TorusChain

namespace ToricCode

variable {L : ℕ} [NeZero L]

/-- The cycles are the sets of the bonds with different spins at their ends, for all spins and all
boundary conditions. -/
theorem boundary_eq_zero_iff_exists_torusCut {D : EdgeChain L} :
    (squareTorus L).boundary D = 0 ↔ ∃ x, torusCut L x = D := by
  have h : (squareTorus L).boundary D = boundary src tgt (toEdgeEquiv L D) := by
    ext v
    rw [Checks.PauliErrors.boundary_squareTorus, boundary_eq]
    simp [starVec, dotProduct_add, toEdgeEquiv_apply]
    ring
  rw [h]
  constructor
  · intro hD
    obtain ⟨x, hx⟩ := exists_faceBoundary_eq (z := toEdgeEquiv L D + rep (wind (toEdgeEquiv L D)))
      (fun v => by rw [boundary_add', hD, boundary_rep]; simp) fun b => by
        have := congrFun (wind_add (toEdgeEquiv L D) (rep (wind (toEdgeEquiv L D)))) b
        rwa [wind_rep, ZModModule.add_self] at this
    refine ⟨(x, wind (toEdgeEquiv L D)), (toEdgeEquiv L).injective ?_⟩
    rw [toEdgeEquiv_torusCut, hx, add_assoc, ZModModule.add_self, add_zero]
  · rintro ⟨x, rfl⟩
    rw [toEdgeEquiv_torusCut, boundary_add', boundary_rep, add_zero]
    exact funext (boundary_faceBoundary _)

/-- A cycle of bonds with different spins at their ends bounds if and only if the spins obey
periodic boundary conditions. -/
theorem torusCut_mem_boundaries_iff {x : (ZMod L × ZMod L → ZMod 2) × (Fin 2 → ZMod 2)} :
    torusCut L x ∈ (squareTorus L).boundaries ↔ x.2 = 0 := by
  have hs : ∀ (y : ZMod L × ZMod L → ZMod 2) (d : ZMod L × ZMod L × Fin 4),
      y ((squareTorus L).face d) + y ((squareTorus L).face ((squareTorus L).flip d)) =
        cut (edgeFaces L) y ((squareTorus L).edge d) := fun y ⟨i, j, k⟩ => by
    change y (squareTorusFace L _) + y (squareTorusFace L (squareTorusFlipFun L _)) =
      cut (edgeFaces L) y (squareTorusEdge L _)
    fin_cases k <;>
      simp [squareTorusFace, squareTorusFlipFun, squareTorusEdge, cut_apply, edgeFaces, add_comm]
  simp only [Checks.CombinatorialMaps.mem_boundaries_iff, hs]
  constructor
  · rintro ⟨y, hy⟩
    have h : torusCut L x = cut (edgeFaces L) y := funext fun e => by
      obtain ⟨d, rfl⟩ := (squareTorus L).edge_surjective e
      exact hy d
    have h' := congrArg (fun z => wind (toEdgeEquiv L z)) h
    simpa [toEdgeEquiv_torusCut, toEdgeEquiv_cut, wind_add, wind_faceBoundary, wind_rep] using h'
  · exact fun h => ⟨x.1, fun d => by simp [torusCut, h, seamBonds]⟩

open scoped Classical in
/-- Every cycle arises from equally many spins and boundary conditions. -/
theorem sum_torusCut (F : EdgeChain L → ℝ) :
    ∑ x, F (torusCut L x) =
      #{x | torusCut L x = 0} * ∑ D with (squareTorus L).boundary D = 0, F D := by
  rw [sum_comp F, mul_sum]
  refine sum_congr ?_ fun D hD => ?_
  · ext D
    simp [boundary_eq_zero_iff_exists_torusCut]
  · obtain ⟨x, hx⟩ := boundary_eq_zero_iff_exists_torusCut.1 (mem_filter.1 hD).2
    rw [nsmul_eq_mul, AddMonoidHom.card_fiber_eq_of_mem_range (torusCut L) ⟨x, hx⟩ ⟨0, map_zero _⟩]

open scoped Classical in
set_option linter.deprecated false in
/-- **Order and the nontrivial cycles.** The random-bond Ising model on the Nishimori line is
ordered if and only if the chains of errors that differ from the actual chain `E` by a nontrivial
cycle `D` are negligible: their probability given the syndrome of `E`, averaged over `E`, tends to
zero as the size of the torus grows. -/
theorem isNishimoriOrdered_iff_nontrivialCycles {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) :
    IsNishimoriOrdered p ↔ Tendsto (fun n : ℕ => ∑ E : EdgeChain (n + 2), bernoulliWeight p E *
      ((∑ D with (squareTorus (n + 2)).boundary D = 0 ∧ D ∉ (squareTorus (n + 2)).boundaries,
          bernoulliWeight p (E + D)) /
        ∑ D with (squareTorus (n + 2)).boundary D = 0, bernoulliWeight p (E + D)))
      atTop (𝓝 0) := by
  refine (isNishimoriOrdered_iff_tendsto h₀ h₁).trans
    (iff_of_eq (congrArg (Tendsto · atTop (𝓝 0)) (funext fun n => ?_)))
  rw [wallError, pairProb, pairMean_eq_sum fun x s g => by simp]
  refine sum_congr rfl fun E _ => congrArg (bernoulliWeight p E * ·) ?_
  have hN : (#{x | torusCut (n + 2) x = 0} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨0, by simp⟩)
  rw [eq_comm, ← mul_div_mul_left _ _ hN, ← sum_torusCut fun D => bernoulliWeight p (E + D),
    ← filter_filter, sum_filter (fun D => D ∉ (squareTorus (n + 2)).boundaries),
    ← sum_torusCut fun D =>
      if D ∉ (squareTorus (n + 2)).boundaries then bernoulliWeight p (E + D) else 0]
  refine congrArg (· / _) (sum_congr rfl fun x _ => ?_)
  simp only [torusCut_mem_boundaries_iff, Prod.snd_zero, ne_comm (a := (0 : Fin 2 → ZMod 2)),
    mul_ite, mul_one, mul_zero]
  rfl

end ToricCode
