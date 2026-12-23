/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorStagesCrossing
import Canon.Lemmas.OblomkovRozansky.GeneratorWeights
import Canon.OblomkovRozansky.Closure

/-!
# The top product of the generators of the unit on the closure

By the scaling weights nothing can move the product `θ^univ` of all generators of the unit at the
points of the closure: the differential and the corrections vanish on it there, the root subgroups
fix it, and it is hit only through functions that vanish with `Y` and `Y'`.

## Main results

* `OblomkovRozansky.diff_top_closurePoint`, `OblomkovRozansky.rep_rootSubgroup_top`.
* `OblomkovRozansky.coord_top_diff_eq_zero`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ} {U : MixedFactorization (configurationSpace n 2) (potential n)}
  {e : Module.Basis (Finset (Root n 2)) ℂ U.carrier}

/-- The element of the strong group with scaling `μ = 2` alone. -/
def doublingElement (n : ℕ) : StrongGroup (GL (Fin n) ℂ) n 2 :=
  scalingPair n 2 1 (Units.mk0 2 two_ne_zero)

theorem prod_unitRowWeight_doubling (A : Finset (Root n 2)) :
    ((∏ a ∈ A, unitRowWeight a (doublingElement n) : ℂˣ) : ℂ) = 2 ^ A.card := by
  simp [doublingElement, unitRowWeight_scalingPair]

theorem eq_univ_of_prod_eq {A : Finset (Root n 2)}
    (h : ∏ a ∈ A, unitRowWeight a (doublingElement n) =
      ∏ a : Root n 2, unitRowWeight a (doublingElement n)) : A = Finset.univ := by
  have h' := congrArg (fun u : ℂˣ => (u : ℂ)) h
  simp only [prod_unitRowWeight_doubling] at h'
  refine Finset.eq_univ_of_card A (Nat.pow_right_injective le_rfl ?_)
  exact_mod_cast h'

/-- A root subgroup of either copy of `B` fixes the product of all generators. -/
theorem rep_rootSubgroup_top
    (hS : IsSplitBasis unitRow unitRowWeight unitBottom (lowerCount n) (framedRoots n) e)
    (b : Root n 2) (t : ℂ) : U.rep (rootSubgroup b t) (e Finset.univ) = e Finset.univ := by
  refine e.repr.injective (Finsupp.ext fun A => ?_)
  rw [e.repr_self]
  rcases eq_or_ne A Finset.univ with rfl | hA
  · obtain ⟨p, hp⟩ := exists_polynomial_of_mem_polyRing
      (IsSplitBasis.coord_rootSubgroup_mem (e := e) b 1 Finset.univ Finset.univ)
    simp only [one_mul] at hp
    have hscale : ∀ v : ℂˣ, p.eval ((v : ℂ) * t) = p.eval t := fun v => by
      let s : StrongGroup (GL (Fin n) ℂ) n 2 :=
        (1, fun _ j => if j = b.row then v else 1, 1, 1)
      have hv : rootValue b s = v := by
        simp [rootValue, s, b.row_lt_col.ne']
      have h := hS.coord_rootSubgroup_scale s b Finset.univ Finset.univ t
      rw [hv, hp, hp] at h
      exact mul_left_cancel₀ (Units.ne_zero _) h
    have hc : p.comp (Polynomial.X * Polynomial.C t) = Polynomial.C (p.eval t) :=
      Polynomial.eq_of_infinite_eval_eq _ _
        (Set.Infinite.mono (s := {x : ℂ | x ≠ 0}) (fun x hx => by
          show (p.comp _).eval x = _
          rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
            Polynomial.eval_C]
          exact hscale (Units.mk0 x hx)) (Set.finite_singleton (0 : ℂ)).infinite_compl)
    have h0 := congrArg (Polynomial.eval 0) hc
    rw [Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
      ← hp, ← hp, rootSubgroup_zero, map_one] at h0
    simpa using h0.symm
  · rw [Finsupp.single_eq_of_ne hA]
    by_contra h
    obtain ⟨k, hk⟩ := hS.exists_coord_rootSubgroup_weight h
    refine hA (eq_univ_of_prod_eq ((hk (doublingElement n)).trans ?_))
    simp [rootValue, doublingElement, scalingPair]

/-- At the points of the closure the differential and every correction vanish on the product of
all generators. -/
theorem diff_top_closurePoint
    (hS : IsSplitBasis unitRow unitRowWeight unitBottom (lowerCount n) (framedRoots n) e)
    (hT : ∀ T, T ≠ ∅ → ∀ z A A', A'.card < A.card ∨ A' = ∅ → e.repr (U.diff T z (e A)) A' = 0)
    (T : Finset (Root n 2)) (z : RestrictedPoint n) :
    U.diff T (closurePoint z) (e Finset.univ) = 0 := by
  refine e.repr.injective (Finsupp.ext fun A => ?_)
  rw [map_zero, Finsupp.zero_apply]
  rcases (Finset.card_le_univ A).lt_or_eq with hA | hA
  · rcases eq_or_ne T ∅ with rfl | hT'
    · refine (hS.contraction (closurePoint z) Finset.univ A (by rwa [Finset.card_univ])).trans ?_
      refine Finset.sum_eq_zero fun a _ => ?_
      have hrow : unitRow a (closurePoint z) = 0 := by
        have h : a.row < a.col := a.row_lt_col
        by_cases hc : a.copy = 0
        · simp [unitRow, hc, framedX, closurePoint, z.triple.upper h]
        · simp [unitRow, hc, transition, closurePoint, h.ne']
      simp [hrow]
    · exact hT T hT' _ _ _ (Or.inl (by rwa [Finset.card_univ]))
  obtain rfl : A = Finset.univ := Finset.eq_univ_of_card A hA
  rcases diff_component_bidegree e hS.rep hS.weight T Finset.univ Finset.univ with
    h | ⟨a, b, ha, hb, hhom⟩
  · exact h _
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  obtain ⟨r, rfl⟩ : ∃ r, T = {r} := Finset.card_eq_one.1 (by omega)
  let z₀ : ConfigPoint n 2 := scaleX 0 (scaleY 0 (closurePoint z))
  have h0 : e.repr (U.diff {r} z₀ (e Finset.univ)) Finset.univ =
      e.repr (U.diff {r} (closurePoint z) (e Finset.univ)) Finset.univ := by
    simpa [z₀] using hhom 0 0 (closurePoint z)
  rw [← h0]
  by_contra h
  let two : ℂˣ := Units.mk0 2 two_ne_zero
  let c : Fin n → ℂˣ := fun j => if j = r.row then two else 1
  let s := closureStrong n ((), fun _ => c, 1)
  have hs : (strongIncl (GL (Fin n) ℂ) n 2 s • z₀ : ConfigPoint n 2) = z₀ := by
    ext1 <;> [skip; funext k; funext k] <;>
      simp [z₀, smul_X, smul_g, smul_Y, scaleX, scaleY, closurePoint, s, closureStrong, strongIncl,
        torusMatrix]
  have hw := hS.diff_weight h hs
  have h1 : ((monomialWeight (GL (Fin n) ℂ) {r} s : ℂˣ) : ℂ) = 1 := by
    have h' := congrArg (fun u : ℂˣ => (u : ℂ)) hw
    simp only [Units.val_mul, show s.2.2.2 = 1 from rfl, mul_one] at h'
    exact (mul_right_cancel₀ (Units.ne_zero _) ((one_mul _).trans h')).symm
  simp [monomialWeight, rootWeight, s, closureStrong, c, two, r.row_lt_col.ne'] at h1

/-- Where `Y` and `Y'` vanish nothing reaches the product of all generators. -/
theorem coord_top_diff_eq_zero
    (hS : IsSplitBasis unitRow unitRowWeight unitBottom (lowerCount n) (framedRoots n) e)
    (z : RestrictedPoint n) (hY : z.triple.Y = 0) (hY' : z.Y' = 0) (v : U.carrier) :
    e.repr (U.diff ∅ (closurePoint z) v) Finset.univ = 0 := by
  refine LinearMap.congr_fun (f := e.coord Finset.univ ∘ₗ U.diff ∅ (closurePoint z)) (g := 0)
    (e.ext fun A => ?_) v
  show e.repr (U.diff ∅ (closurePoint z) (e A)) Finset.univ = 0
  rcases diff_component_bidegree e hS.rep hS.weight ∅ A Finset.univ with h | ⟨a, b, ha, hb, hhom⟩
  · exact h _
  have hA := Finset.card_le_univ A
  rw [← Finset.card_univ] at hA
  rcases eq_or_ne a 0 with rfl | ha0
  · simp only [Finset.card_empty] at ha
    omega
  have hz : scaleX 1 (scaleY 0 (closurePoint z)) = closurePoint z := by
    rw [scaleX_one]
    refine ConfigPoint.ext rfl rfl (funext fun k => ?_)
    fin_cases k <;> simp [scaleY, closurePoint, hY, hY']
  have := hhom 1 0 (closurePoint z)
  rw [hz] at this
  simpa [ha0] using this

end OblomkovRozansky
