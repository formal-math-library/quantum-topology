/-
Real classes that are non-zero on every end torus.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.EndClasses
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation

/-!
# Real classes that data may have

As every end torus carries a class of infinite order, some real class is non-zero on every end torus
and is not zero.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_periods`: real classes that data may have.
-/

open Set Module

namespace SeibergWitten.TorsionSide.TorusManifold

/-- **Real classes that data may have.**  With non-zero homology some real class is non-zero on
every end torus and is not zero. -/
theorem exists_periods (E : TorusManifold) [ConnectedSpace E.carrier] {n : ℕ}
    (b : Basis (Fin n) ℤ E.H) (hn : n ≠ 0) :
    ∃ x : Fin n → ℝ, ∀ o, ∃ g ∈ testClasses E o, b.constr ℤ x g ≠ 0 := by
  classical
  have hg : ∀ o, ∃ g ∈ testClasses E o, g ≠ 0
    | none => ⟨b ⟨0, Nat.pos_of_ne_zero hn⟩, mem_univ _, b.ne_zero _⟩
    | some i => by
      obtain ⟨c, hc⟩ := E.exists_classMap_torus_ne_zero i
      exact ⟨_, mem_range_self c, hc⟩
  choose g hgm hg0 using hg
  -- the values at the powers of a generic number
  let p : Option (Fin E.numEnds) → Polynomial ℝ := fun o =>
    ∑ j, Polynomial.C (b.coord j (g o) : ℝ) * Polynomial.X ^ (j : ℕ)
  have hp : ∏ o, p o ≠ 0 := Finset.prod_ne_zero_iff.2 fun o _ h => hg0 o <| b.ext_elem fun j => by
    have h' := congrArg (fun q : Polynomial ℝ => q.coeff j) h
    simp [p, Polynomial.coeff_X_pow, Fin.val_inj] at h'
    simpa using h'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (∏ o, p o).eval t ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Polynomial.funext fun r => by simpa using h r)
  refine ⟨fun j => t ^ (j : ℕ), fun o => ⟨g o, hgm o, fun h => ht ?_⟩⟩
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ o) ?_
  rw [Basis.constr_apply_fintype] at h
  simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simpa [zsmul_eq_mul, Basis.equivFun_apply, Basis.coord_apply] using h

end SeibergWitten.TorsionSide.TorusManifold
