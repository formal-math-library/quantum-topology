/-
Upper bounds for the Betti numbers of the flat tori.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.SingularHomology.CircleProductBound

/-!
# The Betti numbers of the tori are at most the binomial coefficients

The torus `ℝᵈ⁺¹ / ℤᵈ⁺¹` is the product of `ℝᵈ / ℤᵈ` with a circle, so its real homology in degree
`n` has dimension at most the binomial coefficient of `d + 1` and `n`.

## Main results

* `Manifold.FlatTorus.splitHomeomorph`: the product decomposition.
* `Manifold.FlatTorus.finite_homology_and_finrank_le`: the bound.
-/

open CategoryTheory AlgebraicTopology Module

noncomputable section

namespace Manifold.FlatTorus

/-- The torus is path connected, as a continuous image of a Euclidean space. -/
theorem isPathConnected_torus (d : ℕ) : PathConnectedSpace (FlatTorus d) :=
  proj_surjective.pathConnectedSpace continuous_proj

/-- The torus of dimension `d + 1` is the product of that of dimension `d` with a circle. -/
def splitHomeomorph (d : ℕ) : FlatTorus d × UnitAddCircle ≃ₜ FlatTorus (d + 1) where
  toFun p := (Fin.snoc (α := fun _ : Fin (d + 1) => UnitAddCircle) p.1 p.2 : Fin (d + 1) →
      UnitAddCircle)
  invFun q := (fun i => q i.castSucc, q (Fin.last d))
  left_inv p := Prod.ext (funext fun i => Fin.snoc_castSucc (α := fun _ => UnitAddCircle) p.2 p.1 i)
    (Fin.snoc_last (α := fun _ => UnitAddCircle) p.2 p.1)
  right_inv q := Fin.snoc_init_self (α := fun _ => UnitAddCircle) q
  continuous_toFun :=
    (show Continuous fun p : (Fin d → UnitAddCircle) × UnitAddCircle =>
      (Fin.snoc p.1 p.2 : Fin (d + 1) → UnitAddCircle) from
      Continuous.finSnoc (A := fun _ : Fin (d + 1) => UnitAddCircle) continuous_fst continuous_snd)
  continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
    (continuous_apply (Fin.last d))

/-- The dimension of the real homology of the torus of dimension `d` in degree `n` is finite and
at most the binomial coefficient of `d` and `n`. -/
theorem finite_homology_and_finrank_le (d n : ℕ) :
    Module.Finite ℝ ((singularChainComplexB ℝ (FlatTorus d)).homology n) ∧
      finrank ℝ ((singularChainComplexB ℝ (FlatTorus d)).homology n) ≤ d.choose n :=
  match d, n with
  | d, 0 => by
    have := isPathConnected_torus d
    let e := singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of ℝ (ULift.{0} ℝ))
      (FlatTorus d)
    have : Module.Finite ℝ (ULift.{0} ℝ) := Module.Finite.equiv ULift.moduleEquiv.symm
    refine ⟨Module.Finite.equiv e.symm, ?_⟩
    refine (e.finrank_eq.trans (ULift.moduleEquiv.finrank_eq.trans (finrank_self ℝ))).le.trans ?_
    rw [Nat.choose_zero_right]
  | 0, n + 1 => by
    have : Subsingleton (FlatTorus 0) := inferInstanceAs (Subsingleton (Fin 0 → UnitAddCircle))
    have : Subsingleton ((singularChainComplexB ℝ (FlatTorus 0)).homology (n + 1)) :=
      subsingleton_singularHomology_of_totallyDisconnectedSpace (ModuleCat.of ℝ (ULift.{0} ℝ))
        (Nat.succ_ne_zero n) (FlatTorus 0)
    exact ⟨inferInstance, by simp [finrank_zero_of_subsingleton]⟩
  | d + 1, n + 1 => by
    obtain ⟨i₁, h₁⟩ := finite_homology_and_finrank_le d (n + 1)
    obtain ⟨i₀, h₀⟩ := finite_homology_and_finrank_le d n
    obtain ⟨hfin, hle⟩ :=
      @SingularHomology.finite_homology_prod_circle_and_finrank_le ℝ _
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (FlatTorus d) _ n i₁ i₀
    let e := singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℝ (ULift.{0} ℝ)) (n + 1)
      (splitHomeomorph d)
    refine ⟨Module.Finite.equiv e, ?_⟩
    refine e.finrank_eq.symm.le.trans (hle.trans ?_)
    rw [Nat.choose_succ_succ]
    exact (add_le_add h₁ h₀).trans_eq (add_comm _ _)

end Manifold.FlatTorus
