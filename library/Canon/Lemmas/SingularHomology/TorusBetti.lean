/-
The Betti numbers of the flat tori over a field.
-/
import Canon.Lemmas.Manifold.TorusRealHomology
import Canon.Lemmas.SingularHomology.CircleProductRank

/-!
# The Betti numbers of the tori

Over every field the homology of `ℝᵈ / ℤᵈ` in degree `n` has the dimension `d.choose n`.

## Main results

* `Manifold.FlatTorus.finite_and_finrank_homology`: the count.
-/

open CategoryTheory AlgebraicTopology Module

noncomputable section

namespace Manifold.FlatTorus

variable (k : Type) [Field k]

/-- The homology of the torus of dimension `d` over a field `k` in degree `n` is finite of
dimension `d.choose n`. -/
theorem finite_and_finrank_homology (d n : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (FlatTorus d))) ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (FlatTorus d))) = d.choose n :=
  match d, n with
  | d, 0 => by
    have := isPathConnected_torus d
    let e := singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of k k) (FlatTorus d)
    have : Module.Finite k (ModuleCat.of k k) := inferInstanceAs (Module.Finite k k)
    exact ⟨Module.Finite.equiv e.symm, by
      rw [e.finrank_eq, Nat.choose_zero_right]
      exact finrank_self k⟩
  | 0, n + 1 => by
    have : Subsingleton (FlatTorus 0) := inferInstanceAs (Subsingleton (Fin 0 → UnitAddCircle))
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj
        (ModuleCat.of k k)).obj (TopCat.of (FlatTorus 0))) :=
      subsingleton_singularHomology_of_totallyDisconnectedSpace (ModuleCat.of k k)
        (Nat.succ_ne_zero n) (FlatTorus 0)
    exact ⟨inferInstance, by simp [finrank_zero_of_subsingleton]⟩
  | d + 1, n + 1 => by
    obtain ⟨i₁, h₁⟩ := finite_and_finrank_homology d (n + 1)
    obtain ⟨i₀, h₀⟩ := finite_and_finrank_homology d n
    obtain ⟨hfin, -⟩ :=
      @SingularHomology.finite_homology_prod_circle_and_finrank_le k _
        (ModuleCat.of k k) (FlatTorus d) _ n i₁ i₀
    have heq := @SingularHomology.finrank_homology_prod_circle k _
        (ModuleCat.of k k) (FlatTorus d) _ n i₁ i₀
    let e := singularHomologyLinearEquivOfHomeomorph (ModuleCat.of k k) (n + 1)
      (splitHomeomorph d)
    refine ⟨Module.Finite.equiv e, ?_⟩
    rw [← e.finrank_eq, heq, h₁, h₀, Nat.choose_succ_succ, add_comm]

end Manifold.FlatTorus
