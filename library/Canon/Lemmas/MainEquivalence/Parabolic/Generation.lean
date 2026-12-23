import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Indecomposable

/-!
# Functions that generate a positively graded Hopf algebra

Let `H` be a positively graded commutative Hopf algebra.  A graded subspace `W` that no tangent
vector at the unit annihilates generates `H`.

## Main results

* `PositiveGradedBialgebra.adjoin_eq_top_of_forall_derivation`: the statement.
-/

universe v w

namespace PositiveGradedBialgebra

open HopfAlgebra

variable {k : Type*} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H}
  [GradedAlgebra 𝒜]

/-- **A graded subspace that no tangent vector annihilates generates the functions** on a group with
positively graded functions. -/
theorem adjoin_eq_top_of_forall_derivation (hA : IsPositiveGrading deg 𝒜) {W : Submodule k H}
    (hW : ∀ x, ∀ a ∈ W, GradedAlgebra.proj 𝒜 x a ∈ W)
    (h : ∀ ξ : PointDerivation k H, (∀ a ∈ W, PointDerivation.toForm k H ξ a = 0) → ξ = 0) :
    Algebra.adjoin k (W : Set H) = ⊤ := by
  classical
  set S := Algebra.adjoin k (W : Set H) with hS
  suffices key : ∀ n : ℕ, ∀ x, (deg x).toNat ≤ n → 𝒜 x ≤ Subalgebra.toSubmodule S by
    refine eq_top_iff.2 fun a _ => ?_
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    exact sum_mem fun x _ => key _ x le_rfl (SetLike.coe_mem _)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hxn a ha
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (hA.zero_le ha)
    exact S.algebraMap_mem c
  by_contra haS
  obtain ⟨φ, hφa, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem haS inferInstance
  have hφS : ∀ b ∈ S, φ b = 0 := fun b hb => by
    have := Submodule.mem_map_of_mem (f := φ) (show b ∈ Subalgebra.toSubmodule S from hb)
    rwa [hφ, Submodule.mem_bot] at this
  let ψ : H →ₗ[k] k := φ ∘ₗ GradedAlgebra.proj 𝒜 x
  have hψ : ∀ y, ∀ b ∈ 𝒜 y, ψ b = if y = x then φ b else 0 := fun y b hb => by
    rw [LinearMap.comp_apply, proj_of_mem hb, apply_ite φ, map_zero]
  have hψ1 : ψ 1 = 0 := by
    rw [hψ 0 1 (SetLike.one_mem_graded 𝒜), if_neg fun h => hx0 h.symm]
  refine hφa ?_
  have hder : ∀ a b : H, ψ (a * b) = Coalgebra.counit a * ψ b + ψ a * Coalgebra.counit b := by
    intro a b
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
    | @homogeneous y a =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
      | @homogeneous z b =>
        by_cases hy : y = 0
        · subst hy
          obtain ⟨c, hc⟩ := Submodule.mem_one.1 (hA.zero_le a.2)
          simp [← hc, Algebra.algebraMap_eq_smul_one, hψ1]
        by_cases hz : z = 0
        · subst hz
          obtain ⟨c, hc⟩ := Submodule.mem_one.1 (hA.zero_le b.2)
          simp [← hc, Algebra.algebraMap_eq_smul_one, hψ1, mul_comm]
        rw [hA.counit_eq_zero hy a.2, hA.counit_eq_zero hz b.2, zero_mul, mul_zero, add_zero,
          hψ _ _ (SetLike.mul_mem_graded a.2 b.2)]
        split_ifs with hyz
        · by_cases ha0 : (a : H) = 0
          · rw [ha0, zero_mul, map_zero]
          by_cases hb0 : (b : H) = 0
          · rw [hb0, mul_zero, map_zero]
          have h1 := hA.deg_pos hy a.2 ha0
          have h2 := hA.deg_pos hz b.2 hb0
          have h3 : deg y + deg z = deg x := by rw [← hyz, map_add]
          exact hφS _ (S.mul_mem (ih _ (by omega) y le_rfl a.2) (ih _ (by omega) z le_rfl b.2))
        · rfl
  have h0 := h (PointDerivation.mk ψ hder) fun b hb =>
    hφS _ (Algebra.subset_adjoin (hW x b hb))
  have h1 := congrArg (PointDerivation.toForm k H · a) h0
  simp only [map_zero, LinearMap.zero_apply] at h1
  have h2 : ψ a = 0 := h1
  rwa [hψ x a ha, if_pos rfl] at h2

end PositiveGradedBialgebra
