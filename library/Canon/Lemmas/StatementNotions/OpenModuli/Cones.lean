/-
Cones in oriented simplicial sets.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Restrict

/-!
# Cones in oriented simplicial sets

If every simplex of a part of an oriented simplicial set is the first face of a cone, naturally in
the simplex, then the chains of this part contract to the vertices of the cones.

## Main definitions

* `StatementNotions.OpenModuli.OrientedSimplicialSet.Cone`: cones over the simplices of a part.
* `StatementNotions.OpenModuli.OrientedSimplicialSet.Cone.chains`: the cone over a chain.

## Main results

* `StatementNotions.OpenModuli.OrientedSimplicialSet.Cone.boundary_chains`: the contraction.
-/

open CategoryTheory Simplicial

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OrientedSimplicialSet

/-- A cone over every simplex, whose first face is the simplex. For the simplices of the part `A`
the cones are natural, and cones over cones are degenerate. -/
structure Cone (X : OrientedSimplicialSet.{u}) (A : X.simplices.Subcomplex) where
  /-- The cone over a simplex. -/
  toFun : ∀ n : ℕ, X.simplices _⦋n⦌ → X.simplices _⦋n + 1⦌
  reverse_toFun : ∀ (n : ℕ) (σ : X.simplices _⦋n⦌),
    X.reverse (toFun n σ) = toFun n (X.reverse σ)
  toFun_mem_degenerate : ∀ {n : ℕ} {σ : X.simplices _⦋n⦌},
    σ ∈ X.simplices.degenerate n → toFun n σ ∈ X.simplices.degenerate (n + 1)
  δ_zero : ∀ (n : ℕ) (σ : X.simplices _⦋n⦌), X.simplices.δ 0 (toFun n σ) = σ
  toFun_mem : ∀ {n : ℕ} {σ : X.simplices _⦋n⦌}, σ ∈ A.obj (.op ⦋n⦌) →
    toFun n σ ∈ A.obj (.op ⦋n + 1⦌)
  δ_succ : ∀ {n : ℕ} {σ : X.simplices _⦋n + 1⦌}, σ ∈ A.obj (.op ⦋n + 1⦌) →
    ∀ i : Fin (n + 2), X.simplices.δ i.succ (toFun (n + 1) σ) = toFun n (X.simplices.δ i σ)
  toFun_toFun : ∀ {n : ℕ} {σ : X.simplices _⦋n⦌}, σ ∈ A.obj (.op ⦋n⦌) →
    toFun (n + 1) (toFun n σ) ∈ X.simplices.degenerate (n + 2)

variable {K : Type u} [CommRing K] {d : ℤ} {X : OrientedSimplicialSet.{u}}
  {A : X.simplices.Subcomplex}

variable (K d) in
/-- The chains of the simplices of a part. -/
def partChains (A : X.simplices.Subcomplex) : Submodule K (X.Chains K d) :=
  Submodule.span K {x | ∃ (n : ℕ) (σ : X.simplices _⦋n⦌), σ ∈ A.obj (.op ⦋n⦌) ∧ x = chain K d σ}

theorem chain_mem_partChains {n : ℕ} {σ : X.simplices _⦋n⦌} (hσ : σ ∈ A.obj (.op ⦋n⦌)) :
    chain K d σ ∈ partChains K d A :=
  Submodule.subset_span ⟨n, σ, hσ, rfl⟩

namespace Cone

variable (c : X.Cone A)

variable (K d) in
/-- The cone over a chain. -/
def chains : X.Chains K d →ₗ[K] X.Chains K d :=
  lift (fun n σ => chain K d (c.toFun n σ)) (fun n σ => by rw [← c.reverse_toFun, chain_reverse])
    fun _ _ h => chain_degenerate (c.toFun_mem_degenerate h)

theorem chains_chain {n : ℕ} (σ : X.simplices _⦋n⦌) :
    c.chains K d (chain K d σ) = chain K d (c.toFun n σ) := lift_chain _ _ _ σ

theorem degree_toFun {n : ℕ} (σ : X.simplices _⦋n⦌) : X.degree (c.toFun n σ) = X.degree σ := by
  conv_rhs => rw [← c.δ_zero n σ]
  exact (X.degree_map (SimplexCategory.δ 0) _).symm

theorem chains_mem {m : ℤ} {x : X.Chains K d} (hx : x ∈ X.ofDegree K d m) :
    c.chains K d x ∈ X.ofDegree K d (m + 1) :=
  mem_of_mem_ofDegree _ _ (fun n σ e => by
    rw [chains_chain]
    convert chain_mem (K := K) (d := d) (c.toFun n σ) using 2
    rw [c.degree_toFun, ← e]
    push_cast
    ring) hx

theorem chains_mem_partChains {x : X.Chains K d} (hx : x ∈ partChains K d A) :
    c.chains K d x ∈ partChains K d A := by
  refine (Submodule.span_le (p := (partChains K d A).comap (c.chains K d))).2 ?_ hx
  rintro _ ⟨n, σ, hσ, rfl⟩
  rw [Submodule.comap_coe, Set.mem_preimage, chains_chain]
  exact chain_mem_partChains (c.toFun_mem hσ)

/-- Linear maps that agree on the simplices of a part agree on its chains. -/
theorem partChains_eq {M : Type*} [AddCommGroup M] [Module K M] {f g : X.Chains K d →ₗ[K] M}
    (h : ∀ {n : ℕ} {σ : X.simplices _⦋n⦌}, σ ∈ A.obj (.op ⦋n⦌) → f (chain K d σ) = g (chain K d σ))
    {x : X.Chains K d} (hx : x ∈ partChains K d A) : f x = g x := by
  refine (Submodule.span_le (p := LinearMap.eqLocus f g)).2 ?_ hx
  rintro _ ⟨n, σ, hσ, rfl⟩
  exact h hσ

theorem chains_chains {x : X.Chains K d} (hx : x ∈ partChains K d A) :
    c.chains K d (c.chains K d x) = 0 :=
  partChains_eq (f := c.chains K d ∘ₗ c.chains K d) (g := 0) (fun hσ => by
    rw [LinearMap.comp_apply, chains_chain, chains_chain, chain_degenerate (c.toFun_toFun hσ)]
    rfl) hx

theorem boundary_chain_toFun {n : ℕ} {σ : X.simplices _⦋n + 1⦌} (hσ : σ ∈ A.obj (.op ⦋n + 1⦌)) :
    boundary K d X (chain K d (c.toFun (n + 1) σ)) + c.chains K d (boundary K d X (chain K d σ)) =
      chain K d σ := by
  rw [boundary_chain, boundary_chain, faceSum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul,
    c.δ_zero, faceSum, map_sum, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [c.δ_succ hσ, map_smul, chains_chain, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    neg_add_cancel]

theorem boundary_chain_toFun_zero (σ : X.simplices _⦋0⦌) :
    boundary K d X (chain K d (c.toFun 0 σ)) =
      chain K d σ - chain K d (X.simplices.δ 1 (c.toFun 0 σ)) := by
  rw [boundary_chain, faceSum, Fin.sum_univ_two, c.δ_zero]
  simp [sub_eq_add_neg]

/-- The contraction of the chains in positive degrees. -/
theorem boundary_chains (hA : ∀ {n : ℕ} {σ : X.simplices _⦋n⦌}, σ ∈ A.obj (.op ⦋n⦌) →
    X.degree σ = 0) {x : X.Chains K d} (hx : x ∈ partChains K d A) {m : ℤ}
    (hm : x ∈ X.ofDegree K d m) (h : 1 ≤ m) :
    boundary K d X (c.chains K d x) + c.chains K d (boundary K d X x) = x := by
  set f : X.Chains K d →ₗ[K] X.Chains K d := boundary K d X ∘ₗ c.chains K d +
    c.chains K d ∘ₗ boundary K d X - LinearMap.id with hf
  have h₁ : f x ∈ X.ofDegree K d 0 := by
    refine (Submodule.span_le (p := (X.ofDegree K d 0).comap f)).2 ?_ hx
    rintro _ ⟨n, σ, hσ, rfl⟩
    rw [Submodule.comap_coe, Set.mem_preimage]
    obtain _ | n := n
    · have h₂ : f (chain K d σ) = -chain K d (X.simplices.δ 1 (c.toFun 0 σ)) := by
        simp only [hf, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.id_apply]
        rw [chains_chain, boundary_chain_toFun_zero, boundary_chain σ,
          show faceSum (K := K) (d := d) 0 σ = 0 from rfl, map_zero]
        abel
      have h₃ := chain_mem (K := K) (d := d) (X.simplices.δ 1 (c.toFun 0 σ))
      rw [show X.degree (X.simplices.δ 1 (c.toFun 0 σ)) = 0 from
        (X.degree_map (SimplexCategory.δ 1) _).trans ((c.degree_toFun σ).trans (hA hσ))] at h₃
      rw [h₂]
      simpa using neg_mem h₃
    · have h₂ : f (chain K d σ) = 0 := by
        simp only [hf, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.id_apply]
        rw [chains_chain, c.boundary_chain_toFun hσ, sub_self]
      rw [h₂]
      exact zero_mem _
  have h₂ : f x ∈ X.ofDegree K d m := by
    have h₃ := boundary_mem (c.chains_mem hm)
    have h₄ := c.chains_mem (boundary_mem hm)
    rw [add_sub_cancel_right] at h₃
    rw [sub_add_cancel] at h₄
    exact sub_mem (add_mem h₃ h₄) hm
  have h₃ : f x = 0 := by
    have := DirectSum.decompose_of_mem_ne (X.ofDegree K d) h₁ (show (0 : ℤ) ≠ m by omega)
    rwa [DirectSum.decompose_of_mem_same _ h₂] at this
  exact sub_eq_zero.1 h₃

end Cone

end StatementNotions.OpenModuli.OrientedSimplicialSet

end
