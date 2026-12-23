import Canon.Lemmas.LanglandsSpectral.HK.Lattice.Stages
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.StageScalar

/-!
# The scalar of a relative determinant of two lattices with bases of weights

Let the agreeing pairs of two lattices with bases have coordinates that differ by powers of one
coordinate, with exponents of sum zero.  Then maps that multiply the vectors of both bases by the
same powers of a unit multiply the relative determinant by the power of its value whose exponent is
the sum of the squares of these exponents.

## Main results

* `SatakeTheory.eq_zpow_smul_of_isPushedBy`
-/

noncomputable section

universe u

open LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace SatakeTheory

/-- **Two lattices whose coordinates differ by powers of a coordinate**: powers of a unit with the
same exponents act on the relative determinant by the sum of the squares of the exponents. -/
theorem eq_zpow_smul_of_isPushedBy {R A A' N₀ N₁ : Type u} [CommRing R] [Nontrivial R] [CommRing A]
    [Algebra R A] [CommRing A'] [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
    [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A}
    {Γ : Submodule A (N₀ × N₁)} (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1) {d M : ℕ}
    (hK : IsStage R J Γ (powerStage J Γ M) (d * M)) (e₀ : Module.Basis (Fin d) A N₀)
    (e₁ : Module.Basis (Fin d) A N₁) {w : Fin d → ℤ} (hw : ∑ i, w i = 0) (hM : ∀ i, 0 ≤ M + w i)
    {ϖ : A} (hJ : J = Ideal.span {ϖ}) (π : A →ₐ[R] R) (hπ : ∀ s, π s = 0 → ϖ ∣ s) {ρ : A →+* A'}
    {z : A'ˣ} (hz : ρ ϖ = z) (hΓ : ∀ p, p ∈ Γ ↔ ∀ i,
      ρ (e₀.repr p.1 i) * (z ^ w i : A'ˣ) = ρ (e₁.repr p.2 i)) {σ : R →+* R} (hσ : ∀ r, σ r = r)
    {f₀ : N₀ →ₛₗ[σ] N₀} {f₁ : N₁ →ₛₗ[σ] N₁} {u : Aˣ}
    (h₀ : ∀ x i, e₀.repr (f₀ x) i = (u ^ w i : Aˣ) * e₀.repr x i)
    (h₁ : ∀ x i, e₁.repr (f₁ x) i = (u ^ w i : Aˣ) * e₁.repr x i) {c : Rˣ} (hc : π u = c)
    {ω ω' : rankedDetLine R J Γ} (h : IsPushedBy f₀ f₁ ω.1 ω'.1) :
    ω' = (c ^ ∑ i, w i ^ 2 : Rˣ).val • ω := by
  classical
  let m : Fin d → ℕ := fun i => (M + w i).toNat
  have hm : ∀ i, (m i : ℤ) = M + w i := fun i => Int.toNat_of_nonneg (hM i)
  -- the images of the vectors of the bases
  have hsingle : ∀ i j (s : A), (u ^ w j : Aˣ) * (Finsupp.single i s : Fin d →₀ A) j =
      (Finsupp.single i ((u ^ w i : Aˣ) * s) : Fin d →₀ A) j := fun i j s => by
    by_cases hj : i = j
    · subst hj
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hj), Finsupp.single_eq_of_ne (Ne.symm hj), mul_zero]
  have hf₀ : ∀ i (s : A), f₀ (s • e₀ i) = ((u ^ w i : Aˣ) * s) • e₀ i := fun i s =>
    e₀.ext_elem fun j => by
      rw [h₀, map_smul, map_smul, e₀.repr_self, Finsupp.smul_single_one, Finsupp.smul_single_one,
        hsingle]
  have hf₁ : ∀ i (s : A), f₁ (s • e₁ i) = ((u ^ w i : Aˣ) * s) • e₁ i := fun i s =>
    e₁.ext_elem fun j => by
      rw [h₁, map_smul, map_smul, e₁.repr_self, Finsupp.smul_single_one, Finsupp.smul_single_one,
        hsingle]
  -- scaling both coordinates keeps the stage
  have hmem : ∀ (v : Fin d → A) (g₀ : N₀ → N₀) (g₁ : N₁ → N₁),
      (∀ x i, e₀.repr (g₀ x) i = v i * e₀.repr x i) →
        (∀ x i, e₁.repr (g₁ x) i = v i * e₁.repr x i) →
          ∀ p ∈ powerStage J Γ M, (g₀ p.1, g₁ p.2) ∈ powerStage J Γ M := by
    rintro v g₀ g₁ hg₀ hg₁ p ⟨hp, hp'⟩
    refine ⟨(hΓ _).2 fun i => ?_, ?_⟩
    · rw [hg₀, hg₁, map_mul, map_mul, mul_assoc, (hΓ p).1 hp i]
    · rw [hJ, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hp' ⊢
      obtain ⟨y, -, hy⟩ := hp'
      refine ⟨g₀ y, trivial, e₀.ext_elem fun i => ?_⟩
      change e₀.repr (ϖ ^ M • g₀ y) i = e₀.repr (g₀ p.1) i
      rw [hg₀, show p.1 = ϖ ^ M • y from hy.symm, map_smul, map_smul, Finsupp.smul_apply,
        Finsupp.smul_apply, hg₀, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hinv : ∀ p ∈ powerStage J Γ M, ∃ q ∈ powerStage J Γ M, (f₀ q.1, f₁ q.2) = p := by
    intro p hp
    refine ⟨_, hmem (fun i => (u ^ (-w i) : Aˣ))
      (fun x => e₀.equivFun.symm fun i => (u ^ (-w i) : Aˣ) * e₀.repr x i)
      (fun x => e₁.equivFun.symm fun i => (u ^ (-w i) : Aˣ) * e₁.repr x i)
      (fun x i => congrFun (e₀.equivFun.apply_symm_apply _) i)
      (fun x i => congrFun (e₁.equivFun.apply_symm_apply _) i) p hp, ?_⟩
    have hu : ∀ i, ((u ^ w i : Aˣ) : A) * (u ^ (-w i) : Aˣ) = 1 := fun i => by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    refine Prod.ext (e₀.ext_elem fun i => ?_) (e₁.ext_elem fun i => ?_)
    · refine (h₀ _ i).trans ((congrArg _ (congrFun (e₀.equivFun.apply_symm_apply _) i)).trans ?_)
      rw [← mul_assoc, hu, one_mul]
    · refine (h₁ _ i).trans ((congrArg _ (congrFun (e₁.equivFun.apply_symm_apply _) i)).trans ?_)
      rw [← mul_assoc, hu, one_mul]
  -- the vectors of the stage
  have hpair : ∀ i, (ϖ ^ M • e₀ i, ϖ ^ m i • e₁ i) ∈ powerStage J Γ M := fun i => by
    refine ⟨(hΓ _).2 fun j => ?_, ?_⟩
    · rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, e₀.repr_self, e₁.repr_self]
      by_cases hj : i = j
      · subst hj
        rw [Finsupp.single_eq_same, smul_eq_mul, mul_one, smul_eq_mul, mul_one, map_pow, map_pow,
          hz, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
          ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add, hm]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hj)]
        simp
    · rw [hJ, Ideal.span_singleton_pow]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  have hsum : ∑ i, m i = d * M := by
    have h : ((∑ i, m i : ℕ) : ℤ) = d * M := by
      rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ => hm i, Finset.sum_add_distrib, hw]
      simp
    exact_mod_cast h
  -- the scalars
  have hu : ∀ i, π (u ^ w i : Aˣ) = (c ^ w i : Rˣ) := fun i => by
    have e : Units.map π.toRingHom.toMonoidHom u = c := Units.ext hc
    rw [← e, ← map_zpow]
    rfl
  have hr : ∀ n : Fin d → ℕ, ∏ i, π (u ^ w i : Aˣ) ^ n i = (c ^ ∑ i, w i * n i : Rˣ).val := by
    intro n
    have h : ∏ i, c ^ (w i * n i) = c ^ ∑ i, w i * n i := by
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]
    rw [← h, Units.coe_prod]
    exact Finset.prod_congr rfl fun i _ => by
      rw [hu, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  have hr₀ : ∏ i, π (u ^ w i : Aˣ) ^ M = 1 := by
    rw [hr fun _ => M, ← Finset.sum_mul, hw, zero_mul, zpow_zero, Units.val_one]
  have hr₁ : ∏ i, π (u ^ w i : Aˣ) ^ m i = (c ^ ∑ i, w i ^ 2 : Rˣ).val := by
    rw [hr]
    congr 2
    rw [Finset.sum_congr rfl fun i _ => (congrArg (w i * ·) (hm i)).trans (mul_add _ _ _),
      Finset.sum_add_distrib, ← Finset.sum_mul, hw, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun i _ => (pow_two _).symm
  exact eq_smul_of_atStage (bijective_atStage hΓ₀ hΓ₁ hdir ⟨(_, _), hK⟩).1
    (smul_apply_eq_of_isPushedBy hΓ₀ hσ hK (hmem _ f₀ f₁ h₀ h₁) hinv e₀ e₁ π hπ (by simp) hsum
      (fun i => ⟨_, hpair i, rfl⟩) (fun i => ⟨_, hpair i, rfl⟩) hf₀ hf₁ hr₀ hr₁ h)

end SatakeTheory
