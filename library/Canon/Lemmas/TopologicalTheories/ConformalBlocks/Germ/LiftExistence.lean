/-
Lifts of the sewing parameter from fields with one pole at a branch.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Lift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Recursion

/-!
# Lifts from fields with one pole

Let fields be given which at one branch are `ξ ^ (1 - N) d/dξ` up to order two and at the other
vanish to order two, with poles of bounded order elsewhere and geometric growth in `N`.  Then
every field with no pole or constant at the branches is the order zero of a lift, whose growth
depends only on the bounds.

## Main results

* `FarTopology.ConformalBlocks.exists_isSewingLift_of_kernels`.
-/

noncomputable section

open BordismB
open scoped Manifold

namespace FarTopology.ConformalBlocks

/-- **Lifts from fields with one pole at a branch.**  The map `T` reads the expansions of the
fields in `W`, `E b N` are the fields with one pole, and `w₀` the order zero.  The lift has its
higher orders in the span of the `E b N`, and every functional bounded on `w₀` and the `E b N`
grows at most geometrically on them. -/
theorem exists_isSewingLift_of_kernels (n : ℕ) {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R) :
    ∃ R', 1 ≤ R' ∧ R ≤ R' ∧ ∀ {S : MarkedSurface} {m : ℕ} {p q : S.points} {W : Type}
      [AddCommGroup W] [Module ℂ W] (T : W →ₗ[ℂ] PointIndex S m → LaurentSeries ℂ)
      (E : Bool → ℕ → W) (w₀ : W),
      let at' : Bool → PointIndex S m := fun b => Sum.inl (cond b q p)
      (∀ b' b (N : ℕ), 1 ≤ N → ∀ j : ℤ, j ≤ 1 →
        (T (E b N) (at' b')).coeff j = if b' = b ∧ j = 1 - (N : ℤ) then 1 else 0) →
      (∀ b, ∀ j < (1 : ℤ), (T w₀ (at' b)).coeff j = 0) →
      (∀ b N i, 1 ≤ N → i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ j < -(n : ℤ),
        (T (E b N) i).coeff j = 0) →
      (∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ j < -(n : ℤ), (T w₀ i).coeff j = 0) →
      (∀ i (j : ℤ), ‖(T w₀ i).coeff j‖ ≤ M * R ^ j.natAbs) →
      (∀ b N i (j : ℤ), 1 ≤ N → ‖(T (E b N) i).coeff j‖ ≤ M * R ^ (N + j.natAbs)) →
      ∃ u : ℕ → W, u 0 = w₀ ∧
        IsSewingLift p q ((T w₀ (Sum.inl p)).coeff 1 + (T w₀ (Sum.inl q)).coeff 1)
          (fun k => T (u k)) n M R' ∧
        (∀ k, 1 ≤ k → u k ∈ Submodule.span ℂ
          (E false '' Finset.Icc 1 k ∪ E true '' Finset.Icc 1 k)) ∧
        ∀ (F : W →ₗ[ℂ] ℂ) (A : ℝ), ‖F w₀‖ ≤ A → (∀ b N, 1 ≤ N → ‖F (E b N)‖ ≤ A * R ^ N) →
          ∀ k, ‖F (u k)‖ ≤ A * R' ^ k := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hR' : R ≤ R * R * (1 + 2 * (M * R)) := by
    have : 0 ≤ M * R := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hR hR0.le, mul_nonneg (mul_nonneg hR0.le hR0.le) this]
  refine ⟨R * R * (1 + 2 * (M * R)), hR.trans hR', hR', ?_⟩
  intro S m p q W _ _ T E w₀ at' hE hw hpole hpole₀ hgrow₀ hgrow
  let coef : PointIndex S m → ℤ → W →ₗ[ℂ] ℂ := fun i j =>
    { toFun := fun w => (T w i).coeff j
      map_add' := fun w w' => by simp
      map_smul' := fun a w => by simp }
  obtain ⟨u, hu0, hbr, hbelow, hspan, hbd⟩ :=
    exists_oneNodeSeries (fun b j => coef (at' b) (j + 1)) E w₀
      (fun b' b N hN j hj => (hE b' b N hN (j + 1) (by omega)).trans
        (by simp [show j + 1 = 1 - (N : ℤ) ↔ j = -(N : ℤ) by omega]))
      (fun b k hk => hw b _ (by omega))
  have hbd' := hbd (M := M * R) (ρ := R) (R := R) (by positivity) hR0 hR0
    (fun b k _ => (hgrow₀ _ _).trans_eq
      (by rw [show ((k : ℤ) + 1).natAbs = k + 1 by omega, pow_succ]; ring))
    (fun b k b' N _ hN => (hgrow b' N _ _ hN).trans_eq
      (by rw [show ((k : ℤ) + 1).natAbs = k + 1 by omega, pow_add, pow_succ]; ring))
  refine ⟨u, hu0, ⟨fun i j => ?_, fun k j hj => ?_, fun k j hj => ?_, fun k i hp hq j hj => ?_,
    hR.trans hR', fun k i j => ?_⟩, hspan, hbd'⟩
  · simpa [coef, at'] using hbr i j
  · simpa [coef, at', sub_add_cancel] using hbelow false k (j - 1) (by omega)
  · simpa [coef, at', sub_add_cancel] using hbelow true k (j - 1) (by omega)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hu0]
      exact hpole₀ i hp hq j hj
    · have hle : Submodule.span ℂ (E false '' Finset.Icc 1 k ∪ E true '' Finset.Icc 1 k) ≤
          LinearMap.ker (coef i j) := by
        refine Submodule.span_le.2 ?_
        rintro _ (⟨N, hN, rfl⟩ | ⟨N, hN, rfl⟩) <;>
          exact hpole _ N i (Finset.mem_Icc.1 (Finset.mem_coe.1 hN)).1 hp hq j hj
      exact hle (hspan k hk)
  · refine (hbd' (coef i j) (M * R ^ j.natAbs) (hgrow₀ i j)
      (fun b N hN => (hgrow b N i j hN).trans_eq (by rw [pow_add]; ring)) k).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR0.le hR' _) hM) (pow_nonneg (hR0.le.trans hR') _)) (le_of_eq ?_)
    rw [pow_add]
    ring

end FarTopology.ConformalBlocks

end
