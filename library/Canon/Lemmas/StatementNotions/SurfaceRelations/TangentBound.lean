/-
The motions of an element of a Lie algebra under derivations of the ground field.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.Connection
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# A bound for tangent vectors

Let `L` be a Lie algebra with a non-degenerate Killing form over a field `E`, and let a family of
derivations of `E` act on `L`.  An element `z ≠ 0` is moved by them in a space of dimension less
than `2 d`, where `d` is the dimension of the space of brackets with `z`: if a derivation kills the
coefficients of the characteristic polynomial of the adjoint operator of `z`, then it moves `z` by a
bracket, and at most half of the last `d` coefficients are not zero.

## Main results

* `StatementNotions.SurfaceRelations.coeff_charpoly_ad_eq_zero`: every second coefficient of the
  characteristic polynomial of an adjoint operator is zero.
* `StatementNotions.SurfaceRelations.mem_range_ad`: which elements are brackets with `z`.
* `StatementNotions.SurfaceRelations.finrank_range_le_add_card`: the bound by the number of
  coefficients that are not constant.
* `StatementNotions.SurfaceRelations.finrank_range_le_add_half`: the bound by the space of brackets.
* `StatementNotions.SurfaceRelations.finrank_range_lt_two_mul`: a weaker bound.
-/

open Polynomial Module LieAlgebra

noncomputable section

namespace StatementNotions.SurfaceRelations

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E L : Type*} [Field E] [LieRing L] [LieAlgebra E L] [FiniteDimensional E L]
  [LieAlgebra.IsKilling E L]

/-- Adjoint operators are skew, so every second coefficient of their characteristic polynomials
is zero. -/
theorem coeff_charpoly_ad_eq_zero [CharZero E] (z : L) {i : ℕ} (hi : Odd (finrank E L + i)) :
    (ad E L z).charpoly.coeff i = 0 := by
  have hB := LieAlgebra.IsKilling.killingForm_nondegenerate E L
  have h1 (t : E) : (ad E L z).charpoly.eval t =
      (C ((-1) ^ finrank E L) * (ad E L z).charpoly.comp (C (-1) * X)).eval t := by
    let e := (killingForm E L).toDual hB
    let f : Module.End E L := algebraMap E (Module.End E L) t - ad E L z
    have h2 : (e : L →ₗ[E] Dual E L) ∘ₗ f ∘ₗ (e.symm : Dual E L →ₗ[E] L) =
        (algebraMap E (Module.End E L) t + ad E L z).dualMap := by
      refine LinearMap.ext fun φ => ?_
      obtain ⟨x, rfl⟩ := e.surjective φ
      ext y
      have h3 : killingForm E L ⁅z, x⁆ y = -killingForm E L x ⁅z, y⁆ :=
        LieModule.traceForm_apply_lie_apply' E L L z x y
      simp [f, e, LinearMap.BilinForm.toDual_def, h3, algebraMap_end_apply]
    have h3 : algebraMap E (Module.End E L) t + ad E L z =
        (-1 : E) • (algebraMap E (Module.End E L) (-t) - ad E L z) := by
      rw [map_neg, neg_one_smul]
      abel
    have h4 := LinearMap.det_conj f e
    rw [h2, LinearMap.det_dualMap, h3, LinearMap.det_smul] at h4
    rw [LinearMap.eval_charpoly, eval_mul, eval_C, eval_comp, LinearMap.eval_charpoly]
    simpa [f] using h4.symm
  have : Infinite E := .of_injective ((↑) : ℕ → E) Nat.cast_injective
  have h2 := congrArg (coeff · i) (Polynomial.funext h1)
  simp only [coeff_C_mul, comp_C_mul_X_coeff] at h2
  rw [mul_left_comm, ← pow_add, hi.neg_one_pow, mul_neg_one] at h2
  exact self_eq_neg.1 h2

/-- An element is a bracket with `z` if it is orthogonal to the elements that commute with `z`. -/
theorem mem_range_ad {z x : L} (h : ∀ w, ⁅z, w⁆ = 0 → killingForm E L x w = 0) :
    x ∈ LinearMap.range (ad E L z) := by
  have hB := LieAlgebra.IsKilling.killingForm_nondegenerate E L
  have hB' : (killingForm E L).IsRefl := (LieModule.traceForm_isSymm E L L).isRefl
  rw [← LinearMap.BilinForm.orthogonal_orthogonal hB hB' (LinearMap.range (ad E L z))]
  refine fun w hw => hB' _ _ (h w (hB.1 _ fun y => ?_))
  rw [LieModule.traceForm_apply_lie_apply, ← lie_skew, map_neg,
    ← LieModule.traceForm_apply_lie_apply]
  exact neg_eq_zero.2 (hw _ ⟨y, rfl⟩)

section Derivations

variable {R Θ : Type*} [CommRing R] [Algebra R E] [AddCommGroup Θ] [Module E Θ]
  (δ : Θ →ₗ[E] Derivation R E E) (n : Θ → L →+ L)
  (hn : ∀ t e l, n t (e • l) = δ t e • l + e • n t l)
  (hlie : ∀ t l m, n t ⁅l, m⁆ = ⁅n t l, m⁆ + ⁅l, n t m⁆)

include hn hlie

/-- A family of derivations of a Lie algebra over a field moves an element `z` in a space that is
larger than that of the brackets with `z` by at most the number of coefficients of the
characteristic polynomial that it moves. -/
theorem finrank_range_le_add_card [CharZero E] {z : L} (v : Θ →ₗ[E] L) (hv : ∀ t, v t = n t z)
    (s : Finset ℕ) (hs : ∀ i ∉ s, ∀ t, δ t ((ad E L z).charpoly.coeff i) = 0) :
    finrank E (LinearMap.range v) ≤ finrank E (LinearMap.range (ad E L z)) + s.card := by
  let T : Module.End E L := ad E L z
  let P := T.charpoly
  let c : Θ →ₗ[E] s → E := LinearMap.pi fun i =>
    { toFun := fun t => δ t (P.coeff i)
      map_add' := fun t t' => by simp
      map_smul' := fun a t => by simp }
  have hc (t : Θ) (ht : c t = 0) (i : ℕ) : δ t (P.coeff i) = 0 := by
    by_cases hi : i ∈ s
    · exact congrFun ht ⟨i, hi⟩
    · exact hs i hi t
  have hI (t : Θ) (ht : c t = 0) : v t ∈ LinearMap.range T := by
    obtain ⟨θ, hθ⟩ := exists_lie_eq_of_aeval_eq_zero (δ t) (n t) (hn t) T
      T.charpoly_monic.ne_zero (hc t ht) T.aeval_self_charpoly
    refine mem_range_ad fun w hw => ?_
    have h₂ : ad E L (v t) = θ * T - T * θ := by
      ext x
      have h₃ := hlie t z x
      rw [← hv] at h₃
      exact (eq_sub_of_add_eq h₃.symm).trans (hθ x)
    have h₃ : T * ad E L w = ad E L w * T := by
      have h₄ := (ad E L).map_lie z w
      rw [hw, map_zero, Ring.lie_def] at h₄
      exact (sub_eq_zero.1 h₄.symm)
    rw [killingForm_apply_apply, h₂, ← Module.End.mul_eq_comp, sub_mul, map_sub, mul_assoc, h₃,
      mul_assoc T, LinearMap.trace_mul_comm E T, mul_assoc, sub_self]
  obtain ⟨σ, hσ⟩ := c.rangeRestrict.exists_rightInverse_of_surjective c.range_rangeRestrict
  have hle : LinearMap.range v ≤ LinearMap.range T ⊔ LinearMap.range (v ∘ₗ σ) := by
    rintro _ ⟨t, rfl⟩
    refine Submodule.mem_sup.2 ⟨_, hI (t - σ (c.rangeRestrict t)) ?_, _, ⟨c.rangeRestrict t, rfl⟩,
      by simp⟩
    have h₂ := congrArg Subtype.val (LinearMap.congr_fun hσ (c.rangeRestrict t))
    rw [map_sub, sub_eq_zero]
    exact h₂.symm
  have h₂ := (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h₃ := LinearMap.finrank_range_le (v ∘ₗ σ)
  have h₄ := (Submodule.finrank_le (LinearMap.range c)).trans_eq
    (Module.finrank_fintype_fun_eq_card E)
  rw [Fintype.card_coe] at h₄
  change finrank E (LinearMap.range v) ≤ finrank E (LinearMap.range T) + s.card
  lia

/-- A family of derivations of a Lie algebra over a field moves an element `z` in a space whose
dimension is at most three halves of that of the brackets with `z`. -/
theorem finrank_range_le_add_half [CharZero E] {z : L} (v : Θ →ₗ[E] L) (hv : ∀ t, v t = n t z) :
    finrank E (LinearMap.range v) ≤ finrank E (LinearMap.range (ad E L z)) +
      finrank E (LinearMap.range (ad E L z)) / 2 := by
  let T : Module.End E L := ad E L z
  let P := T.charpoly
  have hdn := T.finrank_range_add_finrank_ker
  have h₀ {i : ℕ} (hi : i < finrank E (LinearMap.ker T)) : P.coeff i = 0 := by
    refine coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le ?_)
    rw [← T.finrank_maxGenEigenspace_zero_eq]
    exact Submodule.finrank_mono fun w hw => (T.mem_maxGenEigenspace 0 w).2 ⟨1, by simpa using hw⟩
  refine (finrank_range_le_add_card δ n hn hlie v hv ((Finset.range (finrank E
    (LinearMap.range T) / 2)).image fun k => finrank E L - 2 * (k + 1)) fun i hi t => ?_).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans_eq (Finset.card_range _)) _)
  change δ t (P.coeff i) = 0
  rcases lt_or_ge i (finrank E (LinearMap.ker T)) with hi' | hi'
  · rw [h₀ hi', map_zero]
  rcases Nat.even_or_odd (finrank E L + i) with hni | hni
  · rcases lt_trichotomy i (finrank E L) with h | h | h
    · refine absurd (Finset.mem_image.2 ⟨(finrank E L - i) / 2 - 1, Finset.mem_range.2 ?_, ?_⟩) hi
      · obtain ⟨k, hk⟩ := hni
        lia
      · obtain ⟨k, hk⟩ := hni
        lia
    · rw [h, ← T.charpoly_natDegree, T.charpoly_monic.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt, map_zero]
      rwa [T.charpoly_natDegree]
  · rw [coeff_charpoly_ad_eq_zero z hni, map_zero]

/-- A family of derivations of a Lie algebra over a field moves an element `z` in a space whose
dimension is less than twice that of the brackets with `z`. -/
theorem finrank_range_lt_two_mul [CharZero E] {z : L} (hz : z ≠ 0) (v : Θ →ₗ[E] L)
    (hv : ∀ t, v t = n t z) :
    finrank E (LinearMap.range v) < 2 * finrank E (LinearMap.range (ad E L z)) := by
  have h := finrank_range_le_add_half δ n hn hlie v hv
  have hd : 0 < finrank E (LinearMap.range (ad E L z)) := by
    rw [finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
    refine fun h => hz ?_
    have h₁ : z ∈ LieAlgebra.center E L := fun x => by
      rw [← lie_skew, neg_eq_zero]
      exact LinearMap.congr_fun (LinearMap.range_eq_bot.1 h) x
    simpa using h₁
  lia

end Derivations

end StatementNotions.SurfaceRelations
