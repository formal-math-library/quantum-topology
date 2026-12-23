/-
Composites of twists move the normal vectors by transvections.
-/
import Canon.Lemmas.Walker.Perturbation.Clean

/-!
# Composites of twists and transvections

A twist along a curve that cuts off a handle moves the normal vectors of a set of representations by
a transvection.  So does the change of the time of one of finitely many successive twists.

## Main result

* `ComparisonTheorems.Walker.exists_normalVectors_twistProd_update`
-/

open Matrix SU2Rep

noncomputable section

namespace ComparisonTheorems.Walker

variable {Γ : Type*} [Group Γ] {g m : ℕ} {a b : Fin g → Γ} {χ : Γ →* Circle}

/-- Multiples of a crossed homomorphism are crossed homomorphisms. -/
theorem IsCrossed.smul {z : Γ → ℂ} (hz : IsCrossed χ z) (c : ℂ) : IsCrossed χ (c • z) :=
  fun γ δ => by
    simp only [Pi.smul_apply, smul_eq_mul, hz γ δ]
    ring

/-- Sums of crossed homomorphisms are crossed homomorphisms. -/
theorem IsCrossed.add {z w : Γ → ℂ} (hz : IsCrossed χ z) (hw : IsCrossed χ w) :
    IsCrossed χ (z + w) := fun γ δ => by
  simp only [Pi.add_apply, hz γ δ, hw γ δ]
  ring

/-- The velocity of conjugation is a crossed homomorphism. -/
theorem isCrossed_sq_sub_one (χ : Γ →* Circle) : IsCrossed χ fun γ => (χ γ : ℂ) ^ 2 - 1 :=
  fun γ δ => by
    simp only [map_mul, Circle.coe_mul]
    ring

/-- The transvection at the time `r` in the direction `e`, for the hermitian form of `a`, `b`. -/
def twistMap (a b : Fin g → Γ) (χ : Γ →* Circle) (e : Γ → ℂ) (r : ℝ) (z : Γ → ℂ) : Γ → ℂ :=
  z + (Complex.I * r * hermitianForm a b χ z e) • e

/-- Transvections are linear. -/
theorem twistMap_add_smul (e : Γ → ℂ) (r : ℝ) (z w : Γ → ℂ) (c : ℂ) :
    twistMap a b χ e r (z + c • w) = twistMap a b χ e r z + c • twistMap a b χ e r w := by
  have h : hermitianForm a b χ (z + c • w) e =
      hermitianForm a b χ z e + c * hermitianForm a b χ w e := by
    change hermitianMap a b χ e (z + c • w) = _
    rw [map_add, map_smul]
    rfl
  rw [twistMap, twistMap, twistMap, h]
  module

/-- The direction of a transvection for the hermitian form of `a`, `b`: a crossed homomorphism that
is orthogonal to itself and to the velocities of conjugation. -/
structure IsTwistDirection (a b : Fin g → Γ) (χ : Γ →* Circle) (e : Γ → ℂ) : Prop where
  /-- It is a crossed homomorphism. -/
  isCrossed : IsCrossed χ e
  /-- It is orthogonal to itself. -/
  self : hermitianForm a b χ e e = 0
  /-- It is orthogonal to the velocities of conjugation. -/
  coboundary : hermitianForm a b χ (fun γ => (χ γ : ℂ) ^ 2 - 1) e = 0

/-- One twist moves the normal vectors by a transvection. -/
theorem HandleCurve.exists_isTwistDirection (T : HandleCurve Γ g)
    (hT : ∀ z w, IsCrossed χ z → IsCrossed χ w →
      hermitianForm T.a T.b χ z w = hermitianForm a b χ z w) :
    ∃ e, IsTwistDirection a b χ e ∧ ∀ (r : ℝ) (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)),
      normalVectors (T.twist r '' Q) χ = twistMap a b χ e r '' normalVectors Q χ := by
  obtain ⟨e, he⟩ := exists_isHandleDirection T.isStandardGenerators T.i χ
  have h1 : ∀ z, IsCrossed χ z → hermitianForm a b χ z e = -Complex.I * z T.curve := fun z hz =>
    (hT z e hz he.1).symm.trans (hermitianForm_handleDirection he hz)
  refine ⟨e, ⟨he.1, ?_, ?_⟩, fun r Q => (T.normalVectors_image_twist he r Q).trans
    (Set.image_congr fun z hz => ?_)⟩
  · rw [h1 e he.1]
    exact mul_eq_zero_of_right _ he.apply_handle
  · rw [h1 _ (isCrossed_sq_sub_one χ), ← one_mul ((χ T.curve : ℂ) ^ 2 - 1), T.coboundary_curve,
      mul_zero]
  · rw [twistMap, h1 z (isCrossed_of_mem_normalVectors hz), LinearMap.transvection.apply,
      LinearMap.proj_apply, smul_smul]
    congr 2
    linear_combination (z T.curve * r) * Complex.I_mul_I

/-- A transvection keeps the hermitian form. -/
theorem IsTwistDirection.hermitianForm_twistMap {e : Γ → ℂ} (he : IsTwistDirection a b χ e) (r : ℝ)
    (z w : Γ → ℂ) : hermitianForm a b χ (twistMap a b χ e r z) (twistMap a b χ e r w) =
      hermitianForm a b χ z w := by
  have h0 : hermitianMap a b χ e e = 0 := he.self
  change hermitianMap a b χ (w + (Complex.I * r * hermitianMap a b χ e w) • e)
    (z + (Complex.I * r * hermitianMap a b χ e z) • e) = hermitianMap a b χ w z
  simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply, h0,
    smul_eq_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have h1 : (starRingEnd ℂ) (hermitianMap a b χ e w) = hermitianMap a b χ w e :=
    hermitianForm_conj a b χ w e
  rw [h1]
  ring

/-- **The change of one time** in a composite of twists moves the normal vectors by a
transvection. -/
theorem exists_normalVectors_twistProd_update {T : Fin m → HandleCurve Γ g}
    (hT : ∀ j z w, IsCrossed χ z → IsCrossed χ w →
      hermitianForm (T j).a (T j).b χ z w = hermitianForm a b χ z w) (s : Fin m → ℝ) (i : Fin m) :
    ∃ e, IsTwistDirection a b χ e ∧ ∀ (r : ℝ) (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)),
      normalVectors (twistProd T (Function.update s i r) '' Q) χ =
        twistMap a b χ e r '' normalVectors (twistProd T (Function.update s i 0) '' Q) χ := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    obtain ⟨e₀, he₀, h₀⟩ := (T 0).exists_isTwistDirection (hT 0)
    simp only [image_twistProd_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨e₀, he₀, fun r Q => ?_⟩
      have h1 : ∀ r, Function.update s 0 r ∘ Fin.succ = s ∘ Fin.succ := fun r =>
        funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
      rw [h1, h1, Function.update_self, Function.update_self, h₀ r, HandleCurve.twist_zero,
        Equiv.Perm.coe_one, Set.image_id]
    · obtain ⟨e, he, h⟩ := ih (T := T ∘ Fin.succ) (fun j => hT j.succ) (s ∘ Fin.succ) j
      have hc : twistMap a b χ e₀ (s 0) (fun γ => (χ γ : ℂ) ^ 2 - 1) =
          fun γ => (χ γ : ℂ) ^ 2 - 1 := by
        rw [twistMap, he₀.coboundary, mul_zero, zero_smul, add_zero]
      refine ⟨twistMap a b χ e₀ (s 0) e, ⟨he.isCrossed.add (he₀.isCrossed.smul _), ?_, ?_⟩,
        fun r Q => ?_⟩
      · rw [he₀.hermitianForm_twistMap, he.self]
      · rw [← hc, he₀.hermitianForm_twistMap, he.coboundary]
      · have h5 : ∀ r, Function.update s j.succ r ∘ Fin.succ = Function.update (s ∘ Fin.succ) j r :=
          fun r => funext fun k => by
            by_cases hk : k = j
            · simp [hk]
            · simp [hk]
        rw [h5, h5, Function.update_of_ne (Fin.succ_ne_zero j).symm,
          Function.update_of_ne (Fin.succ_ne_zero j).symm, h₀, h₀, h r, Set.image_image,
          Set.image_image]
        refine Set.image_congr fun z _ => ?_
        rw [twistMap.eq_1 a b χ e r z, twistMap_add_smul,
          twistMap.eq_1 a b χ (twistMap a b χ _ _ e), he₀.hermitianForm_twistMap]

end ComparisonTheorems.Walker

end
