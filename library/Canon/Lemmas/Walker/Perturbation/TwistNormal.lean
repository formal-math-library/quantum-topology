/-
Effect of a twist along a separating curve of genus one on normal vectors.
-/
import Canon.Lemmas.Walker.Perturbation.Twist
import Canon.Lemmas.Walker.Perturbation.Velocity
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Twists and normal vectors

Let `χ` be a character of the group `Γ` of a closed surface with standard generators `a`, `b`, and
let `c = ⁅a i, b i⁆`.  The twist at time `t` along `c` adds to every normal vector `z` at the
abelian representation of `χ` the multiple `t * z c` of one crossed homomorphism, the velocity of
the conjugation of the handle `i`.

## Main results

* `ComparisonTheorems.Walker.exists_isHandleDirection`: this crossed homomorphism exists.
* `ComparisonTheorems.Walker.normalVectors_image_handleTwist`: the normal vectors of a twisted set.
-/

open Matrix SU2Rep WittenVolume
open scoped ContDiff ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

/-- The element `twistPower s (C t)` of a one-parameter subgroup has the velocity `s • Y` if `C` is
a curve through `1` with the velocity `Y`. -/
theorem hasDerivAt_twistPower {C : ℝ → specialUnitaryGroup (Fin 2) ℂ}
    {Y : Matrix (Fin 2) (Fin 2) ℂ} (h0 : C 0 = 1)
    (hC : ∀ i j, HasDerivAt (fun t => (C t).1 i j) (Y i j) 0) (s : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => (twistPower s (C t)).1 i j) ((s • Y) i j) 0 := by
  let := Matrix.linftyOpNormedRing (n := Fin 2) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin 2) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := Fin 2) (α := ℂ)
  have hs : ∀ i j, HasDerivAt (fun t => (star (C t).1) i j) ((star Y) i j) 0 := fun i j =>
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hC j i) :)
  have hY := star_eq_neg_of_hasDerivAt h0 hC
  have hM : HasDerivAt (fun t => (s / 2 : ℝ) • ((C t).1 - star (C t).1)) (s • Y) 0 := by
    have h1 : HasDerivAt (fun t => ∑ i, ∑ j, ((s / 2 : ℝ) • ((C t).1 i j - (star (C t).1) i j)) •
        single i j (1 : ℂ))
        (∑ i, ∑ j, ((s / 2 : ℝ) • (Y i j - star Y i j)) • single i j (1 : ℂ)) 0 :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        (((hC i j).fun_sub (hs i j)).fun_const_smul _).smul_const _
    have h2 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, ∑ i, ∑ j, ((s / 2 : ℝ) • (A i j - star A i j)) •
        single i j (1 : ℂ) = (s / 2 : ℝ) • (A - star A) := fun A => by
      conv_rhs => rw [Matrix.matrix_eq_sum_single ((s / 2 : ℝ) • (A - star A))]
      simp [Matrix.smul_single]
    rw [funext fun t => h2 (C t).1, h2, hY, sub_neg_eq_add, ← two_smul ℝ, smul_smul,
      div_mul_cancel₀ s two_ne_zero] at h1
    exact h1
  have h3 : HasDerivAt (fun t => (twistPower s (C t)).1) (s • Y) 0 :=
    (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasFDerivAt_exp_zero (𝕂 := ℝ)) hM (by simp [h0]) :)
  exact (LinearMap.toContinuousLinearMap
    ({ toFun := fun N => N i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-- The crossed homomorphism `e` is the velocity of the conjugation of the handle `i`: it is
`1 - χ²` on the two generators of this handle and `0` on the others. -/
def IsHandleDirection (a b : Fin g → Γ) (i : Fin g) (χ : Γ →* Circle) (e : Γ → ℂ) : Prop :=
  IsCrossed χ e ∧ ∀ p : Fin g × Fin 2,
    e (standardTuple a b p) = if p.1 = i then 1 - (χ (standardTuple a b p) : ℂ) ^ 2 else 0

/-- The velocity of the conjugation of a handle exists. -/
theorem exists_isHandleDirection (hab : IsStandardGenerators a b) (i : Fin g) (χ : Γ →* Circle) :
    ∃ e, IsHandleDirection a b i χ e := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Circle →* MulAut (Multiplicative ℂ),
      ∀ u z, (φ u z).toAdd = (u : ℂ) ^ 2 * z.toAdd :=
    ⟨(MulAutMultiplicative ℂ).symm.toMonoidHom.comp
      ((DistribMulAction.toAddAut Circle ℂ).comp (powMonoidHom 2)), fun _ _ => rfl⟩
  let ψ : Γ →* Multiplicative ℂ ⋊[φ] Circle := SemidirectProduct.inr.comp χ
  have hc : handle (ψ ∘ standardTuple a b) i = 1 := by
    rw [← map_handle]
    refine (congrArg SemidirectProduct.inr (?_ : χ _ = 1)).trans (map_one _)
    simp [handle]
  obtain ⟨Ψ, hΨ⟩ := hab.exists_hom_of_relator (x := handleMove i
    (SemidirectProduct.inl (Multiplicative.ofAdd 1)) (ψ ∘ standardTuple a b)) (by
      rw [relator_handleMove (by rw [hc]; exact Commute.one_right _)]
      exact hab.relator_comp_eq_one ψ)
  have hr : SemidirectProduct.rightHom.comp Ψ = χ := hab.hom_ext_tuple (by
    rw [MonoidHom.coe_comp, Function.comp_assoc, hΨ]
    funext p
    by_cases hp : p.1 = i <;> simp [handleMove, hp, ψ])
  refine ⟨fun γ => (Ψ γ).left.toAdd, fun γ δ => ?_, fun p => ?_⟩
  · have h1 : (Ψ γ).right = χ γ := DFunLike.congr_fun hr γ
    simp [h1, hφ]
  · have h1 : Ψ (standardTuple a b p) = _ := congrFun hΨ p
    by_cases hp : p.1 = i
    · simp [h1, handleMove, hp, ψ, hφ, sub_eq_add_neg]
    · simp [h1, handleMove, hp, ψ]

/-- An abelian representation is reducible. -/
theorem not_isIrreducible_abelianRep (χ : Γ →* Circle) : ¬IsIrreducible (abelianRep χ) := by
  intro h
  obtain ⟨γ, δ, hγδ⟩ := (forall_invariant_iff_exists_not_commute _).1 h
  refine hγδ ?_
  rw [← _root_.map_mul, ← _root_.map_mul]
  exact congrArg Gauge.torusSU2 (by rw [_root_.map_mul, _root_.map_mul, mul_comm])

/-- The abelian representations are trivial on the commutator of a handle. -/
theorem abelianRep_handle (χ : Γ →* Circle) (x : Fin g × Fin 2 → Γ) (i : Fin g) :
    abelianRep χ (handle x i) = 1 := by
  refine (congrArg Gauge.torusSU2 (?_ : χ _ = 1)).trans (map_one _)
  simp [handle]

/-- **Effect of a twist on velocities.**  The twist at time `s` along `⁅a i, b i⁆` adds to the upper
right entry of a velocity at an abelian representation a multiple of the direction of the handle. -/
theorem exists_hasVelocity_handleTwist (hab : IsStandardGenerators a b) (i : Fin g) (s : ℝ)
    {χ : Γ →* Circle} {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {X : Γ → Matrix (Fin 2) (Fin 2) ℂ} (h : HasVelocity ρ X) (h0 : ρ 0 = abelianRep χ) {e : Γ → ℂ}
    (he : IsHandleDirection a b i χ e) :
    ∃ Y, HasVelocity (fun t => handleTwist hab i s (ρ t)) Y ∧
      ∀ γ, Y γ 0 1 = X γ 0 1 + s * X (handle (standardTuple a b) i) 0 1 * e γ := by
  obtain ⟨Y, hY⟩ := (isSmoothFamily_handleTwist hab i).exists_hasVelocity h s
  have h0' : handleTwist hab i s (ρ 0) = abelianRep χ := by
    rw [h0, handleTwist_of_not_isIrreducible hab i s (not_isIrreducible_abelianRep χ)]
  refine ⟨Y, hY, congrFun (IsCrossed.ext_of_surjective (surjective_lift_standardTuple hab)
    (hY.isCrossed h0') (w := fun γ => X γ 0 1 + s * X (handle (standardTuple a b) i) 0 1 * e γ)
    (fun γ δ => ?_) fun p => ?_)⟩
  · show X (γ * δ) 0 1 + s * _ * e (γ * δ) = (X γ 0 1 + s * _ * e γ) + _ * (X δ 0 1 + s * _ * e δ)
    linear_combination h.isCrossed h0 γ δ + s * X (handle (standardTuple a b) i) 0 1 * he.1 γ δ
  · set x := standardTuple a b p with hx
    set c := handle (standardTuple a b) i with hc
    have hC0 : ρ 0 c = 1 := by rw [h0, hc, abelianRep_handle]
    have hCd : ∀ j k, HasDerivAt (fun t => (ρ t c).1 j k) (X c j k) 0 := fun j k => by
      simpa [hC0] using h.hasDerivAt c j k
    have hT : ∀ t, handleTwist hab i s (ρ t) x =
        if p.1 = i then twistPower s (ρ t c) * ρ t x * twistPower (-s) (ρ t c) else ρ t x := by
      intro t
      have h1 := congrFun (handleTwist_comp hab i s (ρ t)) p
      have h2 : (twistPower s (ρ t c))⁻¹ = twistPower (-s) (ρ t c) :=
        inv_eq_of_mul_eq_one_left (by rw [← twistPower_add, neg_add_cancel, twistPower_zero])
      rw [← h2, hc, map_handle]
      exact h1
    rw [he.2 p]
    by_cases hp : p.1 = i
    · simp only [hp, if_true] at hT ⊢
      have h1 := hasDerivAt_entries_mul (hasDerivAt_entries_mul (hasDerivAt_entries_mul
        (hasDerivAt_twistPower hC0 hCd s) (h.hasDerivAt x)) (hasDerivAt_twistPower hC0 hCd (-s)))
        (B := fun _ => (abelianRep χ x)⁻¹.1) (B' := 0) (fun i j => hasDerivAt_const _ _) 0 1
      have h2 := hY x 0 1
      simp only [h0', hT] at h2
      have h3 : (abelianRep χ x).1 * (abelianRep χ x)⁻¹.1 = 1 :=
        congrArg Subtype.val (mul_inv_cancel (abelianRep χ x))
      have h4 := h2.unique h1
      rw [hC0, twistPower_one, twistPower_one, h0] at h4
      simp only [OneMemClass.coe_one, one_mul, mul_one, mul_zero, add_zero,
        neg_smul, mul_neg, mul_smul_comm, smul_mul_assoc, add_mul, neg_mul, mul_assoc, h3] at h4
      rw [← mul_assoc (abelianRep χ x).1, Matrix.add_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.smul_apply, abelianRep_mul_mul_inv_apply, Complex.real_smul,
        Complex.real_smul] at h4
      rw [h4]
      ring
    · simp only [hp, if_false, mul_zero, add_zero] at hT ⊢
      have h1 := h x 0 1
      have h2 := hY x 0 1
      simp only [hT] at h2
      exact h2.unique h1

/-- The direction of a handle vanishes on the curve that cuts it off. -/
theorem IsHandleDirection.apply_handle {i : Fin g} {χ : Γ →* Circle} {e : Γ → ℂ}
    (he : IsHandleDirection a b i χ e) : e (handle (standardTuple a b) i) = 0 := by
  have h0 := he.2 (i, 0)
  have h1 := he.2 (i, 1)
  rw [if_pos rfl] at h0 h1
  rw [handle, he.1.apply_commutator, h0, h1]
  ring

/-- **Normal vectors of a twisted set.**  At the abelian representation of `χ` the twist at time `s`
along `⁅a i, b i⁆` adds to every normal vector `z` the multiple `s * z ⁅a i, b i⁆` of the direction
`e` of the handle `i`. -/
theorem normalVectors_image_handleTwist (hab : IsStandardGenerators a b) (i : Fin g) (s : ℝ)
    {χ : Γ →* Circle} {e : Γ → ℂ} (he : IsHandleDirection a b i χ e)
    (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    normalVectors (handleTwist hab i s '' Q) χ =
      (fun z γ => z γ + s * z (handle (standardTuple a b) i) * e γ) '' normalVectors Q χ := by
  have key : ∀ (s : ℝ) (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)), ∀ z ∈ normalVectors Q χ,
      (fun γ => z γ + s * z (handle (standardTuple a b) i) * e γ) ∈
        normalVectors (handleTwist hab i s '' Q) χ := by
    rintro s Q z ⟨ρ, X, hρ, h0, hX, hz⟩
    obtain ⟨Y, hY, hYX⟩ := exists_hasVelocity_handleTwist hab i s hX h0 he
    refine ⟨_, Y, fun t => ⟨ρ t, hρ t, rfl⟩, ?_, hY, fun γ => ?_⟩
    · rw [h0, handleTwist_of_not_isIrreducible hab i s (not_isIrreducible_abelianRep χ)]
    · simp only [hYX, hz]
  refine Set.Subset.antisymm (fun z hz => ?_) (Set.image_subset_iff.2 fun z hz => key s Q z hz)
  have h1 := key (-s) _ z hz
  rw [Set.image_image] at h1
  have h2 : ∀ ρ, handleTwist hab i (-s) (handleTwist hab i s ρ) = ρ :=
    (handleTwist hab i s).left_inv
  simp only [h2, Set.image_id'] at h1
  refine ⟨_, h1, funext fun γ => ?_⟩
  simp only [he.apply_handle]
  push_cast
  ring

end ComparisonTheorems.Walker
