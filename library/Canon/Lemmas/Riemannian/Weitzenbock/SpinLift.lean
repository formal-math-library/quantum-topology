/-
Lifts of rotations near the identity to Clifford endomorphisms.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.Clifford
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Lifting rotations

For Clifford generators `γ a` which are skew endomorphisms of an inner product space, the plane
rotation by `t` in the plane of `a` and `b` lifts to `cos (t/2) + sin (t/2) γ a γ b`.  Products of
these give, smoothly in an array `Θ`, an orthogonal matrix with derivative the skew part of `Θ`
at zero and an orthogonal endomorphism over it that commutes with whatever anticommutes with all
generators.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A rotation with a lift: `G γ a G⁻¹` is the `a`-th vector of the rotated frame. -/
structure IsLift (γ : ι → W →L[ℝ] W) (R : ι → ι → ℝ) (G Ginv : W →L[ℝ] W) : Prop where
  /-- The rotation is orthogonal. -/
  orth : ∀ a b, ∑ c, R a c * R b c = if a = b then 1 else 0
  /-- The lift is inverted on the left. -/
  inv_mul : Ginv * G = 1
  /-- The lift is inverted on the right. -/
  mul_inv : G * Ginv = 1
  /-- The lift is orthogonal. -/
  inner_map : ∀ u v, inner ℝ (G u) (G v) = inner ℝ u v
  /-- The lift covers the rotation. -/
  conj : ∀ a, G * γ a * Ginv = ∑ b, R a b • γ b

namespace IsLift

variable {γ : ι → W →L[ℝ] W}

/-- The identity lifts the identity. -/
theorem one (γ : ι → W →L[ℝ] W) : IsLift γ (fun a b => if a = b then 1 else 0) 1 1 where
  orth a b := by simp
  inv_mul := one_mul 1
  mul_inv := one_mul 1
  inner_map u v := rfl
  conj a := by simp [ite_smul]

/-- Lifts compose. -/
theorem mul {R₁ R₂ : ι → ι → ℝ} {G₁ G₂ I₁ I₂ : W →L[ℝ] W} (h₁ : IsLift γ R₁ G₁ I₁)
    (h₂ : IsLift γ R₂ G₂ I₂) :
    IsLift γ (fun a c => ∑ b, R₂ a b * R₁ b c) (G₁ * G₂) (I₂ * I₁) where
  orth a b := by
    calc ∑ c, (∑ p, R₂ a p * R₁ p c) * (∑ q, R₂ b q * R₁ q c)
        = ∑ p, ∑ q, (R₂ a p * R₂ b q) * ∑ c, R₁ p c * R₁ q c := by
          simp only [Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ = _ := by simp [h₁.orth, h₂.orth]
  inv_mul := by rw [mul_assoc, ← mul_assoc I₁, h₁.inv_mul, one_mul, h₂.inv_mul]
  mul_inv := by rw [mul_assoc, ← mul_assoc G₂, h₂.mul_inv, one_mul, h₁.mul_inv]
  inner_map u v := by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h₁.inner_map,
      h₂.inner_map]
  conj a := by
    rw [show G₁ * G₂ * γ a * (I₂ * I₁) = G₁ * (G₂ * γ a * I₂) * I₁ by noncomm_ring, h₂.conj]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h₁.conj,
      Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm

omit [Fintype ι] in
/-- The rotation by `t` in the plane of `a` and `b`. -/
theorem plane [Fintype ι] (hγ : IsClifford γ)
    (hskew : ∀ a u v, inner ℝ (γ a u) v = -inner ℝ u (γ a v)) {a b : ι} (hab : a ≠ b) (t : ℝ) :
    IsLift γ
      (fun k l => (if k = l then 1 else 0)
        + (Real.cos t - 1) * ((if k = a ∧ l = a then 1 else 0) + if k = b ∧ l = b then 1 else 0)
        + Real.sin t * ((if k = a ∧ l = b then 1 else 0) - if k = b ∧ l = a then 1 else 0))
      (Real.cos (t / 2) • (1 : W →L[ℝ] W) + Real.sin (t / 2) • (γ a * γ b))
      (Real.cos (t / 2) • (1 : W →L[ℝ] W) - Real.sin (t / 2) • (γ a * γ b)) := by
  set c := Real.cos (t / 2)
  set s := Real.sin (t / 2)
  set u := γ a * γ b
  have hcs : c * c + s * s = 1 := by
    rw [← sq, ← sq, add_comm]
    exact Real.sin_sq_add_cos_sq _
  have hsq : ∀ k, γ k * γ k = -(1 : W →L[ℝ] W) := by
    intro k
    have h := hγ k k
    rw [if_pos rfl, ← two_smul ℝ] at h
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) (h.trans ?_)
    simp
  have hanti : ∀ {k l}, k ≠ l → γ k * γ l = -(γ l * γ k) := by
    intro k l hkl
    have h := hγ k l
    rwa [if_neg hkl, zero_smul, add_eq_zero_iff_eq_neg] at h
  have hu : u * u = -1 := by
    calc γ a * γ b * (γ a * γ b) = γ a * (γ b * γ a) * γ b := by noncomm_ring
      _ = γ a * (-(γ a * γ b)) * γ b := by rw [hanti hab.symm]
      _ = -(γ a * γ a * (γ b * γ b)) := by noncomm_ring
      _ = -1 := by rw [hsq, hsq]; simp
  have e1 : (c • (1 : W →L[ℝ] W) - s • u) * (c • 1 + s • u) = 1 := by
    refine Eq.trans ?_ (one_smul ℝ (1 : W →L[ℝ] W))
    rw [← hcs]
    simp only [sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hu]
    module
  have e2 : (c • (1 : W →L[ℝ] W) + s • u) * (c • 1 - s • u) = 1 := by
    refine Eq.trans ?_ (one_smul ℝ (1 : W →L[ℝ] W))
    rw [← hcs]
    simp only [add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, hu]
    module
  set Rp : ι → ι → ℝ := fun k l => (if k = l then 1 else 0)
        + (Real.cos t - 1) * ((if k = a ∧ l = a then 1 else 0) + if k = b ∧ l = b then 1 else 0)
        + Real.sin t * ((if k = a ∧ l = b then 1 else 0) - if k = b ∧ l = a then 1 else 0) with hR
  have hrow : ∀ k, Rp k =
      if k = a then fun j => Real.cos t * (if a = j then 1 else 0) + Real.sin t * if b = j then 1 else 0
      else if k = b then fun j =>
        Real.cos t * (if b = j then 1 else 0) - Real.sin t * if a = j then 1 else 0
      else fun j => if k = j then 1 else 0 := by
    intro k
    funext j
    have hab' := Ne.symm hab
    by_cases hka : k = a
    · by_cases hja : j = a
      · simp [Rp, hka, hja, hab, hab']
      · by_cases hjb : j = b
        · simp [Rp, hka, hjb, hab, hab']
        · simp [Rp, hka, hja, hjb, hab, Ne.symm hja, Ne.symm hjb]
    by_cases hkb : k = b
    · by_cases hja : j = a
      · simp [Rp, hkb, hja, hab, hab']
      · by_cases hjb : j = b
        · simp [Rp, hkb, hjb, hab, hab']
        · simp [Rp, hkb, hja, hjb, hab', Ne.symm hja, Ne.symm hjb]
    simp [Rp, hka, hkb]
  refine
    { orth := fun k l => ?_
      inv_mul := e1
      mul_inv := e2
      inner_map := fun v w => ?_
      conj := fun k => ?_ }
  · have hp : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
      rw [← sq, ← sq]
      exact Real.cos_sq_add_sin_sq t
    have hab' := Ne.symm hab
    simp only [hrow]
    by_cases hka : k = a <;> by_cases hla : l = a <;> by_cases hkb : k = b <;>
      by_cases hlb : l = b
    all_goals first
      | exact absurd (hka.symm.trans hkb) hab
      | exact absurd (hla.symm.trans hlb) hab
      | simp [hka, hla, hkb, hlb, hab, hab', mul_add, mul_sub,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, hp, Ne.symm, mul_comm]
  · have hu' : ∀ v w, inner ℝ (u v) w = -inner ℝ v (u w) := by
      intro v w
      show inner ℝ (γ a (γ b v)) w = -inner ℝ v (γ a (γ b w))
      rw [hskew, hskew, neg_neg, show γ b (γ a w) = -(γ a (γ b w)) from
        congrArg (fun L : W →L[ℝ] W => L w) (hanti hab.symm), inner_neg_right]
    have huu : inner ℝ (u v) (u w) = inner ℝ v w := by
      rw [hu', show u (u w) = -w from congrArg (fun L : W →L[ℝ] W => L w) hu, inner_neg_right,
        neg_neg]
    simp only [add_apply, smul_apply, show ∀ x, (1 : W →L[ℝ] W) x = x from fun _ => rfl, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, huu, hu']
    linear_combination (inner ℝ v w) * hcs
  · have hc2 : Real.cos t = c * c - s * s := by
      rw [show t = 2 * (t / 2) by ring, Real.cos_two_mul', sq, sq]
    have hs2 : Real.sin t = 2 * (s * c) := by
      rw [show t = 2 * (t / 2) by ring, Real.sin_two_mul, mul_assoc]
    simp only [hrow]
    by_cases hka : k = a
    · subst hka
      simp only [if_true, add_smul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
      rw [hc2, hs2]
      have hk : u * γ k = γ b := by
        show γ k * γ b * γ k = γ b
        calc γ k * γ b * γ k = γ k * (γ b * γ k) := mul_assoc _ _ _
          _ = -(γ k * γ k * γ b) := by rw [hanti (Ne.symm hab)]; noncomm_ring
          _ = γ b := by rw [hsq]; simp
      have hk' : γ k * u = -γ b := by
        show γ k * (γ k * γ b) = _
        rw [← mul_assoc, hsq]; simp
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hk, hk',
        smul_smul, smul_add]
      rw [show γ b * u = γ k by
        show γ b * (γ k * γ b) = _
        rw [← mul_assoc, hanti (Ne.symm hab), neg_mul, mul_assoc, hsq]; simp]
      module
    by_cases hkb : k = b
    · subst hkb
      simp only [hka, if_true, if_false, sub_smul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ]
      rw [hc2, hs2]
      have hk : u * γ k = -γ a := by
        show γ a * γ k * γ k = _
        rw [mul_assoc, hsq]; simp
      have hk' : γ k * u = γ a := by
        show γ k * (γ a * γ k) = _
        rw [← mul_assoc, hanti (Ne.symm hab), neg_mul, mul_assoc, hsq]; simp
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hk, hk',
        smul_smul, smul_add, neg_mul]
      rw [show γ a * u = -γ k by
        show γ a * (γ a * γ k) = _
        rw [← mul_assoc, hsq]; simp]
      module
    have hcom : u * γ k = γ k * u := by
      show γ a * γ b * γ k = γ k * (γ a * γ b)
      rw [mul_assoc, hanti (Ne.symm hkb), mul_neg, ← mul_assoc, hanti (Ne.symm hka), neg_mul,
        neg_neg, mul_assoc]
    have hG : (c • (1 : W →L[ℝ] W) + s • u) * γ k = γ k * (c • 1 + s • u) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcom]
    rw [hG, mul_assoc, e2, mul_one]
    simp [hka, hkb, ite_smul]

/-- Rotations near the identity lift, smoothly in the array of their angles. -/
theorem exists_smooth_lift (hγ : IsClifford γ)
    (hskew : ∀ a u v, inner ℝ (γ a u) v = -inner ℝ u (γ a v)) :
    ∃ (R : (ι → ι → ℝ) → ι → ι → ℝ) (G Ginv : (ι → ι → ℝ) → W →L[ℝ] W),
      ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ Ginv ∧
      (∀ Θ, IsLift γ (R Θ) (G Θ) (Ginv Θ)) ∧
      (R 0 = fun a b => if a = b then 1 else 0) ∧ G 0 = 1 ∧
      (∀ Θ a b, fderiv ℝ R 0 Θ a b = (Θ a b - Θ b a) / 2) ∧
      ∀ ε : W →L[ℝ] W, (∀ a, ε * γ a = -(γ a * ε)) → ∀ Θ, Commute ε (G Θ) := by
  have hπ : ∀ a b : ι, ContDiff ℝ ∞ fun Θ : (ι → ι → ℝ) => Θ a b := fun a b =>
    (contDiff_apply ℝ ℝ b).comp (contDiff_apply ℝ (ι → ℝ) a)
  have key : ∀ l : List (ι × ι), (∀ p ∈ l, p.1 ≠ p.2) →
      ∃ (R : (ι → ι → ℝ) → (ι → ι → ℝ)) (G Ginv : (ι → ι → ℝ) → W →L[ℝ] W),
        ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ Ginv ∧
        (∀ Θ, IsLift γ (R Θ) (G Θ) (Ginv Θ)) ∧
        (R 0 = fun a b => if a = b then 1 else 0) ∧ G 0 = 1 ∧
        (∀ Θ k m, fderiv ℝ R 0 Θ k m = (l.map fun p =>
          (Θ p.1 p.2 / 2) * ((if k = p.1 ∧ m = p.2 then 1 else 0) -
            if k = p.2 ∧ m = p.1 then 1 else 0)).sum) ∧
        ∀ ε : W →L[ℝ] W, (∀ a, ε * γ a = -(γ a * ε)) → ∀ Θ, Commute ε (G Θ) := by
    intro l
    induction l with
    | nil =>
      exact fun _ => ⟨fun _ a b => if a = b then 1 else 0, fun _ => 1, fun _ => 1,
        contDiff_const, contDiff_const, contDiff_const, fun _ => one γ, rfl, rfl, fun Θ k m => by simp,
        fun ε _ _ => Commute.one_right ε⟩
    | cons p l ih =>
      intro hl
      obtain ⟨R, G, Ginv, hR, hG, hI, hlift, hR0, hG0, hdR, hev⟩ :=
        ih fun q hq => hl q (List.mem_cons_of_mem p hq)
      set τ : (ι → ι → ℝ) → ℝ := fun Θ => Θ p.1 p.2 / 2
      have hτ : ContDiff ℝ ∞ τ := (hπ p.1 p.2).div_const 2
      set P : (ι → ι → ℝ) → (ι → ι → ℝ) := fun Θ k m => (if k = m then 1 else 0)
        + (Real.cos (τ Θ) - 1) *
          ((if k = p.1 ∧ m = p.1 then 1 else 0) + if k = p.2 ∧ m = p.2 then 1 else 0)
        + Real.sin (τ Θ) *
          ((if k = p.1 ∧ m = p.2 then 1 else 0) - if k = p.2 ∧ m = p.1 then 1 else 0) with hP
      have hPs : ∀ k m, ContDiff ℝ ∞ fun Θ => P Θ k m := fun k m =>
        (contDiff_const.add ((hτ.cos.sub contDiff_const).mul contDiff_const)).add
          (hτ.sin.mul contDiff_const)
      refine ⟨fun Θ k m => ∑ j, R Θ k j * P Θ j m, fun Θ => (Real.cos (τ Θ / 2) • (1 : W →L[ℝ] W)
          + Real.sin (τ Θ / 2) • (γ p.1 * γ p.2)) * G Θ,
        fun Θ => Ginv Θ * (Real.cos (τ Θ / 2) • (1 : W →L[ℝ] W)
          - Real.sin (τ Θ / 2) • (γ p.1 * γ p.2)), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun ε hε Θ => Commute.mul_right (Commute.add_right
          (Commute.smul_right (Commute.one_right ε) _) (Commute.smul_right ?_ _)) (hev ε hε Θ)⟩
      · exact contDiff_pi.2 fun k => contDiff_pi.2 fun m => ContDiff.sum fun j _ =>
          ((hπ k j).comp hR).mul (hPs j m)
      · exact (((hτ.div_const 2).cos.smul contDiff_const).add
          ((hτ.div_const 2).sin.smul contDiff_const)).mul hG
      · exact hI.mul (((hτ.div_const 2).cos.smul contDiff_const).sub
          ((hτ.div_const 2).sin.smul contDiff_const))
      · exact fun Θ => (plane hγ hskew (hl p (List.mem_cons_self ..)) (τ Θ)).mul (hlift Θ)
      · funext k m
        simp [hR0, P, τ]
      · simp [hG0, τ]
      · intro Θ k m
        have hτ0 : τ 0 = 0 := by simp [τ]
        have hR' : ∀ j, HasFDerivAt (fun Θ => R Θ k j)
            ((ContinuousLinearMap.proj j).comp
              ((ContinuousLinearMap.proj k).comp (fderiv ℝ R 0))) (0 : (ι → ι → ℝ)) := fun j =>
          hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 (hR.differentiable (by simp) 0).hasFDerivAt k) j
        have hτ' : HasFDerivAt τ ((2⁻¹ : ℝ) • (ContinuousLinearMap.proj (R := ℝ) p.2).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) p.1)) (0 : (ι → ι → ℝ)) := by
          refine HasFDerivAt.congr_of_eventuallyEq (ContinuousLinearMap.hasFDerivAt _) ?_
          exact Filter.Eventually.of_forall fun Θ => by simp [τ, div_eq_inv_mul]
        have hP' : ∀ j, HasFDerivAt (fun Θ => P Θ j m)
            (((if j = p.1 ∧ m = p.2 then (1 : ℝ) else 0) - if j = p.2 ∧ m = p.1 then 1 else 0) •
              ((2⁻¹ : ℝ) • (ContinuousLinearMap.proj (R := ℝ) p.2).comp
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) p.1))) (0 : (ι → ι → ℝ)) := by
          intro j
          refine (((hτ'.cos.sub_const 1).mul_const ((if j = p.1 ∧ m = p.1 then (1 : ℝ) else 0)
            + if j = p.2 ∧ m = p.2 then 1 else 0)).const_add (if j = m then (1 : ℝ) else 0) |>.add
              (hτ'.sin.mul_const ((if j = p.1 ∧ m = p.2 then (1 : ℝ) else 0)
                - if j = p.2 ∧ m = p.1 then 1 else 0))).congr_fderiv ?_
          simp [hτ0]
        have hmain := (hasFDerivAt_pi'' (Φ' := fderiv ℝ (fun Θ k m => ∑ j, R Θ k j * P Θ j m) 0)
          fun _ => hasFDerivAt_pi'.1 (DifferentiableAt.hasFDerivAt ((contDiff_pi.2 fun k =>
            contDiff_pi.2 fun m => ContDiff.sum fun j _ =>
              ((hπ k j).comp hR).mul (hPs j m)).differentiable (by simp) 0)) _)
        have h1 : HasFDerivAt (fun Θ => ∑ j, R Θ k j * P Θ j m)
            ((ContinuousLinearMap.proj m).comp ((ContinuousLinearMap.proj k).comp
              (fderiv ℝ (fun Θ k m => ∑ j, R Θ k j * P Θ j m) 0))) (0 : (ι → ι → ℝ)) :=
          hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hmain k) m
        have h2 := HasFDerivAt.fun_sum (u := univ) fun j _ => (hR' j).mul (hP' j)
        have e := congrArg (fun L : (ι → ι → ℝ) →L[ℝ] ℝ => L Θ) (h1.unique h2)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          _root_.sum_apply, add_apply, smul_apply, smul_eq_mul] at e
        rw [e, List.map_cons, List.sum_cons, ← hdR]
        simp [hR0, P, hτ0, Finset.sum_add_distrib]
        ring
      · change ε * (γ p.1 * γ p.2) = γ p.1 * γ p.2 * ε
        rw [← mul_assoc, hε, neg_mul, mul_assoc, hε, mul_neg, neg_neg, mul_assoc]
  obtain ⟨R, G, Ginv, hR, hG, hI, hlift, hR0, hG0, hdR, hev⟩ :=
    key ((univ.filter fun p : ι × ι => p.1 ≠ p.2).toList) fun p hp => by simpa using hp
  refine ⟨R, G, Ginv, hR, hG, hI, hlift, hR0, hG0, fun Θ a b => ?_, hev⟩
  rw [hdR, Finset.sum_map_toList, Finset.sum_filter_of_ne, Fintype.sum_prod_type]
  · simp [ite_and, Finset.sum_sub_distrib, mul_sub]
    ring
  · rintro ⟨x, y⟩ - hne (h : x = y)
    subst h
    simp at hne

end IsLift

end Weitzenbock

end Riemannian
