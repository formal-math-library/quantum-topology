import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# Alternatization of wedge products of derivatives

* `Manifold.WedgeAlgebra.norm_wedgeAt_le`: the wedge product is bounded by a multiple of the
  product of the norms.
* `Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt`: the wedge product is a continuous
  bilinear map.
* `Manifold.WedgeAlgebra.alternatizeUncurryFin_eq_altSum`: the alternatization of the first
  argument of an alternatization is an alternatization.
* `Manifold.WedgeAlgebra.alternatizeUncurryFin_wedgeAt_left`: the wedge of a derivative with a
  form, alternatized, is the wedge of the alternatization.
* `Manifold.WedgeAlgebra.alternatizeUncurryFin_wedgeAt_right`: the wedge of a form with a
  derivative, alternatized, is the wedge with the alternatization, with the sign of the degree of
  the form.
-/

open Equiv Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Manifold.WedgeAlgebra

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {p q n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The wedge product is bounded by a multiple of the product of the norms. -/
theorem norm_wedgeAt_le (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) :
    ‖wedgeAt a b‖ ≤ ((p.factorial : ℝ) * q.factorial)⁻¹ * (p + q).factorial * ‖a‖ * ‖b‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h : ((p.factorial : ℝ) * q.factorial)⁻¹ * (p + q).factorial * ‖a‖ * ‖b‖ * ∏ i, ‖v i‖ =
      ((p.factorial : ℝ) * q.factorial)⁻¹ *
        ((p + q).factorial * (‖a‖ * ‖b‖ * ∏ i, ‖v i‖)) := by ring
  rw [wedgeAt_apply, norm_smul, Real.norm_of_nonneg (by positivity), h]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (‖a‖ * ‖b‖ * ∏ i, ‖v i‖) fun σ _ => ?_).trans_eq ?_)
  · have hs (x : A) : ‖((Perm.sign σ : ℤ) : A) * x‖ = ‖x‖ := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    rw [hs]
    refine (norm_mul_le _ _).trans ((mul_le_mul (a.le_opNorm _) (b.le_opNorm _) (norm_nonneg _)
      (by positivity)).trans_eq ?_)
    rw [← Equiv.prod_comp σ fun i => ‖v i‖, Fin.prod_univ_add]
    simp only [Function.comp_apply]
    ring
  · simp [Fintype.card_perm]

/-- The wedge product is a continuous bilinear map. -/
theorem exists_continuousBilinear_wedgeAt :
    ∃ B : (E [⋀^Fin p]→L[ℝ] A) →L[ℝ] (E [⋀^Fin q]→L[ℝ] A) →L[ℝ] E [⋀^Fin (p + q)]→L[ℝ] A,
      ∀ a b, B a b = wedgeAt a b :=
  ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ wedgeAt wedgeAt_add_left wedgeAt_smul_left
    wedgeAt_add_right wedgeAt_smul_right) _ norm_wedgeAt_le, fun _ _ => rfl⟩

/-- The alternatization of the first argument of an alternatization is an alternatization. -/
theorem alternatizeUncurryFin_eq_altSum {L : E →L[ℝ] E [⋀^Fin n]→L[ℝ] A} {c : ℝ}
    {G : E → (Fin n → E) → A} (hL : ∀ w u, L w u = c • altSum (G w) u) (v : Fin (n + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      c • altSum (fun u => G (u 0) (u ∘ Fin.succ)) v := by
  let ext : Perm (Fin n) → Perm (Fin (n + 1)) := fun τ => Perm.decomposeFin.symm (0, τ)
  have ext0 : ∀ τ, ext τ 0 = 0 := fun τ => by simp [ext]
  have extS : ∀ τ x, ext τ (Fin.succ x) = Fin.succ (τ x) := fun τ x => by simp [ext]
  have hbij : Function.Bijective (fun x : Fin (n + 1) × Perm (Fin n) =>
      x.1.cycleRange.symm * ext x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · rintro ⟨i, τ⟩ ⟨j, ρ⟩ h
      have h0 := congrArg (fun σ : Perm (Fin (n + 1)) => σ 0) h
      simp only [Perm.mul_apply, ext0, Fin.cycleRange_symm_zero] at h0
      subst h0
      have h1 : ext τ = ext ρ := mul_left_cancel h
      have h2 : ((0 : Fin (n + 1)), τ) = (0, ρ) := Perm.decomposeFin.symm.injective h1
      exact Prod.ext rfl (congrArg Prod.snd h2 :)
    · simp [Fintype.card_perm, Nat.factorial_succ]
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [hL, smul_comm _ c, ← Finset.smul_sum]
  congr 1
  simp only [altSum, Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective _ hbij _ _ fun x => ?_
  obtain ⟨i, τ⟩ := x
  have hs : Perm.sign (ext τ) = Perm.sign τ := by simp [ext]
  have e : (v ∘ ⇑(i.cycleRange.symm * ext τ)) ∘ Fin.succ = i.removeNth v ∘ ⇑τ := by
    funext x
    simp [extS, Fin.removeNth, Fin.cycleRange_symm_succ]
  simp only [e, Function.comp_apply, Perm.mul_apply, ext0, Fin.cycleRange_symm_zero, Perm.sign_mul,
    Perm.sign_symm, Fin.sign_cycleRange, hs, zsmul_eq_mul]
  push_cast
  ring

/-- The wedge of a derivative with a form, alternatized, is the wedge of the alternatization. -/
theorem alternatizeUncurryFin_wedgeAt_left {L : E →L[ℝ] E [⋀^Fin (p + q)]→L[ℝ] A}
    {D : E →L[ℝ] E [⋀^Fin p]→L[ℝ] A} {b : E [⋀^Fin q]→L[ℝ] A}
    (hL : ∀ w, L w = wedgeAt (D w) b) (v : Fin (p + q + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      wedgeAt (ContinuousAlternatingMap.alternatizeUncurryFin D) b
        (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) := by
  rw [alternatizeUncurryFin_eq_altSum (fun w u => by rw [hL, wedgeAt_apply]),
    wedgeAt_eq_altSum (fun u => alternatizeUncurryFin_eq_altSum
      (fun w x => eq_smul_altSum (D w) x) u) (eq_smul_altSum b), altSum_comp_equiv]
  congr 1
  · simp only [mul_inv]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Function.comp_assoc, Function.comp_apply]
  congr 3
  funext i
  simp only [Function.comp_apply]
  congr 2
  ext
  simp
  omega

/-- The wedge of a form with a derivative, alternatized, is the wedge with the alternatization,
with the sign of the degree of the form. -/
theorem alternatizeUncurryFin_wedgeAt_right {L : E →L[ℝ] E [⋀^Fin (p + q)]→L[ℝ] A}
    {a : E [⋀^Fin p]→L[ℝ] A} {D : E →L[ℝ] E [⋀^Fin q]→L[ℝ] A}
    (hL : ∀ w, L w = wedgeAt a (D w)) (v : Fin (p + q + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      (-1 : ℝ) ^ p • wedgeAt a (ContinuousAlternatingMap.alternatizeUncurryFin D) v := by
  rw [alternatizeUncurryFin_eq_altSum (fun w u => by rw [hL, wedgeAt_apply]),
    wedgeAt_eq_altSum (eq_smul_altSum a) (fun u => alternatizeUncurryFin_eq_altSum
      (fun w x => eq_smul_altSum (D w) x) u)]
  let i₀ : Fin (p + (q + 1)) := Fin.natAdd p 0
  have h := altSum_comp_perm
    (fun u : Fin (p + (q + 1)) → E => a (u ∘ Fin.castAdd (q + 1)) *
      (D ((u ∘ Fin.natAdd p) 0)) ((u ∘ Fin.natAdd p) ∘ Fin.succ)) v i₀.cycleRange
  have hs : ((Perm.sign i₀.cycleRange : ℤ) : A) = algebraMap ℝ A ((-1) ^ p) := by
    simp [Fin.sign_cycleRange, i₀]
  rw [hs, ← Algebra.smul_def] at h
  rw [smul_comm]
  refine Eq.trans ?_ (congrArg _ h)
  congr 1
  · simp only [mul_inv]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h0 : i₀.cycleRange (Fin.natAdd p 0) = (0 : Fin (p + q + 1)) := Fin.cycleRange_self i₀
  have hlo : ∀ i : Fin p, i₀.cycleRange (Fin.castAdd (q + 1) i) =
      Fin.succ (Fin.castAdd q i) := fun i => by
    ext
    rw [Fin.coe_cycleRange_of_lt (by simp [i₀, Fin.lt_def])]
    simp
  have hhi : ∀ i : Fin q, i₀.cycleRange (Fin.natAdd p i.succ) =
      Fin.succ (Fin.natAdd p i) := fun i => by
    ext
    rw [Fin.cycleRange_of_gt (by simp [i₀, Fin.lt_def])]
    simp
    omega
  simp only [Function.comp_assoc, Function.comp_apply]
  congr 2
  · congr 1
    funext i
    simp only [Function.comp_apply, hlo]
  · congr 1
    · rw [h0]
    · funext i
      simp only [Function.comp_apply, hhi]

end Manifold.WedgeAlgebra
