/-
The Leibniz rule for the wedge product on a normed space.
-/
import Canon.Lemmas.Manifold.Dolbeault.AntilinearPart
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.GroupTheory.Perm.Fin

/-!
# The exterior derivative of a wedge product

* `Manifold.exists_continuousBilinear_wedgeAt`: the wedge product is continuous bilinear.
* `Manifold.extDeriv_wedgeAt_apply`: the Leibniz rule.
* `Manifold.antilinearPart_extDeriv_wedgeAt_apply`: the Leibniz rule for `∂̄`.
-/

open Equiv

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p q n : ℕ}

/-- The wedge product is bounded by the product of the norms. -/
theorem norm_wedgeAt_le (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) :
    ‖wedgeAt a b‖ ≤ ((p.factorial : ℝ) * q.factorial)⁻¹ * (p + q).factorial * ‖a‖ * ‖b‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [wedgeAt_apply, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    mul_assoc _ ‖a‖, mul_assoc _ (‖a‖ * ‖b‖), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (‖a‖ * ‖b‖ * ∏ i, ‖v i‖) fun σ _ => ?_).trans_eq ?_)
  · have hs : ‖((Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, hs, one_mul, norm_mul]
    refine (mul_le_mul (a.le_opNorm _) (b.le_opNorm _) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← Equiv.prod_comp σ fun i => ‖v i‖, Fin.prod_univ_add]
    simp only [Function.comp_apply]
    ring
  · simp [Fintype.card_perm]

/-- The wedge product is a continuous bilinear map over the reals. -/
theorem exists_continuousBilinear_wedgeAt :
    ∃ B : (E [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] E [⋀^Fin (p + q)]→L[ℝ] ℂ,
      ∀ a b, B a b = wedgeAt a b := by
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ wedgeAt wedgeAt_add_left (fun c a b => ?_)
    wedgeAt_add_right (fun c a b => ?_)) _ norm_wedgeAt_le, fun a b => rfl⟩
  · rw [← Complex.coe_smul, wedgeAt_smul_left, Complex.coe_smul]
  · rw [← Complex.coe_smul, wedgeAt_smul_right, Complex.coe_smul]

/-- The alternatization of the first argument of an alternatization is an alternatization. -/
theorem alternatizeUncurryFin_eq_sum {L : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ} {c : ℂ}
    {G : E → (Fin n → E) → ℂ}
    (hL : ∀ w u, L w u = c * ∑ τ : Perm (Fin n), ((Perm.sign τ : ℤ) : ℂ) * G w (u ∘ ⇑τ))
    (v : Fin (n + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      c * ∑ σ : Perm (Fin (n + 1)), ((Perm.sign σ : ℤ) : ℂ) * G (v (σ 0)) (v ∘ ⇑σ ∘ Fin.succ) := by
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
  simp only [zsmul_eq_mul, hL]
  rw [Finset.mul_sum]
  have hsum : ∀ i : Fin (n + 1), (((-1 : ℤ) ^ (i : ℕ) : ℤ) : ℂ) *
      (c * ∑ τ : Perm (Fin n), ((Perm.sign τ : ℤ) : ℂ) * G (v i) (i.removeNth v ∘ ⇑τ)) =
      ∑ τ : Perm (Fin n), c * (((Perm.sign (i.cycleRange.symm * ext τ) : ℤ) : ℂ) *
        G (v ((i.cycleRange.symm * ext τ) 0))
          (v ∘ ⇑(i.cycleRange.symm * ext τ) ∘ Fin.succ)) := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hs : Perm.sign (ext τ) = Perm.sign τ := by simp [ext]
    have e : v ∘ ⇑(i.cycleRange.symm * ext τ) ∘ Fin.succ = i.removeNth v ∘ ⇑τ := by
      funext x
      simp [extS, Fin.removeNth, Fin.cycleRange_symm_succ]
    rw [e, Perm.mul_apply, ext0, Fin.cycleRange_symm_zero, Perm.sign_mul, Perm.sign_symm,
      Fin.sign_cycleRange, hs]
    simp [Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  simp only [hsum]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl

/-- The wedge of a derivative with a form, alternatized, is the wedge of the alternatization. -/
theorem alternatizeUncurryFin_wedgeAt_left {L : E →L[ℝ] E [⋀^Fin (p + q)]→L[ℝ] ℂ}
    {D : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℂ} {b : E [⋀^Fin q]→L[ℝ] ℂ}
    (hL : ∀ w, L w = wedgeAt (D w) b) (v : Fin (p + q + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      wedgeAt (ContinuousAlternatingMap.alternatizeUncurryFin D) b
        (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) := by
  rw [alternatizeUncurryFin_eq_sum (G := fun w u => D w (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd p))
      (fun w u => by rw [hL, wedgeAt_apply]; rfl),
    wedgeAt_eq_sum_of_eq_sum (A := fun u => D (u 0) (u ∘ Fin.succ))
      (fun u => alternatizeUncurryFin_eq_sum (fun w x => eq_inv_factorial_mul_sum (D w) x) u)
      (eq_inv_factorial_mul_sum b)]
  have h := sum_sign_mul_comp_equiv (finCongr (Nat.add_right_comm p 1 q))
    (fun u : Fin (p + 1 + q) → E => D (u (Fin.castAdd q 0)) ((u ∘ Fin.castAdd q) ∘ Fin.succ) *
      b (u ∘ Fin.natAdd (p + 1))) v
  simp only [Function.comp_assoc, Function.comp_apply] at h ⊢
  rw [h]
  congr 1
  · simp only [mul_inv]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 3
  funext i
  simp only [Function.comp_apply]
  congr 2
  ext
  simp
  omega

/-- The wedge of a form with a derivative, alternatized, is the wedge with the alternatization,
with the sign of the degree of the form. -/
theorem alternatizeUncurryFin_wedgeAt_right {L : E →L[ℝ] E [⋀^Fin (p + q)]→L[ℝ] ℂ}
    {a : E [⋀^Fin p]→L[ℝ] ℂ} {D : E →L[ℝ] E [⋀^Fin q]→L[ℝ] ℂ}
    (hL : ∀ w, L w = wedgeAt a (D w)) (v : Fin (p + q + 1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      (-1 : ℂ) ^ p * wedgeAt a (ContinuousAlternatingMap.alternatizeUncurryFin D) v := by
  rw [alternatizeUncurryFin_eq_sum (G := fun w u => a (u ∘ Fin.castAdd q) * D w (u ∘ Fin.natAdd p))
      (fun w u => by rw [hL, wedgeAt_apply]; rfl),
    wedgeAt_eq_sum_of_eq_sum (B := fun u => D (u 0) (u ∘ Fin.succ)) (eq_inv_factorial_mul_sum a)
      (fun u => alternatizeUncurryFin_eq_sum (fun w x => eq_inv_factorial_mul_sum (D w) x) u)]
  let i₀ : Fin (p + (q + 1)) := Fin.natAdd p 0
  have h := sum_sign_mul_comp_perm
    (fun u : Fin (p + (q + 1)) → E => a (u ∘ Fin.castAdd (q + 1)) *
      (D ((u ∘ Fin.natAdd p) 0)) ((u ∘ Fin.natAdd p) ∘ Fin.succ)) v i₀.cycleRange
  have hs : ((Perm.sign i₀.cycleRange : ℤ) : ℂ) = (-1) ^ p := by
    simp [Fin.sign_cycleRange, i₀]
  rw [hs] at h
  simp only [Function.comp_assoc, Function.comp_apply] at h ⊢
  rw [mul_left_comm, ← h]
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
  congr 2
  · congr 1
    funext i
    simp only [Function.comp_apply, hlo]
  · congr 1
    · rw [h0]
    · funext i
      simp only [Function.comp_apply, hhi]

/-- **The Leibniz rule** for the exterior derivative of a wedge product. -/
theorem extDeriv_wedgeAt_apply {ω : E → E [⋀^Fin p]→L[ℝ] ℂ} {η : E → E [⋀^Fin q]→L[ℝ] ℂ} {z : E}
    (hω : DifferentiableAt ℝ ω z) (hη : DifferentiableAt ℝ η z) (v : Fin (p + q + 1) → E) :
    _root_.extDeriv (fun y => wedgeAt (ω y) (η y)) z v =
      wedgeAt (_root_.extDeriv ω z) (η z) (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℂ) ^ p * wedgeAt (ω z) (_root_.extDeriv η z) v := by
  obtain ⟨B, hB⟩ := exists_continuousBilinear_wedgeAt (E := E) (p := p) (q := q)
  have hd := (B.hasFDerivAt_of_bilinear hω.hasFDerivAt hη.hasFDerivAt).fderiv
  simp only [hB] at hd
  simp only [_root_.extDeriv, hd, ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.add_apply]
  rw [add_comm]
  congr 1
  · exact alternatizeUncurryFin_wedgeAt_left (fun w => by simp [hB]) v
  · exact alternatizeUncurryFin_wedgeAt_right (fun w => by simp [hB]) v

/-- **The Leibniz rule** for `∂̄` of a wedge product of forms of types `(0, p)` and `(0, q)`. -/
theorem antilinearPart_extDeriv_wedgeAt_apply {ω : E → E [⋀^Fin p]→L[ℝ] ℂ}
    {η : E → E [⋀^Fin q]→L[ℝ] ℂ} {z : E} (hω : DifferentiableAt ℝ ω z)
    (hη : DifferentiableAt ℝ η z) (ha : IsAntilinearForm (ω z)) (hb : IsAntilinearForm (η z))
    (v : Fin (p + q + 1) → E) :
    antilinearPart (_root_.extDeriv (fun y => wedgeAt (ω y) (η y)) z) v =
      wedgeAt (antilinearPart (_root_.extDeriv ω z)) (η z)
          (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℂ) ^ p * wedgeAt (ω z) (antilinearPart (_root_.extDeriv η z)) v := by
  have hsum : antilinearPart (_root_.extDeriv (fun y => wedgeAt (ω y) (η y)) z) v =
      antilinearPart (wedgeAt (_root_.extDeriv ω z) (η z))
          (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℂ) ^ p * antilinearPart (wedgeAt (ω z) (_root_.extDeriv η z)) v := by
    have key : ∀ a b c d e : ℂ, a * (b * (c + d * e)) = a * (b * c) + d * (a * (b * e)) :=
      fun a b c d e => by ring
    simp only [antilinearPart_apply, extDeriv_wedgeAt_apply hω hη, smul_eq_mul, Finset.mul_sum]
    rw [Fintype.sum_equiv (Equiv.finsetCongr (finCongr (Nat.add_right_comm p 1 q))) _
      (fun s => ((2 : ℂ) ^ (p + q + 1))⁻¹ * (Complex.I ^ s.card *
        wedgeAt (_root_.extDeriv ω z) (η z) ((fun i => if i ∈ s then Complex.I • v i else v i) ∘
          ⇑(finCongr (Nat.add_right_comm p 1 q))))) fun s => ?_]
    · refine Eq.trans ?_ Finset.sum_add_distrib
      exact Finset.sum_congr rfl fun s _ => key _ _ _ _ _
    · have e : (2 : ℂ) ^ (p + 1 + q) = 2 ^ (p + q + 1) := by rw [Nat.add_right_comm]
      rw [Equiv.finsetCongr_apply, Finset.card_map, e]
      congr 3
      funext i
      simp [Finset.mem_map_equiv]
  rw [hsum, antilinearPart_wedgeAt, antilinearPart_wedgeAt, ha.antilinearPart_eq,
    hb.antilinearPart_eq]

end Manifold
