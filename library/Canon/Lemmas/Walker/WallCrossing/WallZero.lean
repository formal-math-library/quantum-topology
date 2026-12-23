/-
The solution that leaves an abelian meeting at a bad time.
-/
import Canon.Lemmas.Walker.WallCrossing.ScaledEquation
import Canon.Lemmas.Walker.WallCrossing.WallKernel

/-!
# The solution that leaves an abelian meeting
-/

open Matrix Casson.HeegaardSign Filter Topology Set
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {i : Fin g} {q : Fin 2} {α β : ℂ}
  {L : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] Fin g × Fin 2 → ℂ} {e γ l : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] ℂ}
  {n w : Fin g × Fin 2 → ℂ} {E : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {Φ : ℝ → (Slot g ⊕ Fin 3 → ℝ) → Slot g ⊕ Fin 3 → ℝ} {κ : (Slot g ⊕ Fin 3 → ℝ) → W}

/-- The list of unknowns with the upper right entries `z` and zeros elsewhere. -/
def offLift (g : ℕ) : (Fin g × Fin 2 → ℂ) →ₗ[ℝ] Slot g ⊕ Fin 3 → ℝ :=
  (wallCoords g).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ
    LinearMap.inl ℝ _ _

/-- The coordinates of such a list. -/
theorem wallCoords_offLift (z : Fin g × Fin 2 → ℂ) :
    wallCoords g (offLift g z) = (0, ((z, 0), 0)) :=
  (wallCoords g).apply_symm_apply _

/-- The derivative of the equation at the time `t` is the linearised one. -/
def IsWallDerivative (i : Fin g) (q : Fin 2) (α β : ℂ)
    (L : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] Fin g × Fin 2 → ℂ) (e γ : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (E : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ)
    (Φ : ℝ → (Slot g ⊕ Fin 3 → ℝ) → Slot g ⊕ Fin 3 → ℝ) : Prop :=
  ∀ t x, wallCoords g (fderiv ℝ (Φ t) 0 x) = (E *ᵥ diagCoords x,
    ((L (offCoords x) + (t * e (offCoords x)) • handleVector i q (1 - α ^ 2) (1 - β ^ 2) +
      handleVector i q (α ^ 2 * star α * x (Sum.inr 0))
        (β ^ 2 * (x (Sum.inr 1) + x (Sum.inr 2) * Complex.I)), γ (offCoords x)),
          (e (offCoords x)).im))

/-- The upper right entries of such a list. -/
theorem offCoords_offLift (z : Fin g × Fin 2 → ℂ) : offCoords (offLift g z) = z :=
  congrArg (fun y => y.2.1.1) (wallCoords_offLift z)

/-- The linearised equation is an affine function of the time. -/
theorem IsWallDerivative.wallCoords_sub (hD : IsWallDerivative i q α β L e γ E Φ) (t t' : ℝ)
    (x : Slot g ⊕ Fin 3 → ℝ) : fderiv ℝ (Φ t) 0 x - fderiv ℝ (Φ t') 0 x =
      offLift g (((t - t' : ℝ) * e (offCoords x)) • handleVector i q (1 - α ^ 2) (1 - β ^ 2)) := by
  refine (wallCoords g).injective ?_
  rw [map_sub, hD, hD, wallCoords_offLift]
  refine Prod.ext (sub_self _) (Prod.ext (Prod.ext ?_ (sub_self _)) (sub_self _))
  simp only [Prod.snd_sub, Prod.fst_sub, Complex.ofReal_sub, sub_mul, sub_smul]
  abel

/-- **The solution that leaves an abelian meeting.** -/
theorem exists_wall_zero
    (h : IsTwistPencil L e γ l (handleVector i q (1 - α ^ 2) (1 - β ^ 2)) (handleVector i q 0 1) n)
    (hα : Complex.normSq α = 1) (hαi : α.im ≠ 0) (hβ : Complex.normSq β = 1) {t₀ : ℝ}
    (hw : L w + (t₀ * e w) • handleVector i q (1 - α ^ 2) (1 - β ^ 2) = 0) (hγw : γ w = 0)
    (hew : e w = 1) (hE : E.det ≠ 0) (hΦ : ContDiff ℝ ∞ fun z : ℝ × _ => Φ z.1 z.2)
    (h0 : ∀ t, Φ t 0 = 0) (hD : IsWallDerivative i q α β L e γ E Φ) (hκ : ContDiff ℝ ∞ κ)
    (hκ0 : κ 0 = 0) (hκd : ∀ x, offCoords x = 0 → fderiv ℝ κ 0 x = 0)
    (hκw : fderiv ℝ κ 0 (offLift g w) ≠ 0) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) {r₀ d : ℝ}
    (hr₀ : 0 < r₀) (hζ₀ : ζ r₀ = t₀) (hζd : HasDerivAt ζ d r₀) (hd : d ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ s ^ 2 * ‖fderiv ℝ κ 0 (offLift g w)‖ ^ 2 = r₀ ∧
      ∃ ψ : ℝ → Slot g ⊕ Fin 3 → ℝ, Tendsto ψ (𝓝[>] 0) (𝓝 (s • offLift g w)) ∧
      (∀ᶠ ε in 𝓝[>] 0, frozenFamily Φ κ ζ ε (ε • ψ ε) = 0 ∧
        (SignType.sign (fderiv ℝ (frozenFamily Φ κ ζ ε) (ε • ψ ε)).det : ℤ) =
          -SignType.sign E.det * SignType.sign d * SignType.sign α.im) ∧
      ∀ (ε : ℕ → ℝ) (x : ℕ → Slot g ⊕ Fin 3 → ℝ), Tendsto ε atTop (𝓝[>] 0) →
        Tendsto (fun n => (ε n)⁻¹ • x n) atTop (𝓝 (s • offLift g w)) →
          (∀ n, frozenFamily Φ κ ζ (ε n) (x n) = 0) → ∀ᶠ n in atTop, x n = ε n • ψ (ε n) := by
  set D := fderiv ℝ κ 0 with hDdef
  set q₁ := ‖D (offLift g w)‖ ^ 2 with hq₁
  have hq₁0 : 0 < q₁ := pow_pos (norm_pos_iff.2 hκw) 2
  set s := √(r₀ / q₁) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (div_pos hr₀ hq₁0)
  have hsr : s ^ 2 * q₁ = r₀ := by
    rw [hs, Real.sq_sqrt (div_pos hr₀ hq₁0).le, div_mul_cancel₀ _ hq₁0.ne']
  set x₀ := s • offLift g w with hx₀
  have hx₀r : ‖D x₀‖ ^ 2 = r₀ := by
    rw [hx₀, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsr]
  -- the limit equation and its derivative
  let T := fderiv ℝ (Φ 0) 0
  let B := fderiv ℝ (Φ 1) 0 - fderiv ℝ (Φ 0) 0
  have hB : ∀ x, B x = offLift g (e (offCoords x) • handleVector i q (1 - α ^ 2) (1 - β ^ 2)) :=
    fun x => (hD.wallCoords_sub 1 0 x).trans (by simp)
  have hT : ∀ t x, fderiv ℝ (Φ t) 0 x = T x + t • B x := fun t x => by
    rw [hB, ← map_smul, ← sub_eq_iff_eq_add', hD.wallCoords_sub t 0 x, sub_zero, mul_smul,
      Complex.coe_smul]
  let c' : (Slot g ⊕ Fin 3 → ℝ) →L[ℝ] ℝ := d • (2 • (innerSL ℝ (D x₀)).comp D)
  have hM : HasFDerivAt (fun x => fderiv ℝ (Φ (ζ (‖D x‖ ^ 2))) 0 x)
      (T + (ζ (‖D x₀‖ ^ 2) • B + c'.smulRight (B x₀))) x₀ := by
    simp only [hT]
    have h1 := (D.hasFDerivAt (x := x₀)).norm_sq
    have h2 := HasDerivAt.comp_hasFDerivAt x₀ (h₂ := ζ) (by rwa [hx₀r]) h1
    exact T.hasFDerivAt.add (h2.smul B.hasFDerivAt)
  have hBx₀ : B x₀ = offLift g (s • handleVector i q (1 - α ^ 2) (1 - β ^ 2)) := by
    have h1 : e ((s : ℂ) • w) = s := by rw [map_smul, hew, smul_eq_mul, mul_one]
    rw [hB, hx₀, ← map_smul, offCoords_offLift, ← Complex.coe_smul, h1, Complex.coe_smul]
  have hc' : ∀ x, c' x = c' (offLift g (offCoords x)) := fun x => by
    have h1 : D (x - offLift g (offCoords x)) = 0 := hκd _ (by
      have h2 : offCoords x = (wallCoords g x).2.1.1 := rfl
      change (wallCoords g (x - offLift g (offCoords x))).2.1.1 = 0
      rw [map_sub, wallCoords_offLift]
      exact sub_eq_zero.2 h2.symm)
    simp only [c', FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
      Function.comp_apply]
    rw [← sub_eq_zero.1 ((map_sub D _ _).symm.trans h1)]
  obtain ⟨c, hc, hdet⟩ := exists_det_wall_eq h hα hαi hβ hw hγw hew
  have hMdet := hdet (s • (c'.toLinearMap ∘ₗ offLift g)) E
    (T + (ζ (‖D x₀‖ ^ 2) • B + c'.smulRight (B x₀))).toLinearMap fun x => by
      have h1 : (T + (ζ (‖D x₀‖ ^ 2) • B + c'.smulRight (B x₀))) x =
          fderiv ℝ (Φ t₀) 0 x + offLift g ((s * c' (offLift g (offCoords x)) : ℝ) •
            handleVector i q (1 - α ^ 2) (1 - β ^ 2)) := by
        have h2 : offLift g ((s * c' (offLift g (offCoords x)) : ℝ) •
            handleVector i q (1 - α ^ 2) (1 - β ^ 2)) = c' x • B x₀ := by
          rw [← hc', hBx₀, ← map_smul, smul_smul, mul_comm]
        rw [h2, hT, hx₀r, hζ₀, add_assoc]
        rfl
      refine (congrArg (wallCoords g) h1).trans ?_
      rw [map_add, hD, wallCoords_offLift]
      refine Prod.ext (add_zero _) (Prod.ext (Prod.ext ?_ (add_zero _)) (add_zero _))
      have h3 : (s • (c'.toLinearMap ∘ₗ offLift g)) (offCoords x) =
        s * c' (offLift g (offCoords x)) := rfl
      simp only [Prod.snd_add, Prod.fst_add, add_smul, h3, Complex.coe_smul]
      abel
  have hr : (s • (c'.toLinearMap ∘ₗ offLift g)) w = 2 * d * r₀ := by
    have h1 : (s • (c'.toLinearMap ∘ₗ offLift g)) w =
        s * (d * (2 • inner ℝ (D (s • offLift g w)) (D (offLift g w)))) := rfl
    rw [h1, map_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hq₁, ← hsr, nsmul_eq_mul]
    push_cast
    ring
  have hdet' : (T + (ζ (‖D x₀‖ ^ 2) • B + c'.smulRight (B x₀))).det =
      -(E.det * d * α.im) * (r₀ * c / α.im ^ 2) := by
    refine hMdet.trans ?_
    rw [hr]
    field_simp
  have hpos : 0 < r₀ * c / α.im ^ 2 := by positivity
  obtain ⟨ψ, hψ, hz, hu⟩ := exists_scaled_zero hΦ h0 hκ hκ0 hζ (x₀ := x₀) (by
    rw [← hDdef, hx₀r, hζ₀, hx₀, map_smul]
    refine smul_eq_zero_of_right _ ((wallCoords g).injective ?_)
    have h1 := wallCoords_offLift w
    rw [hD, offCoords_offLift, hw, hγw, hew, map_zero,
      show diagCoords (offLift g w) = 0 from congrArg Prod.fst h1,
      show offLift g w (Sum.inr 0) = 0 from congrArg (fun y => y.2.2) h1,
      show (offLift g w (Sum.inr 1) + offLift g w (Sum.inr 2) * Complex.I : ℂ) = 0 from
        congrArg (fun y => y.2.1.2) h1]
    simp [handleVector]) hM (by
    rw [hdet']
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hE hd) hαi)) hpos.ne')
  refine ⟨s, hs0, hsr, ψ, hψ, hz.mono fun ε hε => ⟨hε.1, ?_⟩, hu⟩
  rw [hε.2, hdet', sign_mul, sign_pos hpos, mul_one, Left.sign_neg, sign_mul, sign_mul]
  simp

omit [CompleteSpace W] in
/-- The kernel of the derivative of the equation. -/
theorem IsWallDerivative.eq_smul (hD : IsWallDerivative i q α β L e γ E Φ)
    (h : IsTwistPencil L e γ l (handleVector i q (1 - α ^ 2) (1 - β ^ 2)) (handleVector i q 0 1) n)
    (hα : Complex.normSq α = 1) (hαi : α.im ≠ 0) (hβ : Complex.normSq β = 1) {t₀ t : ℝ}
    (hw : L w + (t₀ * e w) • handleVector i q (1 - α ^ 2) (1 - β ^ 2) = 0) (hγw : γ w = 0)
    (hew : e w = 1) (hE : E.det ≠ 0) {x : Slot g ⊕ Fin 3 → ℝ} (hx : fderiv ℝ (Φ t) 0 x = 0) :
    x = (e (offCoords x)).re • offLift g w ∧ ((e (offCoords x)).re ≠ 0 → t = t₀) := by
  have h1 := (hD t x).symm.trans ((congrArg (wallCoords g) hx).trans (map_zero _))
  obtain ⟨h2, h3⟩ := wallCoords_eq_of_eq_zero h hα hαi hβ hw hγw hew hE (congrArg Prod.fst h1)
    (congrArg (fun y => y.2.1.1) h1) (congrArg (fun y => y.2.1.2) h1) (congrArg (fun y => y.2.2) h1)
  refine ⟨(wallCoords g).injective ?_, h3⟩
  rw [h2, map_smul, wallCoords_offLift]
  simp

/-- **Solutions that tend to the abelian meeting** in the shell, with a non-negative phase, tend
after division by the scale to one point. -/
theorem exists_tendsto_wall
    (h : IsTwistPencil L e γ l (handleVector i q (1 - α ^ 2) (1 - β ^ 2)) (handleVector i q 0 1) n)
    (hα : Complex.normSq α = 1) (hαi : α.im ≠ 0) (hβ : Complex.normSq β = 1) {t₀ : ℝ}
    (hw : L w + (t₀ * e w) • handleVector i q (1 - α ^ 2) (1 - β ^ 2) = 0) (hγw : γ w = 0)
    (hew : e w = 1) (hE : E.det ≠ 0) (hΦ : ContDiff ℝ ∞ fun z : ℝ × _ => Φ z.1 z.2)
    (h0 : ∀ t, Φ t 0 = 0) (hD : IsWallDerivative i q α β L e γ E Φ) (hκ : ContDiff ℝ ∞ κ)
    (hκ0 : κ 0 = 0) (hκw : fderiv ℝ κ 0 (offLift g w) ≠ 0) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    {r₀ s : ℝ} (hζ₀ : ∀ r ∈ Icc (1 : ℝ) 2, ζ r = t₀ → r = r₀) (hs : 0 < s)
    (hsr : s ^ 2 * ‖fderiv ℝ κ 0 (offLift g w)‖ ^ 2 = r₀) {N : (Slot g ⊕ Fin 3 → ℝ) → ℂ}
    {N' : (Slot g ⊕ Fin 3 → ℝ) →L[ℝ] ℂ} (hN : HasFDerivAt N N' 0) (hN0 : N 0 = 0)
    (hN' : ∀ x, N' x = e (offCoords x)) {ε : ℕ → ℝ} {x : ℕ → Slot g ⊕ Fin 3 → ℝ}
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 0))
    (hxs : ∀ n, ‖κ (x n)‖ ^ 2 / ε n ^ 2 ∈ Icc 1 2) (hz : ∀ n, frozenFamily Φ κ ζ (ε n) (x n) = 0)
    (hxN : ∀ n, 0 ≤ (N (x n)).re) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (ε (φ n))⁻¹ • x (φ n)) atTop (𝓝 (s • offLift g w)) := by
  have hker := fun {t x} (hx : fderiv ℝ (Φ t) 0 x = 0) =>
    hD.eq_smul h hα hαi hβ hw hγw hew hE hx
  obtain ⟨φ, y, hφ, hy, hy0, hyr⟩ := exists_tendsto_scaled hΦ h0 hκ hκ0 hζ (fun t x h1 h2 => by
    rw [(hker h1).1, map_smul, smul_eq_zero, or_iff_left hκw] at h2
    rw [(hker h1).1, h2, zero_smul]) hε0 hε hx hxs hz
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨h1, h2⟩ := hker hy0
  set ρ := (e (offCoords y)).re with hρ
  have hρ0 : 0 ≤ ρ := by
    have h3 := (hN.hasFDerivWithinAt (s := univ)).lim (hx.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun _ => trivial) hy
    rw [hN'] at h3
    refine ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp h3) fun n => ?_
    simp only [Function.comp_apply, zero_add, hN0, sub_zero, Complex.smul_re, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (hε0 _).le) (hxN _)
  have hρ1 : ρ ≠ 0 := fun h3 => by
    rw [h1, h3, zero_smul, map_zero, norm_zero] at hyr
    norm_num at hyr
  have h3 : ρ ^ 2 * ‖fderiv ℝ κ 0 (offLift g w)‖ ^ 2 =
      s ^ 2 * ‖fderiv ℝ κ 0 (offLift g w)‖ ^ 2 := by
    rw [hsr, ← hζ₀ _ hyr (h2 hρ1)]
    conv_rhs => rw [h1]
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h4 : ρ = s := (pow_left_inj₀ hρ0 hs.le two_ne_zero).1
    (mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hκw)) h3)
  rwa [← h4, ← h1]

end ComparisonTheorems.Walker

end
