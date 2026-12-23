/-
The kernel and the determinant of the linearised equation for the meetings near an abelian one.
-/
import Canon.Lemmas.Walker.WallCrossing.BadTime
import Canon.Lemmas.Walker.WallCrossing.Equation

/-!
# The linearised equation at an abelian meeting

The equation for the meetings of a twisted handlebody with another one near an abelian
representation splits, to first order, into a real system for the diagonal parts and a pencil of
complex linear equations for the upper right entries, in which three real numbers that move the
letters of a handle are unknowns as well.  At the bad time of the pencil we find the kernel and the
determinant.

## Main definitions and results

* `ComparisonTheorems.Walker.wallCoords`: the parts of a list of unknowns or equations.
* `ComparisonTheorems.Walker.exists_det_wall_eq`: the determinant.
* `ComparisonTheorems.Walker.wallCoords_eq_of_eq_zero`: the kernel.
-/

open Matrix Casson.HeegaardSign

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- The coordinates of a list of unknowns or equations: the diagonal parts, the upper right entries,
a complex number and a real number. -/
def wallCoords (g : ℕ) : (Slot g ⊕ Fin 3 → ℝ) ≃ₗ[ℝ]
    (Fin g × Fin 2 → ℝ) × (((Fin g × Fin 2 → ℂ) × ℂ) × ℝ) where
  toFun x := (diagCoords x, (offCoords x, x (Sum.inr 1) + x (Sum.inr 2) * Complex.I), x (Sum.inr 0))
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun p => ?_) ?_) rfl) <;>
    · simp [offCoords]
      ring
  map_smul' r x := by
    refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun p => ?_) ?_) rfl) <;>
    · simp [offCoords]
      ring
  invFun y := Sum.elim (fun s => ![y.1 s.1, (y.2.1.1 s.1).re, (y.2.1.1 s.1).im] s.2)
    ![y.2.2, y.2.1.2.re, y.2.1.2.im]
  left_inv x := by
    funext s
    rcases s with ⟨p, c⟩ | c <;> fin_cases c <;> simp [diagCoords, offCoords]
  right_inv y := by
    refine Prod.ext (funext fun p => ?_) (Prod.ext (Prod.ext (funext fun p => ?_) ?_) ?_) <;>
      simp [diagCoords, offCoords]

/-- The change of the three numbers that move the letters of the handle: the first letter moves in
the direction of the twist and the second one. -/
def moveCoords (α β : ℂ) : ((Fin g × Fin 2 → ℂ) × ℂ) × ℝ →ₗ[ℝ] ((Fin g × Fin 2 → ℂ) × ℂ) × ℝ where
  toFun x := ((x.1.1, β ^ 2 * x.1.2 - x.2 / (2 * α.im) * Complex.I * (1 - β ^ 2)), x.2 / (2 * α.im))
  map_add' x y := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · simp
      ring
    · simp
      ring
  map_smul' r x := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · simp
      ring
    · simp
      ring

/-- The determinant of this change. -/
theorem det_moveCoords {α β : ℂ} (hβ : Complex.normSq β = 1) :
    (moveCoords (g := g) α β).det = (2 * α.im)⁻¹ := by
  have h1 := det_eq_mul_of_upper (T := moveCoords (g := g) α β) (d := (2 * α.im)⁻¹)
    (M := LinearMap.id.prodMap (Algebra.lmul ℝ ℂ (β ^ 2)))
    (b := (0, -((2 * α.im)⁻¹ : ℝ) * Complex.I * (1 - β ^ 2))) fun x t => by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp [moveCoords]
      · simp [moveCoords]
        ring
      · simp [moveCoords]
        ring
  rw [h1, LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← Algebra.norm_apply,
    Algebra.norm_complex_apply, map_pow, hβ, one_pow, one_mul]

/-- The vector with the entries `x`, `y` at the letters `(i, q)`, `(i, 1 - q)`. -/
def handleVector (i : Fin g) (q : Fin 2) (x y : ℂ) : Fin g × Fin 2 → ℂ :=
  Pi.single (i, q) x + Pi.single (i, 1 - q) y

variable {i : Fin g} {q : Fin 2} {α β : ℂ} {L : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] Fin g × Fin 2 → ℂ}
  {e γ l : (Fin g × Fin 2 → ℂ) →ₗ[ℂ] ℂ} {n w : Fin g × Fin 2 → ℂ}

/-- The moves of the letters are moves in the direction of the twist and of the second letter. -/
theorem handleVector_eq (hα : Complex.normSq α = 1) (hαi : α.im ≠ 0) (u : ℂ) (μ : ℝ) :
    handleVector i q (α ^ 2 * star α * μ) (β ^ 2 * u) =
      (μ / (2 * α.im) * Complex.I) • handleVector i q (1 - α ^ 2) (1 - β ^ 2) +
        (β ^ 2 * u - μ / (2 * α.im) * Complex.I * (1 - β ^ 2)) • handleVector i q 0 1 := by
  have h1 : α ^ 2 * star α * μ = μ / (2 * α.im) * Complex.I * (1 - α ^ 2) := by
    have h2 : α * star α = 1 := by
      rw [Complex.star_def, Complex.mul_conj, hα, Complex.ofReal_one]
    have h3 : (2 * α.im : ℂ) * Complex.I = α - star α := by
      rw [Complex.star_def, Complex.sub_conj]
      push_cast
      ring
    have h4 : (2 * α.im : ℂ) ≠ 0 := by simpa using hαi
    have h5 : (2 * α.im : ℂ) * α = Complex.I * (1 - α ^ 2) := by
      have h6 : (2 * α.im : ℂ) = -Complex.I * (α - star α) := by
        rw [← h3]
        linear_combination (2 * α.im : ℂ) * Complex.I_mul_I
      rw [h6]
      linear_combination Complex.I * h2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff h4]
    linear_combination (2 * α.im * α * μ : ℂ) * h2 + μ * h5
  funext p
  simp only [handleVector, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, h1]
  split_ifs <;> ring

/-- **The determinant of the linearised equation.** -/
theorem exists_det_wall_eq
    (h : IsTwistPencil L e γ l (handleVector i q (1 - α ^ 2) (1 - β ^ 2)) (handleVector i q 0 1) n)
    (hα : Complex.normSq α = 1) (hαi : α.im ≠ 0) (hβ : Complex.normSq β = 1) {t : ℂ}
    (hw : L w + (t * e w) • handleVector i q (1 - α ^ 2) (1 - β ^ 2) = 0) (hγw : γ w = 0)
    (hew : e w = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : (Fin g × Fin 2 → ℂ) →ₗ[ℝ] ℝ)
      (E : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ)
      (M : (Slot g ⊕ Fin 3 → ℝ) →ₗ[ℝ] Slot g ⊕ Fin 3 → ℝ),
      (∀ x, wallCoords g (M x) = (E *ᵥ diagCoords x,
        ((L (offCoords x) + (t * e (offCoords x) + r (offCoords x)) •
            handleVector i q (1 - α ^ 2) (1 - β ^ 2) +
              handleVector i q (α ^ 2 * star α * x (Sum.inr 0))
                (β ^ 2 * (x (Sum.inr 1) + x (Sum.inr 2) * Complex.I)),
              γ (offCoords x)), (e (offCoords x)).im))) →
      M.det = E.det * (-r w * c) * (2 * α.im)⁻¹ := by
  obtain ⟨c, hc, hdet⟩ := h.exists_det_eq hw hγw hew
  refine ⟨c, hc, fun r E M hM => ?_⟩
  have hS : (moveCoords (g := g) α β).det ≠ 0 := by
    rw [det_moveCoords hβ]
    exact inv_ne_zero (mul_ne_zero two_ne_zero hαi)
  let S := LinearMap.equivOfDetNeZero (moveCoords (g := g) α β) hS
  let N : (Fin g × Fin 2 → ℝ) × (((Fin g × Fin 2 → ℂ) × ℂ) × ℝ) →ₗ[ℝ]
      (Fin g × Fin 2 → ℝ) × (((Fin g × Fin 2 → ℂ) × ℂ) × ℝ) :=
    (wallCoords g).toLinearMap ∘ₗ M ∘ₗ (wallCoords g).symm.toLinearMap
  let M₁ : ((Fin g × Fin 2 → ℂ) × ℂ) × ℝ →ₗ[ℝ] ((Fin g × Fin 2 → ℂ) × ℂ) × ℝ :=
    LinearMap.snd ℝ _ _ ∘ₗ N ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ S.symm.toLinearMap
  have hN : ∀ θ z u k, N (θ, ((z, u), k)) = (E *ᵥ θ, ((L z + (t * e z + r z) •
      handleVector i q (1 - α ^ 2) (1 - β ^ 2) +
        handleVector i q (α ^ 2 * star α * k) (β ^ 2 * u), γ z), (e z).im)) := fun θ z u k => by
    have h0 := (wallCoords g).apply_symm_apply (θ, ((z, u), k))
    refine (hM ((wallCoords g).symm (θ, ((z, u), k)))).trans ?_
    set x := (wallCoords g).symm (θ, ((z, u), k))
    rw [show diagCoords x = θ from congrArg Prod.fst h0,
      show offCoords x = z from congrArg (fun y => y.2.1.1) h0,
      show (x (Sum.inr 1) + x (Sum.inr 2) * Complex.I : ℂ) = u from congrArg (fun y => y.2.1.2) h0,
      show x (Sum.inr 0) = k from congrArg (fun y => y.2.2) h0]
  have h1 : N = E.toLin'.prodMap (M₁ ∘ₗ S.toLinearMap) := by
    refine LinearMap.ext fun ⟨θ, ⟨⟨z, u⟩, k⟩⟩ => ?_
    rw [hN]
    refine Prod.ext rfl ?_
    change _ = (N (0, S.symm (S ((z, u), k)))).2
    rw [S.symm_apply_apply, hN]
  have h2 : M₁.det = -r w * c := hdet r M₁ fun z u k => by
    obtain ⟨⟨⟨z', u'⟩, k'⟩, hy⟩ := S.surjective ((z, u), k)
    obtain rfl : z' = z := congrArg (fun y => y.1.1) hy
    obtain rfl : β ^ 2 * u' - k' / (2 * α.im) * Complex.I * (1 - β ^ 2) = u :=
      congrArg (fun y => y.1.2) hy
    obtain rfl : k' / (2 * α.im) = k := congrArg (fun y => y.2) hy
    change (N (0, S.symm _)).2 = _
    rw [← hy, S.symm_apply_apply, hN, handleVector_eq hα hαi]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, add_smul]
    abel
  have h3 : N.det = M.det := LinearMap.det_conj M (wallCoords g)
  rw [← h3, h1, LinearMap.det_prodMap, LinearMap.det_comp, h2, LinearMap.det_toLin',
    show S.toLinearMap = moveCoords α β from rfl, det_moveCoords hβ]
  ring

/-- **The kernel of the linearised equation** consists of real multiples of the solution `w` at the
bad time, and it is zero at all other times. -/
theorem wallCoords_eq_of_eq_zero
    (h : IsTwistPencil L e γ l (handleVector i q (1 - α ^ 2) (1 - β ^ 2)) (handleVector i q 0 1) n)
    (hα : Complex.normSq α = 1) (hαi : α.im ≠ 0) (hβ : Complex.normSq β = 1) {t₀ t : ℝ}
    (hw : L w + (t₀ * e w) • handleVector i q (1 - α ^ 2) (1 - β ^ 2) = 0) (hγw : γ w = 0)
    (hew : e w = 1) {E : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ} (hE : E.det ≠ 0)
    {x : Slot g ⊕ Fin 3 → ℝ} (hx : E *ᵥ diagCoords x = 0)
    (hx' : L (offCoords x) + (t * e (offCoords x)) • handleVector i q (1 - α ^ 2) (1 - β ^ 2) +
      handleVector i q (α ^ 2 * star α * x (Sum.inr 0))
        (β ^ 2 * (x (Sum.inr 1) + x (Sum.inr 2) * Complex.I)) = 0)
    (hxγ : γ (offCoords x) = 0) (hxe : (e (offCoords x)).im = 0) :
    wallCoords g x = (0, ((((e (offCoords x)).re : ℂ) • w, 0), 0)) ∧
      ((e (offCoords x)).re ≠ 0 → t = t₀) := by
  set z := offCoords x with hz
  set u : ℂ := x (Sum.inr 1) + x (Sum.inr 2) * Complex.I with hu
  set k : ℝ := x (Sum.inr 0) / (2 * α.im) with hk
  have hez : e z = (e z).re := Complex.ext rfl hxe
  rw [handleVector_eq hα hαi] at hx'
  have h1 := congrArg l hx'
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, h.condition, h.condition_twist,
    smul_zero, smul_zero, zero_add, zero_add, zero_add, map_zero, smul_eq_mul, mul_eq_zero,
    or_iff_left h.condition_ne] at h1
  have h2 : L z + (t * e z + k * Complex.I) • handleVector i q (1 - α ^ 2) (1 - β ^ 2) = 0 := by
    rw [h1, zero_smul, add_zero, add_assoc, ← add_smul] at hx'
    simpa [hk] using hx'
  have h3 : z = ((e z).re : ℂ) • w ∧ k = 0 ∧ ((e z).re ≠ 0 → t = t₀) := by
    by_cases h0 : e z = 0
    · rw [h0, mul_zero, zero_add] at h2
      obtain ⟨h3, h4⟩ := h.eq_zero hw hγw (hew ▸ one_ne_zero) h2 hxγ h0
      rw [h0, Complex.zero_re, Complex.ofReal_zero, zero_smul]
      exact ⟨h3, by simpa using h4, fun h5 => absurd rfl h5⟩
    · have h4 : L z + ((t + k * Complex.I / e z) * e z) •
          handleVector i q (1 - α ^ 2) (1 - β ^ 2) = 0 := by
        rwa [add_mul, div_mul_cancel₀ _ h0]
      have h5 := h.time_unique hw hγw hew h4 hxγ fun h5 => h0 (by rw [h5, map_zero])
      have h6 : t * e z + k * Complex.I = t₀ * e z := by
        rw [← h5, add_mul, div_mul_cancel₀ _ h0]
      have h7 : (e z).re ≠ 0 := fun h7 => h0 (by rw [hez, h7, Complex.ofReal_zero])
      have h8 : t = t₀ := by
        have h9 := congrArg Complex.re h6
        simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero] at h9
        exact mul_right_cancel₀ h7 h9
      have h9 : k = 0 := by
        have h9 := congrArg Complex.im h6
        simpa [hxe] using h9
      refine ⟨?_, h9, fun _ => h8⟩
      rw [← hez]
      rw [h9, h8, Complex.ofReal_zero, zero_mul, zero_div, add_zero] at h4
      exact h.eq_smul_of_kernel hw hγw hew h4 hxγ
  have h4 : x (Sum.inr 0) = 0 := by
    simpa [hk, hαi] using h3.2.1
  have h5 : β ≠ 0 := fun h5 => by simp [h5] at hβ
  rw [h4, Complex.ofReal_zero, zero_div, zero_mul, zero_mul, sub_zero, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 h5)] at h1
  exact ⟨Prod.ext (Matrix.eq_zero_of_mulVec_eq_zero hE hx) (Prod.ext (Prod.ext h3.1 h1) h4), h3.2.2⟩

end ComparisonTheorems.Walker

end
