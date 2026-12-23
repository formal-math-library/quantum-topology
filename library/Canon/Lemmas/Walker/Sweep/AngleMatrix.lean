/-
The derivative of the bent side along the abelian representations.
-/
import Canon.Lemmas.Walker.Sweep.BentNormal
import Canon.Lemmas.Walker.WallCrossing.LetterVelocity

/-!
# The bent side along the abelian representations

On the diagonal matrices of `SU(2)` sliding is a monotone map of the angle, if the amount is a
monotone function of the trace.  So the bent side maps the angles of an abelian representation of
the free group to those of the surface group by a matrix which is a combination, with coefficients
that are not negative, of those of the two sides at the end of the path.

## Main definitions

* `ComparisonTheorems.Walker.Sweep.slideSpeed p c`: the derivative of the angle.
* `ComparisonTheorems.Walker.Sweep.sideMatrix i X Y`: the matrix of the side of a slope.
* `ComparisonTheorems.Walker.Sweep.pairMatrix D D'`: the matrix of two sides.

## Main results

* `ComparisonTheorems.Walker.Sweep.hasAngleMatrix_bentSide`: the derivative of the bent side.
* `ComparisonTheorems.Walker.Sweep.exists_angleMatrix_bentSide`: the sign of the determinant.
-/

open Matrix SU2Rep Function
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

/-- The speed at which the angle of the result of sliding by `p` changes with the angle of the
element, as a function of half the trace. -/
def slideSpeed (p : ℝ → ℝ) (c : ℝ) : ℝ :=
  (1 - p c ^ 2 + 2 * (1 - c ^ 2) * deriv p c) / (1 + 2 * p c * c + p c ^ 2)

variable {p : ℝ → ℝ} {A : ℝ → specialUnitaryGroup (Fin 2) ℂ} {r : ℝ}

/-- The upper left entry of the result of sliding a curve of elements that starts at a diagonal
one. -/
theorem hasDerivAt_slide (hp : DifferentiableAt ℝ p (halfTrace (A 0))) (h0 : (A 0).1 0 1 = 0)
    (h : HasDerivAt (fun s => (A s).1 0 0) (r * Complex.I * (A 0).1 0 0) 0)
    (hD : slideDet (p (halfTrace (A 0))) (A 0) ≠ 0) :
    HasDerivAt (fun s => (slide (p (halfTrace (A s))) (A s)).1 0 0)
      ((r * slideSpeed p (halfTrace (A 0)) : ℝ) * Complex.I *
        (slide (p (halfTrace (A 0))) (A 0)).1 0 0) 0 := by
  set u₀ := (A 0).1 0 0 with hu₀
  have hn : u₀.re ^ 2 + u₀.im ^ 2 = 1 := by
    obtain ⟨-, -, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff (A 0).1).1 (A 0).2
    rw [h0, map_zero, Complex.ofReal_zero, add_zero, Complex.normSq_apply] at hn
    have : u₀.re * u₀.re + u₀.im * u₀.im = 1 := by exact_mod_cast hn
    linarith
  have hc : HasDerivAt (fun s => halfTrace (A s)) (-(r * u₀.im)) 0 := by
    refine HasDerivAt.congr_deriv (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h) ?_
    simp [Complex.mul_re]
  have hT : HasDerivAt (fun s => p (halfTrace (A s)))
      (deriv p (halfTrace (A 0)) * -(r * u₀.im)) 0 := hp.hasDerivAt.comp (0 : ℝ) hc
  have hD' : HasDerivAt (fun s => slideDet (p (halfTrace (A s))) (A s)) _ 0 :=
    (((hT.const_mul 2).mul hc).const_add 1).add (hT.pow 2)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (2 * (p (halfTrace (A s)) : ℂ) * (1 + p (halfTrace (A s)) *
      halfTrace (A s)) + (1 - (p (halfTrace (A s)) : ℂ) ^ 2) * (A s).1 0 0) /
        slideDet (p (halfTrace (A s))) (A s) = (slide (p (halfTrace (A s))) (A s)).1 0 0 := by
    filter_upwards [hD'.continuousAt.eventually_ne hD] with s hs
    exact (slide_apply_zero_zero hs).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ (hev.mono fun _ h => h.symm)
  have h1 := ((hT.ofReal_comp.const_mul 2).mul
    ((hT.ofReal_comp.mul hc.ofReal_comp).const_add 1)).add
      (((hT.ofReal_comp.pow 2).const_sub 1).mul h)
  have h1 := h1.div hD'.ofReal_comp (Complex.ofReal_ne_zero.2 hD)
  refine h1.congr_deriv ?_
  clear h1 hev
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  rw [slide_apply_zero_zero hD, slideSpeed]
  have hD2 : slideDet (p (halfTrace (A 0))) (A 0) =
    1 + 2 * p (halfTrace (A 0)) * halfTrace (A 0) + p (halfTrace (A 0)) ^ 2 := rfl
  rw [hD2] at hD ⊢
  have hu : u₀ = halfTrace (A 0) + u₀.im * Complex.I := (Complex.re_add_im u₀).symm
  have hn' : halfTrace (A 0) ^ 2 + u₀.im ^ 2 = 1 := hn
  rw [← hu₀]
  generalize halfTrace (A 0) = c at *
  generalize p c = t at *
  generalize deriv p c = d at *
  generalize u₀.im = v at *
  have hDc : (1 + 2 * t * c + t ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hD
  have hnc : (c : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast hn'
  rw [hu]
  push_cast
  field_simp
  linear_combination (2 * Complex.I * r * (t * (1 - t ^ 2) + d * (2 * t + c * (1 + t ^ 2)))) * hnc +
    2 * r * v * (d * (t ^ 2 - 1) * (1 - c ^ 2) + t * (c + t) * (1 - t ^ 2)) * Complex.I_sq

/-- The speed is not negative for monotone functions with values between `-1` and `1`. -/
theorem slideSpeed_nonneg (hpm : Monotone p) {c : ℝ} (hp : |p c| ≤ 1) (hc : |c| ≤ 1) :
    0 ≤ slideSpeed p c := by
  have h1 := (sq_le_one_iff_abs_le_one _).2 hp
  have h2 := (sq_le_one_iff_abs_le_one _).2 hc
  refine div_nonneg (add_nonneg (by linarith) ?_) (by nlinarith [sq_nonneg (p c + c)])
  exact mul_nonneg (by linarith) hpm.deriv_nonneg

/-- The speed is positive where the absolute value is less than `1`. -/
theorem slideSpeed_pos (hpm : Monotone p) {c : ℝ} (hp : |p c| < 1) (hc : |c| ≤ 1) :
    0 < slideSpeed p c := by
  have h1 := (sq_lt_one_iff_abs_lt_one _).2 hp
  have h2 := (sq_le_one_iff_abs_le_one _).2 hc
  refine div_pos (add_pos_of_pos_of_nonneg (by linarith) ?_)
    (by nlinarith [sq_nonneg (p c + c), sq_nonneg (p c * c + 1)])
  exact mul_nonneg (by linarith) hpm.deriv_nonneg

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} {a b : Fin g → Γ} {i : Fin g}

/-- The diagonal part of the velocity of a curve of representations, from the upper left entry of
its values `A s` on a group element, if these values start at a diagonal matrix. -/
theorem im_velocity_eq {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {X : Γ → Matrix (Fin 2) (Fin 2) ℂ} (h : HasVelocity ρ X) {γ : Γ} (hA : ∀ s, ρ s γ = A s)
    (h0 : (A 0).1 0 1 = 0)
    (hd : HasDerivAt (fun s => (A s).1 0 0) (r * Complex.I * (A 0).1 0 0) 0) :
    (X γ 0 0).im = r := by
  obtain ⟨-, h2, h3⟩ := su2_normal_form (A 0)
  have h1 := h.hasDerivAt γ 0 0
  simp only [hA] at h1
  have h1 := h1.unique hd
  have h4 : (A 0).1 0 0 ≠ 0 := fun h4 => by simp [h0, h4] at h3
  rw [Matrix.mul_apply, Fin.sum_univ_two, h2, h0, star_zero, neg_zero, mul_zero, add_zero] at h1
  rw [mul_right_cancel₀ h4 h1]
  simp

variable {δ e : ℝ}

/-- **The derivative of the bent side along the abelian representations.** -/
theorem exists_hasVelocity_bentSide (hab : IsStandardGenerators a b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : |e| = 1) (s : ℝ) (x : FreeGroupBasis (Fin g) G) (β : G →* Circle) (θ : Fin g → ℝ) :
    ∃ (σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ) (Y : G → Matrix (Fin 2) (Fin 2) ℂ)
      (X : Γ → Matrix (Fin 2) (Fin 2) ℂ), σ 0 = abelianRep β ∧ HasVelocity σ Y ∧
        HasVelocity (fun r => sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹)
          (σ r ∘ x)) X ∧ (∀ k, Y (x k) = su2Mat (θ k) 0 0) ∧
        (∀ k ≠ i, (X (a k) 0 0).im = θ k ∧ (X (b k) 0 0).im = 0) ∧
        (X (a i) 0 0).im = θ i * slideSpeed (fun c => -(e * bendTime δ s (e * c)))
          (halfTrace (abelianRep β (x i))) ∧
        (X (b i) 0 0).im = -(θ i * slideSpeed (fun c => -(-e * bendTime δ s (-e * c)))
          (halfTrace (abelianRep β (x i)))) := by
  let w : Additive G →+ ℝ := (x.lift fun k => Multiplicative.ofAdd (θ k)).toAdditiveLeft
  have hw : ∀ k, w (Additive.ofMul (x k)) = θ k := fun k => by simp [w]
  obtain ⟨σ, h0, hσ, hY⟩ := exists_hasVelocity_diag (ρ₀ := abelianRep β) (fun γ => by
    simp [abelianRep, Gauge.coe_torusSU2]) w
  obtain ⟨M, hM, -⟩ := exists_velocityMap_basis (exists_contDiff_bentSide hab hδ hδ' he) x
  have hX := hM s β σ _ h0 hY
  let Q : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ :=
    fun A => (bendBy δ (-e) s A)⁻¹
  have hfst := fun r k => sideRep_fst hab (i := i) (P := bendBy δ e s) (Q := Q) (y := σ r ∘ x)
    ((isCommutingPair_bendBy hδ hδ' he s).commute _) k
  have hsnd := fun r k => sideRep_snd hab (i := i) (P := bendBy δ e s) (Q := Q) (y := σ r ∘ x)
    ((isCommutingPair_bendBy hδ hδ' he s).commute _) k
  have hσk : ∀ k, HasDerivAt (fun r => (σ r (x k)).1 0 0)
      (θ k * Complex.I * (σ 0 (x k)).1 0 0) 0 := fun k => by
    refine (hY.hasDerivAt (x k) 0 0).congr_deriv ?_
    simp [hw, coe_diagI, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨σ, _, _, h0, hY, hX, fun k => ?_, fun k hk => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hw]
    ext p q
    fin_cases p <;> fin_cases q <;> simp [su2Mat, coe_diagI]
  · exact im_velocity_eq hX (fun r => (hfst r k).trans (update_of_ne hk ..)) (hσ 0 _) (hσk k)
  · refine im_velocity_eq hX (fun r => (hsnd r k).trans (update_of_ne hk ..)) ?_ ?_
    · simp
    · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
  · have hD := (slideDet_bendTime_pos hδ hδ' he s (σ 0 (x i))).ne'
    rw [← h0]
    refine im_velocity_eq hX (fun r => (hfst r i).trans (update_self ..)) ?_ ?_
    · exact (slide_apply_zero_one hD).trans (by rw [hσ, mul_zero, zero_div])
    · exact hasDerivAt_slide (A := fun r => σ r (x i))
        ((contDiff_neg_mul_bendTime δ e s).differentiable (by simp) _) (hσ 0 _) (hσk i) hD
  · have hD := (slideDet_bendTime_pos hδ hδ' (e := -e) (by rwa [abs_neg]) s (σ 0 (x i))).ne'
    rw [← h0]
    have h1 := (hasDerivAt_slide (A := fun r => σ r (x i))
      ((contDiff_neg_mul_bendTime δ (-e) s).differentiable (by simp) _) (hσ 0 _) (hσk i) hD).star
    refine im_velocity_eq hX (fun r => (hsnd r i).trans (update_self ..)) ?_ ?_
    · obtain ⟨-, h2, -⟩ := su2_normal_form (bendBy δ (-e) s (σ 0 (x i)))
      have h3 : (bendBy δ (-e) s (σ 0 (x i))).1 0 1 = 0 :=
        (slide_apply_zero_one hD).trans (by rw [hσ, mul_zero, zero_div])
      change ((bendBy δ (-e) s (σ 0 (x i)))⁻¹).1 0 1 = 0
      rw [coe_inv, star_apply, h2, h3]
      simp
    · refine h1.congr_deriv ?_
      change _ = _ * ((bendBy δ (-e) s (σ 0 (x i)))⁻¹).1 0 0
      rw [coe_inv, star_apply]
      simp [bendBy]

/-! ### Matrices of angles -/

/-- The angles of the representations on the side of a slope, from those of the letters: the handle
`i` has the angles `X θ` and `Y θ`, every other one `θ` and `0`. -/
def sideMatrix (i : Fin g) (X Y : ℝ) : Matrix (Fin g × Fin 2) (Fin g) ℝ :=
  of fun r k => if r.1 = k then (if k = i then ![X, Y] else ![1, 0]) r.2 else 0

/-- The matrices of the two sides, the second one with the sign `-1`, beside each other. -/
def pairMatrix (D D' : Matrix (Fin g × Fin 2) (Fin g) ℝ) :
    Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ :=
  of fun r s => Sum.elim (D r) (fun k => -D' r k) ((sides g).symm s)

/-- The bent side has such a matrix. -/
theorem hasAngleMatrix_bentSide (hab : IsStandardGenerators a b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : |e| = 1) (s : ℝ) (x : FreeGroupBasis (Fin g) G) (β : G →* Circle) :
    HasAngleMatrix (standardTuple a b) (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ =>
      sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹) (σ ∘ x)) x (abelianRep β)
        (sideMatrix i (slideSpeed (fun c => -(e * bendTime δ s (e * c)))
          (halfTrace (abelianRep β (x i))))
            (-slideSpeed (fun c => -(-e * bendTime δ s (-e * c)))
              (halfTrace (abelianRep β (x i))))) := by
  intro θ
  obtain ⟨σ, Y, X, h0, hY, hX, hYθ, hk, hi, hi'⟩ :=
    exists_hasVelocity_bentSide hab hδ hδ' he s x β θ (i := i)
  refine ⟨σ, Y, X, h0, hY, hX, hYθ, fun ⟨k, l⟩ => ?_⟩
  have h1 : (sideMatrix i (slideSpeed (fun c => -(e * bendTime δ s (e * c)))
      (halfTrace (abelianRep β (x i)))) (-slideSpeed (fun c => -(-e * bendTime δ s (-e * c)))
        (halfTrace (abelianRep β (x i)))) *ᵥ θ) (k, l) = (if k = i then
          ![slideSpeed (fun c => -(e * bendTime δ s (e * c))) (halfTrace (abelianRep β (x i))),
            -slideSpeed (fun c => -(-e * bendTime δ s (-e * c))) (halfTrace (abelianRep β (x i)))]
              else ![1, 0]) l * θ k := by
    simp [sideMatrix, mulVec, dotProduct]
  rw [h1]
  rcases eq_or_ne k i with rfl | hne
  · fin_cases l
    · simpa [standardTuple, mul_comm] using hi
    · simpa [standardTuple, mul_comm] using hi'
  · fin_cases l
    · simpa [standardTuple, hne] using (hk k hne).1
    · simpa [standardTuple, hne] using (hk k hne).2

/-- The matrix of a pair of sides, of which the second one is that of a slope, as a function of this
slope. -/
theorem pairMatrix_sideMatrix (D : Matrix (Fin g × Fin 2) (Fin g) ℝ) (i : Fin g) (X Y : ℝ) :
    pairMatrix D (sideMatrix i X Y) = updateCol (pairMatrix D (sideMatrix i 0 0))
      (sides g (Sum.inr i)) fun r => if r.1 = i then -![X, Y] r.2 else 0 := by
  ext r s
  obtain ⟨s, rfl⟩ := (sides g).surjective s
  simp only [updateCol_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases s with k | k
  · simp [pairMatrix]
  · rcases eq_or_ne k i with rfl | hk
    · by_cases hr : r.1 = k <;> simp [pairMatrix, sideMatrix, hr]
    · simp [pairMatrix, sideMatrix, hk]

/-- The determinant is a linear function of the slope. -/
theorem det_pairMatrix_sideMatrix (D : Matrix (Fin g × Fin 2) (Fin g) ℝ) (i : Fin g) (X Y : ℝ) :
    (pairMatrix D (sideMatrix i X Y)).det = X * (pairMatrix D (sideMatrix i 1 0)).det -
      Y * (pairMatrix D (sideMatrix i 0 (-1))).det := by
  rw [pairMatrix_sideMatrix, pairMatrix_sideMatrix D i 1 0, pairMatrix_sideMatrix D i 0 (-1),
    sub_eq_add_neg, ← neg_mul, ← det_updateCol_smul, ← det_updateCol_smul, ← det_updateCol_add]
  congr 2
  funext ⟨k, l⟩
  by_cases hk : k = i <;> fin_cases l <;> simp [hk]

open Casson Casson.IsCassonOrientation in
/-- The exponent sums of a homomorphism to a free group that sends the handles other than `i` to
`x k` and `1`. -/
theorem exponentSum_eq_sideMatrix (x : FreeGroupBasis (Fin g) G) {j : Γ →* G} {m n : ℤ}
    (ha : ∀ k ≠ i, j (a k) = x k) (hb : ∀ k ≠ i, j (b k) = 1)
    (hm : exponentSum x (j (a i)) = Pi.single i m) (hn : exponentSum x (j (b i)) = Pi.single i n) :
    (of fun r k => (exponentSum x (j (standardTuple a b r)) k : ℝ)) = sideMatrix i m n := by
  ext ⟨k, l⟩ q
  rcases eq_or_ne k i with rfl | hk <;> rcases eq_or_ne k q with rfl | hq <;> fin_cases l
  all_goals simp_all [standardTuple, sideMatrix, exponentSum_basis, exponentSum_one]

/-- **The condition on the angles for the bent side.**  If the determinants of the angles of another
side and of the two sides at the end have the sign `(-1) ^ g`, so has that of this side and of the
bent side, at every time. -/
theorem exists_angleMatrix_bentSide {G₁ : Type*} [Group G₁] (hab : IsStandardGenerators a b)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s : ℝ) (x : FreeGroupBasis (Fin g) G)
    (β : G →* Circle)
    {f : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {x₁ : FreeGroupBasis (Fin g) G₁} {σ₁ : G₁ →* specialUnitaryGroup (Fin 2) ℂ}
    {D : Matrix (Fin g × Fin 2) (Fin g) ℝ} (hf : HasAngleMatrix (standardTuple a b) f x₁ σ₁ D)
    (h₁ : 0 < (-1) ^ g * (pairMatrix D (sideMatrix i 1 0)).det)
    (h₂ : 0 < (-1) ^ g * (pairMatrix D (sideMatrix i 0 (-1))).det) :
    ∃ D' : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ,
      HasAngleMatrix (standardTuple a b) f x₁ σ₁ (of fun p j => D' p (sides g (Sum.inl j))) ∧
      HasAngleMatrix (standardTuple a b) (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ =>
        sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹) (σ ∘ x)) x (abelianRep β)
          (of fun p j => -D' p (sides g (Sum.inr j))) ∧ 0 < (-1) ^ g * D'.det := by
  set c := halfTrace (abelianRep β (x i))
  have hc : |c| ≤ 1 := abs_le.2 ⟨neg_one_le_halfTrace _, halfTrace_le_one _⟩
  have habs : ∀ {e : ℝ}, |e| = 1 → |-(e * bendTime δ s (e * c))| = bendTime δ s (e * c) :=
    fun he => by rw [abs_neg, abs_mul, he, one_mul, abs_of_nonneg (bendTime_nonneg hδ.le hδ' s _)]
  have he' : |-e| = 1 := by rwa [abs_neg]
  have hm := monotone_neg_mul_bendTime hδ.le he s
  have hm' := monotone_neg_mul_bendTime hδ.le he' s
  have hX := slideSpeed_nonneg hm ((habs he).trans_le (bendTime_le_one hδ.le hδ' s _)) hc
  have hY := slideSpeed_nonneg hm' ((habs he').trans_le (bendTime_le_one hδ.le hδ' s _)) hc
  refine ⟨pairMatrix D (sideMatrix i (slideSpeed (fun c => -(e * bendTime δ s (e * c))) c)
    (-slideSpeed (fun c => -(-e * bendTime δ s (-e * c))) c)), ?_, ?_, ?_⟩
  · convert hf using 1
    ext p j
    simp [pairMatrix]
  · convert hasAngleMatrix_bentSide hab hδ hδ' he s x β (i := i) using 1
    ext p j
    simp [pairMatrix, c]
  · rw [det_pairMatrix_sideMatrix, neg_mul, sub_neg_eq_add, mul_add, mul_left_comm,
      mul_left_comm ((-1) ^ g)]
    rcases lt_or_ge (-1 / 2) (e * c) with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (slideSpeed_pos hm
        ((habs he).trans_lt (bendTime_lt_one hδ hδ' s h)) hc) h₁) (mul_nonneg hY h₂.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hX h₁.le) (mul_pos (slideSpeed_pos hm'
        ((habs he').trans_lt (bendTime_lt_one hδ hδ' s (by linarith))) hc) h₂)

end ComparisonTheorems.Walker.Sweep

end
