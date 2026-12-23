/-
The derivative of the equation for a common value of two families of representations.
-/
import Canon.Lemmas.Walker.WallCrossing.Equation
import Canon.Lemmas.Walker.WallCrossing.FrameOfFamily

/-!
# The equation for a common value of two families

Two families of representations of a surface group meet at a common value.  The equation for the
common values has three more unknowns, which move the letters of a handle, and three more
conditions, which fix a representation in its conjugacy class.  The determinant of its derivative at
a solution is, up to a sign, that of the matrix whose sign is the sign of the meeting.

## Main definitions

* `ComparisonTheorems.Walker.gaugedEquation`: the equation.
* `ComparisonTheorems.Walker.moveVelocities`, `ComparisonTheorems.Walker.gaugeLin`: the derivatives in the three
  unknowns and of the three conditions.

## Main results

* `ComparisonTheorems.Walker.fderiv_gaugedEquation`: the derivative.
* `ComparisonTheorems.Walker.det_eq_det_meetingMatrix`: its determinant.
-/

open Matrix SU2Rep WittenVolume Casson.HeegaardSign Casson.IsCassonOrientation Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ : Type*} [Group Γ] {a b : Fin g → Γ}

/-- The coordinates in `su(2)` of a curve of matrices. -/
theorem hasDerivAt_su2CoordLin {M : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {D : Matrix (Fin 2) (Fin 2) ℂ}
    {t₀ : ℝ} (h : ∀ i j, HasDerivAt (fun t => M t i j) (D i j) t₀) (l : Fin 3) :
    HasDerivAt (fun t => su2CoordLin l (M t)) (su2CoordLin l D) t₀ := by
  fin_cases l
  exacts [Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (h 0 0),
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ (h 0 1),
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (h 0 1)]

/-- The velocity of a family of representations is linear in the direction. -/
theorem familyVelocity_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : (ι → ℝ) → Γ →* specialUnitaryGroup (Fin 2) ℂ) (y v : ι → ℝ) :
    familyVelocity σ y v = ∑ p, v p • familyVelocity σ y (Pi.single p 1) := by
  funext γ
  have h : (Matrix.of fun i j => fderiv ℝ (fun z => (σ z γ).1 i j) y v) =
      ∑ p, v p • Matrix.of fun i j => fderiv ℝ (fun z => (σ z γ).1 i j) y (Pi.single p 1) := by
    ext i j
    rw [Matrix.sum_apply]
    conv_lhs => rw [of_apply, ← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_apply, of_apply, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, familyVelocity, h, Finset.sum_mul, smul_mul_assoc]

/-- A product of three curves in `SU(2)`, of which the second starts at `1` and the first and the
third at the same point. -/
theorem hasDerivAt_mul_mul_inv {P Q : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {m : ℝ → specialUnitaryGroup (Fin 2) ℂ} {X Y : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hP : HasVelocity P X) (hQ : HasVelocity Q Y) (h0 : P 0 = Q 0)
    (hm0 : m 0 = 1) (hm : ∀ i j, HasDerivAt (fun t => (m t).1 i j) (V i j) 0) (γ : Γ)
    (i j : Fin 2) : HasDerivAt (fun t => (P t γ * m t * (Q t γ)⁻¹).1 i j)
      ((X γ + (Q 0 γ).1 * V * (Q 0 γ)⁻¹.1 - Y γ) i j) 0 := by
  have h1 := hasDerivAt_mul_apply (hasDerivAt_mul_apply (hP.hasDerivAt γ) hm)
    (hasDerivAt_inv_apply (hQ.hasDerivAt γ)) i j
  have h2 : (Q 0 γ).1 * (Q 0 γ)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (Q 0 γ))
  have h3 : star (Y γ * (Q 0 γ).1) = (Q 0 γ)⁻¹.1 * -Y γ := by
    rw [star_mul, hQ.star_eq_neg]
    rfl
  have h4 : ((X γ * (P 0 γ).1 * (m 0).1 + (P 0 γ).1 * V) * (Q 0 γ)⁻¹.1 +
      (P 0 γ * m 0).1 * star (Y γ * (Q 0 γ).1) : Matrix (Fin 2) (Fin 2) ℂ) =
      X γ + (Q 0 γ).1 * V * (Q 0 γ)⁻¹.1 - Y γ := by
    rw [h3, hm0, h0, mul_one, OneMemClass.coe_one, mul_one, Matrix.add_mul, Matrix.mul_assoc (X γ),
      h2, mul_one, ← Matrix.mul_assoc (Q 0 γ).1, h2, one_mul, sub_eq_add_neg]
  exact h1.congr_deriv (congrFun (congrFun h4 i) j)

/-- The velocity of a move of the letters. -/
theorem hasDerivAt_letterMove (i : Fin g) (q : Fin 2) (v : ℂ) (μ : Fin 3 → ℝ) (p : Fin g × Fin 2)
    (j k : Fin 2) : HasDerivAt (fun t : ℝ => (letterMove i q v (t • μ) p).1 j k)
      (su2Mat (moveParam i q v μ (p, 0)) (moveParam i q v μ (p, 1)) (moveParam i q v μ (p, 2)) j k)
      0 := by
  have h : ∀ t : ℝ, letterMove i q v (t • μ) p = su2Curve (fun c => moveParam i q v μ (p, c)) t :=
    fun t => by
      rw [letterMove, genFamily, Pi.one_apply, mul_one, map_smul]
      exact su2Curve_smul (fun c => moveParam i q v μ (p, c)) t
  simp only [h]
  exact hasDerivAt_su2Curve _ j k

/-- The entries of a move of the letters are smooth. -/
theorem contDiff_letterMove (i : Fin g) (q : Fin 2) (v : ℂ) (p : Fin g × Fin 2) (j k : Fin 2) :
    ContDiff ℝ ∞ fun μ => (letterMove i q v μ p).1 j k := by
  have h := (contDiff_wordFamily (1 : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
    (FreeGroup.of p) j k).comp (moveParam i q v).toContinuousLinearMap.contDiff
  simpa [wordFamily, letterMove, Function.comp_def] using h

/-- The equation for the common values of two families of representations: `P'` is the first family,
`Q` the second one, and the representations `P` fix the gauge. -/
def gaugedEquation (a b : Fin g → Γ) (i : Fin g) (q : Fin 2) (v : ℂ)
    (P' P Q : (Fin g × Fin 3 → ℝ) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (x : Slot g ⊕ Fin 3 → ℝ) : Slot g ⊕ Fin 3 → ℝ :=
  Sum.elim
    (fun s => su2CoordLin s.2 (P' (firstSide g x) (standardTuple a b s.1) *
      letterMove i q v (movePart g x) s.1 * (Q (secondSide g x) (standardTuple a b s.1))⁻¹).1)
    ![((P (firstSide g x) (handle (standardTuple a b) i)).1 0 1).im,
      ((P (firstSide g x) (standardTuple a b (i, q))).1 0 1).re,
      ((P (firstSide g x) (standardTuple a b (i, q))).1 0 1).im]

section

variable {i : Fin g} {q : Fin 2} {v : ℂ}
  {P' P Q : (Fin g × Fin 3 → ℝ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- The equation is smooth. -/
theorem contDiff_gaugedEquation (hP' : ∀ γ j k, ContDiff ℝ ∞ fun ξ => (P' ξ γ).1 j k)
    (hP : ∀ γ j k, ContDiff ℝ ∞ fun ξ => (P ξ γ).1 j k)
    (hQ : ∀ γ j k, ContDiff ℝ ∞ fun ξ => (Q ξ γ).1 j k) :
    ContDiff ℝ ∞ (gaugedEquation a b i q v P' P Q) := by
  have h1 := (firstSide g).toContinuousLinearMap.contDiff (n := ∞)
  have h2 := (secondSide g).toContinuousLinearMap.contDiff (n := ∞)
  have h3 := (movePart g).toContinuousLinearMap.contDiff (n := ∞)
  refine contDiff_pi.2 fun s => ?_
  rcases s with s | l
  · have h4 : ∀ j k, ContDiff ℝ ∞ fun x => (P' (firstSide g x) (standardTuple a b s.1) *
        letterMove i q v (movePart g x) s.1 *
          (Q (secondSide g x) (standardTuple a b s.1))⁻¹).1 j k := by
      have h5 : ContDiff ℝ ∞ fun x j k => (P' (firstSide g x) (standardTuple a b s.1)).1 j k :=
        contDiff_pi.2 fun j => contDiff_pi.2 fun k => (hP' _ j k).comp h1
      have h6 : ContDiff ℝ ∞ fun x j k => (letterMove i q v (movePart g x) s.1).1 j k :=
        contDiff_pi.2 fun j => contDiff_pi.2 fun k => (contDiff_letterMove i q v s.1 j k).comp h3
      have h7 : ContDiff ℝ ∞ fun x j k => ((Q (secondSide g x) (standardTuple a b s.1))⁻¹).1 j k :=
        contDiff_pi.2 fun j => contDiff_pi.2 fun k => by
          simp only [← map_inv]
          exact (hQ _ j k).comp h2
      exact fun j k => contDiff_pi.1 (contDiff_pi.1
        (contDiff_entries_mul (contDiff_entries_mul h5 h6) h7) j) k
    obtain ⟨p, l⟩ := s
    fin_cases l
    exacts [Complex.imCLM.contDiff.comp (h4 0 0), Complex.reCLM.contDiff.comp (h4 0 1),
      Complex.imCLM.contDiff.comp (h4 0 1)]
  · fin_cases l
    exacts [Complex.imCLM.contDiff.comp ((hP _ 0 1).comp h1),
      Complex.reCLM.contDiff.comp ((hP _ 0 1).comp h1),
      Complex.imCLM.contDiff.comp ((hP _ 0 1).comp h1)]

/-- The velocities of the moves of the letters at the representation `ρ`. -/
def moveVelocities (a b : Fin g → Γ) (i : Fin g) (q : Fin 2) (v : ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : Matrix (Slot g) (Fin 3) ℝ :=
  Matrix.of fun s l => su2CoordLin s.2 ((ρ (standardTuple a b s.1)).1 *
    su2Mat (moveParam i q v (Pi.single l 1) (s.1, 0)) (moveParam i q v (Pi.single l 1) (s.1, 1))
      (moveParam i q v (Pi.single l 1) (s.1, 2)) * (ρ (standardTuple a b s.1))⁻¹.1)

/-- The derivatives of the conditions that fix the gauge, on a function on the group `Γ`. -/
def gaugeLin (a b : Fin g → Γ) (i : Fin g) (q : Fin 2) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (X : Γ → Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![((X (handle (standardTuple a b) i) * (ρ (handle (standardTuple a b) i)).1) 0 1).im,
    ((X (standardTuple a b (i, q)) * (ρ (standardTuple a b (i, q))).1) 0 1).re,
    ((X (standardTuple a b (i, q)) * (ρ (standardTuple a b (i, q))).1) 0 1).im]

/-- The velocities of the moves are linear in the parameters. -/
theorem moveVelocities_mulVec (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (μ : Fin 3 → ℝ)
    (s : Slot g) : (moveVelocities a b i q v ρ *ᵥ μ) s =
      su2CoordLin s.2 ((ρ (standardTuple a b s.1)).1 *
        su2Mat (moveParam i q v μ (s.1, 0)) (moveParam i q v μ (s.1, 1))
          (moveParam i q v μ (s.1, 2)) * (ρ (standardTuple a b s.1))⁻¹.1) := by
  have h : su2Mat (moveParam i q v μ (s.1, 0)) (moveParam i q v μ (s.1, 1))
      (moveParam i q v μ (s.1, 2)) = ∑ l, μ l •
        su2Mat (moveParam i q v (Pi.single l 1) (s.1, 0)) (moveParam i q v (Pi.single l 1) (s.1, 1))
          (moveParam i q v (Pi.single l 1) (s.1, 2)) := by
    have h1 : ∀ c, moveParam i q v μ c = ∑ l, μ l * moveParam i q v (Pi.single l 1) c := fun c => by
      conv_lhs => rw [pi_eq_sum_univ' μ]
      simp [map_sum, Finset.sum_apply]
    simp only [h1, smul_su2Mat, Fin.sum_univ_three]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [su2Mat] <;> ring
  rw [h]
  simp only [Matrix.mul_sum, Matrix.sum_mul, map_sum, Matrix.mul_smul, Matrix.smul_mul, map_smul,
    smul_eq_mul, mulVec, dotProduct, moveVelocities, of_apply, mul_comm]

/-- **The derivative of the equation** at a solution. -/
theorem fderiv_gaugedEquation (hP' : ∀ γ j k, ContDiff ℝ ∞ fun ξ => (P' ξ γ).1 j k)
    (hP : ∀ γ j k, ContDiff ℝ ∞ fun ξ => (P ξ γ).1 j k)
    (hQ : ∀ γ j k, ContDiff ℝ ∞ fun ξ => (Q ξ γ).1 j k) {x : Slot g ⊕ Fin 3 → ℝ}
    (h : P' (firstSide g x) = Q (secondSide g x)) (hm : movePart g x = 0)
    (y : Slot g ⊕ Fin 3 → ℝ) :
    fderiv ℝ (gaugedEquation a b i q v P' P Q) x y = Sum.elim
      (fun s => slotCoords a b (familyVelocity P' (firstSide g x) (firstSide g y)) s +
        (moveVelocities a b i q v (Q (secondSide g x)) *ᵥ movePart g y) s -
          slotCoords a b (familyVelocity Q (secondSide g x) (secondSide g y)) s)
      (gaugeLin a b i q (P (firstSide g x))
        (familyVelocity P (firstSide g x) (firstSide g y))) := by
  have hd : ∀ {R : (Fin g × Fin 3 → ℝ) → Γ →* specialUnitaryGroup (Fin 2) ℂ} (ξ η),
      (∀ γ j k, ContDiff ℝ ∞ fun ξ => (R ξ γ).1 j k) →
      HasVelocity (fun t : ℝ => R (ξ + t • η)) (familyVelocity R ξ η) := fun ξ η hR =>
    hasVelocity_line (fun γ j k => (hR γ j k).contDiffAt.differentiableAt (by simp)) η
  have h1 : HasDerivAt (fun t : ℝ => gaugedEquation a b i q v P' P Q (x + t • y))
      (fderiv ℝ (gaugedEquation a b i q v P' P Q) x y) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    have h3 : HasFDerivAt (gaugedEquation a b i q v P' P Q)
        (fderiv ℝ (gaugedEquation a b i q v P' P Q) x) ((fun t : ℝ => x + t • y) 0) := by
      simpa using ((contDiff_gaugedEquation hP' hP hQ).contDiffAt.differentiableAt
        (by simp)).hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h2
  refine h1.unique (hasDerivAt_pi.2 fun s => ?_)
  rcases s with s | l
  · have h4 := hasDerivAt_su2CoordLin (hasDerivAt_mul_mul_inv
      (hd (firstSide g x) (firstSide g y) hP') (hd (secondSide g x) (secondSide g y) hQ)
      (by simpa using h) (by rw [zero_smul, letterMove_zero]; rfl)
      (hasDerivAt_letterMove i q v (movePart g y) s.1) (standardTuple a b s.1)) s.2
    rw [zero_smul, add_zero, map_sub, map_add, ← moveVelocities_mulVec] at h4
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [gaugedEquation, Sum.elim_inl, map_add, map_smul, hm, zero_add]
  · have h4 : ∀ γ, HasDerivAt (fun t : ℝ => (P (firstSide g x + t • firstSide g y) γ).1 0 1)
        ((familyVelocity P (firstSide g x) (firstSide g y) γ * (P (firstSide g x) γ).1) 0 1) 0 :=
      fun γ => by
        have h5 := (hd (firstSide g x) (firstSide g y) hP).hasDerivAt γ 0 1
        rwa [zero_smul, add_zero] at h5
    simp only [gaugedEquation, Sum.elim_inr, map_add, map_smul]
    fin_cases l
    exacts [Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h4 _),
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h4 _),
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h4 _)]

end

/-- The parts of the vectors of the standard basis of the unknowns. -/
theorem parts_single (j : ((Fin g × Fin 3) ⊕ (Fin g × Fin 3)) ⊕ Fin 3) :
    firstSide g (Pi.single ((sideSlots g).sumCongr (Equiv.refl _) j) 1) =
        (fun p => if j = Sum.inl (Sum.inl p) then 1 else 0) ∧
      secondSide g (Pi.single ((sideSlots g).sumCongr (Equiv.refl _) j) 1) =
        (fun p => if j = Sum.inl (Sum.inr p) then 1 else 0) ∧
      movePart g (Pi.single ((sideSlots g).sumCongr (Equiv.refl _) j) 1) =
        fun l => if j = Sum.inr l then 1 else 0 := by
  have h : ∀ k : ((Fin g × Fin 3) ⊕ (Fin g × Fin 3)) ⊕ Fin 3,
      (Pi.single ((sideSlots g).sumCongr (Equiv.refl (Fin 3)) j) 1 : Slot g ⊕ Fin 3 → ℝ)
        ((sideSlots g).sumCongr (Equiv.refl _) k) = if j = k then 1 else 0 := fun k => by
    simp only [Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, eq_comm]
  exact ⟨funext fun p => h (Sum.inl (Sum.inl p)), funext fun p => h (Sum.inl (Sum.inr p)),
    funext fun l => h (Sum.inr l)⟩

/-- The determinant of a linear map whose matrix is, up to signs of columns, that of the linearised
equation at a meeting. -/
theorem det_eq_det_meetingMatrix {D₁ D₂ : Matrix (Slot g) (Fin g × Fin 3) ℝ}
    {N : Matrix (Slot g) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin g × Fin 3) ℝ} {c : ℝ} (hc : c * c = 1)
    {T : (Slot g ⊕ Fin 3 → ℝ) →ₗ[ℝ] Slot g ⊕ Fin 3 → ℝ}
    (hs : ∀ x s, T x (Sum.inl s) =
      (D₁ *ᵥ firstSide g x) s + (N *ᵥ movePart g x) s - (D₂ *ᵥ secondSide g x) s)
    (hl : ∀ x l, T x (Sum.inr l) = (P *ᵥ firstSide g x) l) :
    T.det = (-1) ^ g * c * (meetingMatrix D₁ D₂ (c • N) P 0).det := by
  set e := (sideSlots g).sumCongr (Equiv.refl (Fin 3)) with he
  have h : LinearMap.toMatrix' T = meetingMatrix D₁ D₂ (c • N) P 0 *
      (fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (c • (1 : Matrix (Fin 3) (Fin 3) ℝ))).submatrix
        e.symm e.symm := by
    rw [meetingMatrix, submatrix_mul_equiv, fromBlocks_multiply]
    ext i j
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨h1, h2, h3⟩ := parts_single j
    rw [LinearMap.toMatrix'_apply, submatrix_apply, e.symm_apply_apply]
    rcases i with i | i <;> [rw [hs]; rw [hl]] <;> rw [he, h1] <;> [rw [h2, h3]; skip] <;>
      rcases j with (j | j) | j <;>
      simp [mulVec, dotProduct, fromCols_mul_fromBlocks, smul_smul, hc]
  rw [← LinearMap.det_toMatrix', h, det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₁₂, det_one, one_mul, det_neg, det_one, mul_one, det_smul, det_one, mul_one,
    Fintype.card_fin, mul_comm]
  congr 1
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm g, pow_mul]
  norm_num
  rw [pow_three, hc, mul_one]


/-- The derivatives of the gauge conditions are linear. -/
theorem gaugeLin_sum {ι : Type*} (t : Finset ι) (i : Fin g) (q : Fin 2)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (r : ι → ℝ) (X : ι → Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    gaugeLin a b i q ρ (∑ p ∈ t, r p • X p) = ∑ p ∈ t, r p • gaugeLin a b i q ρ (X p) := by
  funext l
  simp only [gaugeLin, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, smul_mul_assoc,
    Matrix.sum_apply, Matrix.smul_apply]
  fin_cases l <;> simp

/-- The determinant of the gauge conditions on the velocities of conjugation. -/
theorem det_gaugeLin_orbitCocycle {i : Fin g} {q : Fin 2} {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : (ρ (standardTuple a b (i, q))).1 0 1 = 0) :
    (Matrix.of fun l l' => gaugeLin a b i q ρ (orbitCocycle ρ l') l).det =
      8 * ((ρ (handle (standardTuple a b) i)).1 0 1).re *
        ((ρ (standardTuple a b (i, q))).1 0 0).im ^ 2 := by
  have h1 : ∀ (γ : Γ) (l : Fin 3), (orbitCocycle ρ l γ * (ρ γ).1) 0 1 =
      (Casson.IsCassonOrientation.su2Basis l * (ρ γ).1 -
        (ρ γ).1 * Casson.IsCassonOrientation.su2Basis l) 0 1 := fun γ l => by
    rw [orbitCocycle, Matrix.sub_mul, Matrix.mul_assoc ((ρ γ).1 * _), coe_inv_mul_self, mul_one]
  have h2 := (su2_normal_form (ρ (handle (standardTuple a b) i))).1
  have h3 := (su2_normal_form (ρ (standardTuple a b (i, q)))).1
  simp only [gaugeLin, h1, det_fin_three, of_apply, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Casson.IsCassonOrientation.su2Basis, su2Mat, h, h2, h3]
  simp
  ring

end ComparisonTheorems.Walker

end
