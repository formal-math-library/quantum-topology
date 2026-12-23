/-
Velocities of the images of the representations of a free group near a diagonal one.
-/
import Canon.Lemmas.Walker.Passage.Homology
import Canon.Lemmas.Walker.Passage.Reducible
import Canon.Lemmas.Walker.Stability.Pairs
import Canon.Lemmas.Walker.WallCrossing.EquationZero
import Canon.Lemmas.Walker.WallCrossing.Normalise
import Canon.Lemmas.Walker.WallCrossing.TorusLinear

/-!
# Velocities near a diagonal representation

The representations of a free group in `SU(2)` near a diagonal one have the coordinates of their
letters as parameters.  Let `φ` be a map of representations that commutes with conjugation.  To
first order, the diagonal entries of the image are a linear function of those of the letters, and
the upper right entries are a complex linear function of those of the letters.

## Main definition

* `ComparisonTheorems.Walker.HasAngleMatrix`: the derivative on diagonal representations.

## Main results

* `ComparisonTheorems.Walker.exists_parts_familyVelocity`: the velocities of the images.
* `ComparisonTheorems.Walker.hasAngleMatrix_of_comp`: the diagonal entries for restrictions.
* `ComparisonTheorems.Walker.map_direction_conj`: the velocities of conjugation.
-/

open Matrix SU2Rep Casson Casson.IsCassonOrientation
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ G : Type*} [Group Γ] [Group G]

/-- Conjugation by a diagonal matrix keeps the diagonal entries and turns the other ones. -/
theorem torusSU2_mul_mul_inv (z : Circle) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (Gauge.torusSU2 z).1 * M * (Gauge.torusSU2 z)⁻¹.1 =
      !![M 0 0, (z : ℂ) ^ 2 * M 0 1; ((z⁻¹ : Circle) : ℂ) ^ 2 * M 1 0, M 1 1] := by
  have h2 : (Gauge.torusSU2 z)⁻¹.1 = diagonal ![((z⁻¹ : Circle) : ℂ), ((z⁻¹⁻¹ : Circle) : ℂ)] := by
    rw [← Gauge.coe_torusSU2, map_inv]
  have h3 : (z : ℂ) * (z : ℂ)⁻¹ = 1 := mul_inv_cancel₀ z.coe_ne_zero
  rw [h2, Gauge.coe_torusSU2, inv_inv]
  ext p q
  rw [mul_diagonal, diagonal_mul]
  fin_cases p <;> fin_cases q <;> simp
  · linear_combination M 0 0 * h3
  · ring
  · ring
  · linear_combination M 1 1 * h3

/-- A diagonal matrix of `SU(2)` that turns the upper right entries by a right angle. -/
def turnMatrix : specialUnitaryGroup (Fin 2) ℂ := Gauge.torusSU2 (Circle.exp (Real.pi / 4))

/-- Conjugation by `turnMatrix`. -/
theorem turnMatrix_mul_mul_inv (M : Matrix (Fin 2) (Fin 2) ℂ) :
    turnMatrix.1 * M * turnMatrix⁻¹.1 =
      !![M 0 0, Complex.I * M 0 1; -Complex.I * M 1 0, M 1 1] := by
  have h1 : ∀ s : ℝ, (Circle.exp s : ℂ) ^ 2 = Complex.exp (2 * s * Complex.I) := fun s => by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [turnMatrix, torusSU2_mul_mul_inv, ← Circle.exp_neg, h1, h1]
  have h2 : (2 * ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = Real.pi / 2 * Complex.I := by
    push_cast
    ring
  have h3 : (2 * ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) = -(Real.pi / 2 * Complex.I) := by
    push_cast
    ring
  rw [h2, h3, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- The quarter turn of the coordinates of the letters is a conjugation. -/
theorem conj_turnMatrix_nearRep (x : FreeGroupBasis (Fin g) G)
    {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0)
    (ξ : Fin g × Fin 3 → ℝ) :
    SU2Rep.conj turnMatrix (nearRep x σ₀ ξ) = nearRep x σ₀ (quarterTurn ξ) := by
  refine x.ext_hom _ _ fun j => ?_
  have h1 : turnMatrix * σ₀ (x j) * turnMatrix⁻¹ = σ₀ (x j) :=
    DFunLike.congr_fun (conj_torusSU2_eq hσ₀ (Circle.exp (Real.pi / 4))) (x j)
  have h2 : turnMatrix * su2Curve (fun l => ξ (j, l)) 1 * turnMatrix⁻¹ =
      su2Curve (fun l => quarterTurn ξ (j, l)) 1 := by
    refine Subtype.ext ?_
    have h3 : quarterTurn ξ (j, 0) = ξ (j, 0) := rfl
    have h4 : quarterTurn ξ (j, 1) = -ξ (j, 2) := by simp [quarterTurn, ofParts, offPart]
    have h5 : quarterTurn ξ (j, 2) = ξ (j, 1) := by simp [quarterTurn, ofParts, offPart]
    rw [Submonoid.coe_mul, Submonoid.coe_mul, turnMatrix_mul_mul_inv, su2Curve_coe, su2Curve_coe,
      h3, h4, h5, neg_sq, add_right_comm (ξ (j, 0) ^ 2)]
    set c := curveFactor (ξ (j, 0) ^ 2 + ξ (j, 2) ^ 2 + ξ (j, 1) ^ 2) 1
    ext p q
    fin_cases p <;> fin_cases q <;> simp [su2Mat]
    · linear_combination (c * ξ (j, 2) : ℂ) * Complex.I_sq
    · linear_combination (-c * ξ (j, 2) : ℂ) * Complex.I_sq
  have h3 : SU2Rep.conj turnMatrix (nearRep x σ₀ ξ) (x j) =
      turnMatrix * nearRep x σ₀ ξ (x j) * turnMatrix⁻¹ := rfl
  rw [h3, nearRep_apply, nearRep_apply, genFamily, genFamily, ← h2]
  conv_rhs => rw [← h1]
  group

/-- The velocity of the representations with the coordinates `t • v`. -/
theorem hasVelocity_nearRep (x : FreeGroupBasis (Fin g) G)
    (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ) (v : Fin g × Fin 3 → ℝ) :
    HasVelocity (fun t : ℝ => nearRep x σ₀ (t • v)) (familyVelocity (nearRep x σ₀) 0 v) := by
  simpa only [zero_add] using hasVelocity_line (σ := nearRep x σ₀) (y := 0) (fun δ p q =>
    (contDiff_lift_genFamily x _ δ p q).contDiffAt.differentiableAt (by simp)) v

/-- The coordinates of the letters are those of their velocities. -/
theorem familyVelocity_nearRep_apply (x : FreeGroupBasis (Fin g) G)
    (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ) (v : Fin g × Fin 3 → ℝ) (k : Fin g) :
    familyVelocity (nearRep x σ₀) 0 v (x k) = su2Mat (v (k, 0)) (v (k, 1)) (v (k, 2)) := by
  have h : ∀ c, su2CoordLin c (familyVelocity (nearRep x σ₀) 0 v (x k)) = v (k, c) := fun c =>
    congrFun (sideCoords_familyVelocity_zero x (fun j => σ₀ (x j)) v) (k, c)
  rw [← su2Mat_su2CoordLin ((hasVelocity_nearRep x σ₀ v).mem_su2 (x k)), h, h, h]

/-- The velocity of the images of the representations with the coordinates `t • v`. -/
theorem hasVelocity_map_nearRep
    {φ : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (F : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ σ, F (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ σ γ).1 p q)
    (x : FreeGroupBasis (Fin g) G) (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ)
    (v : Fin g × Fin 3 → ℝ) : HasVelocity (fun t : ℝ => φ (nearRep x σ₀ (t • v)))
      (familyVelocity (fun ξ => φ (nearRep x σ₀ ξ)) 0 v) := by
  simpa only [zero_add] using hasVelocity_line (σ := fun ξ => φ (nearRep x σ₀ ξ)) (y := 0)
    (fun δ p q => (contDiff_map_lift_genFamily hφ x _ δ p q).contDiffAt.differentiableAt
      (by simp)) v

/-- Two elements of `su(2)` with the same first row are equal. -/
theorem ext_su2 {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ su2) (hB : B ∈ su2)
    (h0 : (A 0 0).im = (B 0 0).im) (h1 : A 0 1 = B 0 1) : A = B := by
  rw [eq_su2Mat_of_mem hA, eq_su2Mat_of_mem hB, h0, h1]

/-- Crossed homomorphisms into `su(2)` that agree on generators are equal. -/
theorem ext_cocycles {ι : Type*} {y : ι → Γ} (hy : Function.Surjective (FreeGroup.lift y))
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {X Y : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ cocycles ρ) (hY : Y ∈ cocycles ρ) (h : ∀ i, X (y i) = Y (y i)) : X = Y := by
  refine sub_eq_zero.1 (cocycle_eq_zero_of_closure_eq_top ρ (S := Set.range y) ?_
    (Submodule.sub_mem _ hX hY) ?_)
  · rw [← FreeGroup.range_lift_eq_closure, MonoidHom.range_eq_top.2 hy]
  · rintro _ ⟨i, rfl⟩
    exact sub_eq_zero.2 (h i)

/-- The image of a curve has the velocity that belongs to the coordinates of the velocity of the
curve. -/
theorem HasVelocity.eq_familyVelocity
    {φ : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (F : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ σ, F (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ σ γ).1 p q)
    (x : FreeGroupBasis (Fin g) G) {σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ}
    {Y : G → Matrix (Fin 2) (Fin 2) ℂ} (hY : HasVelocity σ Y) {X : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : HasVelocity (fun s => φ (σ s)) X) :
    X = familyVelocity (fun ξ => φ (nearRep x (σ 0) ξ)) 0 (sideCoords x Y) := by
  obtain ⟨L, hL⟩ := exists_velocityMap hφ (σ 0)
  have h1 := hasVelocity_nearRep x (σ 0) (sideCoords x Y)
  have h2 : familyVelocity (nearRep x (σ 0)) 0 (sideCoords x Y) = Y := by
    refine ext_cocycles (surjective_lift_basis x) (by simpa [nearRep_zero] using h1.mem_cocycles)
      hY.mem_cocycles fun i => ?_
    rw [familyVelocity_nearRep_apply]
    exact su2Mat_su2CoordLin (hY.mem_su2 (x i))
  have h3 := map_familyVelocity hφ x (fun j => σ 0 (x j)) 0 (sideCoords x Y)
    (L := L) fun τ X h0 => hL τ X (h0.trans (nearRep_zero x (σ 0)))
  exact (hX.unique (hL σ Y rfl hY)).trans ((congrArg L h2.symm).trans h3)

/-- **Velocities near a diagonal representation.**  For a map of representations that commutes with
conjugation the diagonal entries of the velocities of the images are a linear function of those of
the letters, and the upper right entries a complex linear function of those of the letters. -/
theorem exists_parts_familyVelocity
    {φ : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (F : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ σ, F (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ σ γ).1 p q)
    (hc : ∀ k σ, φ (SU2Rep.conj k σ) = SU2Rep.conj k (φ σ)) (x : FreeGroupBasis (Fin g) G)
    {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0) :
    ∃ (R : (Fin g → ℝ) →ₗ[ℝ] Γ → ℝ) (C : (Fin g → ℂ) →ₗ[ℂ] Γ → ℂ), ∀ v γ,
      (familyVelocity (fun ξ => φ (nearRep x σ₀ ξ)) 0 v γ 0 0).im = R (diagPart _ v) γ ∧
      familyVelocity (fun ξ => φ (nearRep x σ₀ ξ)) 0 v γ 0 1 = C (offPart _ v) γ := by
  have hv := hasVelocity_map_nearRep hφ x σ₀
  -- the coordinates of the velocity, as a linear map
  let T : (Fin g × Fin 3 → ℝ) →ₗ[ℝ] Γ × Fin 3 → ℝ :=
    { toFun := fun v s => su2CoordLin s.2 (familyVelocity (fun ξ => φ (nearRep x σ₀ ξ)) 0 v s.1)
      map_add' := fun v w => funext fun s => by
        rw [Pi.add_apply, ← map_add]
        congr 1
        simp only [familyVelocity, map_add]
        exact add_mul (of fun p q => _) (of fun p q => _) _
      map_smul' := fun c v => funext fun s => by
        rw [Pi.smul_apply, ← map_smul]
        congr 1
        simp only [familyVelocity, map_smul]
        exact smul_mul_assoc c (of fun p q => _) _ }
  have hT : ∀ v γ,
      diagPart Γ (T v) γ = (familyVelocity (fun ξ => φ (nearRep x σ₀ ξ)) 0 v γ 0 0).im ∧
      offPart Γ (T v) γ = familyVelocity (fun ξ => φ (nearRep x σ₀ ξ)) 0 v γ 0 1 := fun v γ =>
    ⟨rfl, Complex.re_add_im _⟩
  obtain ⟨R, C, h⟩ := exists_parts_of_quarterTurn T fun v => by
    have h2 : ∀ t : ℝ, t • quarterTurn v = quarterTurn (t • v) := fun t => by
      refine ext_parts ?_ ?_ <;> simp [quarterTurn, smul_comm t]
    have h3 := hv (quarterTurn v)
    simp only [h2, ← conj_turnMatrix_nearRep x hσ₀, hc] at h3
    have h4 := fun γ => (congrFun (h3.unique ((hv v).conj turnMatrix)) γ).trans
      (turnMatrix_mul_mul_inv _)
    refine ext_parts (funext fun γ => ?_) (funext fun γ => ?_)
    · rw [(hT _ γ).1, h4, quarterTurn, diagPart_ofParts, (hT v γ).1]
      rfl
    · rw [(hT _ γ).2, h4, quarterTurn, offPart_ofParts, Pi.smul_apply, (hT v γ).2]
      rfl
  exact ⟨R, C, fun v γ => ⟨by rw [← (hT v γ).1, (h v).1], by rw [← (hT v γ).2, (h v).2]⟩⟩

/-! ### Diagonal representations -/

/-- A map that commutes with conjugation sends the diagonal representations near `σ₀` to diagonal
ones. -/
theorem map_nearRep_apply_of_diag
    {φ : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hc : ∀ k σ, φ (SU2Rep.conj k σ) = SU2Rep.conj k (φ σ)) (x : FreeGroupBasis (Fin g) G)
    {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0) (θ : Fin g → ℝ) (t : ℝ)
    (γ : Γ) : (φ (nearRep x σ₀ (t • ofParts θ 0)) γ).1 0 1 = 0 := by
  have h1 : quarterTurn (t • ofParts θ 0) = t • ofParts θ (0 : Fin g → ℂ) := by
    refine ext_parts ?_ ?_ <;> simp [quarterTurn]
  have h2 := congrArg (fun σ => (φ σ γ).1 0 1) (conj_turnMatrix_nearRep x hσ₀ (t • ofParts θ 0))
  rw [h1, hc] at h2
  have h3 : Complex.I * (φ (nearRep x σ₀ (t • ofParts θ 0)) γ).1 0 1 =
      (φ (nearRep x σ₀ (t • ofParts θ 0)) γ).1 0 1 :=
    (congrFun (congrFun (turnMatrix_mul_mul_inv _) 0) 1).symm.trans h2
  have h4 : (Complex.I - 1) * (φ (nearRep x σ₀ (t • ofParts θ 0)) γ).1 0 1 = 0 := by
    linear_combination h3
  refine (mul_eq_zero.1 h4).resolve_left fun h => ?_
  simpa using congrArg Complex.im h

/-- To first order the matrix `D` gives the angles of the images under `φ` of the diagonal
representations near `σ₀`, on the elements `y` of `Γ`, from those of the letters. -/
def HasAngleMatrix {κ : Type*} (y : κ → Γ)
    (φ : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (x : FreeGroupBasis (Fin g) G) (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ)
    (D : Matrix κ (Fin g) ℝ) : Prop :=
  ∀ θ : Fin g → ℝ, ∃ (σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ)
    (Y : G → Matrix (Fin 2) (Fin 2) ℂ) (X : Γ → Matrix (Fin 2) (Fin 2) ℂ), σ 0 = σ₀ ∧
      HasVelocity σ Y ∧ HasVelocity (fun s => φ (σ s)) X ∧ (∀ j, Y (x j) = su2Mat (θ j) 0 0) ∧
        ∀ p, (X (y p) 0 0).im = (D *ᵥ θ) p

/-- The diagonal entries of the velocities of the images. -/
theorem HasAngleMatrix.familyVelocity_apply {κ : Type*} {y : κ → Γ}
    {φ : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {x : FreeGroupBasis (Fin g) G} {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ}
    {D : Matrix κ (Fin g) ℝ} (h : HasAngleMatrix y φ x σ₀ D)
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (F : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ σ, F (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ σ γ).1 p q)
    (hc : ∀ k σ, φ (SU2Rep.conj k σ) = SU2Rep.conj k (φ σ)) (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0)
    (v : Fin g × Fin 3 → ℝ) (p : κ) :
    (familyVelocity (fun ξ => φ (nearRep x σ₀ ξ)) 0 v (y p) 0 0).im = (D *ᵥ diagPart _ v) p := by
  obtain ⟨R, C, hR⟩ := exists_parts_familyVelocity hφ hc x hσ₀
  obtain ⟨σ, Y, X, h0, hY, hX, hYθ, hXD⟩ := h (diagPart _ v)
  have h1 : diagPart _ (sideCoords x Y) = diagPart _ v := funext fun j => by
    refine (congrArg (su2CoordLin 0) (hYθ j)).trans ?_
    simp [su2CoordLin_zero, su2Mat]
  rw [(hR v _).1, ← hXD, ← h1, ← (hR _ _).1, ← h0, ← hY.eq_familyVelocity hφ x hX]

/-- A map that is the restriction along `j` on the reducible representations has the matrix of the
exponent sums. -/
theorem hasAngleMatrix_of_comp {κ : Type*} (y : κ → Γ)
    {φ : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ} {j : Γ →* G}
    (hr : ∀ σ, ¬SU2Rep.IsIrreducible σ → φ σ = σ.comp j) (x : FreeGroupBasis (Fin g) G)
    {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0) :
    HasAngleMatrix y φ x σ₀ (Matrix.of fun p k => (exponentSum x (j (y p)) k : ℝ)) := by
  intro θ
  have h1 : ∀ (t : ℝ) δ, (nearRep x σ₀ (t • ofParts θ 0) δ).1 0 1 = 0 :=
    map_nearRep_apply_of_diag (φ := id) (fun _ _ => rfl) x hσ₀ θ
  have h2 := hasVelocity_nearRep x σ₀ (ofParts θ 0)
  refine ⟨_, _, fun γ => familyVelocity (nearRep x σ₀) 0 (ofParts θ 0) (j γ),
    by rw [zero_smul, nearRep_zero], h2, ?_,
    familyVelocity_nearRep_apply x σ₀ (ofParts θ 0), fun p => ?_⟩
  · simp only [hr _ (not_isIrreducible_of_diag (h1 _))]
    exact h2.comp j
  · refine (apply_eq_sum_exponentSum x (AddMonoidHom.mk'
      (fun δ => (familyVelocity (nearRep x σ₀) 0 (ofParts θ 0) δ.toMul 0 0).im) fun δ ε => by
        have h6 := congrFun (congrFun (h2.mem_cocycles.2 δ.toMul ε.toMul) 0) 0
        rw [zero_smul, nearRep_zero, Matrix.add_apply, (conj_apply_of_diag (hσ₀ _) _).2] at h6
        exact (congrArg Complex.im h6).trans (Complex.add_im _ _)) (j (y p))).trans ?_
    have h4 : ∀ k, (familyVelocity (nearRep x σ₀) 0 (ofParts θ 0) (x k) 0 0).im = θ k := fun k => by
      rw [familyVelocity_nearRep_apply]
      simp [su2Mat, ofParts]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (h4 k)

/-! ### Conjugation -/

/-- The upper right entries of a principal crossed homomorphism at a diagonal representation. -/
theorem coboundaryMap_apply_of_diag {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ γ, (ρ γ).1 0 1 = 0) (C : Matrix (Fin 2) (Fin 2) ℂ) (γ : Γ) :
    coboundaryMap ρ C γ 0 1 = C 0 1 * ((ρ γ).1 0 0 ^ 2 - 1) := by
  change ((ρ γ).1 * C * (ρ γ)⁻¹.1) 0 1 - C 0 1 = _
  rw [(conj_apply_of_diag (hρ γ) _).1]
  ring

omit [Group G] in
/-- The upper right entries in the coordinates of a function. -/
theorem offPart_sideCoords (x : Fin g → G) (Y : G → Matrix (Fin 2) (Fin 2) ℂ) :
    offPart _ (sideCoords x Y) = fun j => Y (x j) 0 1 :=
  funext fun _ => Complex.re_add_im _

/-- The map of the upper right entries respects the directions of conjugation. -/
theorem map_direction_conj
    {φ : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G) (F : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ σ, F (fun i p q => (σ (δ i)).1 p q) = fun p q => (φ σ γ).1 p q)
    (hc : ∀ k σ, φ (SU2Rep.conj k σ) = SU2Rep.conj k (φ σ)) (x : FreeGroupBasis (Fin g) G)
    {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0)
    (h₀ : ∀ γ, (φ σ₀ γ).1 0 1 = 0) {C : (Fin g → ℂ) →ₗ[ℂ] Γ → ℂ}
    (hC : ∀ v γ, familyVelocity (fun ξ => φ (nearRep x σ₀ ξ)) 0 v γ 0 1 = C (offPart _ v) γ)
    (γ : Γ) : C (fun j => 1 - (σ₀ (x j)).1 0 0 ^ 2) γ = 1 - (φ σ₀ γ).1 0 0 ^ 2 := by
  have h1 := hasVelocity_conj σ₀ (su2Mat_mem 0 (-1) 0)
  have h2 := hasVelocity_conj (φ σ₀) (su2Mat_mem 0 (-1) 0)
  have h3 : SU2Rep.conj (su2Curve (su2Coord (-su2Mat 0 (-1) 0)) 0) σ₀ = σ₀ := by
    ext1 γ
    simp [SU2Rep.conj, su2Curve_zero]
  simp only [← hc] at h2
  have h4 := congrFun (congrFun (congrFun (h1.eq_familyVelocity hφ x h2) γ) 0) 1
  have h5 : su2Mat 0 (-1) 0 0 1 = -1 := by simp [su2Mat]
  rw [h3, hC, offPart_sideCoords, coboundaryMap_apply_of_diag h₀, h5, neg_one_mul, neg_sub] at h4
  simp only [coboundaryMap_apply_of_diag hσ₀, h5, neg_one_mul, neg_sub] at h4
  exact h4.symm

/-- The upper right entries of the letters for the directions of conjugation. -/
theorem offPart_of_eq_coboundaryMap (x : FreeGroupBasis (Fin g) G)
    {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0) {v : Fin g × Fin 3 → ℝ}
    {C : Matrix (Fin 2) (Fin 2) ℂ} (h : familyVelocity (nearRep x σ₀) 0 v = coboundaryMap σ₀ C)
    (j : Fin g) : offPart _ v j = C 0 1 * ((σ₀ (x j)).1 0 0 ^ 2 - 1) := by
  have h1 := congrArg (offPart _) (sideCoords_familyVelocity_zero x (fun j => σ₀ (x j)) v)
  rw [← coboundaryMap_apply_of_diag hσ₀, ← h]
  exact (congrFun h1 j).symm.trans (congrFun (offPart_sideCoords x _) j)

/-- A velocity is that of conjugation if it is so on the letters: there it has no diagonal entries
and the upper right entries of a direction of conjugation. -/
theorem HasVelocity.eq_coboundaryMap_of_offPart (x : FreeGroupBasis (Fin g) G)
    {σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ} {Y : G → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : HasVelocity σ Y) (hσ : ∀ γ, (σ 0 γ).1 0 1 = 0) {c : ℂ}
    (h₀ : ∀ j, diagPart _ (sideCoords x Y) j = 0)
    (h₁ : ∀ j, offPart _ (sideCoords x Y) j = c * ((σ 0 (x j)).1 0 0 ^ 2 - 1)) :
    Y = coboundaryMap (σ 0) (su2Mat 0 c.re c.im) := by
  refine hY.eq_coboundaryMap (surjective_lift_basis x) fun j => ext_su2 (hY.mem_su2 _) ?_ ?_ ?_
  · exact (coboundaries_le_cocycles _ ⟨_, su2Mat_mem _ _ _, rfl⟩).1 _
  · refine (h₀ j).trans ?_
    change 0 = (((σ 0 (x j)).1 * su2Mat 0 c.re c.im * (σ 0 (x j))⁻¹.1) 0 0 -
      su2Mat 0 c.re c.im 0 0).im
    rw [(conj_apply_of_diag (hσ _) _).2, sub_self, Complex.zero_im]
  · rw [coboundaryMap_apply_of_diag hσ]
    refine ((congrFun (offPart_sideCoords x Y) j).symm.trans (h₁ j)).trans ?_
    simp [su2Mat]

end ComparisonTheorems.Walker

end
