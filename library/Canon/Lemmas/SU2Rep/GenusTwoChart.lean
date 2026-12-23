import Canon.Lemmas.SU2Rep.TwistPairing
import Canon.Lemmas.SU2Rep.Invariant

/-!
# A chart of the space of representations of the genus two surface group

An explicit family of representations of the fundamental group of the closed orientable surface
of genus two in `SU(2)`, with six real parameters, and the volume of the Goldman symplectic form
in these parameters.

Write `T θ = diag (e^{iθ}, e^{-iθ})`, `J` for the quaternion `j`, and `R β θ` for the rotation of
angle `θ` (the unit quaternion `cos θ + sin θ n`) about the axis `n = -cos β i + sin β j`.  For
`0 < η < π / 2` and `η < φ < π - η` let `β` be the angle in `(0, π)` with
`cos β = cot φ tan η`.  Then the matrices `A = T η J R β s` and `B = R β φ` have commutator
`⁅A, B⁆ = T (2η)` for every `s`.  The family sends the first handle `a 0, b 0` to such a pair with
parameters `(φ₀, η, s₀)`, conjugated by `T ψ`, and the second handle `a 1, b 1` to such a pair
with parameters `(φ₁, η, s₁)`, conjugated by `J`, so that its commutator is `T (-2η)` and the
relation of the surface group holds.

In the coordinates `(φ₀, η, φ₁, s₀, ψ, s₁)` the Goldman form is
`2 ds₀ ∧ dφ₀ + 4 dψ ∧ dη + 2 ds₁ ∧ dφ₁` plus terms in `dφ₀, dη, dφ₁` only: the parameters `s₀`,
`s₁` are twist flows of the traces of `b 0`, `b 1` and `ψ` is the twist flow of the trace of the
commutator.  Hence the determinant of the matrix of the form is `256` and the density of its
volume is `16`.

## Main definitions

* `SU2Rep.GenusTwoGroup`, `SU2Rep.genusTwoA`, `SU2Rep.genusTwoB`: the surface group of genus two,
  `SU2Rep.SurfaceGroup 2`, with its generators.
* `SU2Rep.genusTwoChart`: the family of representations; `SU2Rep.genusTwoChartDomain`: the open
  set of parameters on which it is used.

## Main results

* `SU2Rep.isStandardGenerators_genusTwo`: the generators are standard generators.
* `SU2Rep.isOpen_genusTwoChartDomain`, `SU2Rep.genusTwoChartDomain_nonempty`,
  `SU2Rep.contDiffOn_genusTwoChart`, `SU2Rep.isIrreducible_genusTwoChart`,
  `SU2Rep.injOn_mk_genusTwoChart`: the family is a smooth injective parametrisation of classes
  of irreducible representations by a nonempty open set.
* `SU2Rep.det_goldmanForm_genusTwoChart`, `SU2Rep.familyDensity_genusTwoChart`: the
  matrix of the Goldman pairings of the coordinate tangents has determinant `256`, and the
  symplectic density is `16`; by `SU2Rep.familyDensity_genusTwoChart_of_isStandardGenerators`
  this holds for every system of standard generators.
* `SU2Rep.IsSymplecticVolume.measure_genusTwoChart`: a symplectic volume of genus two gives the
  set of classes with parameter in `W` the measure `16 * volume W`.
-/

open Matrix Complex
open scoped ContDiff Topology

namespace SU2Rep

/-! ### Diagonal matrices and rotations about an axis in the plane of `i` and `j` -/

/-- The matrix of `su2Mk a b`. -/
theorem coe_su2Mk (a b : ℂ) (h : (normSq a : ℂ) + normSq b = 1) :
    (su2Mk a b h).1 = !![a, b; -starRingEnd ℂ b, starRingEnd ℂ a] := rfl

/-- The rotation of angle `θ` (as a unit quaternion: `cos θ + sin θ n`) about the axis
`n = -cos β i + sin β j`. -/
noncomputable def axisRot (β θ : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  su2Mk (Real.cos θ + (-(Real.cos β * Real.sin θ) : ℝ) * I) ((Real.sin β * Real.sin θ : ℝ)) (by
    rw [Complex.normSq_add_mul_I, Complex.normSq_ofReal]
    norm_cast
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq β])

/-- The matrix of `torus θ`, with the exponentials written with cosine and sine. -/
theorem coe_torus_cos_sin (θ : ℝ) :
    (torus θ).1 = !![(Real.cos θ : ℂ) + Real.sin θ * I, 0;
      0, (Real.cos θ : ℂ) - Real.sin θ * I] := by
  rw [coe_torus, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
  ring_nf

/-- The matrix of `axisRot β θ`. -/
theorem coe_axisRot (β θ : ℝ) :
    (axisRot β θ).1 = !![(Real.cos θ : ℂ) - Real.cos β * Real.sin θ * I, Real.sin β * Real.sin θ;
      -(Real.sin β * Real.sin θ), (Real.cos θ : ℂ) + Real.cos β * Real.sin θ * I] := by
  unfold axisRot
  rw [coe_su2Mk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- The diagonal matrix of angle `-a` is the inverse of the diagonal matrix of angle `a`. -/
theorem torus_neg (a : ℝ) : torus (-a) = (torus a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← torus_add, neg_add_cancel, torus_zero]

/-- The rotations about a fixed axis form a one-parameter group. -/
theorem axisRot_add (β s t : ℝ) : axisRot β (s + t) = axisRot β s * axisRot β t := by
  apply su2_ext
  · simp only [Submonoid.coe_mul, coe_axisRot, Real.cos_add, Real.sin_add]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(Complex.cos ↑β ^ 2 * Complex.sin ↑s * Complex.sin ↑t)) * Complex.I_sq
      + (Complex.sin ↑s * Complex.sin ↑t) * Complex.sin_sq_add_cos_sq (↑β : ℂ)
  · simp only [Submonoid.coe_mul, coe_axisRot, Real.cos_add, Real.sin_add]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Moving `rotJ` across a diagonal matrix inverts the diagonal matrix. -/
theorem rotJ_mul_torus (θ : ℝ) : rotJ * torus θ = (torus θ)⁻¹ * rotJ := by
  rw [← torus_neg]
  apply su2_ext
  · simp only [Submonoid.coe_mul, coe_torus_cos_sin, coe_rotJ]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Submonoid.coe_mul, coe_torus_cos_sin, coe_rotJ]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Moving `rotJ` across the rotation `axisRot β φ`, when `cos β sin φ cos η = cos φ sin η`:
the rotation is multiplied on both sides by the diagonal matrix of angle `η`. -/
theorem rotJ_mul_axisRot {β φ η : ℝ}
    (h : Real.cos β * Real.sin φ * Real.cos η = Real.cos φ * Real.sin η) :
    rotJ * axisRot β φ = torus η * axisRot β φ * torus η * rotJ := by
  have hc : Complex.cos ↑β * Complex.sin ↑φ * Complex.cos ↑η
      = Complex.cos ↑φ * Complex.sin ↑η := by exact_mod_cast h
  apply su2_ext
  · simp only [Submonoid.coe_mul, coe_torus_cos_sin, coe_rotJ, coe_axisRot]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (Complex.sin ↑β * Complex.sin ↑η ^ 2 * Complex.sin ↑φ) * Complex.I_sq
      + (-(Complex.sin ↑β * Complex.sin ↑φ)) * Complex.sin_sq_add_cos_sq (↑η : ℂ)
  · simp only [Submonoid.coe_mul, coe_torus_cos_sin, coe_rotJ, coe_axisRot]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (2 * Complex.cos ↑β * Complex.cos ↑η * Complex.sin ↑η * Complex.sin ↑φ
        + Complex.cos ↑β * I * Complex.sin ↑η ^ 2 * Complex.sin ↑φ
        + -(Complex.cos ↑φ * Complex.sin ↑η ^ 2)) * Complex.I_sq
      + (2 * Complex.cos ↑η * I + (-2) * Complex.sin ↑η) * hc
      + (-(Complex.cos ↑β * I * Complex.sin ↑φ) + -(Complex.cos ↑φ))
        * Complex.sin_sq_add_cos_sq (↑η : ℂ)

/-- Two rotations about the same axis commute. -/
theorem axisRot_comm (β s t : ℝ) : axisRot β s * axisRot β t = axisRot β t * axisRot β s := by
  rw [← axisRot_add, ← axisRot_add, add_comm]

/-- The commutator of `A = torus η * rotJ * axisRot β s` and `B = axisRot β φ` is
`torus η * torus η`, when `cos β sin φ cos η = cos φ sin η`. -/
theorem handle_commutator {β φ η : ℝ} (s : ℝ)
    (h : Real.cos β * Real.sin φ * Real.cos η = Real.cos φ * Real.sin η) :
    (torus η * rotJ * axisRot β s) * axisRot β φ * (torus η * rotJ * axisRot β s)⁻¹
      * (axisRot β φ)⁻¹ = torus η * torus η := by
  have h1 : torus η * rotJ * axisRot β s * axisRot β φ
      = torus η * (rotJ * axisRot β φ) * axisRot β s := by
    rw [mul_assoc (torus η * rotJ), axisRot_comm]
    group
  rw [h1, rotJ_mul_axisRot h]
  group

/-! ### The surface group of genus two and the family of representations -/

/-- The fundamental group of the closed orientable surface of genus two: generators
`a 0, a 1, b 0, b 1` and the relation `⁅a 0, b 0⁆ * ⁅a 1, b 1⁆ = 1`. -/
abbrev GenusTwoGroup : Type := SurfaceGroup 2

/-- The generators `a 0`, `a 1` of the genus two surface group. -/
abbrev genusTwoA : Fin 2 → GenusTwoGroup := surfaceA

/-- The generators `b 0`, `b 1` of the genus two surface group. -/
abbrev genusTwoB : Fin 2 → GenusTwoGroup := surfaceB

/-- The product of two commutators. -/
theorem commutatorProd_two {Γ : Type*} [Group Γ] (a b : Fin 2 → Γ) :
    commutatorProd a b 2 = (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹) * (a 1 * b 1 * (a 1)⁻¹ * (b 1)⁻¹) := by
  simp [commutatorProd, List.ofFn_succ]

open Classical in
/-- The representation of the genus two surface group in `SU(2)` that sends the generators
`a j`, `b j` to the matrices `A j`, `B j`, when these satisfy the relation
`⁅A 0, B 0⁆ * ⁅A 1, B 1⁆ = 1`; the trivial representation otherwise. -/
noncomputable def genusTwoRep (A B : Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    GenusTwoGroup →* specialUnitaryGroup (Fin 2) ℂ :=
  if h : commutatorProd A B 2 = 1 then
    PresentedGroup.toGroup (f := Sum.elim A B) (by
      intro r hr
      rw [Set.mem_singleton_iff.1 hr, lift_commutatorProd]
      exact h)
  else 1

/-- The representation `genusTwoRep A B` sends `a j` to `A j`, when the relation holds. -/
theorem genusTwoRep_genusTwoA {A B : Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (h : commutatorProd A B 2 = 1) (j : Fin 2) : genusTwoRep A B (genusTwoA j) = A j := by
  unfold genusTwoRep genusTwoA surfaceA
  rw [dif_pos h, PresentedGroup.toGroup.of]
  rfl

/-- The representation `genusTwoRep A B` sends `b j` to `B j`, when the relation holds. -/
theorem genusTwoRep_genusTwoB {A B : Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (h : commutatorProd A B 2 = 1) (j : Fin 2) : genusTwoRep A B (genusTwoB j) = B j := by
  unfold genusTwoRep genusTwoB surfaceB
  rw [dif_pos h, PresentedGroup.toGroup.of]
  rfl

/-- The angle `β` in `[0, π]` with `cos β = cot φ * tan η`: in a right-angled spherical triangle
with hypotenuse `φ` and a side `η`, the angle between them. -/
noncomputable def axisAngle (φ η : ℝ) : ℝ := Real.arccos (Real.cot φ * Real.tan η)

/-- The images of the generators `a 0`, `a 1` under the family `genusTwoChart`, with parameters
`x = (φ₀, η, φ₁, s₀, ψ, s₁)`: `T ψ (T η J R β₀ s₀) (T ψ)⁻¹` and `J (T η J R β₁ s₁) J⁻¹`, where
`cos βₖ = cot φₖ tan η`. -/
noncomputable def genusTwoChartA (x : EuclideanSpace ℝ (Fin 6)) :
    Fin 2 → specialUnitaryGroup (Fin 2) ℂ :=
  ![torus (x 4) * (torus (x 1) * rotJ * axisRot (axisAngle (x 0) (x 1)) (x 3))
      * (torus (x 4))⁻¹,
    rotJ * (torus (x 1) * rotJ * axisRot (axisAngle (x 2) (x 1)) (x 5)) * rotJ⁻¹]

/-- The images of the generators `b 0`, `b 1` under the family `genusTwoChart`, with parameters
`x = (φ₀, η, φ₁, s₀, ψ, s₁)`: `T ψ (R β₀ φ₀) (T ψ)⁻¹` and `J (R β₁ φ₁) J⁻¹`, where
`cos βₖ = cot φₖ tan η`. -/
noncomputable def genusTwoChartB (x : EuclideanSpace ℝ (Fin 6)) :
    Fin 2 → specialUnitaryGroup (Fin 2) ℂ :=
  ![torus (x 4) * axisRot (axisAngle (x 0) (x 1)) (x 0) * (torus (x 4))⁻¹,
    rotJ * axisRot (axisAngle (x 2) (x 1)) (x 2) * rotJ⁻¹]

/-- A family of representations of the genus two surface group in `SU(2)` with six real
parameters `x = (φ₀, η, φ₁, s₀, ψ, s₁)`: the representation sending `a j`, `b j` to
`genusTwoChartA x j`, `genusTwoChartB x j`.  These satisfy the relation of the surface group for
`x` in `genusTwoChartDomain`; for a parameter where they do not, the value is the trivial
representation. -/
noncomputable def genusTwoChart (x : EuclideanSpace ℝ (Fin 6)) :
    GenusTwoGroup →* specialUnitaryGroup (Fin 2) ℂ :=
  genusTwoRep (genusTwoChartA x) (genusTwoChartB x)

/-- The open set of parameters `(φ₀, η, φ₁, s₀, ψ, s₁)` with `0 < η < π / 2`,
`η < φ₀, φ₁ < π - η`, `|s₀|, |s₁| < π / 2` and `0 < ψ < π / 2`. -/
def genusTwoChartDomain : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | 0 < x 1 ∧ x 1 < Real.pi / 2 ∧ x 1 < x 0 ∧ x 0 < Real.pi - x 1 ∧ x 1 < x 2 ∧
    x 2 < Real.pi - x 1 ∧ -(Real.pi / 2) < x 3 ∧ x 3 < Real.pi / 2 ∧ 0 < x 4 ∧
    x 4 < Real.pi / 2 ∧ -(Real.pi / 2) < x 5 ∧ x 5 < Real.pi / 2}

/-- For `0 < η < π / 2` and `η < φ < π - η` the number `cot φ * tan η` lies strictly between
`-1` and `1`. -/
theorem abs_cot_mul_tan_lt_one {φ η : ℝ} (h0 : 0 < η) (h1 : η < Real.pi / 2) (h2 : η < φ)
    (h3 : φ < Real.pi - η) : -1 < Real.cot φ * Real.tan η ∧ Real.cot φ * Real.tan η < 1 := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have e : Real.cot φ * Real.tan η = Real.cos φ * Real.sin η / (Real.sin φ * Real.cos η) := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
    field_simp
  have hm : 0 < Real.sin (φ - η) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hp : 0 < Real.sin (φ + η) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at hm
  rw [Real.sin_add] at hp
  rw [e]
  constructor
  · rw [lt_div_iff₀ (mul_pos hs hc)]
    linarith
  · rw [div_lt_one (mul_pos hs hc)]
    linarith

/-- The defining property of the angle `axisAngle φ η`. -/
theorem cos_axisAngle {φ η : ℝ} (h0 : 0 < η) (h1 : η < Real.pi / 2) (h2 : η < φ)
    (h3 : φ < Real.pi - η) : Real.cos (axisAngle φ η) = Real.cot φ * Real.tan η := by
  obtain ⟨ha, hb⟩ := abs_cot_mul_tan_lt_one h0 h1 h2 h3
  exact Real.cos_arccos ha.le hb.le

/-- The sine of the angle `axisAngle φ η` is positive. -/
theorem sin_axisAngle_pos {φ η : ℝ} (h0 : 0 < η) (h1 : η < Real.pi / 2) (h2 : η < φ)
    (h3 : φ < Real.pi - η) : 0 < Real.sin (axisAngle φ η) := by
  obtain ⟨ha, hb⟩ := abs_cot_mul_tan_lt_one h0 h1 h2 h3
  unfold axisAngle
  rw [Real.sin_arccos]
  apply Real.sqrt_pos.2
  nlinarith

/-- Napier's rule for the angle `axisAngle φ η`, in the form used for the commutator. -/
theorem cos_axisAngle_mul {φ η : ℝ} (h0 : 0 < η) (h1 : η < Real.pi / 2) (h2 : η < φ)
    (h3 : φ < Real.pi - η) :
    Real.cos (axisAngle φ η) * Real.sin φ * Real.cos η = Real.cos φ * Real.sin η := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  rw [cos_axisAngle h0 h1 h2 h3, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
  field_simp

/-! ### The relation of the surface group -/

/-- Two diagonal matrices commute. -/
theorem torus_comm (a b : ℝ) : torus a * torus b = torus b * torus a := by
  rw [← torus_add, ← torus_add, add_comm]

/-- On the domain, the commutator of the images of `a 0` and `b 0` is `diag(e^{2iη}, e^{-2iη})`,
where `η = x 1`. -/
theorem genusTwoChart_commutator_zero {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) :
    genusTwoChartA x 0 * genusTwoChartB x 0 * (genusTwoChartA x 0)⁻¹ * (genusTwoChartB x 0)⁻¹
      = torus (x 1) * torus (x 1) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := hx
  have hK := handle_commutator (x 3) (cos_axisAngle_mul h0 h1 h2 h3)
  have e : genusTwoChartA x 0 * genusTwoChartB x 0 * (genusTwoChartA x 0)⁻¹
        * (genusTwoChartB x 0)⁻¹
      = torus (x 4) * ((torus (x 1) * rotJ * axisRot (axisAngle (x 0) (x 1)) (x 3))
          * axisRot (axisAngle (x 0) (x 1)) (x 0)
          * (torus (x 1) * rotJ * axisRot (axisAngle (x 0) (x 1)) (x 3))⁻¹
          * (axisRot (axisAngle (x 0) (x 1)) (x 0))⁻¹) * (torus (x 4))⁻¹ := by
    simp only [genusTwoChartA, genusTwoChartB, Matrix.cons_val_zero]
    group
  rw [e, hK, ← mul_assoc, torus_comm (x 4) (x 1), mul_assoc (torus (x 1)),
    torus_comm (x 4) (x 1)]
  group

/-- On the domain, the commutator of the images of `a 1` and `b 1` is `diag(e^{-2iη}, e^{2iη})`,
where `η = x 1`. -/
theorem genusTwoChart_commutator_one {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) :
    genusTwoChartA x 1 * genusTwoChartB x 1 * (genusTwoChartA x 1)⁻¹ * (genusTwoChartB x 1)⁻¹
      = (torus (x 1))⁻¹ * (torus (x 1))⁻¹ := by
  obtain ⟨h0, h1, -, -, h2, h3, -⟩ := hx
  have hK := handle_commutator (x 5) (cos_axisAngle_mul h0 h1 h2 h3)
  have e : genusTwoChartA x 1 * genusTwoChartB x 1 * (genusTwoChartA x 1)⁻¹
        * (genusTwoChartB x 1)⁻¹
      = rotJ * ((torus (x 1) * rotJ * axisRot (axisAngle (x 2) (x 1)) (x 5))
          * axisRot (axisAngle (x 2) (x 1)) (x 2)
          * (torus (x 1) * rotJ * axisRot (axisAngle (x 2) (x 1)) (x 5))⁻¹
          * (axisRot (axisAngle (x 2) (x 1)) (x 2))⁻¹) * rotJ⁻¹ := by
    simp only [genusTwoChartA, genusTwoChartB, Matrix.cons_val_one, Matrix.cons_val_zero]
    group
  rw [e, hK, ← mul_assoc, rotJ_mul_torus, mul_assoc (torus (x 1))⁻¹,
    rotJ_mul_torus]
  group

/-- On the domain, the images of the generators satisfy the relation of the surface group. -/
theorem commutatorProd_genusTwoChart {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) :
    commutatorProd (genusTwoChartA x) (genusTwoChartB x) 2 = 1 := by
  rw [commutatorProd_two, genusTwoChart_commutator_zero hx, genusTwoChart_commutator_one hx]
  group

/-- On the domain, the family sends `a j` to `genusTwoChartA x j`. -/
theorem genusTwoChart_genusTwoA {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ genusTwoChartDomain)
    (j : Fin 2) : genusTwoChart x (genusTwoA j) = genusTwoChartA x j :=
  genusTwoRep_genusTwoA (commutatorProd_genusTwoChart hx) j

/-- On the domain, the family sends `b j` to `genusTwoChartB x j`. -/
theorem genusTwoChart_genusTwoB {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ genusTwoChartDomain)
    (j : Fin 2) : genusTwoChart x (genusTwoB j) = genusTwoChartB x j :=
  genusTwoRep_genusTwoB (commutatorProd_genusTwoChart hx) j

/-- On the domain, the family sends the commutator of `a 0` and `b 0` to
`diag(e^{2iη}, e^{-2iη})`, where `η = x 1`. -/
theorem genusTwoChart_commutator {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ genusTwoChartDomain) :
    genusTwoChart x (genusTwoA 0 * genusTwoB 0 * (genusTwoA 0)⁻¹ * (genusTwoB 0)⁻¹)
      = torus (x 1) * torus (x 1) := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, genusTwoChart_genusTwoA hx,
    genusTwoChart_genusTwoB hx, genusTwoChart_commutator_zero hx]

/-! ### Smoothness -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- The entries of a product of two smooth families of matrices of `SU(2)` are smooth. -/
theorem contDiffOn_su2_mul {U W : E → specialUnitaryGroup (Fin 2) ℂ}
    (hU : ∀ p q, ContDiffOn ℝ ∞ (fun y => (U y).1 p q) S)
    (hW : ∀ p q, ContDiffOn ℝ ∞ (fun y => (W y).1 p q) S) (p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => (U y * W y).1 p q) S := by
  have e : (fun y => (U y * W y).1 p q)
      = fun y => (U y).1 p 0 * (W y).1 0 q + (U y).1 p 1 * (W y).1 1 q := by
    funext y
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  exact ((hU p 0).mul (hW 0 q)).add ((hU p 1).mul (hW 1 q))

/-- The entries of the inverse of a smooth family of matrices of `SU(2)` are smooth. -/
theorem contDiffOn_su2_inv {U : E → specialUnitaryGroup (Fin 2) ℂ}
    (hU : ∀ p q, ContDiffOn ℝ ∞ (fun y => (U y).1 p q) S) (p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => ((U y)⁻¹).1 p q) S := by
  have e : (fun y => ((U y)⁻¹).1 p q) = fun y => star ((U y).1 q p) := by
    funext y
    rw [coe_inv_su2]
    rfl
  rw [e]
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => star z) := Complex.conjCLE.contDiff
  exact h1.comp_contDiffOn (hU q p)

/-- The entries of a constant family are smooth. -/
theorem contDiffOn_su2_const (A : specialUnitaryGroup (Fin 2) ℂ) (p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun _ : E => A.1 p q) S :=
  contDiffOn_const

/-- The entries of `torus (f y)` are smooth when `f` is. -/
theorem contDiffOn_torus {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f S) (p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => (torus (f y)).1 p q) S := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  simp only [coe_torus_cos_sin]
  fin_cases p <;> fin_cases q <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> fun_prop

/-- The entries of `axisRot (β y) (θ y)` are smooth when `β` and `θ` are. -/
theorem contDiffOn_axisRot {β θ : E → ℝ} (hβ : ContDiffOn ℝ ∞ β S)
    (hθ : ContDiffOn ℝ ∞ θ S) (p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => (axisRot (β y) (θ y)).1 p q) S := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  simp only [coe_axisRot]
  fin_cases p <;> fin_cases q <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> fun_prop

/-- The angle `axisAngle (f y) (g y)` is smooth where `0 < g < π / 2` and `g < f < π - g`. -/
theorem contDiffOn_axisAngle {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S)
    (h : ∀ y ∈ S, 0 < g y ∧ g y < Real.pi / 2 ∧ g y < f y ∧ f y < Real.pi - g y) :
    ContDiffOn ℝ ∞ (fun y => axisAngle (f y) (g y)) S := by
  intro y hy
  obtain ⟨h0, h1, h2, h3⟩ := h y hy
  obtain ⟨ha, hb⟩ := abs_cot_mul_tan_lt_one h0 h1 h2 h3
  have hs : Real.sin (f y) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hc : Real.cos (g y) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  have hcot : ContDiffWithinAt ℝ ∞ (fun y => Real.cot (f y)) S y := by
    have e : (fun y => Real.cot (f y)) = fun y => Real.cos (f y) / Real.sin (f y) := by
      funext z
      rw [Real.cot_eq_cos_div_sin]
    rw [e]
    exact ((Real.contDiff_cos.contDiffAt).comp_contDiffWithinAt y (hf y hy)).div
      ((Real.contDiff_sin.contDiffAt).comp_contDiffWithinAt y (hf y hy)) hs
  have htan : ContDiffWithinAt ℝ ∞ (fun y => Real.tan (g y)) S y :=
    (Real.contDiffAt_tan.2 hc).comp_contDiffWithinAt y (hg y hy)
  exact (Real.contDiffAt_arccos ha.ne' hb.ne).comp_contDiffWithinAt y (hcot.mul htan)

end Smooth

/-- The domain is open. -/
theorem isOpen_genusTwoChartDomain : IsOpen genusTwoChartDomain := by
  have hc : ∀ i : Fin 6, Continuous fun x : EuclideanSpace ℝ (Fin 6) => x i := fun i =>
    (EuclideanSpace.proj i).continuous
  unfold genusTwoChartDomain
  simp only [Set.ofPred_and]
  repeat' apply IsOpen.inter
  all_goals
    apply isOpen_lt
    all_goals first
      | exact continuous_const
      | exact hc _
      | exact continuous_const.sub (hc _)

/-- The coordinates are smooth. -/
theorem contDiffOn_coord (i : Fin 6) (S : Set (EuclideanSpace ℝ (Fin 6))) :
    ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) => y i) S :=
  (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i)).contDiffOn

/-- The entries of the images of `a 0`, `a 1` are smooth on the domain. -/
theorem contDiffOn_genusTwoChartA (j p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => (genusTwoChartA y j).1 p q) genusTwoChartDomain := by
  have hβ0 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) => axisAngle (y 0) (y 1))
      genusTwoChartDomain :=
    contDiffOn_axisAngle (contDiffOn_coord 0 _) (contDiffOn_coord 1 _)
      fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
  have hβ2 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) => axisAngle (y 2) (y 1))
      genusTwoChartDomain :=
    contDiffOn_axisAngle (contDiffOn_coord 2 _) (contDiffOn_coord 1 _)
      fun y hy => ⟨hy.1, hy.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1⟩
  fin_cases j
  · simp only [genusTwoChartA, Fin.zero_eta, Matrix.cons_val_zero]
    exact contDiffOn_su2_mul (contDiffOn_su2_mul (contDiffOn_torus (contDiffOn_coord 4 _))
      (contDiffOn_su2_mul (contDiffOn_su2_mul (contDiffOn_torus (contDiffOn_coord 1 _))
        (contDiffOn_su2_const rotJ)) (contDiffOn_axisRot hβ0 (contDiffOn_coord 3 _))))
      (contDiffOn_su2_inv (contDiffOn_torus (contDiffOn_coord 4 _))) p q
  · simp only [genusTwoChartA, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact contDiffOn_su2_mul (contDiffOn_su2_mul (contDiffOn_su2_const rotJ)
      (contDiffOn_su2_mul (contDiffOn_su2_mul (contDiffOn_torus (contDiffOn_coord 1 _))
        (contDiffOn_su2_const rotJ)) (contDiffOn_axisRot hβ2 (contDiffOn_coord 5 _))))
      (contDiffOn_su2_const rotJ⁻¹) p q

/-- The entries of the images of `b 0`, `b 1` are smooth on the domain. -/
theorem contDiffOn_genusTwoChartB (j p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => (genusTwoChartB y j).1 p q) genusTwoChartDomain := by
  have hβ0 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) => axisAngle (y 0) (y 1))
      genusTwoChartDomain :=
    contDiffOn_axisAngle (contDiffOn_coord 0 _) (contDiffOn_coord 1 _)
      fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
  have hβ2 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 6) => axisAngle (y 2) (y 1))
      genusTwoChartDomain :=
    contDiffOn_axisAngle (contDiffOn_coord 2 _) (contDiffOn_coord 1 _)
      fun y hy => ⟨hy.1, hy.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1⟩
  fin_cases j
  · simp only [genusTwoChartB, Fin.zero_eta, Matrix.cons_val_zero]
    exact contDiffOn_su2_mul (contDiffOn_su2_mul (contDiffOn_torus (contDiffOn_coord 4 _))
      (contDiffOn_axisRot hβ0 (contDiffOn_coord 0 _)))
      (contDiffOn_su2_inv (contDiffOn_torus (contDiffOn_coord 4 _))) p q
  · simp only [genusTwoChartB, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact contDiffOn_su2_mul (contDiffOn_su2_mul (contDiffOn_su2_const rotJ)
      (contDiffOn_axisRot hβ2 (contDiffOn_coord 2 _))) (contDiffOn_su2_const rotJ⁻¹) p q

/-- The matrix entries of the family are smooth functions of the parameter on the domain. -/
theorem contDiffOn_genusTwoChart (γ : GenusTwoGroup) (p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => (genusTwoChart y γ).1 p q) genusTwoChartDomain := by
  have hγ : γ ∈ Subgroup.closure (Set.range genusTwoA ∪ Set.range genusTwoB) := by
    rw [closure_range_surfaceA_union_range_surfaceB]
    trivial
  induction hγ using Subgroup.closure_induction generalizing p q with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (contDiffOn_genusTwoChartA j p q).congr fun y hy => by
        rw [genusTwoChart_genusTwoA hy]
    · exact (contDiffOn_genusTwoChartB j p q).congr fun y hy => by
        rw [genusTwoChart_genusTwoB hy]
  | one =>
    simp only [map_one]
    exact contDiffOn_const
  | mul x y _ _ hx hy =>
    simp only [map_mul]
    exact contDiffOn_su2_mul hx hy p q
  | inv x _ hx =>
    simp only [map_inv]
    exact contDiffOn_su2_inv hx p q

/-! ### Irreducibility and injectivity -/

/-- The real part of the upper left entry of the image of `b 0`. -/
theorem re_genusTwoChartB_zero (x : EuclideanSpace ℝ (Fin 6)) :
    ((genusTwoChartB x 0).1 0 0).re = Real.cos (x 0) := by
  simp only [genusTwoChartB, Matrix.cons_val_zero, ← torus_neg, Submonoid.coe_mul,
    coe_torus_cos_sin, coe_axisRot]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  linear_combination (Real.cos (x 0)) * Real.sin_sq_add_cos_sq (x 4)

/-- The real part of the upper left entry of the image of `b 1`. -/
theorem re_genusTwoChartB_one (x : EuclideanSpace ℝ (Fin 6)) :
    ((genusTwoChartB x 1).1 0 0).re = Real.cos (x 2) := by
  simp only [genusTwoChartB, Matrix.cons_val_one, Matrix.cons_val_zero, Submonoid.coe_mul,
    coe_rotJ, coe_inv_rotJ, coe_axisRot]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.cos_ofReal_re]

/-- The real part of the upper left entry of the image of `a 0`. -/
theorem re_genusTwoChartA_zero (x : EuclideanSpace ℝ (Fin 6)) :
    ((genusTwoChartA x 0).1 0 0).re
      = -(Real.cos (x 1) * Real.sin (axisAngle (x 0) (x 1)) * Real.sin (x 3)) := by
  simp only [genusTwoChartA, Matrix.cons_val_zero, ← torus_neg, Submonoid.coe_mul,
    coe_torus_cos_sin, coe_axisRot, coe_rotJ]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  linear_combination (-(Real.cos (x 1) * Real.sin (axisAngle (x 0) (x 1)) * Real.sin (x 3)))
    * Real.sin_sq_add_cos_sq (x 4)

/-- The real part of the upper left entry of the image of `a 1`. -/
theorem re_genusTwoChartA_one (x : EuclideanSpace ℝ (Fin 6)) :
    ((genusTwoChartA x 1).1 0 0).re
      = -(Real.cos (x 1) * Real.sin (axisAngle (x 2) (x 1)) * Real.sin (x 5)) := by
  simp only [genusTwoChartA, Matrix.cons_val_one, Matrix.cons_val_zero, Submonoid.coe_mul,
    coe_torus_cos_sin, coe_axisRot, coe_rotJ, coe_inv_rotJ]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring

/-- The real part of the upper left entry of the image of `b 0 * b 1`. -/
theorem re_genusTwoChartB_mul (x : EuclideanSpace ℝ (Fin 6)) :
    ((genusTwoChartB x 0 * genusTwoChartB x 1).1 0 0).re
      = Real.cos (x 0) * Real.cos (x 2)
        + Real.cos (axisAngle (x 0) (x 1)) * Real.cos (axisAngle (x 2) (x 1))
          * Real.sin (x 0) * Real.sin (x 2)
        - (Real.cos (x 4) ^ 2 - Real.sin (x 4) ^ 2) * Real.sin (axisAngle (x 0) (x 1))
          * Real.sin (axisAngle (x 2) (x 1)) * Real.sin (x 0) * Real.sin (x 2) := by
  simp only [genusTwoChartB, Matrix.cons_val_one, Matrix.cons_val_zero, ← torus_neg,
    Submonoid.coe_mul, coe_torus_cos_sin, coe_axisRot, coe_rotJ, coe_inv_rotJ]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  linear_combination (Real.cos (x 0) * Real.cos (x 2)
    + Real.cos (axisAngle (x 0) (x 1)) * Real.cos (axisAngle (x 2) (x 1)) * Real.sin (x 0)
      * Real.sin (x 2)) * Real.sin_sq_add_cos_sq (x 4)

/-- The imaginary part of the upper left entry of `torus θ`. -/
theorem torus_apply_zero_zero_im (θ : ℝ) : ((torus θ).1 0 0).im = Real.sin θ := by
  simp [coe_torus_cos_sin, Complex.sin_ofReal_re]

/-- Every representation of the family with parameter in the domain is irreducible. -/
theorem isIrreducible_genusTwoChart {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) : IsIrreducible (genusTwoChart x) := by
  refine (forall_invariant_iff_exists_not_commute _).2 ⟨genusTwoA 0, genusTwoB 0, fun h => ?_⟩
  have hc := genusTwoChart_commutator hx
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, h] at hc
  have h1 : torus (x 1 + x 1) = 1 := by
    rw [torus_add, ← hc]
    group
  have h2 := torus_apply_zero_zero_im (x 1 + x 1)
  rw [h1] at h2
  have h3 : 0 < Real.sin (x 1 + x 1) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2.1])
  simp at h2
  linarith

/-- Distinct parameters in the domain give representations that are not conjugate. -/
theorem injOn_mk_genusTwoChart :
    Set.InjOn (fun x => RepSpace.mk (genusTwoChart x)) genusTwoChartDomain := by
  intro x hx x' hx' h
  obtain ⟨g, hg⟩ := Quotient.exact h
  have hre : ∀ γ, ((genusTwoChart x' γ).1 0 0).re = ((genusTwoChart x γ).1 0 0).re := by
    intro γ
    rw [← hg]
    exact re_apply_zero_zero_conj g _
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hx
  obtain ⟨h0', h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11'⟩ := hx'
  have hx : x ∈ genusTwoChartDomain := ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hx' : x' ∈ genusTwoChartDomain :=
    ⟨h0', h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11'⟩
  -- the parameter `η`
  have e1 : x 1 = x' 1 := by
    have h := hre (genusTwoA 0 * genusTwoB 0 * (genusTwoA 0)⁻¹ * (genusTwoB 0)⁻¹)
    rw [genusTwoChart_commutator hx, genusTwoChart_commutator hx', ← torus_add,
      ← torus_add, torus_apply_zero_zero_re, torus_apply_zero_zero_re] at h
    have := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
    linarith
  -- the parameters `φ₀`, `φ₁`
  have e0 : x 0 = x' 0 := by
    have h := hre (genusTwoB 0)
    rw [genusTwoChart_genusTwoB hx, genusTwoChart_genusTwoB hx', re_genusTwoChartB_zero,
      re_genusTwoChartB_zero] at h
    exact (Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h).symm
  have e2 : x 2 = x' 2 := by
    have h := hre (genusTwoB 1)
    rw [genusTwoChart_genusTwoB hx, genusTwoChart_genusTwoB hx', re_genusTwoChartB_one,
      re_genusTwoChartB_one] at h
    exact (Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h).symm
  have hcos : 0 < Real.cos (x 1) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hβ0 := sin_axisAngle_pos h0 h1 h2 h3
  have hβ2 := sin_axisAngle_pos h0 h1 h4 h5
  have hs0 : 0 < Real.sin (x 0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- the parameters `s₀`, `s₁`
  have e3 : x 3 = x' 3 := by
    have h := hre (genusTwoA 0)
    rw [genusTwoChart_genusTwoA hx, genusTwoChart_genusTwoA hx', re_genusTwoChartA_zero,
      re_genusTwoChartA_zero, ← e1, ← e0, neg_inj] at h
    have h' := mul_left_cancel₀ (mul_pos hcos hβ0).ne' h
    exact (Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h').symm
  have e5 : x 5 = x' 5 := by
    have h := hre (genusTwoA 1)
    rw [genusTwoChart_genusTwoA hx, genusTwoChart_genusTwoA hx', re_genusTwoChartA_one,
      re_genusTwoChartA_one, ← e1, ← e2, neg_inj] at h
    have h' := mul_left_cancel₀ (mul_pos hcos hβ2).ne' h
    exact (Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h').symm
  -- the parameter `ψ`
  have e4 : x 4 = x' 4 := by
    have h := hre (genusTwoB 0 * genusTwoB 1)
    rw [map_mul, map_mul, genusTwoChart_genusTwoB hx, genusTwoChart_genusTwoB hx',
      genusTwoChart_genusTwoB hx, genusTwoChart_genusTwoB hx', re_genusTwoChartB_mul,
      re_genusTwoChartB_mul, ← e1, ← e0, ← e2] at h
    have hpos : 0 < Real.sin (axisAngle (x 0) (x 1)) * Real.sin (axisAngle (x 2) (x 1))
        * Real.sin (x 0) * Real.sin (x 2) := by positivity
    have h' : Real.cos (x' 4) ^ 2 - Real.sin (x' 4) ^ 2
        = Real.cos (x 4) ^ 2 - Real.sin (x 4) ^ 2 := by
      apply mul_right_cancel₀ hpos.ne'
      linarith
    have hc4 : 0 < Real.cos (x 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h9⟩
    have hc4' : 0 < Real.cos (x' 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h9'⟩
    have hsq : Real.cos (x 4) ^ 2 = Real.cos (x' 4) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (x 4), Real.sin_sq_add_cos_sq (x' 4)]
    have hcc : Real.cos (x 4) = Real.cos (x' 4) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · exact h
      · linarith
    exact Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcc
  ext i
  fin_cases i <;> assumption

/-! ### Tangents of the family along the coordinate lines -/

/-- A line through a point of the domain stays in the domain near that point. -/
theorem eventually_line_mem_genusTwoChartDomain {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (v : EuclideanSpace ℝ (Fin 6)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ genusTwoChartDomain := by
  have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
  have h0 : x + (0 : ℝ) • v ∈ genusTwoChartDomain := by simpa using hx
  exact hc.continuousAt.preimage_mem_nhds (isOpen_genusTwoChartDomain.mem_nhds h0)

/-- The matrix entries of the family are differentiable at the points of the domain. -/
theorem differentiableAt_genusTwoChart {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (γ : GenusTwoGroup) (p q : Fin 2) :
    DifferentiableAt ℝ (fun y => (genusTwoChart y γ).1 p q) x :=
  ((contDiffOn_genusTwoChart γ p q).contDiffAt
    (isOpen_genusTwoChartDomain.mem_nhds hx)).differentiableAt (by simp)

/-- The tangents of the family at a point of the domain are crossed homomorphisms. -/
theorem tangentCocycle_genusTwoChart_mul {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (i : Fin 6) (γ δ : GenusTwoGroup) :
    tangentCocycle genusTwoChart x i (γ * δ) = tangentCocycle genusTwoChart x i γ
      + (genusTwoChart x γ).1 * tangentCocycle genusTwoChart x i δ * (genusTwoChart x γ)⁻¹.1 :=
  of_fderiv_map_mul_inv genusTwoChart (differentiableAt_genusTwoChart hx) _ γ δ

/-- The tangent of the family at a point of the domain, computed along a coordinate line. -/
theorem tangentCocycle_genusTwoChart_eq_of_line {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (i : Fin 6) (γ : GenusTwoGroup)
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hF : ∀ p q, HasDerivAt (fun t => F t p q) (M p q) 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ),
      (genusTwoChart (x + t • EuclideanSpace.single i (1 : ℝ)) γ).1 = F t) :
    tangentCocycle genusTwoChart x i γ = M * (genusTwoChart x γ)⁻¹.1 := by
  unfold tangentCocycle
  rw [of_fderiv_eq_of_hasDerivAt_line (U := fun y => (genusTwoChart y γ).1)
    (differentiableAt_genusTwoChart hx γ) hF h]

/-- The tangent of the family vanishes at a group element whose image is constant along the
coordinate line. -/
theorem tangentCocycle_genusTwoChart_eq_zero {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (i : Fin 6) (γ : GenusTwoGroup)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ),
      genusTwoChart (x + t • EuclideanSpace.single i (1 : ℝ)) γ = genusTwoChart x γ) :
    tangentCocycle genusTwoChart x i γ = 0 := by
  rw [tangentCocycle_genusTwoChart_eq_of_line hx i γ (F := fun _ => (genusTwoChart x γ).1)
    (M := 0) (fun p q => by simpa using hasDerivAt_const (0 : ℝ) ((genusTwoChart x γ).1 p q))
    (h.mono fun t ht => by rw [ht]), zero_mul]

/-- The unit vector `-cos β i + sin β j` of the imaginary quaternions, as a matrix of `su(2)`. -/
noncomputable def axisMatrix (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(Real.cos β : ℂ) * I, Real.sin β; -(Real.sin β : ℂ), Real.cos β * I]

/-- The rotation of angle `t` about an axis is `cos t + sin t` times the axis. -/
theorem coe_axisRot_eq (β t : ℝ) :
    (axisRot β t).1 = Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sin t • axisMatrix β := by
  rw [coe_axisRot]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [axisMatrix, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

/-- The product `g * g⁻¹` in `SU(2)`, read in matrices. -/
theorem coe_mul_coe_inv (g : specialUnitaryGroup (Fin 2) ℂ) : g.1 * (g⁻¹).1 = 1 :=
  congrArg Subtype.val (mul_inv_cancel g)

/-- A conjugate of the rotation of angle `t` about an axis, in terms of the conjugate of the
rotation of angle `φ` about the same axis. -/
theorem coe_conj_axisRot (g : specialUnitaryGroup (Fin 2) ℂ) (β t : ℝ) {φ : ℝ}
    (hφ : Real.sin φ ≠ 0) :
    (g * axisRot β t * g⁻¹).1 = Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      + Real.sin t • ((1 / Real.sin φ) • ((g * axisRot β φ * g⁻¹).1
        - Real.cos φ • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have h : ∀ s : ℝ, (g * axisRot β s * g⁻¹).1 = Real.cos s • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      + Real.sin s • (g.1 * axisMatrix β * (g⁻¹).1) := by
    intro s
    simp only [Submonoid.coe_mul, coe_axisRot_eq, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, coe_mul_coe_inv]
  rw [h t, h φ, add_sub_cancel_left, smul_smul (1 / Real.sin φ), one_div, inv_mul_cancel₀ hφ,
    one_smul]

/-- The derivative at `0` of the entries of `A (cos t + sin t Z)`. -/
theorem hasDerivAt_mul_cos_add_sin (A Z : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 2) :
    HasDerivAt (fun t : ℝ => (A * (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      + Real.sin t • Z)) p q) ((A * Z) p q) 0 := by
  have e : (fun t : ℝ => (A * (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      + Real.sin t • Z)) p q)
      = fun t : ℝ => (Real.cos t : ℂ) * A p q + (Real.sin t : ℂ) * (A * Z) p q := by
    funext t
    simp only [mul_add, mul_smul_comm, mul_one, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul]
  rw [e]
  have h : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ) * A p q + (Real.sin t : ℂ) * (A * Z) p q)
      (((-Real.sin 0 : ℝ) : ℂ) * A p q + ((Real.cos 0 : ℝ) : ℂ) * (A * Z) p q) 0 :=
    (((Real.hasDerivAt_cos 0).ofReal_comp).mul_const (A p q)).add
      (((Real.hasDerivAt_sin 0).ofReal_comp).mul_const ((A * Z) p q))
  exact h.congr_deriv (by simp)

/-- The derivative at `0` of `cos (t m) + sin (t m) i`. -/
theorem hasDerivAt_cos_add_sin_mul_I (m : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.cos (t * m) : ℂ) + Real.sin (t * m) * I) (m * I) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (t * m)) (-Real.sin (0 * m) * m) 0 :=
    (Real.hasDerivAt_cos (0 * m)).comp 0 ((hasDerivAt_id 0).mul_const m |>.congr_deriv (by simp))
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (t * m)) (Real.cos (0 * m) * m) 0 :=
    (Real.hasDerivAt_sin (0 * m)).comp 0 ((hasDerivAt_id 0).mul_const m |>.congr_deriv (by simp))
  have h : HasDerivAt (fun t : ℝ => (Real.cos (t * m) : ℂ) + Real.sin (t * m) * I)
      (((-Real.sin (0 * m) * m : ℝ) : ℂ) + ((Real.cos (0 * m) * m : ℝ) : ℂ) * I) 0 :=
    (h1.ofReal_comp).add ((h2.ofReal_comp).mul_const I)
  exact h.congr_deriv (by simp)

/-- The derivative at `0` of `cos (t m) - sin (t m) i`. -/
theorem hasDerivAt_cos_sub_sin_mul_I (m : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.cos (t * m) : ℂ) - Real.sin (t * m) * I) (-(m * I)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (t * m)) (-Real.sin (0 * m) * m) 0 :=
    (Real.hasDerivAt_cos (0 * m)).comp 0 ((hasDerivAt_id 0).mul_const m |>.congr_deriv (by simp))
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (t * m)) (Real.cos (0 * m) * m) 0 :=
    (Real.hasDerivAt_sin (0 * m)).comp 0 ((hasDerivAt_id 0).mul_const m |>.congr_deriv (by simp))
  have h : HasDerivAt (fun t : ℝ => (Real.cos (t * m) : ℂ) - Real.sin (t * m) * I)
      (((-Real.sin (0 * m) * m : ℝ) : ℂ) - ((Real.cos (0 * m) * m : ℝ) : ℂ) * I) 0 :=
    (h1.ofReal_comp).sub ((h2.ofReal_comp).mul_const I)
  exact h.congr_deriv (by simp)

/-- The entries of `torus θ`. -/
theorem torus_apply (θ : ℝ) :
    (torus θ).1 0 0 = (Real.cos θ : ℂ) + Real.sin θ * I ∧ (torus θ).1 0 1 = 0 ∧
      (torus θ).1 1 0 = 0 ∧ (torus θ).1 1 1 = (Real.cos θ : ℂ) - Real.sin θ * I := by
  rw [coe_torus_cos_sin]
  simp

/-- The entries of `diagI`. -/
theorem diagI_apply :
    diagI.1 0 0 = I ∧ diagI.1 0 1 = 0 ∧ diagI.1 1 0 = 0 ∧ diagI.1 1 1 = -I := by
  rw [coe_diagI]
  simp

/-- The derivative at `0` of the entries of `torus t * A * torus (-t)`. -/
theorem hasDerivAt_torus_conj (A : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 2) :
    HasDerivAt (fun t : ℝ => ((torus t).1 * A * (torus (-t)).1) p q)
      ((diagI.1 * A - A * diagI.1) p q) 0 := by
  have hu : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ) + Real.sin t * I) I 0 := by
    simpa using hasDerivAt_cos_add_sin_mul_I 1
  have hw : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ) - Real.sin t * I) (-I) 0 := by
    simpa using hasDerivAt_cos_sub_sin_mul_I 1
  obtain ⟨d00, d01, d10, d11⟩ := diagI_apply
  have e : ∀ t : ℝ, (torus t).1 * A * (torus (-t)).1
      = !![((Real.cos t : ℂ) + Real.sin t * I) * A 0 0 * ((Real.cos t : ℂ) - Real.sin t * I),
          ((Real.cos t : ℂ) + Real.sin t * I) * A 0 1 * ((Real.cos t : ℂ) + Real.sin t * I);
        ((Real.cos t : ℂ) - Real.sin t * I) * A 1 0 * ((Real.cos t : ℂ) - Real.sin t * I),
          ((Real.cos t : ℂ) - Real.sin t * I) * A 1 1 * ((Real.cos t : ℂ) + Real.sin t * I)] := by
    intro t
    obtain ⟨a00, a01, a10, a11⟩ := torus_apply t
    obtain ⟨b00, b01, b10, b11⟩ := torus_apply (-t)
    rw [Real.cos_neg, Real.sin_neg] at b00 b11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, a10, a11, b00, b01, b10, b11,
        -Complex.ofReal_cos, -Complex.ofReal_sin, sub_eq_add_neg]
  simp only [e]
  fin_cases p <;> fin_cases q
  · exact ((hu.mul_const (A 0 0)).mul hw).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_two, d00, d01, d10]; ring)
  · exact ((hu.mul_const (A 0 1)).mul hu).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_two, d00, d01, d11])
  · exact ((hw.mul_const (A 1 0)).mul hw).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_two, d00, d10, d11]; ring)
  · exact ((hw.mul_const (A 1 1)).mul hu).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_two, d01, d10, d11])

/-- The derivative at `0` of the entries of `A * torus (t m)`. -/
theorem hasDerivAt_mul_torus (A : Matrix (Fin 2) (Fin 2) ℂ) (m : ℝ) (p q : Fin 2) :
    HasDerivAt (fun t : ℝ => (A * (torus (t * m)).1) p q) ((A * (m • diagI.1)) p q) 0 := by
  obtain ⟨d00, d01, d10, d11⟩ := diagI_apply
  have e : ∀ t : ℝ, (A * (torus (t * m)).1) p q
      = A p q * ![(Real.cos (t * m) : ℂ) + Real.sin (t * m) * I,
          (Real.cos (t * m) : ℂ) - Real.sin (t * m) * I] q := by
    intro t
    obtain ⟨a00, a01, a10, a11⟩ := torus_apply (t * m)
    fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, a10, a11,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
  simp only [e]
  fin_cases q
  · exact ((hasDerivAt_cos_add_sin_mul_I m).const_mul (A p 0)).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_two, d00, d10])
  · exact ((hasDerivAt_cos_sub_sin_mul_I m).const_mul (A p 1)).congr_deriv (by
      simp [Matrix.mul_apply, Fin.sum_univ_two, d01, d11])

/-! ### The images of the generators along the coordinate lines -/

/-- The coordinates along a coordinate line. -/
theorem line_apply (x : EuclideanSpace ℝ (Fin 6)) (t : ℝ) (i k : Fin 6) :
    (x + t • EuclideanSpace.single i (1 : ℝ)) k = x k + t * (if k = i then 1 else 0) := by
  by_cases h : k = i
  · subst h
    simp
  · simp [h]

/-- Along the line of the parameter `s₀ = x 3`, the image of `a 0` is multiplied on the right by
a rotation about the axis of the image of `b 0`. -/
theorem genusTwoChartA_zero_line_three (x : EuclideanSpace ℝ (Fin 6)) (t : ℝ) :
    genusTwoChartA (x + t • EuclideanSpace.single 3 (1 : ℝ)) 0 = genusTwoChartA x 0
      * (torus (x 4) * axisRot (axisAngle (x 0) (x 1)) t * (torus (x 4))⁻¹) := by
  simp only [genusTwoChartA, Matrix.cons_val_zero, line_apply]
  simp only [Fin.reduceEq, if_false, if_true, mul_zero, mul_one, add_zero, axisRot_add]
  group

/-- Along the line of the parameter `s₁ = x 5`, the image of `a 1` is multiplied on the right by
a rotation about the axis of the image of `b 1`. -/
theorem genusTwoChartA_one_line_five (x : EuclideanSpace ℝ (Fin 6)) (t : ℝ) :
    genusTwoChartA (x + t • EuclideanSpace.single 5 (1 : ℝ)) 1 = genusTwoChartA x 1
      * (rotJ * axisRot (axisAngle (x 2) (x 1)) t * rotJ⁻¹) := by
  simp only [genusTwoChartA, Matrix.cons_val_one, Matrix.cons_val_zero, line_apply]
  simp only [Fin.reduceEq, if_false, if_true, mul_zero, mul_one, add_zero, axisRot_add]
  group

/-- Along the line of the parameter `ψ = x 4`, the image of `a 0` is conjugated by a diagonal
matrix. -/
theorem genusTwoChartA_zero_line_four (x : EuclideanSpace ℝ (Fin 6)) (t : ℝ) :
    genusTwoChartA (x + t • EuclideanSpace.single 4 (1 : ℝ)) 0
      = torus t * genusTwoChartA x 0 * (torus t)⁻¹ := by
  simp only [genusTwoChartA, Matrix.cons_val_zero, line_apply]
  simp only [Fin.reduceEq, if_false, if_true, mul_zero, mul_one, add_zero]
  rw [add_comm (x 4) t, torus_add]
  group

/-- Along the line of the parameter `ψ = x 4`, the image of `b 0` is conjugated by a diagonal
matrix. -/
theorem genusTwoChartB_zero_line_four (x : EuclideanSpace ℝ (Fin 6)) (t : ℝ) :
    genusTwoChartB (x + t • EuclideanSpace.single 4 (1 : ℝ)) 0
      = torus t * genusTwoChartB x 0 * (torus t)⁻¹ := by
  simp only [genusTwoChartB, Matrix.cons_val_zero, line_apply]
  simp only [Fin.reduceEq, if_false, if_true, mul_zero, mul_one, add_zero]
  rw [add_comm (x 4) t, torus_add]
  group

/-- The image of `a 1` does not depend on the parameter `s₀ = x 3`. -/
theorem genusTwoChartA_one_line_three (x : EuclideanSpace ℝ (Fin 6)) (t : ℝ) :
    genusTwoChartA (x + t • EuclideanSpace.single 3 (1 : ℝ)) 1 = genusTwoChartA x 1 := by
  simp only [genusTwoChartA, Matrix.cons_val_one, Matrix.cons_val_zero, line_apply]
  simp only [Fin.reduceEq, if_false, mul_zero, add_zero]

/-- The images of `b 0`, `b 1` do not depend on the parameter `s₀ = x 3`. -/
theorem genusTwoChartB_line_three (x : EuclideanSpace ℝ (Fin 6)) (t : ℝ) (j : Fin 2) :
    genusTwoChartB (x + t • EuclideanSpace.single 3 (1 : ℝ)) j = genusTwoChartB x j := by
  fin_cases j <;>
    simp only [genusTwoChartB, Matrix.cons_val_one, Matrix.cons_val_zero, line_apply,
      Fin.reduceEq, if_false, mul_zero, add_zero, Fin.zero_eta, Fin.mk_one]

/-- The image of `a 0` does not depend on the parameter `s₁ = x 5`. -/
theorem genusTwoChartA_zero_line_five (x : EuclideanSpace ℝ (Fin 6)) (t : ℝ) :
    genusTwoChartA (x + t • EuclideanSpace.single 5 (1 : ℝ)) 0 = genusTwoChartA x 0 := by
  simp only [genusTwoChartA, Matrix.cons_val_zero, line_apply]
  simp only [Fin.reduceEq, if_false, mul_zero, add_zero]

/-- The images of `b 0`, `b 1` do not depend on the parameter `s₁ = x 5`. -/
theorem genusTwoChartB_line_five (x : EuclideanSpace ℝ (Fin 6)) (t : ℝ) (j : Fin 2) :
    genusTwoChartB (x + t • EuclideanSpace.single 5 (1 : ℝ)) j = genusTwoChartB x j := by
  fin_cases j <;>
    simp only [genusTwoChartB, Matrix.cons_val_one, Matrix.cons_val_zero, line_apply,
      Fin.reduceEq, if_false, mul_zero, add_zero, Fin.zero_eta, Fin.mk_one]

/-- The image of `a 1` does not depend on the parameter `ψ = x 4`. -/
theorem genusTwoChartA_one_line_four (x : EuclideanSpace ℝ (Fin 6)) (t : ℝ) :
    genusTwoChartA (x + t • EuclideanSpace.single 4 (1 : ℝ)) 1 = genusTwoChartA x 1 := by
  simp only [genusTwoChartA, Matrix.cons_val_one, Matrix.cons_val_zero, line_apply]
  simp only [Fin.reduceEq, if_false, mul_zero, add_zero]

/-- The image of `b 1` does not depend on the parameter `ψ = x 4`. -/
theorem genusTwoChartB_one_line_four (x : EuclideanSpace ℝ (Fin 6)) (t : ℝ) :
    genusTwoChartB (x + t • EuclideanSpace.single 4 (1 : ℝ)) 1 = genusTwoChartB x 1 := by
  simp only [genusTwoChartB, Matrix.cons_val_one, Matrix.cons_val_zero, line_apply]
  simp only [Fin.reduceEq, if_false, mul_zero, add_zero]

/-! ### Derivatives of the traces of the images of `b 0`, `b 1` -/

/-- The derivative at `0` of `2 cos (a + t m)`, as a complex number. -/
theorem hasDerivAt_two_mul_cos (a m : ℝ) :
    HasDerivAt (fun t : ℝ => ((2 * Real.cos (a + t * m) : ℝ) : ℂ))
      ((-(2 * Real.sin a) * m : ℝ) : ℂ) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => a + t * m) m 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const m).const_add a
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.cos (a + t * m))
      (2 * (-Real.sin (a + 0 * m) * m)) 0 :=
    h1.cos.const_mul 2
  exact h2.ofReal_comp.congr_deriv (by simp; ring)

/-- The derivative of the trace of the image of `b 0` along the family. -/
theorem fderiv_trace_genusTwoChart_genusTwoB_zero {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (j : Fin 6) :
    fderiv ℝ (fun y => (genusTwoChart y (genusTwoB 0)).1.trace) x (EuclideanSpace.single j 1)
      = ((-(2 * Real.sin (x 0)) * (if (0 : Fin 6) = j then 1 else 0) : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ (fun y => (genusTwoChart y (genusTwoB 0)).1.trace) x := by
    have e1 : (fun y => (genusTwoChart y (genusTwoB 0)).1.trace)
        = fun y => (genusTwoChart y (genusTwoB 0)).1 0 0
          + (genusTwoChart y (genusTwoB 0)).1 1 1 := by
      funext y
      rw [trace_fin_two]
    rw [e1]
    exact (differentiableAt_genusTwoChart hx _ 0 0).add (differentiableAt_genusTwoChart hx _ 1 1)
  refine fderiv_eq_of_hasDerivAt_line hd (hasDerivAt_two_mul_cos (x 0) _) ?_
  filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
  rw [trace_su2, genusTwoChart_genusTwoB ht, re_genusTwoChartB_zero, line_apply]

/-- The derivative of the trace of the image of `b 1` along the family. -/
theorem fderiv_trace_genusTwoChart_genusTwoB_one {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (j : Fin 6) :
    fderiv ℝ (fun y => (genusTwoChart y (genusTwoB 1)).1.trace) x (EuclideanSpace.single j 1)
      = ((-(2 * Real.sin (x 2)) * (if (2 : Fin 6) = j then 1 else 0) : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ (fun y => (genusTwoChart y (genusTwoB 1)).1.trace) x := by
    have e1 : (fun y => (genusTwoChart y (genusTwoB 1)).1.trace)
        = fun y => (genusTwoChart y (genusTwoB 1)).1 0 0
          + (genusTwoChart y (genusTwoB 1)).1 1 1 := by
      funext y
      rw [trace_fin_two]
    rw [e1]
    exact (differentiableAt_genusTwoChart hx _ 0 0).add (differentiableAt_genusTwoChart hx _ 1 1)
  refine fderiv_eq_of_hasDerivAt_line hd (hasDerivAt_two_mul_cos (x 2) _) ?_
  filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
  rw [trace_su2, genusTwoChart_genusTwoB ht, re_genusTwoChartB_one, line_apply]

/-! ### The pairings of the twist directions with all tangents -/

/-- The matrix `c (B - τ)` is unchanged by conjugation with `B`. -/
theorem conj_smul_sub_smul_one (B : specialUnitaryGroup (Fin 2) ℂ) (c τ : ℝ) :
    B.1 * (c • (B.1 - τ • (1 : Matrix (Fin 2) (Fin 2) ℂ))) * (B⁻¹).1
      = c • (B.1 - τ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    mul_assoc, coe_mul_coe_inv, mul_one]

/-- The pairings of the tangent in the direction of the twist parameter `s₀ = x 3` with all
the tangents: `ω (∂/∂s₀, ·) = 2 dφ₀`. -/
theorem goldmanForm_genusTwoChart_three {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (j : Fin 6) :
    goldmanForm genusTwoA genusTwoB (genusTwoChart x) (tangentCocycle genusTwoChart x 3)
      (tangentCocycle genusTwoChart x j) = if j = 0 then 2 else 0 := by
  have hs0 : Real.sin (x 0) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, hx.2.2.1])
      (by linarith [hx.1, hx.2.2.2.1])).ne'
  set Zb : Matrix (Fin 2) (Fin 2) ℂ := (1 / Real.sin (x 0)) •
    ((genusTwoChart x (genusTwoB 0)).1 - Real.cos (x 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    with hZb
  have tb : ∀ i, tangentCocycle genusTwoChart x 3 (genusTwoB i) = 0 := fun i =>
    tangentCocycle_genusTwoChart_eq_zero hx 3 _ (by
      filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
      rw [genusTwoChart_genusTwoB ht, genusTwoChart_genusTwoB hx, genusTwoChartB_line_three])
  have ta1 : tangentCocycle genusTwoChart x 3 (genusTwoA 1) = 0 :=
    tangentCocycle_genusTwoChart_eq_zero hx 3 _ (by
      filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
      rw [genusTwoChart_genusTwoA ht, genusTwoChart_genusTwoA hx,
        genusTwoChartA_one_line_three])
  have ta0 : tangentCocycle genusTwoChart x 3 (genusTwoA 0)
      = (genusTwoChart x (genusTwoA 0)).1 * Zb * (genusTwoChart x (genusTwoA 0))⁻¹.1 := by
    rw [tangentCocycle_genusTwoChart_eq_of_line hx 3 (genusTwoA 0)
      (F := fun t => (genusTwoChart x (genusTwoA 0)).1
        * (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sin t • Zb))
      (M := (genusTwoChart x (genusTwoA 0)).1 * Zb) (hasDerivAt_mul_cos_add_sin _ _)]
    filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
    rw [genusTwoChart_genusTwoA ht, genusTwoChartA_zero_line_three, Submonoid.coe_mul,
      coe_conj_axisRot _ _ _ hs0, hZb, genusTwoChart_genusTwoA hx, genusTwoChart_genusTwoB hx]
    rfl
  rw [goldmanForm_twist (genusTwoChart x) genusTwoA genusTwoB _
    (tangentCocycle_genusTwoChart_mul hx 3) ![Zb, 0] tb
    (fun i => by
      fin_cases i
      · simpa using ta0
      · simpa using ta1)
    (fun i => by
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [hZb]
        exact conj_smul_sub_smul_one _ _ _
      · simp)]
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, trace_zero, Complex.zero_re,
    neg_zero, add_zero]
  unfold tangentCocycle
  rw [hZb, re_trace_sub_smul_mul_tangent (U := fun y => genusTwoChart y (genusTwoB 0))
    (differentiableAt_genusTwoChart hx _), fderiv_trace_genusTwoChart_genusTwoB_zero hx,
    Complex.ofReal_re]
  by_cases h : j = 0
  · subst h
    simp
    field_simp
  · have h' : (0 : Fin 6) ≠ j := fun e => h e.symm
    simp [h, h']

/-- The pairings of the tangent in the direction of the twist parameter `s₁ = x 5` with all
the tangents: `ω (∂/∂s₁, ·) = 2 dφ₁`. -/
theorem goldmanForm_genusTwoChart_five {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (j : Fin 6) :
    goldmanForm genusTwoA genusTwoB (genusTwoChart x) (tangentCocycle genusTwoChart x 5)
      (tangentCocycle genusTwoChart x j) = if j = 2 then 2 else 0 := by
  have hs2 : Real.sin (x 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, hx.2.2.2.2.1])
      (by linarith [hx.1, hx.2.2.2.2.2.1])).ne'
  set Zb : Matrix (Fin 2) (Fin 2) ℂ := (1 / Real.sin (x 2)) •
    ((genusTwoChart x (genusTwoB 1)).1 - Real.cos (x 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    with hZb
  have tb : ∀ i, tangentCocycle genusTwoChart x 5 (genusTwoB i) = 0 := fun i =>
    tangentCocycle_genusTwoChart_eq_zero hx 5 _ (by
      filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
      rw [genusTwoChart_genusTwoB ht, genusTwoChart_genusTwoB hx, genusTwoChartB_line_five])
  have ta0 : tangentCocycle genusTwoChart x 5 (genusTwoA 0) = 0 :=
    tangentCocycle_genusTwoChart_eq_zero hx 5 _ (by
      filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
      rw [genusTwoChart_genusTwoA ht, genusTwoChart_genusTwoA hx,
        genusTwoChartA_zero_line_five])
  have ta1 : tangentCocycle genusTwoChart x 5 (genusTwoA 1)
      = (genusTwoChart x (genusTwoA 1)).1 * Zb * (genusTwoChart x (genusTwoA 1))⁻¹.1 := by
    rw [tangentCocycle_genusTwoChart_eq_of_line hx 5 (genusTwoA 1)
      (F := fun t => (genusTwoChart x (genusTwoA 1)).1
        * (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sin t • Zb))
      (M := (genusTwoChart x (genusTwoA 1)).1 * Zb) (hasDerivAt_mul_cos_add_sin _ _)]
    filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
    rw [genusTwoChart_genusTwoA ht, genusTwoChartA_one_line_five, Submonoid.coe_mul,
      coe_conj_axisRot _ _ _ hs2, hZb, genusTwoChart_genusTwoA hx, genusTwoChart_genusTwoB hx]
    rfl
  rw [goldmanForm_twist (genusTwoChart x) genusTwoA genusTwoB _
    (tangentCocycle_genusTwoChart_mul hx 5) ![0, Zb] tb
    (fun i => by
      fin_cases i
      · simpa using ta0
      · simpa using ta1)
    (fun i => by
      fin_cases i
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hZb]
        exact conj_smul_sub_smul_one _ _ _)]
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, trace_zero, Complex.zero_re,
    neg_zero, zero_add]
  unfold tangentCocycle
  rw [hZb, re_trace_sub_smul_mul_tangent (U := fun y => genusTwoChart y (genusTwoB 1))
    (differentiableAt_genusTwoChart hx _), fderiv_trace_genusTwoChart_genusTwoB_one hx,
    Complex.ofReal_re]
  by_cases h : j = 2
  · subst h
    simp
    field_simp
  · have h' : (2 : Fin 6) ≠ j := fun e => h e.symm
    simp [h, h']

/-- The matrix `diag(i, -i)` is unchanged by conjugation with a diagonal matrix of `SU(2)`. -/
theorem torus_conj_diagI (θ : ℝ) : (torus θ).1 * diagI.1 * ((torus θ)⁻¹).1 = diagI.1 := by
  obtain ⟨a00, a01, a10, a11⟩ := torus_apply θ
  obtain ⟨d00, d01, d10, d11⟩ := diagI_apply
  have hcomm : (torus θ).1 * diagI.1 = diagI.1 * (torus θ).1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, a10, a11, d00, d01, d10, d11,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  rw [hcomm, mul_assoc, coe_mul_coe_inv, mul_one]

/-- The pairings of the tangent in the direction of the parameter `ψ = x 4`, the rotation of
the first handle about the axis of its commutator, with all the tangents:
`ω (∂/∂ψ, ·) = 4 dη`. -/
theorem goldmanForm_genusTwoChart_four {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (j : Fin 6) :
    goldmanForm genusTwoA genusTwoB (genusTwoChart x) (tangentCocycle genusTwoChart x 4)
      (tangentCocycle genusTwoChart x j) = if j = 1 then 4 else 0 := by
  have tconj : ∀ γ : GenusTwoGroup,
      (∀ᶠ t in 𝓝 (0 : ℝ), genusTwoChart (x + t • EuclideanSpace.single 4 (1 : ℝ)) γ
        = torus t * genusTwoChart x γ * (torus t)⁻¹) →
      tangentCocycle genusTwoChart x 4 γ
        = diagI.1 - (genusTwoChart x γ).1 * diagI.1 * (genusTwoChart x γ)⁻¹.1 := by
    intro γ h
    rw [tangentCocycle_genusTwoChart_eq_of_line hx 4 γ
      (F := fun t => (torus t).1 * (genusTwoChart x γ).1 * (torus (-t)).1)
      (M := diagI.1 * (genusTwoChart x γ).1 - (genusTwoChart x γ).1 * diagI.1)
      (hasDerivAt_torus_conj _) (h.mono fun t ht => by rw [ht, torus_neg]; rfl)]
    rw [sub_mul, mul_assoc, coe_mul_coe_inv, mul_one]
  have ta0 := tconj (genusTwoA 0) (by
    filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
    rw [genusTwoChart_genusTwoA ht, genusTwoChart_genusTwoA hx, genusTwoChartA_zero_line_four])
  have tb0 := tconj (genusTwoB 0) (by
    filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
    rw [genusTwoChart_genusTwoB ht, genusTwoChart_genusTwoB hx, genusTwoChartB_zero_line_four])
  have ta1 : tangentCocycle genusTwoChart x 4 (genusTwoA 1) = 0 :=
    tangentCocycle_genusTwoChart_eq_zero hx 4 _ (by
      filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
      rw [genusTwoChart_genusTwoA ht, genusTwoChart_genusTwoA hx,
        genusTwoChartA_one_line_four])
  have tb1 : tangentCocycle genusTwoChart x 4 (genusTwoB 1) = 0 :=
    tangentCocycle_genusTwoChart_eq_zero hx 4 _ (by
      filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
      rw [genusTwoChart_genusTwoB ht, genusTwoChart_genusTwoB hx,
        genusTwoChartB_one_line_four])
  have hc := genusTwoChart_commutator hx
  have hZ : (genusTwoChart x (genusTwoA 0 * genusTwoB 0 * (genusTwoA 0)⁻¹
        * (genusTwoB 0)⁻¹)).1 * diagI.1
      * (genusTwoChart x (genusTwoA 0 * genusTwoB 0 * (genusTwoA 0)⁻¹ * (genusTwoB 0)⁻¹))⁻¹.1
      = diagI.1 := by
    rw [hc, ← torus_add]
    exact torus_conj_diagI _
  rw [goldmanForm_conj_handle (genusTwoChart x) genusTwoA genusTwoB
    (tangentCocycle_genusTwoChart_mul hx 4) (tangentCocycle_genusTwoChart_mul hx j) diagI.1
    ta0 tb0 ta1 tb1 hZ]
  set m : ℝ := 2 * (if (1 : Fin 6) = j then 1 else 0) with hm
  have tc : tangentCocycle genusTwoChart x j
      (genusTwoA 0 * genusTwoB 0 * (genusTwoA 0)⁻¹ * (genusTwoB 0)⁻¹) = m • diagI.1 := by
    rw [tangentCocycle_genusTwoChart_eq_of_line hx j _
      (F := fun t => (genusTwoChart x (genusTwoA 0 * genusTwoB 0 * (genusTwoA 0)⁻¹
        * (genusTwoB 0)⁻¹)).1 * (torus (t * m)).1)
      (M := (genusTwoChart x (genusTwoA 0 * genusTwoB 0 * (genusTwoA 0)⁻¹
        * (genusTwoB 0)⁻¹)).1 * (m • diagI.1)) (hasDerivAt_mul_torus _ _)]
    · rw [mul_smul_comm, smul_mul_assoc, hZ]
    · filter_upwards [eventually_line_mem_genusTwoChartDomain hx _] with t ht
      rw [genusTwoChart_commutator ht, hc, ← Submonoid.coe_mul, ← torus_add, ← torus_add,
        ← torus_add, line_apply]
      congr 2
      rw [hm]
      ring
  rw [tc, mul_smul_comm, trace_smul, coe_diagI_mul_self, Complex.real_smul,
    Complex.re_ofReal_mul]
  by_cases h : j = 1
  · subst h
    simp [hm]
    norm_num
  · have h' : (1 : Fin 6) ≠ j := fun e => h e.symm
    simp [hm, h, h']

/-! ### The matrix of the Goldman form and its volume -/

/-- The pairings of the tangents of the family are antisymmetric. -/
theorem goldmanForm_genusTwoChart_antisymm {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (i j : Fin 6) :
    goldmanForm genusTwoA genusTwoB (genusTwoChart x) (tangentCocycle genusTwoChart x i)
        (tangentCocycle genusTwoChart x j)
      = -goldmanForm genusTwoA genusTwoB (genusTwoChart x) (tangentCocycle genusTwoChart x j)
        (tangentCocycle genusTwoChart x i) := by
  have hR : (List.ofFn fun k : Fin 2 =>
      genusTwoA k * genusTwoB k * (genusTwoA k)⁻¹ * (genusTwoB k)⁻¹).prod = 1 := by
    rw [← prod_take_ofFn_self]
    exact commutatorProd_surfaceA_surfaceB
  exact foxSum_cup_antisymm (genusTwoChart x) genusTwoA genusTwoB hR
    (tangentCocycle_genusTwoChart_mul hx i) (tangentCocycle_genusTwoChart_mul hx j)

/-- The determinant of the matrix of the pairings of the tangents of the family is `256` at
every point of the domain. -/
theorem det_goldmanForm_genusTwoChart {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) :
    (Matrix.of fun i j : Fin 6 => goldmanForm genusTwoA genusTwoB (genusTwoChart x)
      (tangentCocycle genusTwoChart x i) (tangentCocycle genusTwoChart x j)).det = 256 := by
  rw [det_of_rows_cols (d₀ := 2) (d₁ := 4) (d₂ := 2)
    (fun j => goldmanForm_genusTwoChart_three hx j)
    (fun j => goldmanForm_genusTwoChart_four hx j)
    (fun j => goldmanForm_genusTwoChart_five hx j)
    (fun i => by
      rw [Matrix.of_apply, goldmanForm_genusTwoChart_antisymm hx,
        goldmanForm_genusTwoChart_three hx]
      split_ifs <;> simp)
    (fun i => by
      rw [Matrix.of_apply, goldmanForm_genusTwoChart_antisymm hx,
        goldmanForm_genusTwoChart_four hx]
      split_ifs <;> simp)
    (fun i => by
      rw [Matrix.of_apply, goldmanForm_genusTwoChart_antisymm hx,
        goldmanForm_genusTwoChart_five hx]
      split_ifs <;> simp)]
  norm_num

/-- The domain is not empty. -/
theorem genusTwoChartDomain_nonempty : genusTwoChartDomain.Nonempty := by
  refine ⟨!₂[Real.pi / 2, Real.pi / 4, Real.pi / 2, 0, Real.pi / 4, 0], ?_⟩
  have hpi := Real.pi_pos
  simp only [genusTwoChartDomain, Set.mem_ofPred_eq]
  simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The generators `a 0`, `a 1`, `b 0`, `b 1` of the genus two surface group are standard
generators. -/
theorem isStandardGenerators_genusTwo : IsStandardGenerators genusTwoA genusTwoB :=
  isStandardGenerators_surface

/-- The density of the volume of the Goldman form in the coordinates of the family is `16` at
every point of the domain. -/
theorem familyDensity_genusTwoChart {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) :
    familyDensity genusTwoA genusTwoB genusTwoChart x = 16 := by
  unfold familyDensity
  rw [det_goldmanForm_genusTwoChart hx, show |(256 : ℝ)| = 16 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The density of the volume of the Goldman form in the coordinates of the family is `16` at
every point of the domain, for every system of standard generators of the genus two surface
group. -/
theorem familyDensity_genusTwoChart_of_isStandardGenerators {a b : Fin 2 → GenusTwoGroup}
    (hab : IsStandardGenerators a b) {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) : familyDensity a b genusTwoChart x = 16 := by
  rw [familyDensity_eq_of_isStandardGenerators a b hab genusTwoChart
    (differentiableAt_genusTwoChart hx), familyDensity_genusTwoChart hx]

/-- A symplectic volume of genus two on the classes of irreducible representations of the genus
two surface group gives the set of classes of the representations of the family with parameter
in a measurable subset `W` of the domain the measure `16 * volume W`. -/
theorem IsSymplecticVolume.measure_genusTwoChart
    [MeasurableSpace ↥(irreducibleLocus GenusTwoGroup)]
    [BorelSpace ↥(irreducibleLocus GenusTwoGroup)]
    {ν : MeasureTheory.Measure ↥(irreducibleLocus GenusTwoGroup)} (hν : IsSymplecticVolume 2 ν)
    {W : Set (EuclideanSpace ℝ (Fin 6))} (hW : W ⊆ genusTwoChartDomain)
    (hm : MeasurableSet W) :
    ν {c | ∃ x ∈ W, (c : RepSpace GenusTwoGroup) = RepSpace.mk (genusTwoChart x)}
      = 16 * MeasureTheory.volume W := by
  have h := ((isSymplecticVolume_iff 2 ν).mp hν).2 genusTwoA genusTwoB
    isStandardGenerators_genusTwo genusTwoChartDomain
    genusTwoChart isOpen_genusTwoChartDomain contDiffOn_genusTwoChart
    (fun x hx => isIrreducible_genusTwoChart hx) injOn_mk_genusTwoChart W hW hm
  rw [h, MeasureTheory.setLIntegral_congr_fun hm (g := fun _ => 16)
    (fun x hx => by rw [familyDensity_genusTwoChart (hW hx)]; simp)]
  simp

/-- The domain of the family has positive volume. -/
theorem volume_genusTwoChartDomain_pos :
    0 < MeasureTheory.volume genusTwoChartDomain :=
  isOpen_genusTwoChartDomain.measure_pos _ genusTwoChartDomain_nonempty

/-- The zero measure is not a symplectic volume of genus two on the classes of irreducible
representations of the genus two surface group. -/
theorem not_isSymplecticVolume_two_zero [MeasurableSpace ↥(irreducibleLocus GenusTwoGroup)]
    [BorelSpace ↥(irreducibleLocus GenusTwoGroup)] :
    ¬ IsSymplecticVolume 2 (0 : MeasureTheory.Measure ↥(irreducibleLocus GenusTwoGroup)) := by
  intro h
  have h1 := h.measure_genusTwoChart subset_rfl isOpen_genusTwoChartDomain.measurableSet
  have h2 := volume_genusTwoChartDomain_pos
  simp only [MeasureTheory.Measure.coe_zero, Pi.zero_apply] at h1
  rcases mul_eq_zero.1 h1.symm with h3 | h3
  · simp at h3
  · exact h2.ne' h3

end SU2Rep
