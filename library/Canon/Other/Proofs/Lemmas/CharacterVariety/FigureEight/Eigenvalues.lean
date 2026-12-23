import Canon.Other.Proofs.CharacterVariety.APolynomial
import Canon.Other.Proofs.Lemmas.CharacterVariety.PlaneCurve
import Canon.Other.Proofs.Lemmas.CharacterVariety.Trefoil.Eigenvalues
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Group

/-!
# The eigenvalue curve of the figure eight knot

The group of the figure eight diagram has two generators `x` and `y` with one relation `w x = y w`
for `w = x⁻¹ y x y⁻¹`. The eigenvalue pairs `(l, m)` of the longitude and of `x` are exactly the
points of the torus on `l = 1` or on `m⁴ l² + (-m⁸ + m⁶ + 2 m⁴ + m² - 1) l + m⁴ = 0`, so that the
product of the two polynomials is the A-polynomial. Every point of the second curve comes from one
of Riley's representations.
-/

noncomputable section

open scoped MatrixGroups
open Matrix Polynomial

namespace Canon.CharacterVariety.FigureEightGroup

/-- The longitude, in two generators. -/
def longitude {G : Type*} [Group G] (x y : G) : G :=
  (x⁻¹ * y * x * y⁻¹ * x)⁻¹ * (y * x * y⁻¹) * x⁻¹ * y

/-- The polynomial of the representations that send the generators to triangular matrices with
off-diagonal product `z`. -/
def riley (m z : ℂ) : ℂ := z ^ 2 + (m ^ 2 + m⁻¹ ^ 2 - 3) * z + 3 - m ^ 2 - m⁻¹ ^ 2

/-- The first eigenvalue of the longitude in these representations. -/
def longitudeValue (m z : ℂ) : ℂ :=
  (m ^ 2 - m⁻¹ ^ 2) * z + m ^ 4 - 2 * m ^ 2 - 1 + m⁻¹ ^ 2

variable {A B : SL(2, ℂ)} {m a b : ℂ} (hm : m ≠ 0) (hA : A.1 = !![m, a; 0, m⁻¹])
  (hB : B.1 = !![m, 0; b, m⁻¹])

include hm hA hB in
theorem relation_apply_zero_one :
    (A⁻¹ * B * A * B⁻¹ * A).1 0 1 - (B * (A⁻¹ * B * A * B⁻¹)).1 0 1 = a * riley m (a * b) := by
  simp [hA, hB, riley, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
  field_simp
  ring

include hm hA hB in
theorem relation_of_riley (h : riley m (a * b) = 0) :
    A⁻¹ * B * A * B⁻¹ * A = B * (A⁻¹ * B * A * B⁻¹) := by
  unfold riley at h
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hA, hB, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
  · field_simp
  · field_simp at h ⊢; linear_combination a * h
  · field_simp at h ⊢; linear_combination (-b) * h
  · field_simp; ring

include hm hA hB in
/-- The first basis vector is an eigenvector of the longitude. -/
theorem longitude_mulVec (h : riley m (a * b) = 0) :
    (longitude A B).1 *ᵥ ![1, 0] = longitudeValue m (a * b) • ![1, 0] := by
  have hC : (B * A * B⁻¹).1 = !![m * (1 - a * b), a * m ^ 2;
      b * (1 - a * b) - b * m⁻¹ ^ 2, a * b * m + m⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hA, hB, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] <;> field_simp <;> ring
  have e : longitude A B = A⁻¹ * (B * A * B⁻¹)⁻¹ * A * (B * A * B⁻¹) * A⁻¹ * B := by
    unfold longitude; group
  unfold riley at h
  rw [e, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv A,
    SpecialLinearGroup.coe_inv (B * A * B⁻¹), hC, hA, hB]
  simp only [← mulVec_mulVec, adjugate_fin_two]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, longitudeValue]
  · field_simp at h ⊢; grind
  · field_simp at h ⊢; grind

/-- A pair on the curve of the figure eight comes from a point of the Riley curve. -/
theorem exists_riley {m l : ℂ} (hm : m ≠ 0)
    (h : m ^ 4 * l ^ 2 + (-m ^ 8 + m ^ 6 + 2 * m ^ 4 + m ^ 2 - 1) * l + m ^ 4 = 0) :
    ∃ z, riley m z = 0 ∧ longitudeValue m z = l := by
  unfold riley longitudeValue
  by_cases hu : m ^ 4 = 1
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
      ((m ^ 2 + m⁻¹ ^ 2 - 3) ^ 2 - 4 * (3 - m ^ 2 - m⁻¹ ^ 2)) two_pos
    refine ⟨(-(m ^ 2 + m⁻¹ ^ 2 - 3) + s) / 2, by linear_combination hs / 4, ?_⟩
    have hi : m⁻¹ ^ 2 = m ^ 2 := by
      field_simp
      linear_combination -hu
    rw [hi]
    have h2 : (l - (m ^ 4 - m ^ 2 - 1)) ^ 2 = 0 := by
      grind
    have h3 := eq_zero_of_pow_eq_zero h2
    linear_combination -h3
  · have ha : m ^ 2 - m⁻¹ ^ 2 ≠ 0 := fun ha => hu (by field_simp at ha; linear_combination ha)
    refine ⟨(l - (m ^ 4 - 2 * m ^ 2 - 1 + m⁻¹ ^ 2)) / (m ^ 2 - m⁻¹ ^ 2), ?_, by
      rw [mul_div_cancel₀ _ ha]; ring⟩
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 4 hm)) ?_
    rw [mul_zero]
    field_simp
    grind

/-- The value of the longitude at a point of the Riley curve lies on the curve of the figure
eight. -/
theorem curve_longitudeValue {m z : ℂ} (hm : m ≠ 0) (h : riley m z = 0) :
    m ^ 4 * longitudeValue m z ^ 2 +
      (-m ^ 8 + m ^ 6 + 2 * m ^ 4 + m ^ 2 - 1) * longitudeValue m z + m ^ 4 = 0 := by
  unfold riley at h
  unfold longitudeValue
  field_simp at h ⊢
  grind

theorem inv_mulVec_eq {M : SL(2, ℂ)} {u : Fin 2 → ℂ} {c : ℂ} (hu : u ≠ 0)
    (h : M.1 *ᵥ u = c • u) : (M⁻¹).1 *ᵥ u = c⁻¹ • u := by
  simpa using TrefoilGroup.eigen_pow_inv (TrefoilGroup.eigenvalue_ne_zero hu h) h 1

/-- On a line that both generators keep, the longitude acts as the identity. -/
theorem longitude_mulVec_common {X Y : SL(2, ℂ)}
    (hrel : X⁻¹ * Y * X * Y⁻¹ * X = Y * (X⁻¹ * Y * X * Y⁻¹))
    {u : Fin 2 → ℂ} {a b : ℂ} (hu : u ≠ 0) (hX : X.1 *ᵥ u = a • u) (hY : Y.1 *ᵥ u = b • u) :
    (longitude X Y).1 *ᵥ u = u := by
  have ha := TrefoilGroup.eigenvalue_ne_zero hu hX
  have hb := TrefoilGroup.eigenvalue_ne_zero hu hY
  have hX' := inv_mulVec_eq hu hX
  have hY' := inv_mulVec_eq hu hY
  have h := congrArg (fun M : SL(2, ℂ) => M.1 *ᵥ u) hrel
  simp only [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hX, hY, hX', hY', mulVec_smul,
    smul_smul] at h
  have hab := smul_left_injective ℂ hu h
  have e : longitude X Y = X⁻¹ * (Y * (X⁻¹ * Y⁻¹)) * X * (Y * X * Y⁻¹) * X⁻¹ * Y := by
    unfold longitude; group
  simp only [e, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hX, hY, hX', hY', mulVec_smul,
    smul_smul]
  convert one_smul ℂ u using 2
  field_simp at hab ⊢
  grind

variable {G : Type*} [Group G] {x y : G}
  (hrel : x⁻¹ * y * x * y⁻¹ * x = y * (x⁻¹ * y * x * y⁻¹))
  (hlift : ∀ {H : Type} [Group H] (a b : H),
    a⁻¹ * b * a * b⁻¹ * a = b * (a⁻¹ * b * a * b⁻¹) → ∃ f : G →* H, f x = a ∧ f y = b)

theorem map_longitude {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (longitude x y) = longitude (f x) (f y) := by
  simp [longitude]

include hrel in
/-- The eigenvalue pairs lie on `l = 1` or on the curve of the figure eight. -/
theorem eigenvalueSet_subset {l m : ℂ} (hp : (l, m) ∈ eigenvalueSet x (longitude x y)) :
    l ≠ 0 ∧ m ≠ 0 ∧
      (l = 1 ∨ m ^ 4 * l ^ 2 + (-m ^ 8 + m ^ 6 + 2 * m ^ 4 + m ^ 2 - 1) * l + m ^ 4 = 0) := by
  obtain ⟨ρ, v, hv, hl, hm⟩ := hp
  simp only at hl hm
  rw [map_longitude] at hl
  have hXY := congrArg ρ hrel
  simp only [map_mul, map_inv] at hXY
  set X := ρ x
  set Y := ρ y
  have hm0 := TrefoilGroup.eigenvalue_ne_zero hv hm
  refine ⟨TrefoilGroup.eigenvalue_ne_zero hv hl, hm0, ?_⟩
  have hred : ∀ (u : Fin 2 → ℂ) (a b : ℂ), u ≠ 0 → X.1 *ᵥ u = a • u → Y.1 *ᵥ u = b • u → l = 1 :=
    fun u a b hu hXu hYu =>
      TrefoilGroup.eq_one_of_fixed hu hv (longitude_mulVec_common hXY hu hXu hYu) hl
  -- `y` is conjugate to `x`
  have htr : Y.1.trace = X.1.trace := by
    set W := X⁻¹ * Y * X * Y⁻¹
    rw [show Y = W * X * W⁻¹ from eq_mul_inv_of_mul_eq hXY.symm, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_mul, trace_mul_comm, ← mul_assoc, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel, SpecialLinearGroup.coe_one, one_mul]
  obtain ⟨w, hw0, hw⟩ := TrefoilGroup.exists_eigenvector (M := Y) (a := m⁻¹) (by
    have hd := (TrefoilGroup.det_sub_smul_one X m).symm.trans (exists_mulVec_eq_zero_iff.1
      ⟨v, hv, by rw [sub_mulVec, hm, smul_mulVec, one_mulVec, sub_self]⟩)
    rw [htr]; field_simp; linear_combination hd)
  rcases em (v 0 * w 1 - w 0 * v 1 = 0) with hd | hd
  · left
    obtain ⟨s, rfl⟩ : ∃ s : ℂ, v = s • w := by
      rcases eq_or_ne (w 0) 0 with h0 | h0
      · have h1 : w 1 ≠ 0 := fun h1 => hw0 (funext fun i => by fin_cases i <;> assumption)
        refine ⟨v 1 / w 1, funext fun i => ?_⟩
        fin_cases i
        · simp [h0]; exact mul_left_cancel₀ h1 (by linear_combination hd + v 1 * h0)
        · simp [h1]
      · refine ⟨v 0 / w 0, funext fun i => ?_⟩
        fin_cases i
        · simp [h0]
        · simp; field_simp; linear_combination -hd
    exact hred _ _ m⁻¹ hv hm (by rw [mulVec_smul, hw, smul_comm])
  set d := v 0 * w 1 - w 0 * v 1 with hdd
  let P₀ : SL(2, ℂ) := ⟨!![v 0 / d, w 0; v 1 / d, w 1], by
    rw [det_fin_two_of]; field_simp; linear_combination -hdd⟩
  have e0 : P₀.1 *ᵥ ![1, 0] = d⁻¹ • v := by
    ext i; fin_cases i <;> simp [P₀] <;> field_simp
  have e1 : P₀.1 *ᵥ ![0, 1] = w := by
    ext i; fin_cases i <;> simp [P₀]
  have hconj : ∀ (M : SL(2, ℂ)) (e u : Fin 2 → ℂ) (c r : ℂ), M.1 *ᵥ u = c • u →
      P₀.1 *ᵥ e = r • u → (P₀⁻¹ * M * P₀).1 *ᵥ e = c • e := fun M e u c r h he => by
    have he' : (P₀⁻¹).1 *ᵥ (r • u) = e := by
      rw [← he, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
        SpecialLinearGroup.coe_one, one_mulVec]
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, he, mulVec_smul,
      ← mulVec_mulVec, h, mulVec_smul, smul_comm, ← mulVec_smul, he']
  set f : SL(2, ℂ) →* SL(2, ℂ) := (MulAut.conj P₀⁻¹).toMonoidHom
  have hf : ∀ M, f M = P₀⁻¹ * M * P₀ := fun M => by simp [f]
  have colX : (f X).1 *ᵥ ![1, 0] = m • ![1, 0] := by
    rw [hf]; exact hconj X _ v m d⁻¹ hm e0
  have colY : (f Y).1 *ᵥ ![0, 1] = m⁻¹ • ![0, 1] := by
    rw [hf]; exact hconj Y _ w m⁻¹ 1 hw (e1.trans (one_smul ℂ w).symm)
  have X00 : (f X).1 0 0 = m := by simpa [mulVec, dotProduct] using congrFun colX 0
  have X10 : (f X).1 1 0 = 0 := by simpa [mulVec, dotProduct] using congrFun colX 1
  have Y01 : (f Y).1 0 1 = 0 := by simpa [mulVec, dotProduct] using congrFun colY 0
  have Y11 : (f Y).1 1 1 = m⁻¹ := by simpa [mulVec, dotProduct] using congrFun colY 1
  have X11 : (f X).1 1 1 = m⁻¹ := by
    have := (f X).2
    rw [det_fin_two, X00, X10] at this
    field_simp
    linear_combination this
  have Y00 : (f Y).1 0 0 = m := by
    have := (f Y).2
    rw [det_fin_two, Y01, Y11] at this
    field_simp at this
    linear_combination this
  obtain ⟨a, ha⟩ : ∃ a, a = (f X).1 0 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (f Y).1 1 0 := ⟨_, rfl⟩
  have hA : (f X).1 = !![m, a; 0, m⁻¹] := by
    rw [eta_fin_two (f X).1, X00, X10, X11, ha]
  have hB : (f Y).1 = !![m, 0; b, m⁻¹] := by
    rw [eta_fin_two (f Y).1, Y00, Y01, Y11, hb]
  by_cases ha0 : a = 0
  · left
    refine hred w m⁻¹ m⁻¹ hw0 ?_ hw
    have h := congrArg (P₀.1 *ᵥ ·) (show (f X).1 *ᵥ ![0, 1] = m⁻¹ • ![0, 1] by
      ext i; fin_cases i <;> simp [hA, ha0])
    rwa [hf, mulVec_smul, e1, mulVec_mulVec, ← SpecialLinearGroup.coe_mul,
      show P₀ * (P₀⁻¹ * X * P₀) = X * P₀ by group, SpecialLinearGroup.coe_mul, ← mulVec_mulVec,
      e1] at h
  have hrel' : (f X)⁻¹ * f Y * f X * (f Y)⁻¹ * f X = f Y * ((f X)⁻¹ * f Y * f X * (f Y)⁻¹) := by
    simpa only [map_mul, map_inv] using congrArg f hXY
  have hr : riley m (a * b) = 0 := (mul_eq_zero.1 (by
    rw [← relation_apply_zero_one hm0 hA hB, hrel', sub_self])).resolve_left ha0
  right
  have hl' : (longitude (f X) (f Y)).1 *ᵥ ![1, 0] = l • ![1, 0] := by
    rw [← map_longitude, hf]
    exact hconj _ _ v l d⁻¹ hl e0
  have : longitudeValue m (a * b) = l :=
    smul_left_injective ℂ (show (![1, 0] : Fin 2 → ℂ) ≠ 0 by simp)
      ((longitude_mulVec hm0 hA hB hr).symm.trans hl')
  exact this ▸ curve_longitudeValue hm0 hr

include hlift in
/-- Both curves consist of eigenvalue pairs. -/
theorem mem_eigenvalueSet {l m : ℂ} (hm : m ≠ 0)
    (h : l = 1 ∨ m ^ 4 * l ^ 2 + (-m ^ 8 + m ^ 6 + 2 * m ^ 4 + m ^ 2 - 1) * l + m ^ 4 = 0) :
    (l, m) ∈ eigenvalueSet x (longitude x y) := by
  have key : ∀ a b : ℂ, ∃ A B : SL(2, ℂ), A.1 = !![m, a; 0, m⁻¹] ∧ B.1 = !![m, 0; b, m⁻¹] :=
    fun a b => ⟨⟨!![m, a; 0, m⁻¹], by simp [det_fin_two_of, hm]⟩,
      ⟨!![m, 0; b, m⁻¹], by simp [det_fin_two_of, hm]⟩, rfl, rfl⟩
  rcases h with rfl | h
  · obtain ⟨A, -, hA, -⟩ := key 0 0
    have hA' : A⁻¹ * A * A * A⁻¹ * A = A * (A⁻¹ * A * A * A⁻¹) := by group
    obtain ⟨ρ, hx, hy⟩ := hlift A A hA'
    have hAu : A.1 *ᵥ ![1, 0] = m • ![1, 0] := by ext i; fin_cases i <;> simp [hA]
    refine ⟨ρ, ![1, 0], by simp, ?_, by rw [hx, hAu]⟩
    rw [map_longitude, hx, hy, one_smul]
    exact longitude_mulVec_common hA' (by simp) hAu hAu
  · obtain ⟨z, hz, rfl⟩ := exists_riley hm h
    obtain ⟨A, B, hA, hB⟩ := key 1 z
    rw [← one_mul z] at hz ⊢
    obtain ⟨ρ, hx, hy⟩ := hlift A B (relation_of_riley hm hA hB hz)
    refine ⟨ρ, ![1, 0], by simp, ?_, ?_⟩
    · rw [map_longitude, hx, hy]
      exact longitude_mulVec hm hA hB hz
    · rw [hx]
      ext i; fin_cases i <;> simp [hA]

/-- The non-abelian factor of the A-polynomial of the figure eight. -/
def curve : ℂ[X][X] :=
  C (X ^ 4) * X ^ 2 + C (-X ^ 8 + X ^ 6 + 2 * X ^ 4 + X ^ 2 - 1) * X + C (X ^ 4)

theorem evalEval_curve (m l : ℂ) :
    curve.evalEval m l =
      m ^ 4 * l ^ 2 + (-m ^ 8 + m ^ 6 + 2 * m ^ 4 + m ^ 2 - 1) * l + m ^ 4 := by
  simp [curve, evalEval_C]

theorem middle_coeff_ne (i j : ℕ) (c c' : ℂ) :
    (-X ^ 8 + X ^ 6 + 2 * X ^ 4 + X ^ 2 - 1 : ℂ[X]) ≠ C c * X ^ i + C c' * X ^ j := fun h => by
  have h0 := congrArg (coeff · 0) h
  have h2 := congrArg (coeff · 2) h
  have h6 := congrArg (coeff · 6) h
  simp [coeff_X_pow, coeff_one] at h0 h2 h6
  grind

theorem not_X_dvd_middle : ¬ X ∣ (-X ^ 8 + X ^ 6 + 2 * X ^ 4 + X ^ 2 - 1 : ℂ[X]) := by
  simp [X_dvd_iff, coeff_X_pow]

theorem coeff_quadratic {R : Type*} [CommRing R] (a b c : R) :
    (C a * X ^ 2 + C b * X + C c).coeff 0 = c ∧ (C a * X ^ 2 + C b * X + C c).coeff 1 = b ∧
      (C a * X ^ 2 + C b * X + C c).coeff 2 = a ∧ (C a * X ^ 2 + C b * X + C c).coeff 3 = 0 := by
  simp [coeff_X, coeff_C, coeff_X_pow]

theorem coeff_curve :
    curve.coeff 0 = X ^ 4 ∧ curve.coeff 1 = -X ^ 8 + X ^ 6 + 2 * X ^ 4 + X ^ 2 - 1 ∧
      curve.coeff 2 = X ^ 4 :=
  ⟨(coeff_quadratic ..).1, (coeff_quadratic ..).2.1, (coeff_quadratic ..).2.2.1⟩

theorem natDegree_curve : curve.natDegree = 2 := by
  unfold curve
  compute_degree!

theorem irreducible_curve : Irreducible curve := by
  have h0 : curve ≠ 0 := fun h => by
    have := natDegree_curve
    simp [h] at this
  refine ⟨fun h => ?_, fun f g hfg => ?_⟩
  · have := natDegree_curve
    simp [natDegree_eq_zero_of_isUnit h] at this
  have hdeg := natDegree_mul (p := f) (q := g) (left_ne_zero_of_mul (hfg ▸ h0))
    (right_ne_zero_of_mul (hfg ▸ h0))
  rw [← hfg, natDegree_curve] at hdeg
  -- a factor that is free of `L` divides the coefficients, which are coprime
  have hconst : ∀ f g : ℂ[X][X], curve = f * g → f.natDegree = 0 → IsUnit f := fun f g hfg hf => by
    obtain ⟨a, rfl⟩ : ∃ a, f = C a := ⟨_, eq_C_of_natDegree_eq_zero hf⟩
    have hd := fun i => (C_dvd_iff_dvd_coeff a curve).1 ⟨g, hfg⟩ i
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow prime_X 4).1 (coeff_curve.2.2 ▸ hd 2)
    rcases i with _ | i
    · exact isUnit_C.2 (hi.symm.isUnit (by simp))
    · exact absurd (((dvd_pow_self X i.succ_ne_zero).trans hi.symm.dvd).trans
        (coeff_curve.2.1 ▸ hd 1)) not_X_dvd_middle
  rcases Nat.eq_zero_or_pos f.natDegree with hf | hf
  · exact .inl (hconst f g hfg hf)
  rcases Nat.eq_zero_or_pos g.natDegree with hg | hg
  · exact .inr (hconst g f (hfg.trans (mul_comm f g)) hg)
  -- two linear factors would give the middle coefficient only two monomials
  exfalso
  obtain ⟨p, q, rfl⟩ : ∃ p q, f = C p * X + C q :=
    ⟨_, _, eq_X_add_C_of_natDegree_le_one (by omega)⟩
  obtain ⟨r, s, rfl⟩ : ∃ r s, g = C r * X + C s :=
    ⟨_, _, eq_X_add_C_of_natDegree_le_one (by omega)⟩
  rw [show (C p * X + C q) * (C r * X + C s) =
    C (p * r) * X ^ 2 + C (p * s + q * r) * X + C (q * s) by simp only [map_mul, map_add]; ring]
    at hfg
  have e0 : q * s = X ^ 4 := (coeff_quadratic ..).1.symm.trans
    ((congrArg (coeff · 0) hfg).symm.trans coeff_curve.1)
  have e2 : p * r = X ^ 4 := (coeff_quadratic ..).2.2.1.symm.trans
    ((congrArg (coeff · 2) hfg).symm.trans coeff_curve.2.2)
  have e1 : p * s + q * r = -X ^ 8 + X ^ 6 + 2 * X ^ 4 + X ^ 2 - 1 :=
    (coeff_quadratic ..).2.1.symm.trans ((congrArg (coeff · 1) hfg).symm.trans coeff_curve.2.1)
  have mono : ∀ p : ℂ[X], p ∣ X ^ 4 → ∃ i c, p = C c * X ^ i := fun p hp => by
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow prime_X 4).1 hp
    obtain ⟨u, hu⟩ := hi.symm
    obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 u.isUnit
    exact ⟨i, c, by rw [← hu, ← hc, mul_comm]⟩
  obtain ⟨i, a, rfl⟩ := mono p ⟨r, e2.symm⟩
  obtain ⟨i', a', rfl⟩ := mono r ⟨_, (mul_comm _ _).trans e2 |>.symm⟩
  obtain ⟨j, b, rfl⟩ := mono q ⟨s, e0.symm⟩
  obtain ⟨j', b', rfl⟩ := mono s ⟨_, (mul_comm _ _).trans e0 |>.symm⟩
  exact middle_coeff_ne (i + j') (j + i') (a * b') (b * a') (e1.symm.trans (by
    simp only [map_mul, pow_add]; ring))

theorem squarefree_mul_curve : Squarefree ((X - 1) * curve : ℂ[X][X]) := by
  have hpr : Prime (X - 1 : ℂ[X][X]) := by simpa using prime_X_sub_C (1 : ℂ[X])
  refine squarefree_mul_iff.2 ⟨hpr.irreducible.isRelPrime_iff_not_dvd.2 fun hd => ?_,
    hpr.squarefree, irreducible_curve.squarefree⟩
  obtain ⟨c, hc⟩ := hd
  have := congrArg (evalEval 0 1) hc
  simp [evalEval_curve] at this

include hrel hlift in
/-- The A-polynomial of the pair. -/
theorem isAPolynomialOf : IsAPolynomialOf x (longitude x y) ((X - 1) * curve) := by
  refine ⟨squarefree_mul_curve, ?_, fun ⟨c, hc⟩ => ?_, fun p hp hnm => ⟨?_, fun h => ?_⟩, ?_⟩
  · simp [X_dvd_iff, mul_coeff_zero, coeff_curve.1]
  · have := congrArg (evalEval 0 2) hc
    norm_num [evalEval_curve, evalEval_C] at this
  · rintro ⟨B, hB⟩ ⟨l, m⟩ ⟨-, hm, hz⟩ q hq
    refine hq _ (mem_eigenvalueSet hlift hm ?_)
    have := congrArg (evalEval m l) hB
    rw [evalEval_mul, evalEval_mul, hz, zero_mul, evalEval_curve] at this
    simpa [sub_eq_zero] using this
  · refine PlaneCurve.dvd_of_torus_zeros_subset hp hnm fun m l hm hl hpz => ?_
    refine h (show (l, m) ∈ torusZeroLocus p from ⟨hl, hm, hpz⟩) _ fun ⟨l', m'⟩ hy => ?_
    rcases (eigenvalueSet_subset hrel hy).2.2 with h' | h'
    · simp [h']
    · simp [evalEval_curve, h']
  · refine ⟨(X - 1) * (C (X ^ 4) * X ^ 2 + C (-X ^ 8 + X ^ 6 + 2 * X ^ 4 + X ^ 2 - 1) * X +
      C (X ^ 4)), by simp [curve], fun n hn => ?_⟩
    have h := (C_dvd_iff_dvd_coeff _ _).1 ((C_dvd_iff_dvd_coeff _ _).1 hn 3) 4
    have e : ((X - 1) * (C (X ^ 4) * X ^ 2 + C (-X ^ 8 + X ^ 6 + 2 * X ^ 4 + X ^ 2 - 1) * X +
        C (X ^ 4)) : ℤ[X][X]).coeff 3 = X ^ 4 := by
      rw [sub_mul, one_mul, coeff_sub, coeff_X_mul, (coeff_quadratic ..).2.2.1,
        (coeff_quadratic ..).2.2.2, sub_zero]
    rw [e] at h
    exact isUnit_of_dvd_one (by simpa using h)

section Wirtinger

open LinkDiagram

/-- The labelling of the figure eight diagram by two elements with the relation of its group. -/
def label {H : Type*} [Group H] (a b : H) (s : Fin 4 × Fin 4) : H :=
  let c := b * a * b⁻¹
  let d := a⁻¹ * c * a
  ![![d, c, b, c], ![c, a, d, a], ![a, b, c, b], ![b, d, a, d]] s.1 s.2

theorem isWirtingerLabelling_label {H : Type*} [Group H] {a b : H}
    (h : a⁻¹ * b * a * b⁻¹ * a = b * (a⁻¹ * b * a * b⁻¹)) :
    figureEight.IsWirtingerLabelling (label a b) where
  edge := by rintro ⟨c, i⟩; fin_cases c <;> fin_cases i <;> rfl
  upper c := by fin_cases c <;> rfl
  lower c := by
    have hd : a⁻¹ * (b * a * b⁻¹) * a = b * (a⁻¹ * b * a * b⁻¹) := by rw [← h]; group
    fin_cases c
    · show b = b * a * b⁻¹ * (a⁻¹ * (b * a * b⁻¹) * a) * (b * a * b⁻¹)⁻¹
      rw [eq_mul_inv_iff_mul_eq]
      calc b * (b * a * b⁻¹) = b * a * (a⁻¹ * b * a * b⁻¹) := by group
        _ = b * a * b⁻¹ * (b * (a⁻¹ * b * a * b⁻¹)) := by group
        _ = _ := by rw [← hd]
    · exact rfl
    · exact rfl
    · show a = (a⁻¹ * (b * a * b⁻¹) * a)⁻¹ * b * (a⁻¹ * (b * a * b⁻¹) * a)
      rw [mul_assoc, eq_inv_mul_iff_mul_eq]
      calc a⁻¹ * (b * a * b⁻¹) * a * a = a⁻¹ * b * a * b⁻¹ * a * a := by group
        _ = b * (a⁻¹ * b * a * b⁻¹) * a := by rw [h]
        _ = _ := by group

/-- The generators of the arcs of the figure eight diagram that leave crossings `2`, `1` and `3`
below, in terms of two of them, and the relation of these two. -/
theorem arcGen_relations :
    let g : Fin 4 × Fin 4 → figureEight.WirtingerGroup := figureEight.arcGen
    g (2, 2) = g (0, 2) * g (3, 2) * (g (0, 2))⁻¹ ∧
    g (1, 2) = (g (3, 2))⁻¹ * g (2, 2) * g (3, 2) ∧
    g (3, 2) = (g (1, 2))⁻¹ * g (0, 2) * g (1, 2) := by
  intro g
  have hW := figureEight.isWirtingerLabelling_arcGen
  have e : ∀ x y : Fin 4 × Fin 4, figureEightEdge x = y → g y = g x :=
    fun x y h => h ▸ hW.edge x
  have up : ∀ c : Fin 4, g (c, 1) = g (c, 3) := hW.upper
  have l1 : g (1, 2) = (g (1, 1))⁻¹ * g (1, 0) * g (1, 1) :=
    (hW.lower (1 : Fin 4)).trans (if_neg Bool.false_ne_true)
  have l2 : g (2, 2) = g (2, 1) * g (2, 0) * (g (2, 1))⁻¹ :=
    (hW.lower (2 : Fin 4)).trans (if_pos rfl)
  have l3 : g (3, 2) = (g (3, 1))⁻¹ * g (3, 0) * g (3, 1) :=
    (hW.lower (3 : Fin 4)).trans (if_neg Bool.false_ne_true)
  have h21 : g (2, 1) = g (0, 2) := (up 2).trans (e (0, 2) (2, 3) rfl)
  have h30 : g (3, 0) = g (0, 2) := (e (2, 1) (3, 0) rfl).trans h21
  have h11 : g (1, 1) = g (3, 2) := e (3, 2) (1, 1) rfl
  have h20 : g (2, 0) = g (3, 2) := (e (1, 3) (2, 0) rfl).trans ((up 1).symm.trans h11)
  have h10 : g (1, 0) = g (2, 2) :=
    (e (0, 1) (1, 0) rfl).trans ((up 0).trans (e (2, 2) (0, 3) rfl))
  have h31 : g (3, 1) = g (1, 2) := e (1, 2) (3, 1) rfl
  exact ⟨by rw [← h21, ← h20]; exact l2, by rw [← h11, ← h10]; exact l1,
    by rw [← h31, ← h30]; exact l3⟩

/-- The A-polynomial of the figure eight group, with the generator of an arc as meridian and the
product of the overcrossing generators along the diagram as longitude. -/
theorem isAPolynomialOf_figureEight (e : G ≃* figureEight.WirtingerGroup) :
    IsAPolynomialOf (e.symm (figureEight.arcGen ((3 : Fin 4), 2)))
      (e.symm ((figureEight.arcGen ((1 : Fin 4), 2))⁻¹ * figureEight.arcGen ((2 : Fin 4), 2) *
        (figureEight.arcGen ((3 : Fin 4), 2))⁻¹ * figureEight.arcGen ((0 : Fin 4), 2)))
      ((X - 1) * curve) := by
  obtain ⟨h2, h1, h3⟩ := arcGen_relations
  suffices h : ∀ x y c d : figureEight.WirtingerGroup, c = y * x * y⁻¹ → d = x⁻¹ * c * x →
      x = d⁻¹ * y * d →
      (∀ {H : Type} [Group H] (a b : H), a⁻¹ * b * a * b⁻¹ * a = b * (a⁻¹ * b * a * b⁻¹) →
        ∃ f : figureEight.WirtingerGroup →* H, f x = a ∧ f y = b) →
      IsAPolynomialOf (e.symm x) (e.symm (d⁻¹ * c * x⁻¹ * y)) ((X - 1) * curve) by
    refine h _ _ _ _ h2 h1 h3 fun {H} _ a b hab => ?_
    exact ⟨(isWirtingerLabelling_label hab).hom fun k => k.elim0,
      IsWirtingerLabelling.hom_arcGen _ _ _, IsWirtingerLabelling.hom_arcGen _ _ _⟩
  intro x y c d hc hd hx hlift
  subst hc hd
  have hrel : x⁻¹ * y * x * y⁻¹ * x = y * (x⁻¹ * y * x * y⁻¹) := by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq] at hx
    calc x⁻¹ * y * x * y⁻¹ * x = x⁻¹ * (y * x * y⁻¹) * x * x * x⁻¹ := by group
      _ = y * (x⁻¹ * (y * x * y⁻¹) * x) * x⁻¹ := by rw [hx]
      _ = _ := by group
  have key : e.symm ((x⁻¹ * (y * x * y⁻¹) * x)⁻¹ * (y * x * y⁻¹) * x⁻¹ * y) =
      longitude (e.symm x) (e.symm y) := by
    refine Eq.trans ?_ (map_longitude e.symm.toMonoidHom x y)
    exact congrArg e.symm (by unfold longitude; group)
  rw [key]
  refine isAPolynomialOf (by simpa using congrArg e.symm hrel) fun a b hab => ?_
  obtain ⟨f, hfx, hfy⟩ := hlift a b hab
  exact ⟨f.comp e.toMonoidHom, by simp [hfx], by simp [hfy]⟩

end Wirtinger

end Canon.CharacterVariety.FigureEightGroup
