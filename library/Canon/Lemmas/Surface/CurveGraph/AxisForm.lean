/-
Algebra of the forms of the axes of hyperbolic matrices.
-/
import Canon.Lemmas.Surface.CurveGraph.Axis

/-!
# The forms of axes

The form of a matrix is preserved by the matrix and transported by conjugation, and it has no
zero at a cusp when the matrix is hyperbolic. Commuting hyperbolic matrices have proportional
forms, so the classes of `Surface.AxisClass` are the orbits of axes, and sides and crossings of
axes do not depend on the matrices chosen.

* `Surface.axisForm_ne_zero`, `axisForm_conj`, `commute_of_axisForm`.
* `Surface.isAxisOf_iff`, `Surface.axesCross_iff_trace`.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular

namespace Surface

variable {γ δ ε k : SL(2, ℤ)}

/-- The form of an axis as a binary quadratic form. -/
theorem axisForm_eq (γ : SL(2, ℤ)) (v : ℤ × ℤ) :
    axisForm γ v = γ 1 0 * v.1 ^ 2 + (γ 1 1 - γ 0 0) * (v.1 * v.2) + -γ 0 1 * v.2 ^ 2 := by
  simp only [axisForm, Modular.det, act]
  ring

/-- The form is even. -/
theorem axisForm_neg_vec (γ : SL(2, ℤ)) (v : ℤ × ℤ) : axisForm γ (-v) = axisForm γ v := by
  simp only [axisForm_eq, Prod.fst_neg, Prod.snd_neg]
  ring

/-- Conjugation transports the form by the action on vectors. -/
theorem axisForm_conj (k γ : SL(2, ℤ)) (v : ℤ × ℤ) :
    axisForm (k * γ * k⁻¹) (act k v) = axisForm γ v := by
  rw [axisForm, ← act_mul, inv_mul_cancel_right, act_mul, det_act, axisForm]

/-- Conjugation transports the values of the form at cusps. -/
theorem axisForm_conj_smul (k γ : SL(2, ℤ)) (x : Cusp) :
    axisForm (k * γ * k⁻¹) (vec (k • x)) = axisForm γ (vec x) := by
  rcases isCoprime_vec_smul k x with e | e <;> simp [e, axisForm_neg_vec, axisForm_conj]

/-- Conjugation transports the sides of an axis. -/
theorem sameSide_conj (k γ : SL(2, ℤ)) (x y : Cusp) :
    SameSide (k * γ * k⁻¹) (k • x) (k • y) ↔ SameSide γ x y := by
  rw [SameSide, SameSide, axisForm_conj_smul, axisForm_conj_smul]

/-- The sides seen after translating by a matrix are those of the conjugate axis. -/
theorem sameSide_conj_inv (k γ : SL(2, ℤ)) (x y : Cusp) :
    SameSide γ (k • x) (k • y) ↔ SameSide (k⁻¹ * γ * k) x y := by
  rw [← sameSide_conj k (k⁻¹ * γ * k)]
  simp [mul_assoc]

/-- Being on one side is symmetric. -/
theorem SameSide.symm {x y : Cusp} (h : SameSide γ x y) : SameSide γ y x := by
  rwa [SameSide, mul_comm]

/-- Being on one side is transitive. -/
theorem SameSide.trans {x y z : Cusp} (h : SameSide γ x y) (h' : SameSide γ y z) :
    SameSide γ x z := by
  unfold SameSide at *
  rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases mul_pos_iff.1 h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      first
        | exact mul_pos h1 h4
        | exact mul_pos_of_neg_of_neg h1 h4
        | linarith

section Hyperbolic

variable (hγ : 2 < |γ 0 0 + γ 1 1|)
include hγ

/-- The off-diagonal entries of a hyperbolic matrix are non-zero. -/
theorem offDiag_ne_zero : γ 1 0 ≠ 0 ∧ γ 0 1 ≠ 0 := by
  have hd := γ.det_coe
  rw [Matrix.det_fin_two] at hd
  constructor <;> intro h <;> rw [h] at hd <;> simp at hd <;>
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with e | e <;>
    rw [e, show γ 1 1 = γ 0 0 by rw [e] at hd ⊢; linarith, e] at hγ <;> norm_num at hγ

/-- The discriminant of a hyperbolic matrix is no square. -/
theorem not_isSquare_disc (m : ℤ) : (γ 0 0 + γ 1 1) ^ 2 - 4 ≠ m ^ 2 := by
  intro h
  have h1 := sq_abs (γ 0 0 + γ 1 1)
  have h2 := sq_abs m
  have h3 : |m| < |γ 0 0 + γ 1 1| := by
    by_contra! hle
    have := pow_le_pow_left₀ (abs_nonneg _) hle 2
    omega
  nlinarith [abs_nonneg m]

/-- The form of a hyperbolic matrix has no nonzero integer zero. -/
theorem axisForm_ne_zero {v : ℤ × ℤ} (hv : v ≠ 0) : axisForm γ v ≠ 0 := by
  intro h
  have hd := γ.det_coe
  rw [Matrix.det_fin_two] at hd
  rw [axisForm_eq] at h
  have key : (2 * γ 1 0 * v.1 + (γ 1 1 - γ 0 0) * v.2) ^ 2 =
      ((γ 0 0 + γ 1 1) ^ 2 - 4) * v.2 ^ 2 := by
    linear_combination 4 * γ 1 0 * h - 4 * v.2 ^ 2 * hd
  by_cases h2 : v.2 = 0
  · have h1 := fst_ne_zero_of_snd_eq_zero hv h2
    simp [h2, (offDiag_ne_zero hγ).1, h1] at h
  obtain ⟨m, hm⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨(γ 0 0 + γ 1 1) ^ 2 - 4,
    key.trans (mul_comm _ _)⟩
  refine not_isSquare_disc hγ m (mul_right_cancel₀ (pow_ne_zero 2 h2) ?_)
  rw [← key, hm]
  ring

/-- The form of a hyperbolic matrix has no zero at a cusp. -/
theorem axisForm_vec_ne_zero (x : Cusp) : axisForm γ (vec x) ≠ 0 :=
  axisForm_ne_zero hγ (vec_ne_zero x)

/-- A cusp is on its own side. -/
theorem sameSide_self (x : Cusp) : SameSide γ x x :=
  mul_self_pos.2 (axisForm_vec_ne_zero hγ x)

/-- A matrix keeps the sides of its axis. -/
theorem sameSide_smul_self (x : Cusp) : SameSide γ x (γ • x) := by
  have h : axisForm γ (vec (γ • x)) = axisForm γ (vec x) := by
    simpa using axisForm_conj_smul γ γ x
  rw [SameSide, h]
  exact sameSide_self hγ x

/-- Two cusps are separated exactly when the form takes opposite signs at them. -/
theorem not_sameSide_iff {x y : Cusp} :
    ¬ SameSide γ x y ↔ axisForm γ (vec x) * axisForm γ (vec y) < 0 := by
  rw [SameSide, not_lt]
  exact ⟨fun h => h.lt_of_ne
    (mul_ne_zero (axisForm_vec_ne_zero hγ x) (axisForm_vec_ne_zero hγ y)), le_of_lt⟩

/-- Proportional forms give the same sides. -/
theorem SameSide.congr {x y : Cusp} (hδ : ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧
    ∀ v, m * axisForm δ v = n * axisForm γ v) (h : SameSide δ x y) : SameSide γ x y := by
  obtain ⟨m, n, hm, -, e⟩ := hδ
  by_contra hn
  rw [not_sameSide_iff hγ] at hn
  have h1 := mul_pos (mul_self_pos.2 hm) h
  have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg n) hn.le
  have : m * m * (axisForm δ (vec x) * axisForm δ (vec y)) =
      n * n * (axisForm γ (vec x) * axisForm γ (vec y)) := by
    linear_combination m * axisForm δ (vec y) * e (vec x) + n * axisForm γ (vec x) * e (vec y)
  linarith

end Hyperbolic

/-- Crossing of axes is read from the traces of the two matrices and of their product. -/
theorem axesCross_iff_trace (γ δ : SL(2, ℤ)) : AxesCross γ δ ↔
    (2 * ((γ * δ) 0 0 + (γ * δ) 1 1) - (γ 0 0 + γ 1 1) * (δ 0 0 + δ 1 1)) ^ 2 <
      ((γ 0 0 + γ 1 1) ^ 2 - 4) * ((δ 0 0 + δ 1 1) ^ 2 - 4) := by
  have h1 := γ.det_coe
  have h2 := δ.det_coe
  rw [Matrix.det_fin_two] at h1 h2
  have key : 4 * axisResultant γ δ =
      (2 * ((γ * δ) 0 0 + (γ * δ) 1 1) - (γ 0 0 + γ 1 1) * (δ 0 0 + δ 1 1)) ^ 2 -
      ((γ 0 0 + γ 1 1) ^ 2 - 4) * ((δ 0 0 + δ 1 1) ^ 2 - 4) := by
    simp only [axisResultant, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    linear_combination (4 * ((δ 0 0 + δ 1 1) ^ 2 - 4)) * h1 +
      (4 * ((γ 1 1 - γ 0 0) ^ 2 + 4 * γ 1 0 * γ 0 1)) * h2
  unfold AxesCross
  omega

/-- Conjugation keeps the sum of the diagonal entries. -/
theorem trace_conj (k γ : SL(2, ℤ)) :
    (k * γ * k⁻¹) 0 0 + (k * γ * k⁻¹) 1 1 = γ 0 0 + γ 1 1 := by
  have h := k.det_coe
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (γ 0 0 + γ 1 1) * h

/-- Crossing of axes is symmetric. -/
theorem AxesCross.symm (h : AxesCross γ δ) : AxesCross δ γ := by
  have : axisResultant δ γ = axisResultant γ δ := by simp only [axisResultant]; ring
  rwa [AxesCross, this]

/-- Crossing of axes does not depend on the order. -/
theorem axesCross_comm : AxesCross γ δ ↔ AxesCross δ γ :=
  ⟨AxesCross.symm, AxesCross.symm⟩

/-- Conjugation keeps crossing of axes. -/
theorem axesCross_conj (k γ δ : SL(2, ℤ)) :
    AxesCross (k * γ * k⁻¹) (k * δ * k⁻¹) ↔ AxesCross γ δ := by
  have e : k * γ * k⁻¹ * (k * δ * k⁻¹) = k * (γ * δ) * k⁻¹ := by group
  rw [axesCross_iff_trace, axesCross_iff_trace, e, trace_conj, trace_conj, trace_conj]

/-- Commuting hyperbolic matrices have proportional forms. -/
theorem axisForm_of_commute (h : Commute γ δ) (v : ℤ × ℤ) :
    γ 1 0 * axisForm δ v = δ 1 0 * axisForm γ v := by
  have e : ∀ i j, (γ * δ) i j = (δ * γ) i j := fun i j => by rw [h.eq]
  have h00 := e 0 0
  have h10 := e 1 0
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  simp only [axisForm_eq]
  linear_combination v.2 ^ 2 * h00 - (v.1 * v.2) * h10

/-- Matrices with proportional forms commute. -/
theorem commute_of_axisForm {m n : ℤ} (hm : m ≠ 0)
    (h : ∀ v, m * axisForm δ v = n * axisForm γ v) : Commute γ δ := by
  have hA := h (1, 0)
  have hC := h (0, 1)
  have hB := h (1, 1)
  simp only [axisForm_eq] at hA hB hC
  refine Subtype.ext (Matrix.ext fun i j => mul_left_cancel₀ hm ?_)
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one]
  · linear_combination γ 0 1 * hA + γ 1 0 * hC
  · linear_combination γ 0 1 * (hB - hA - hC) + (γ 1 1 - γ 0 0) * hC
  · linear_combination -γ 1 0 * (hB - hA - hC) + (γ 1 1 - γ 0 0) * hA
  · linear_combination -γ 0 1 * hA - γ 1 0 * hC

/-- A commuting hyperbolic matrix has the same crossings. -/
theorem axesCross_congr_left {γ' : SL(2, ℤ)} (hγ : 2 < |γ 0 0 + γ 1 1|)
    (hγ' : 2 < |γ' 0 0 + γ' 1 1|) (h : Commute γ γ') (δ : SL(2, ℤ)) :
    AxesCross γ δ ↔ AxesCross γ' δ := by
  have e : ∀ i j, (γ * γ') i j = (γ' * γ) i j := fun i j => by rw [h.eq]
  have h00 := e 0 0
  have h10 := e 1 0
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  have hB : γ' 1 0 * (γ 1 1 - γ 0 0) = γ 1 0 * (γ' 1 1 - γ' 0 0) := by linarith
  have hC : γ' 1 0 * γ 0 1 = γ 1 0 * γ' 0 1 := by linarith
  have key : γ' 1 0 ^ 2 * axisResultant γ δ = γ 1 0 ^ 2 * axisResultant γ' δ := by
    calc γ' 1 0 ^ 2 * axisResultant γ δ
        = (γ' 1 0 * γ 1 0 * -δ 0 1 - δ 1 0 * -(γ' 1 0 * γ 0 1)) ^ 2 -
          (γ' 1 0 * γ 1 0 * (δ 1 1 - δ 0 0) - δ 1 0 * (γ' 1 0 * (γ 1 1 - γ 0 0))) *
            (γ' 1 0 * (γ 1 1 - γ 0 0) * -δ 0 1 - (δ 1 1 - δ 0 0) * -(γ' 1 0 * γ 0 1)) := by
          rw [axisResultant]; ring
      _ = γ 1 0 ^ 2 * axisResultant γ' δ := by rw [hB, hC, axisResultant]; ring
  unfold AxesCross
  have p := sq_pos_of_ne_zero (offDiag_ne_zero hγ).1
  have p' := sq_pos_of_ne_zero (offDiag_ne_zero hγ').1
  constructor <;> intro h' <;> nlinarith

/-- A commuting hyperbolic matrix has the same sides. -/
theorem sameSide_congr (hγ : 2 < |γ 0 0 + γ 1 1|) (hδ : 2 < |δ 0 0 + δ 1 1|) (h : Commute γ δ)
    (x y : Cusp) : SameSide γ x y ↔ SameSide δ x y := by
  have hc := (offDiag_ne_zero hγ).1
  have hc' := (offDiag_ne_zero hδ).1
  exact ⟨SameSide.congr hδ ⟨_, _, hc', hc, axisForm_of_commute h.symm⟩,
    SameSide.congr hγ ⟨_, _, hc, hc', axisForm_of_commute h⟩⟩

/-- Commuting is transitive through a hyperbolic matrix. -/
theorem commute_trans (hδ : 2 < |δ 0 0 + δ 1 1|) (hε : 2 < |ε 0 0 + ε 1 1|) (h : Commute γ δ)
    (h' : Commute δ ε) : Commute γ ε :=
  (commute_of_axisForm (m := ε 1 0 * δ 1 0) (n := γ 1 0 * δ 1 0)
    (mul_ne_zero (offDiag_ne_zero hε).1 (offDiag_ne_zero hδ).1) fun v => by
      linear_combination ε 1 0 * axisForm_of_commute h.symm v -
        γ 1 0 * axisForm_of_commute h' v).symm

section Classes

variable {Γ : Subgroup SL(2, ℤ)} {c d : AxisClass Γ}

/-- A matrix of a class of axes lies in the group. -/
theorem IsAxisOf.mem (h : IsAxisOf γ c) : γ ∈ Γ := h.1.1

/-- A matrix of a class of axes is hyperbolic. -/
theorem IsAxisOf.hyperbolic (h : IsAxisOf γ c) : 2 < |γ 0 0 + γ 1 1| := h.1.2.1

/-- A conjugate in the group of a simple hyperbolic matrix is simple. -/
theorem IsSimpleHyperbolic.conj (h : IsSimpleHyperbolic Γ γ) (hk : k ∈ Γ) :
    IsSimpleHyperbolic Γ (k * γ * k⁻¹) := by
  refine ⟨Γ.mul_mem (Γ.mul_mem hk h.1) (Γ.inv_mem hk), (trace_conj k γ).symm ▸ h.2.1,
    fun g hg hx => h.2.2 (k⁻¹ * g * k) (Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hk) hg) hk) ?_⟩
  rw [← axesCross_conj k]
  have e : k * (k⁻¹ * g * k * γ * (k⁻¹ * g * k)⁻¹) * k⁻¹ = g * (k * γ * k⁻¹) * g⁻¹ := by group
  rwa [e]

/-- Two matrices give one class exactly when a conjugate of one commutes with the other. -/
theorem isAxisOf_iff (h : IsAxisOf γ c) :
    IsAxisOf δ c ↔ IsSimpleHyperbolic Γ δ ∧ ∃ k ∈ Γ, Commute (k * γ * k⁻¹) δ := by
  obtain ⟨hγ, rfl⟩ := h
  constructor
  · rintro ⟨hδ, e⟩
    have key : (∃ k ∈ Γ, Commute (k * γ * k⁻¹) γ) = ∃ k ∈ Γ, Commute (k * γ * k⁻¹) δ :=
      congrArg (Quot.lift (fun ε : {ε // IsSimpleHyperbolic Γ ε} =>
        ∃ k ∈ Γ, Commute (k * γ * k⁻¹) ε.1) ?_) e.symm
    · exact ⟨hδ, key.mp ⟨1, Γ.one_mem, by simp⟩⟩
    rintro ⟨ε, hε⟩ ⟨η, hη⟩ ⟨g, hg, hc⟩
    have hgε := (hε.conj hg).2.1
    refine propext ⟨fun ⟨k, hk, hkc⟩ => ⟨g * k, Γ.mul_mem hg hk, ?_⟩,
      fun ⟨k, hk, hkc⟩ => ⟨g⁻¹ * k, Γ.mul_mem (Γ.inv_mem hg) hk, ?_⟩⟩
    · refine commute_trans hgε hη.2.1 ?_ hc
      simpa [mul_assoc] using hkc.map (MulAut.conj g)
    · simpa [mul_assoc] using
        (commute_trans hη.2.1 hgε hkc hc.symm).map (MulAut.conj g⁻¹)
  · rintro ⟨hδ, k, hk, hc⟩
    exact ⟨hδ, (Quot.sound ⟨k, hk, hc⟩).symm⟩

/-- A conjugate in the group of a matrix of a class is in that class. -/
theorem IsAxisOf.conj (h : IsAxisOf γ c) (hk : k ∈ Γ) : IsAxisOf (k * γ * k⁻¹) c :=
  (isAxisOf_iff h).2 ⟨h.1.conj hk, k, hk, Commute.refl _⟩

/-- To avoid a class it is enough to avoid the translates of one of its axes. -/
theorem arcAvoids_iff (h : IsAxisOf γ c) (q : ArcOrbit Cusp (deckGroup Γ)) :
    ArcAvoids q c ↔ ∀ s : Cusp × Cusp, IsLift s q → ∀ k ∈ Γ, SameSide (k * γ * k⁻¹) s.1 s.2 := by
  refine ⟨fun H s hs k hk => H s hs _ (h.conj hk), fun H s hs δ hδ => ?_⟩
  obtain ⟨-, k, hk, hc⟩ := (isAxisOf_iff h).1 hδ
  exact (sameSide_congr (h.conj hk).hyperbolic hδ.hyperbolic hc _ _).1 (H s hs k hk)

/-- Two classes are adjacent exactly when they differ and no translates of their axes cross. -/
theorem axisGraph_adj_iff (hγ : IsAxisOf γ c) (hδ : IsAxisOf δ d) :
    (axisGraph Γ).Adj c d ↔ c ≠ d ∧ ∀ k ∈ Γ, ¬ AxesCross γ (k * δ * k⁻¹) := by
  rw [axisGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, fun H => Or.inl fun γ' δ' hγ' hδ' hx => ?_⟩
  · rintro (H | H) k hk hx
    exacts [H _ _ hγ (hδ.conj hk) hx, H _ _ (hδ.conj hk) hγ hx.symm]
  · obtain ⟨-, g, hg, hcγ⟩ := (isAxisOf_iff hγ).1 hγ'
    obtain ⟨-, k, hk, hcδ⟩ := (isAxisOf_iff hδ).1 hδ'
    rw [← axesCross_congr_left (hγ.conj hg).hyperbolic hγ'.hyperbolic hcγ, axesCross_comm,
      ← axesCross_congr_left (hδ.conj hk).hyperbolic hδ'.hyperbolic hcδ, axesCross_comm,
      ← axesCross_conj g⁻¹] at hx
    refine H (g⁻¹ * k) (Γ.mul_mem (Γ.inv_mem hg) hk) ?_
    convert hx using 1 <;> group

end Classes

end Surface
