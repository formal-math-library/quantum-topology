/-
Bounds on the Harnack tensor from bounds on the derivatives of the curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.Positivity
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.RadialControl

/-!
# Bounds on the Harnack tensor

In an orthonormal frame the components of `Rm`, `t P` and `t² M` are bounded by `|Rm|`, `|∇Rm|`,
`|∇²Rm|` and the time, as `M` is `ΔRic` and `∇²R` and terms quadratic in the curvature.

* `Riemannian.Coord.exists_pullQuad_harnack_le`: the bound in an orthonormal frame.
* `Riemannian.Coord.exists_harnackAdd_bounds`: so `S + K (k ∧ k)` and `K (k ∧ k) - S` are
  nonnegative, and `t² |Ric|² + t R + n / 4 ≤ K`, with `K` depending only on these bounds.
-/

open scoped ContDiff Topology
open Set Function Finset TensorCalc

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {E : Fin n → Fin n → ℝ}

/-- A component in an orthonormal frame is bounded by the norm. -/
theorem abs_frame_le (hE : ∀ i j, ginv g i j y = ∑ p, E p i * E p j) {m : ℕ} (S : Comp n m) {A : ℝ}
    (hA : compSq g S y ≤ A ^ 2) (hA0 : 0 ≤ A) (a : Fin m → Fin n) :
    |TensorCalc.frame E (fun I => S I y) a| ≤ A := by
  refine abs_le_of_sq_le_sq (le_trans ?_ hA) hA0
  rw [compSq_eq, TensorCalc.inner_eq_sum_frame hE, sq]
  exact single_le_sum (f := fun J => TensorCalc.frame E (fun I => S I y) J *
    TensorCalc.frame E (fun I => S I y) J) (fun J _ => mul_self_nonneg _) (mem_univ a)

/-- The components in a frame of a tensor of rank two. -/
theorem frame_two (S : Comp n 2) (a b : Fin n) :
    TensorCalc.frame E (fun I => S I y) ![a, b] = ∑ i, ∑ j, E a i * E b j * S ![i, j] y := by
  rw [TensorCalc.frame, sum_two]
  simp [Fin.prod_univ_two]

/-- The components in a frame of a tensor of rank three. -/
theorem frame_three (S : Comp n 3) (a b c : Fin n) :
    TensorCalc.frame E (fun I => S I y) ![a, b, c] =
      ∑ i, ∑ j, ∑ k, E a i * E b j * E c k * S ![i, j, k] y := by
  rw [TensorCalc.frame, sum_triple]
  simp [Fin.prod_univ_three]

/-- The components in a frame of a tensor of rank four. -/
theorem frame_four (S : Comp n 4) (a b c d : Fin n) :
    TensorCalc.frame E (fun I => S I y) ![a, b, c, d] =
      ∑ i, ∑ j, ∑ k, ∑ l, E a i * E b j * E c k * E d l * S ![i, j, k, l] y := by
  rw [TensorCalc.frame, ← (Fin.consEquiv fun _ : Fin 4 => Fin n).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_triple]
  simp [Fin.prod_univ_four]
  rfl

/-- The derivatives of the Ricci tensor and of the scalar curvature in a frame. -/
theorem curvature_frame_le (hg : IsMetricOn g U) (hy : y ∈ U)
    (hE : ∀ i j, ginv g i j y = ∑ p, E p i * E p j) {B : ℝ}
    (hB : ∀ k ≤ 2, derivSq g k y ≤ B) :
    let A := ((n : ℝ) ^ 2 + 1) * √B
    (∀ a, |TensorCalc.frame E (fun I => rmComp g I y) a| ≤ A) ∧
    (∀ a, |TensorCalc.frame E (fun I => ricComp g I y) a| ≤ A) ∧
    (∀ a, |TensorCalc.frame E (fun I => cov g (ricComp g) I y) a| ≤ A) ∧
    (∀ a, |TensorCalc.frame E (fun I : Fin 2 → Fin n => lap2 g (ric g) (I 0) (I 1) y) a| ≤ A) ∧
    ∀ a, |TensorCalc.frame E (fun I : Fin 2 → Fin n => hess g (scal g) (I 0) (I 1) y) a| ≤ A := by
  intro A
  have hB0 : 0 ≤ B := (compSq_nonneg hg hy _).trans (hB 0 (by norm_num))
  have hA0 : 0 ≤ A := by positivity
  have hA : A ^ 2 = ((n : ℝ) ^ 2 + 1) ^ 2 * B := by rw [mul_pow, Real.sq_sqrt hB0]
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg _)
  have hle : ∀ {c : ℝ}, 0 ≤ c → c ≤ ((n : ℝ) ^ 2 + 1) ^ 2 → ∀ k ≤ 2,
      c * derivSq g k y ≤ A ^ 2 := fun hc hcle k hk => hA ▸
    (mul_le_mul_of_nonneg_left (hB k hk) hc).trans (mul_le_mul_of_nonneg_right hcle hB0)
  have hn2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2 + 1) ^ 2 := by nlinarith
  have hn4 : (n : ℝ) ^ 4 ≤ ((n : ℝ) ^ 2 + 1) ^ 2 := by nlinarith
  refine ⟨fun a => abs_frame_le hE _ ?_ hA0 a, fun a => abs_frame_le hE _ ?_ hA0 a,
    fun a => abs_frame_le hE _ ?_ hA0 a,
    fun a => abs_frame_le hE (fun (I : Fin 2 → Fin n) z => lap2 g (ric g) (I 0) (I 1) z) ?_ hA0 a,
    fun a => abs_frame_le hE (fun (I : Fin 2 → Fin n) z => hess g (scal g) (I 0) (I 1) z) ?_ hA0 a⟩
  · have := hle zero_le_one (one_le_pow₀ h1) 0 (by norm_num)
    rw [one_mul] at this
    exact this
  · exact (compSq_covIter_ricComp_le hg hy 0).trans (hle (sq_nonneg _) hn2 0 (by norm_num))
  · exact (compSq_cov_ricComp_le_derivSq_one hg hy).trans (hle (sq_nonneg _) hn2 1 (by norm_num))
  · rw [compSq_congr fun a => lap2_ric_eq_trace₂ g a y]
    refine (compSq_trace₂_le hg hy _).trans ((mul_le_mul_of_nonneg_left
      (compSq_covIter_ricComp_le hg hy 2) (sq_nonneg _)).trans ?_)
    rw [← mul_assoc, ← pow_add]
    exact hle (by positivity) hn4 2 le_rfl
  · rw [← compSq_congr fun a => covIter_two_eq_hess (g := g) (scal g) a y]
    exact (compSq_covIter_scal_le hg hy 2).trans (hle (by positivity) hn4 2 le_rfl)

/-- A product of two components in a frame, summed, is bounded by the square of the bound. -/
theorem abs_sum_mul_le {ι : Type*} [Fintype ι] {A : ℝ} {u v : ι → ℝ} (hu : ∀ r, |u r| ≤ A)
    (hv : ∀ r, |v r| ≤ A) : |∑ r, u r * v r| ≤ Fintype.card ι * A ^ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (A ^ 2) fun r _ => ?_).trans_eq ?_)
  · rw [abs_mul, sq]
    exact mul_le_mul (hu r) (hv r) (abs_nonneg _) ((abs_nonneg _).trans (hu r))
  · rw [nsmul_eq_mul, card_univ]

/-- The terms quadratic in the curvature, in a frame. -/
theorem reaction_frame_le (hg : IsMetricOn g U) (hy : y ∈ U)
    (hE : ∀ i j, ginv g i j y = ∑ p, E p i * E p j) {A : ℝ}
    (hR : ∀ a, |TensorCalc.frame E (fun I => rmComp g I y) a| ≤ A)
    (hS : ∀ a, |TensorCalc.frame E (fun I => ricComp g I y) a| ≤ A) (a b : Fin n) :
    |∑ i, ∑ j, E a i * E b j * ricSq g i j y| ≤ n * A ^ 2 ∧
      |∑ i, ∑ j, E a i * E b j * riemRic g i j y| ≤ (n * n : ℕ) * A ^ 2 := by
  constructor
  · have h : |∑ r : Fin n, TensorCalc.frame E (fun I => ricComp g I y) ![a, r] *
        TensorCalc.frame E (fun I => ricComp g I y) ![r, b]| ≤ Fintype.card (Fin n) * A ^ 2 :=
      abs_sum_mul_le (fun r => hS _) fun r => hS _
    rw [Fintype.card_fin] at h
    refine le_of_eq_of_le (congrArg abs ?_) h
    simp only [frame_two, ricSq, hE, sum_mul, mul_sum, ricComp, Matrix.cons_val,
      ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun ⟨i, j, p, q, r⟩ => (r, (q, j), i, p)
        invFun := fun ⟨r, (q, j), i, p⟩ => (i, j, p, q, r)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => ?_
    simp only [Equiv.coe_fn_mk]
    ring
  · have hlow : ∀ i j k m, riem g i j k m y =
        ∑ l, rmComp g ![i, j, k, l] y * ∑ r, E r l * E r m := fun i j k m => by
      rw [riem_eq_sum_lowered hg hy]
      simp [rmComp, hE]
    have h : |∑ z : Fin n × Fin n, TensorCalc.frame E (fun I => rmComp g I y) ![z.1, a, b, z.2] *
        TensorCalc.frame E (fun I => ricComp g I y) ![z.2, z.1]| ≤
          Fintype.card (Fin n × Fin n) * A ^ 2 :=
      abs_sum_mul_le (fun r => hR _) fun r => hS _
    rw [Fintype.card_prod, Fintype.card_fin] at h
    refine le_of_eq_of_le (congrArg abs ?_) h
    simp only [frame_two, frame_four, riemRic, hlow, hE, ricComp, Matrix.cons_val,
      Fintype.sum_prod_type]
    simp only [sum_mul, mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun ⟨i, j, i', l', (m, l, r), r'⟩ => (r', r, (m, l'), i', i, j, l)
        invFun := fun ⟨r', r, (m, l'), i', i, j, l⟩ => (i, j, i', l', (m, l, r), r')
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => ?_
    simp only [Equiv.coe_fn_mk]
    ring

/-- The expression `t² M` in terms of the curvature and its derivatives. -/
theorem harnackTimeBlock_eq {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ}
    (hG : IsFlowOn G I U) (hI : I.OrdConnected) (hI' : I.Nontrivial) {t : ℝ} (ht : t ∈ I)
    (hy : y ∈ U) (i j : Fin n) :
    harnackTimeBlock G I t i j y = t ^ 2 * (lap2 (G t) (ric (G t)) i j y + riemRic (G t) i j y +
      riemRic (G t) j i y - ricSq (G t) i j y - 1 / 2 * hess (G t) (scal (G t)) i j y) +
        1 / 2 * t * ric (G t) i j y := by
  have h : ∑ a, (∑ b, ginv (G t) b a y * ric (G t) i b y) * ric (G t) a j y =
      ricSq (G t) i j y := by
    simp only [ricSq, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  rw [harnackTimeBlock, h, (hG.hasDerivWithinAt_ric hI hI' ht hy i j).derivWithin
    ((hG.isMetricFamilyOn hI hI').uniqueDiffWithinAt ht), ricRate]
  ring

/-- The matrix of a frame of space, fixing the vector of time. -/
def frameMatrix (E : Fin n → Fin n → ℝ) : Option (Fin n) → Option (Fin n) → ℝ
  | some i, some p => E p i
  | none, none => 1
  | _, _ => 0

section Blocks

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ} {t T A : ℝ}

/-- The block `Rm` in a frame. -/
theorem pullQuad_harnack_space (a b c d : Fin n) :
    pullQuad (frameMatrix E) (harnack G I t y) (some a) (some b) (some c) (some d) =
      TensorCalc.frame E (fun J => rmComp (G t) J y) ![a, b, c, d] := by
  rw [frame_four (rmComp (G t))]
  simp [pullQuad, Fintype.sum_option, harnack, frameMatrix]

/-- The block `t P` in a frame. -/
theorem abs_pullQuad_harnack_mixed_le (htT : |t| ≤ T)
    (hcov : ∀ a, |TensorCalc.frame E (fun J => cov (G t) (ricComp (G t)) J y) a| ≤ A)
    (b c d : Fin n) :
    |pullQuad (frameMatrix E) (harnack G I t y) none (some b) (some c) (some d)| ≤ 2 * T * A := by
  have e : pullQuad (frameMatrix E) (harnack G I t y) none (some b) (some c) (some d) =
      t * (TensorCalc.frame E (fun J => cov (G t) (ricComp (G t)) J y) ![d, b, c] -
        TensorCalc.frame E (fun J => cov (G t) (ricComp (G t)) J y) ![c, b, d]) := by
    rw [frame_three (cov (G t) (ricComp (G t))), frame_three (cov (G t) (ricComp (G t)))]
    simp only [pullQuad, Fintype.sum_option, harnack, frameMatrix, ricciCurl, mul_zero, zero_mul,
      sum_const_zero, zero_add, add_zero, one_mul, mul_sub, mul_sum, sum_sub_distrib]
    congr 1
    · refine ((sum_congr rfl fun i _ => sum_comm).trans sum_comm).trans ?_
      exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    · exact sum_comm.trans (sum_congr rfl fun k _ => sum_congr rfl fun i _ =>
        sum_congr rfl fun l _ => by ring)
  rw [e, abs_mul, show 2 * T * A = T * (A + A) by ring]
  exact mul_le_mul htT ((abs_sub _ _).trans (add_le_add (hcov _) (hcov _))) (abs_nonneg _)
    ((abs_nonneg t).trans htT)

/-- The block `t² M` in a frame. -/
theorem abs_pullQuad_harnack_time_le (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U) (htT : |t| ≤ T)
    (hE : ∀ i j, ginv (G t) i j y = ∑ p, E p i * E p j)
    (hR : ∀ a, |TensorCalc.frame E (fun J => rmComp (G t) J y) a| ≤ A)
    (hS : ∀ a, |TensorCalc.frame E (fun J => ricComp (G t) J y) a| ≤ A)
    (hl : ∀ a, |TensorCalc.frame E
      (fun J : Fin 2 → Fin n => lap2 (G t) (ric (G t)) (J 0) (J 1) y) a| ≤ A)
    (hh : ∀ a, |TensorCalc.frame E
      (fun J : Fin 2 → Fin n => hess (G t) (scal (G t)) (J 0) (J 1) y) a| ≤ A)
    (b c : Fin n) :
    |pullQuad (frameMatrix E) (harnack G I t y) none (some b) (some c) none| ≤
      T ^ 2 * (A + (n * n : ℕ) * A ^ 2 + (n * n : ℕ) * A ^ 2 + n * A ^ 2 + A) + T * A := by
  have hT : 0 ≤ T := (abs_nonneg t).trans htT
  obtain ⟨hq, hr⟩ := reaction_frame_le (hG.isMetricOn t) hy hE hR hS b c
  have hr' := (reaction_frame_le (hG.isMetricOn t) hy hE hR hS c b).2
  have hl := hl ![b, c]
  have hh := hh ![b, c]
  have hc := hS ![b, c]
  rw [frame_two (fun (J : Fin 2 → Fin n) z => lap2 (G t) (ric (G t)) (J 0) (J 1) z)] at hl
  rw [frame_two (fun (J : Fin 2 → Fin n) z => hess (G t) (scal (G t)) (J 0) (J 1) z)] at hh
  rw [frame_two (ricComp (G t))] at hc
  simp only [Matrix.cons_val] at hl hh
  simp only [ricComp, Matrix.cons_val] at hc
  have e : pullQuad (frameMatrix E) (harnack G I t y) none (some b) (some c) none =
      t ^ 2 * (∑ i, ∑ j, E b i * E c j * lap2 (G t) (ric (G t)) i j y +
        ∑ i, ∑ j, E b i * E c j * riemRic (G t) i j y +
        ∑ i, ∑ j, E c i * E b j * riemRic (G t) i j y -
        ∑ i, ∑ j, E b i * E c j * ricSq (G t) i j y -
        1 / 2 * ∑ i, ∑ j, E b i * E c j * hess (G t) (scal (G t)) i j y) +
      1 / 2 * t * ∑ i, ∑ j, E b i * E c j * ric (G t) i j y := by
    rw [sum_comm (f := fun i j => E c i * E b j * riemRic (G t) i j y)]
    simp only [pullQuad, Fintype.sum_option, harnack, frameMatrix,
      harnackTimeBlock_eq hG hI hI' ht hy, mul_zero, zero_mul, sum_const_zero, zero_add, add_zero,
      one_mul, mul_one]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_pow]
    refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) htT 2) ?_ (abs_nonneg _) (sq_nonneg T)
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hl hr)) hr')) hq))
      ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (∑ i, ∑ j, E b i * E c j * hess (G t) (scal (G t)) i j y)]
  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul ?_ hc (abs_nonneg _) hT
    linarith [abs_nonneg t]

end Blocks

/-- **The Harnack tensor is bounded in an orthonormal frame** by a constant of the dimension, the
time and `|∇ᵏRm|`, `k ≤ 2`. -/
theorem exists_pullQuad_harnack_le (n : ℕ) (B T : ℝ) :
    ∃ C, ∀ (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ) (U : Set (Space n)),
      IsFlowOn G I U → I.OrdConnected → I.Nontrivial → ∀ t ∈ I, ∀ y ∈ U, |t| ≤ T →
      (∀ k ≤ 2, derivSq (G t) k y ≤ B) →
      ∃ J K : Option (Fin n) → Option (Fin n) → ℝ,
        (∀ a c, ∑ b, J a b * K b c = if a = c then 1 else 0) ∧
        (∀ b c, (if b = c then 1 else 0) =
          ∑ p, ∑ q, J p b * J q c * spaceTimeForm (G t) y p q) ∧
        ∀ b c p q, |pullQuad J (harnack G I t y) b c p q| ≤ C := by
  set A := ((n : ℝ) ^ 2 + 1) * √B
  refine ⟨A + 2 * T * A + (T ^ 2 * (A + (n * n : ℕ) * A ^ 2 + (n * n : ℕ) * A ^ 2 + n * A ^ 2 + A) +
    T * A), fun G I U hG hI hI' t ht y hy htT hB => ?_⟩
  have hg := hG.isMetricOn t
  obtain ⟨E₀, F, hE₀, hF, hEF⟩ := exists_frame hg hy
  let E : Fin n → Fin n → ℝ := fun p i => E₀ i p
  have hE : ∀ i j, ginv (G t) i j y = ∑ p, E p i * E p j := hE₀
  obtain ⟨hRm, hRic, hcov, hlap, hhess⟩ := curvature_frame_le hg hy hE hB
  let K : Option (Fin n) → Option (Fin n) → ℝ := fun a b => match a, b with
    | some p, some i => F p i
    | none, none => 1
    | _, _ => 0
  have hFE : ∀ r p, ∑ i, F r i * E p i = if r = p then 1 else 0 := by
    have h1 : E₀ * F = 1 := Matrix.ext fun i j => by
      simp [Matrix.mul_apply, hEF, Matrix.one_apply]
    have h2 : F * E₀ = 1 := mul_eq_one_comm.1 h1
    intro r p
    simpa [Matrix.mul_apply, Matrix.one_apply, E] using congrFun (congrFun h2 r) p
  refine ⟨frameMatrix E, K, ?_, ?_, ?_⟩
  · rintro (_ | a) (_ | c) <;> simp [frameMatrix, K, E, Fintype.sum_option, hEF]
  · rintro (_ | b) (_ | c) <;> simp [frameMatrix, spaceTimeForm, Fintype.sum_option]
    calc (if b = c then (1 : ℝ) else 0) = ∑ r, (∑ i, F r i * E b i) * ∑ j, F r j * E c j := by
          simp [hFE, eq_comm]
      _ = ∑ r, ∑ i, ∑ j, E b i * E c j * (F r i * F r j) :=
          sum_congr rfl fun r _ => by
            rw [sum_mul_sum]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = _ := by
          simp only [hF, mul_sum]
          exact sum_comm.trans (sum_congr rfl fun i _ => sum_comm)
  have hop := (isOperator_harnack hG hI hI' ht hy).pullQuad (frameMatrix E)
  have hA : 0 ≤ A := by positivity
  have hT : 0 ≤ T := (abs_nonneg t).trans htT
  set M := T ^ 2 * (A + (n * n : ℕ) * A ^ 2 + (n * n : ℕ) * A ^ 2 + n * A ^ 2 + A) + T * A
  have hM : 0 ≤ M := by positivity
  have hP : 0 ≤ 2 * T * A := by positivity
  set S := pullQuad (frameMatrix E) (harnack G I t y) with hS
  have h4 : ∀ a b c d, |S (some a) (some b) (some c) (some d)| ≤ A := fun a b c d => by
    rw [hS, pullQuad_harnack_space]
    exact hRm _
  have h3 : ∀ b c d, |S none (some b) (some c) (some d)| ≤ 2 * T * A :=
    abs_pullQuad_harnack_mixed_le htT hcov
  have h2 : ∀ b c, |S none (some b) (some c) none| ≤ M :=
    abs_pullQuad_harnack_time_le hG hI hI' ht hy htT hE hRm hRic hlap hhess
  have h0 : ∀ c d, S none none c d = 0 := fun c d => by
    linarith [hop.antisymm none none c d]
  have h0' : ∀ a b, S a b none none = 0 := fun a b => by
    linarith [hop.antisymm_right a b none none]
  have h3' : ∀ b c d, |S (some b) none (some c) (some d)| ≤ 2 * T * A := fun b c d => by
    rw [hop.antisymm, abs_neg]
    exact h3 b c d
  have h2' : ∀ b c, |S none (some b) none (some c)| ≤ M := fun b c => by
    rw [hop.antisymm_right, abs_neg]
    exact h2 b c
  rintro (_ | b) (_ | c) (_ | p) (_ | q)
  all_goals try simp only [h0, h0', abs_zero]
  all_goals try linarith
  all_goals first
    | linarith [h4 b c p q]
    | linarith [h3 c p q]
    | linarith [h3' b p q]
    | linarith [h2 c p]
    | linarith [h2' c q]
    | (rw [hop.pair]; linarith [h3 q b c])
    | (rw [hop.pair]; linarith [h3' p b c])
    | (rw [hop.antisymm, abs_neg]; linarith [h2 b p])
    | (rw [hop.antisymm, abs_neg]; linarith [h2' b q])

/-- **Bounds on the Harnack tensor**: where `|t| ≤ T` and `|∇ᵏRm|² ≤ B` for `k ≤ 2`, both
`S + K (k ∧ k)` and `K (k ∧ k) - S` are nonnegative and `t² |Ric|² + t R + n / 4 ≤ K`. -/
theorem exists_harnackAdd_bounds (n : ℕ) (B T : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ)
      (U : Set (Space n)), IsFlowOn G I U → I.OrdConnected → I.Nontrivial →
      ∀ t ∈ I, ∀ y ∈ U, |t| ≤ T → (∀ k ≤ 2, derivSq (G t) k y ≤ B) →
      IsNonnegOperator (harnackAdd G I K t y) ∧
        IsNonnegOperator (fun b c p q => -harnackAdd G I (-K) t y b c p q) ∧
        shearNormSq (G t) t y ≤ K := by
  obtain ⟨C, hC⟩ := exists_pullQuad_harnack_le n B T
  set N : ℝ := (Fintype.card (Option (Fin n) × Option (Fin n)) : ℝ)
  set A := ((n : ℝ) ^ 2 + 1) * √B
  refine ⟨max 0 (max (C * N ^ 2) (T ^ 2 * A ^ 2 + T * (n * A) + n / 4)), le_max_left _ _,
    fun G I U hG hI hI' t ht y hy htT hB => ?_⟩
  set K := max 0 (max (C * N ^ 2) (T ^ 2 * A ^ 2 + T * (n * A) + n / 4))
  obtain ⟨J, J', hJ, hk, hS⟩ := hC G I U hG hI hI' t ht y hy htT hB
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hS none none none none)
  have hg := hG.isMetricOn t
  let δ : Option (Fin n) → Option (Fin n) → ℝ := fun b c => if b = c then 1 else 0
  have hW : ∀ b c p q, pullQuad J (wedge (spaceTimeForm (G t) y) (spaceTimeForm (G t) y)) b c p q =
      wedge δ δ b c p q := fun b c p q => (wedge_pullback J δ _ hk b c p q).symm
  have hbound : ∀ U : Option (Fin n) → Option (Fin n) → ℝ, (∀ b c, U b c = -U c b) →
      |quadForm (pullQuad J (harnack G I t y)) U| ≤ K * quadForm (wedge δ δ) U := by
    intro U hU
    rw [quadForm_wedge hU]
    have hsq : pairForm δ δ U = ∑ z : Option (Fin n) × Option (Fin n), U z.1 z.2 ^ 2 := by
      simp [pairForm, δ, Fintype.sum_prod_type, sq]
    have hU2 : ∀ b c, U b c ^ 2 ≤ pairForm δ δ U := fun b c => hsq ▸
      single_le_sum (f := fun z : Option (Fin n) × Option (Fin n) => U z.1 z.2 ^ 2)
        (fun z _ => sq_nonneg _) (mem_univ (b, c))
    have h0 : 0 ≤ pairForm δ δ U := hsq ▸ sum_nonneg fun z _ => sq_nonneg _
    have hCK : C * N ^ 2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have e : quadForm (pullQuad J (harnack G I t y)) U =
        ∑ z : Option (Fin n) × Option (Fin n), ∑ w : Option (Fin n) × Option (Fin n),
          pullQuad J (harnack G I t y) z.1 z.2 w.1 w.2 * U z.1 z.2 * U w.2 w.1 := by
      simp only [quadForm, Fintype.sum_prod_type]
    rw [e]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (N * (C * pairForm δ δ U))
      fun z _ => ?_)).trans ?_
    · refine ((abs_sum_le_sum_abs _ _).trans
        (sum_le_card_nsmul _ _ (C * pairForm δ δ U) fun w _ => ?_)).trans_eq ?_
      · rw [abs_mul, abs_mul, mul_assoc]
        refine mul_le_mul (hS _ _ _ _) ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC0
        nlinarith [sq_abs (U z.1 z.2), sq_abs (U w.2 w.1), hU2 z.1 z.2, hU2 w.2 w.1,
          sq_nonneg (|U z.1 z.2| - |U w.2 w.1|)]
      · rw [nsmul_eq_mul, card_univ]
    · rw [nsmul_eq_mul, card_univ]
      nlinarith [mul_le_mul_of_nonneg_right hCK h0, mul_nonneg (le_max_left 0 _ : (0 : ℝ) ≤ K) h0]
  have hop := fun r => isOperator_harnackAdd hG hI hI' ht hy r
  have hop' : ∀ r, IsOperator fun b c p q => -harnackAdd G I r t y b c p q := fun r => by
    simpa using (hop r).smul (-1)
  have hpull : ∀ r b c p q, pullQuad J (harnackAdd G I r t y) b c p q =
      pullQuad J (harnack G I t y) b c p q + r * wedge δ δ b c p q := fun r b c p q => by
    rw [← hW]
    simp only [pullQuad, harnackAdd, mul_add, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hgoal : ∀ {T' : Option (Fin n) → Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ},
      IsOperator T' → (∀ U : Option (Fin n) → Option (Fin n) → ℝ, (∀ b c, U b c = -U c b) →
        0 ≤ quadForm (pullQuad J T') U) → IsNonnegOperator T' := fun hT' hpos =>
    ((isPosOperator_iff_of_pullback (fun _ _ _ _ => rfl) (hT'.pullQuad J) hT' hJ).2).1
      ⟨hT'.pullQuad J, hpos⟩
  refine ⟨hgoal (hop K) fun U hU => ?_, hgoal (hop' (-K)) fun U hU => ?_, ?_⟩
  · rw [show pullQuad J (harnackAdd G I K t y) = fun b c p q =>
      pullQuad J (harnack G I t y) b c p q + K * wedge δ δ b c p q from
      funext fun b => funext fun c => funext fun p => funext (hpull K b c p),
      quadForm_add, quadForm_smul]
    linarith [(abs_le.1 (hbound U hU)).1]
  · rw [show pullQuad J (fun b c p q => -harnackAdd G I (-K) t y b c p q) = fun b c p q =>
      -(pullQuad J (harnack G I t y) b c p q + -K * wedge δ δ b c p q) from
      funext fun b => funext fun c => funext fun p => funext fun q => by
        rw [← hpull]
        simp only [pullQuad, mul_neg, sum_neg_distrib],
      quadForm_neg, quadForm_add, quadForm_smul]
    linarith [(abs_le.1 (hbound U hU)).2]
  · obtain ⟨E₀, F, hE₀, -, -⟩ := exists_frame hg hy
    have hRic := compSq_covIter_ricComp_le hg hy 0
    have hB0 : 0 ≤ B := (compSq_nonneg hg hy _).trans (hB 0 (by norm_num))
    have hA2 : tensorInner (G t) (ric (G t)) (ric (G t)) y ≤ A ^ 2 := by
      rw [← compInner_two, mul_pow, Real.sq_sqrt hB0]
      refine (hRic.trans (mul_le_mul_of_nonneg_left (hB 0 (by norm_num)) (sq_nonneg _))).trans
        (mul_le_mul_of_nonneg_right ?_ hB0)
      nlinarith [sq_nonneg (n : ℝ)]
    have hs : |scal (G t) y| ≤ n * A := by
      have hS2 : scal (G t) y ^ 2 ≤ n * tensorInner (G t) (ric (G t)) (ric (G t)) y :=
        sq_trace_le hg hy _
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hA2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n), sq_nonneg A,
        show (n : ℝ) ≤ (n : ℝ) ^ 2 from mod_cast Nat.le_self_pow two_ne_zero n]
    have hT : 0 ≤ T := (abs_nonneg t).trans htT
    have h1 : t ^ 2 * tensorInner (G t) (ric (G t)) (ric (G t)) y ≤ T ^ 2 * A ^ 2 :=
      mul_le_mul (sq_le_sq.2 (htT.trans (le_abs_self T))) hA2
        (tensorInner_self_nonneg hg hy _) (sq_nonneg T)
    have h2 : t * scal (G t) y ≤ T * (n * A) :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul htT hs (abs_nonneg _) hT))
    exact (show shearNormSq (G t) t y ≤ _ by rw [shearNormSq]; linarith).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end Coord

end Riemannian
