import Canon.Other.Proofs.Lemmas.Analysis.SimplePole.Nilpotent
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Series

/-!
# The associator of the KZ equation at complex arguments

For two elements `A`, `B` of a Banach algebra with non-resonant brackets the ratio of the
normalised solutions of `G' = (A / t + B / (t - 1)) G` is defined, invertible and holomorphic in
parameters. It is the associator at nilpotent arguments, and its Taylor coefficients along
`z ↦ (z • A, z • B)` are the homogeneous parts of the KZ series.

## Main definitions

* `Canon.SimplePole.complexPhi`: the ratio of the normalised solutions.
-/

noncomputable section

open Set Filter Topology Finset Metric

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

namespace Canon.SimplePole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The ratio of the normalised solutions of the KZ equation at the two end points. -/
def complexPhi (A B : 𝔸) : 𝔸 :=
  Ring.inverse (solution B (fun _ => -A) (1 / 2)) * solution A (fun _ => -B) (1 / 2)

variable [CompleteSpace 𝔸] {A B : 𝔸}

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
theorem norm_neg_mul_one_pow_le (B : 𝔸) (j : ℕ) : ‖-B‖ * (1 : ℝ) ^ j ≤ ‖B‖ := by simp

omit [CompleteSpace 𝔸] in
/-- The regular part at the constant coefficients `-B` is that of the KZ equation. -/
theorem regularPart_const (B : 𝔸) {t : ℝ} (ht : |t| < 1) :
    regularPart (fun _ => -B) (t : ℂ) = NilpotentODE.kzRegular B t := by
  rw [regularPart, NilpotentODE.kzRegular]
  refine (((hasSum_geometric_of_norm_lt_one (ξ := (t : ℂ)) (by simpa using ht)).smul_const
    (-B))).tsum_eq.trans ?_
  rw [← neg_sub (t : ℂ) 1, inv_neg, smul_neg, neg_smul]
  simp

/-- At nilpotent arguments the ratio is the associator. -/
theorem complexPhi_eq_phi {I : Submodule ℂ 𝔸} {n : ℕ} (h : NilpotentODE.IsNilpotentSpace I n)
    (hA : A ∈ I) (hB : B ∈ I) : complexPhi A B = NilpotentODE.phi A B := by
  have key : ∀ {A B : 𝔸}, A ∈ I → B ∈ I →
      solution A (fun _ => -B) (1 / 2) = NilpotentODE.kzBase A B (1 / 2) := by
    intro A B hA hB
    have hsol := isTangentialSolution_solution (r := fun _ => -B) h hA
      (norm_neg_mul_one_pow_le B) one_pos le_rfl
    refine NilpotentODE.IsTangentialSolution.eqOn h hA
      (fun u _ => NilpotentODE.kzRegular_mem hB u) ⟨fun t ht => ?_, hsol.2⟩
      (NilpotentODE.isTangentialSolution_kzBase h hA hB) (by norm_num)
    have := hsol.1 t ht
    simp only [NilpotentODE.poleCoeff] at this ⊢
    rwa [regularPart_const B (by rw [abs_of_pos ht.1]; exact ht.2)] at this
  rw [complexPhi, NilpotentODE.phi, key hA hB, key hB hA]

/-- The ratio is invertible at non-resonant arguments. -/
theorem isUnit_complexPhi (hA : IsNonResonant A) (hB : IsNonResonant B) :
    IsUnit (complexPhi A B) :=
  ((isUnit_solution hB (norm_neg_mul_one_pow_le A) (by norm_num)).ringInverse).mul
    (isUnit_solution hA (norm_neg_mul_one_pow_le B) (by norm_num))

/-- The solution depends holomorphically on parameters. -/
theorem differentiableOn_solution_const {U : Set ℂ} (hU : IsOpen U) {D E : ℂ → 𝔸}
    (hD : DifferentiableOn ℂ D U) (hE : DifferentiableOn ℂ E U)
    (hres : ∀ z ∈ U, IsNonResonant (D z)) :
    DifferentiableOn ℂ (fun z => solution (D z) (fun _ => -E z) (1 / 2)) U := by
  refine (differentiableOn_holomorphicPart (ρ := 1) hU hD (fun _ => hE.neg) hres
    (fun z hz => ⟨‖E z‖ + 1, ?_⟩) (by norm_num)).mul ?_
  · filter_upwards [((hE z hz).continuousWithinAt.continuousAt (hU.mem_nhds hz)).norm.eventually_lt
      continuousAt_const (lt_add_one _)] with w hw j
    exact (norm_neg_mul_one_pow_le (E w) j).trans hw.le
  · intro z hz
    exact (NormedSpace.exp_analytic _).differentiableAt.comp_differentiableWithinAt
      (f := fun z => ((Real.log (1 / 2) : ℝ) : ℂ) • D z) z ((hD z hz).fun_const_smul _)

/-- The ratio depends holomorphically on parameters. -/
theorem differentiableOn_complexPhi {U : Set ℂ} (hU : IsOpen U) {D E : ℂ → 𝔸}
    (hD : DifferentiableOn ℂ D U) (hE : DifferentiableOn ℂ E U)
    (hresD : ∀ z ∈ U, IsNonResonant (D z)) (hresE : ∀ z ∈ U, IsNonResonant (E z)) :
    DifferentiableOn ℂ (fun z => complexPhi (D z) (E z)) U :=
  DifferentiableOn.mul
    (fun z hz => (differentiableAt_inverse
      (isUnit_solution (hresE z hz) (norm_neg_mul_one_pow_le (D z))
        (by norm_num))).comp_differentiableWithinAt
      (f := fun z => solution (E z) (fun _ => -D z) (1 / 2)) z
      (differentiableOn_solution_const hU hE hD hresE z hz))
    (differentiableOn_solution_const hU hD hE hresD)

/-- The jet of the ratio along a ray is the associator of the jets. -/
theorem jet_complexPhi (A B : 𝔸) (n : ℕ) :
    Jet.jet n (fun z : ℂ => complexPhi (z • A) (z • B)) =
      NilpotentODE.phi (Jet.shift n A) (Jet.shift n B) := by
  have hN := Jet.isNilpotentSpace_strictUpper (𝔸 := 𝔸) (n := n)
  rw [← complexPhi_eq_phi hN (Jet.shift_mem A) (Jet.shift_mem B)]
  have hneg : ∀ x : 𝔸, -Jet.shift n x = Jet.shift n (-x) := fun x => by
    ext i j
    simp only [Matrix.neg_apply, Jet.shift_apply]
    split_ifs <;> simp
  have hj : ∀ A B : 𝔸, Jet.jet n (fun z : ℂ => solution (z • A) (fun _ => -(z • B)) (1 / 2)) =
      solution (Jet.shift n A) (fun _ => -Jet.shift n B) (1 / 2) := by
    intro A B
    simpa only [← smul_neg, hneg] using
      jet_smul_solution A (r := fun _ => -B) (norm_neg_mul_one_pow_le B) (t := 1 / 2) (by norm_num)
  have han : ∀ A B : 𝔸,
      AnalyticAt ℂ (fun z : ℂ => solution (z • A) (fun _ => -(z • B)) (1 / 2)) 0 := by
    intro A B
    obtain ⟨R, K, hR, -, hK⟩ := exists_ball_isNonResonant A
    exact (differentiableOn_solution_const isOpen_ball (differentiableOn_id.smul_const A)
      (differentiableOn_id.smul_const B) fun z hz => (hK z hz).1).analyticAt (ball_mem_nhds _ hR)
  have hu : IsUnit (solution ((0 : ℂ) • B) (fun _ => -((0 : ℂ) • A)) (1 / 2)) :=
    isUnit_solution (by simpa using isNonResonant_zero) (norm_neg_mul_one_pow_le _)
      (by norm_num)
  have hinv : AnalyticAt ℂ
      (fun z : ℂ => Ring.inverse (solution (z • B) (fun _ => -(z • A)) (1 / 2))) 0 :=
    AnalyticAt.comp (g := Ring.inverse) (analyticAt_inverse hu.unit) (han B A)
  simp only [complexPhi]
  rw [Jet.jet_mul hinv (han A B), Jet.jet_inverse (han B A) hu, hj, hj]

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
/-- A product of first-order jets lies on one diagonal. -/
theorem shift_prod_apply {n : ℕ} : ∀ (l : List 𝔸) (i j : Fin n),
    (l.map (Jet.shift n)).prod i j = if (j : ℕ) = i + l.length then l.prod else 0
  | [], i, j => by simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | x :: l, i, j => by
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, List.length_cons, List.prod_cons]
    by_cases h : (j : ℕ) = i + (l.length + 1)
    · rw [if_pos h, Finset.sum_eq_single ⟨i + 1, by omega⟩, Jet.shift_apply,
        shift_prod_apply l, if_pos rfl, if_pos (by simp only; omega)]
      · intro a _ ha
        rw [Jet.shift_apply, if_neg fun h' : (a : ℕ) = i + 1 => ha (Fin.ext h'), zero_mul]
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Jet.shift_apply, shift_prod_apply l]
      split_ifs <;> first | omega | simp

/-- The Taylor coefficients of the ratio along a ray are the homogeneous parts of the KZ
series. -/
theorem taylor_complexPhi (A B : 𝔸) (k : ℕ) :
    Jet.taylor (fun z : ℂ => complexPhi (z • A) (z • B)) k =
      ∑ f : Fin k → Fin 2,
        FiniteType.KZ.coeff (List.ofFn f) • (List.ofFn fun i => ![A, B] (f i)).prod := by
  have hN := Jet.isNilpotentSpace_strictUpper (𝔸 := 𝔸) (n := k + 1)
  have h : Jet.jet (k + 1) (fun z : ℂ => complexPhi (z • A) (z • B)) 0 (Fin.last k) =
      NilpotentODE.phi (Jet.shift (k + 1) A) (Jet.shift (k + 1) B) 0 (Fin.last k) := by
    rw [jet_complexPhi]
  rw [Jet.jet_apply, if_pos (Fin.zero_le _)] at h
  simp only [Fin.val_last, Fin.val_zero, Nat.sub_zero] at h
  have hword : ∀ (m : ℕ) (f : Fin m → Fin 2),
      (List.ofFn fun i => ![Jet.shift (k + 1) A, Jet.shift (k + 1) B] (f i)) =
        (List.ofFn fun i => ![A, B] (f i)).map (Jet.shift (k + 1)) := fun m f => by
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply]
    generalize f i = a
    fin_cases a <;> rfl
  rw [h, FiniteType.KZ.phi_eq_sum hN (Jet.shift_mem A) (Jet.shift_mem B), Matrix.sum_apply,
    Finset.sum_eq_single k]
  · rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.smul_apply, hword, shift_prod_apply, if_pos (by simp)]
  · intro m _ hm
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [Matrix.smul_apply, hword, shift_prod_apply, if_neg (by simp; omega), smul_zero]
  · simp

end Canon.SimplePole
