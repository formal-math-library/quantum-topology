/-
Witnesses of knot labels and models for the rotation group.
-/
import Canon.Lemmas.Gauge.RotationGroup
import Canon.Lemmas.StatementNotions.NahmPole.TripleKnot

/-!
# Knots of `SO(3)`

The dual group of `SO(3)` is `SU(2)`, so its labels are all the natural multiples of the first
element of a principal triple, the model of charge one among the models.

## Main results

* `KapustinWitten.RotationKnot.isPrincipalTriple_rotationTriple`
* `KapustinWitten.RotationKnot.isKnotLabel_iff`
* `KapustinWitten.RotationKnot.isModelKnotSolution_connection`
-/

noncomputable section

namespace KapustinWitten.RotationKnot

open Set Module
open scoped Matrix Matrix.Norms.Frobenius

/-- The rotation group `SO(3)` as a group of complex matrices. -/
abbrev rotationGroup : Submonoid (Matrix (Fin 3) (Fin 3) ℂ) :=
  (Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
    (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)

/-- The infinitesimal rotations about the axes. -/
def rotationTriple : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![Gauge.so3Mat 1 0 0, Gauge.so3Mat 0 1 0, Gauge.so3Mat 0 0 1]

theorem rotationTriple_mem (a : Fin 3) :
    rotationTriple a ∈ Gauge.lieAlgebra ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix :
        Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) := by
  refine (Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).2 ?_
  fin_cases a <;> exact ⟨_, _, _, rfl⟩

theorem rotationTriple_mem_span (a : Fin 3) :
    rotationTriple a ∈ Submodule.span ℝ (Gauge.lieAlgebra ((Matrix.specialOrthogonalGroup (Fin 3)
      ℝ).map (Complex.ofRealHom.mapMatrix :
        Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))) :=
  Submodule.subset_span (rotationTriple_mem a)

theorem rotationTriple_rel :
    rotationTriple 0 * rotationTriple 1 - rotationTriple 1 * rotationTriple 0 = rotationTriple 2 ∧
      rotationTriple 1 * rotationTriple 2 - rotationTriple 2 * rotationTriple 1 =
        rotationTriple 0 ∧
      rotationTriple 2 * rotationTriple 0 - rotationTriple 0 * rotationTriple 2 =
        rotationTriple 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rotationTriple, Gauge.so3Mat_commutator]

/-- The real span of the Lie algebra of `SO(3)` is the Lie algebra. -/
theorem span_lieAlgebra_subset :
    (Submodule.span ℝ (Gauge.lieAlgebra ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix :
          Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))) : Set _) ⊆
      Gauge.lieAlgebra ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix :
          Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) := by
  intro X hX
  induction hX using Submodule.span_induction with
  | mem Y hY => exact hY
  | zero =>
    refine (Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).2 ?_
    exact ⟨0, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [Gauge.so3Mat]⟩
  | add Y Z _ _ hY hZ =>
    obtain ⟨a, b, c, rfl⟩ :=
      (Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).1 hY
    obtain ⟨a', b', c', rfl⟩ :=
      (Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).1 hZ
    refine (Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).2 ?_
    exact ⟨a + a', b + b', c + c', by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Gauge.so3Mat] <;> ring⟩
  | smul r Y _ hY =>
    obtain ⟨a, b, c, rfl⟩ :=
      (Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).1 hY
    refine (Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).2 ?_
    exact ⟨r * a, r * b, r * c, by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Gauge.so3Mat, Complex.real_smul]⟩

/-- The complexified Lie algebra is spanned by the triple. -/
theorem exists_coords {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X ∈ Submodule.span ℂ (Gauge.lieAlgebra ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix :
        Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)))) :
    ∃ x y z : ℂ, X = !![0, -z, y; z, 0, -x; -y, x, 0] := by
  induction hX using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨a, b, c, rfl⟩ :=
      (Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).1 hY
    exact ⟨a, b, c, rfl⟩
  | zero => exact ⟨0, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  | add Y Z _ _ hY hZ =>
    obtain ⟨a, b, c, rfl⟩ := hY
    obtain ⟨a', b', c', rfl⟩ := hZ
    exact ⟨a + a', b + b', c + c', by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring⟩
  | smul r Y _ hY =>
    obtain ⟨a, b, c, rfl⟩ := hY
    exact ⟨r * a, r * b, r * c, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- The triple is principal: the centraliser of `t₀ + i t₁` is its multiples. -/
theorem isPrincipalTriple_rotationTriple :
    Gauge.IsPrincipalTriple ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))
      rotationTriple := by
  refine ⟨rotationTriple_mem, rotationTriple_rel, fun x hx => ?_⟩
  set N := rotationTriple 0 + Complex.I • rotationTriple 1 with hN
  calc finrank ℂ (Gauge.complexCentralizer _ N) ≤ finrank ℂ (Submodule.span ℂ {N}) := by
        refine Submodule.finrank_mono fun X hX => ?_
        obtain ⟨hX, hc⟩ := hX
        obtain ⟨a, b, c, rfl⟩ := exists_coords hX
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hc
        have h01 := congrFun (congrFun hc 0) 1
        have h12 := congrFun (congrFun hc 1) 2
        simp [hN, rotationTriple, Gauge.so3Mat, Matrix.mul_apply, Fin.sum_univ_three] at h01 h12
        refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hN, rotationTriple, Gauge.so3Mat] <;>
          grind [Complex.I_sq, Complex.I_ne_zero]
    _ = 1 := finrank_span_singleton fun h => by
        simpa [hN, rotationTriple, Gauge.so3Mat] using congrFun (congrFun h 2) 1
    _ ≤ _ := by
        refine Submodule.one_le_finrank_iff.2 fun hbot => ?_
        have hz : ∀ {y}, y ∈ Gauge.complexCentralizer _ x → y = 0 := fun hy => by
          rw [hbot] at hy; exact (Submodule.mem_bot ℂ).1 hy
        by_cases h0 : x = 0
        · subst h0
          have := congrFun (congrFun (hz (y := rotationTriple 0)
            ⟨Submodule.subset_span (rotationTriple_mem 0), by simp⟩) 2) 1
          simp [rotationTriple, Gauge.so3Mat] at this
        · exact h0 (hz ⟨hx, by simp⟩)

theorem rotationTriple_zero_ne_zero : rotationTriple 0 ≠ 0 := fun h => by
  simpa [rotationTriple, Gauge.so3Mat] using congrFun (congrFun h 2) 1

/-- The exponential of a multiple of `t₀` is one exactly at the periods. -/
theorem exp_smul_rotationTriple_eq_one_iff (x : ℝ) :
    NormedSpace.exp ((2 * Real.pi) • (x • rotationTriple 0)) = 1 ↔ ∃ j : ℤ, x = j := by
  set P : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 1; 0, -Complex.I, Complex.I] with hP
  set P' : Matrix (Fin 3) (Fin 3) ℂ :=
    !![1, 0, 0; 0, 1 / 2, Complex.I / 2; 0, 1 / 2, -Complex.I / 2] with hP'
  have h1 : P * P' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hP, hP', Matrix.mul_apply, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
  let u : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := ⟨P, P', h1, mul_eq_one_comm.1 h1⟩
  set θ : ℂ := 2 * Real.pi * x * Complex.I with hθ
  have e : (2 * Real.pi) • (x • rotationTriple 0) =
      (u : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal ![0, θ, -θ] *
        (↑u⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) := by
    show _ = P * _ * P'
    rw [smul_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hP, hP', hθ, rotationTriple, Gauge.so3Mat, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.vecMul_diagonal, Complex.real_smul, Complex.ext_iff] <;> ring_nf
  rw [e, Matrix.exp_units_conj, Matrix.exp_diagonal, Units.mul_inv_eq_iff_eq_mul, one_mul,
    show ((u : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal (NormedSpace.exp ![0, θ, -θ]) = u ↔
      Matrix.diagonal (NormedSpace.exp ![0, θ, -θ]) = 1) from u.isUnit.mul_eq_left]
  constructor
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ] at h11
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h11
    have := congrArg Complex.im hj
    simp [hθ] at this
    exact ⟨j, by nlinarith [Real.pi_pos]⟩
  · rintro ⟨j, rfl⟩
    have hexp : Complex.exp θ = 1 := Complex.exp_eq_one_iff.2 ⟨j, by simp [hθ]; ring⟩
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_neg, hexp]

/-- The natural multiples of `t₀` are labels. -/
theorem isKnotLabel_smul (k : ℕ) :
    IsKnotLabel ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))
      rotationTriple ((k : ℝ) • rotationTriple 0) :=
  (TripleKnot.isKnotLabel_smul_iff isPrincipalTriple_rotationTriple
    rotationTriple_zero_ne_zero).2
    ⟨k.cast_nonneg, (exp_smul_rotationTriple_eq_one_iff _).2 ⟨k, by simp⟩⟩

/-- The labels are exactly the natural multiples of `t₀`. -/
theorem isKnotLabel_iff (H : Matrix (Fin 3) (Fin 3) ℂ) :
    IsKnotLabel ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))
      rotationTriple H ↔ ∃ k : ℕ, H = (k : ℝ) • rotationTriple 0 := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸ isKnotLabel_smul k⟩
  obtain ⟨a, b, c, rfl⟩ := (Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).1
    (span_lieAlgebra_subset h.1)
  have h02 := congrFun (congrFun h.2.1 0) 2
  have h01 := congrFun (congrFun h.2.1 0) 1
  simp [rotationTriple, Gauge.so3Mat, Matrix.mul_apply, Fin.sum_univ_three] at h02 h01
  have eH : Gauge.so3Mat a b c = a • rotationTriple 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotationTriple, Gauge.so3Mat, Complex.real_smul, h02, h01]
  rw [eH] at h ⊢
  obtain ⟨ha, hexp⟩ := (TripleKnot.isKnotLabel_smul_iff isPrincipalTriple_rotationTriple
    rotationTriple_zero_ne_zero).1 h
  obtain ⟨j, rfl⟩ := (exp_smul_rotationTriple_eq_one_iff a).1 hexp
  refine ⟨j.toNat, ?_⟩
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg (Int.cast_nonneg_iff.1 ha)).symm

/-- The model of charge one is the model solution of the label `t₀`. -/
theorem isModelKnotSolution_connection :
    IsModelKnotSolution ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))
      rotationTriple (rotationTriple 0) (KnotModelOne.connection rotationTriple)
      (KnotModelOne.higgs rotationTriple) :=
  TripleKnot.isModelKnotSolution_connection isPrincipalTriple_rotationTriple
    (by simpa using isKnotLabel_smul 1)

end KapustinWitten.RotationKnot

end
