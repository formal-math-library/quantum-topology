import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.DevelopedCount
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SheetLift
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The orbit map of the isometry group

The special linear group is unimodular, being its own commutator, and its orbit map at a point is
proper, so it carries the Haar measure to a multiple of the hyperbolic measure: two points can be
exchanged by an element, and the multiple then comes out of Fubini's theorem.

## Main results

* `Canon.UpperHalfSpace3.exists_map_orbit_eq_smul`
-/

noncomputable section

open MeasureTheory Measure Matrix Set Topology
open scoped MatrixGroups ENNReal

namespace Canon.UpperHalfSpace3

/-- The Borel structure of the special linear group, an instance only in the files that integrate
over the group. -/
@[instance_reducible]
def borelSpecialLinear : MeasurableSpace SL(2, ℂ) := borel _

attribute [local instance] borelSpecialLinear

/-- The measurable sets of the special linear group are the Borel sets. -/
instance : BorelSpace SL(2, ℂ) := ⟨rfl⟩

/-- The special linear group is second countable. -/
instance : SecondCountableTopology SL(2, ℂ) :=
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2)
    (R := ℂ)).isEmbedding.secondCountableTopology

/-- The special linear group is locally compact. -/
instance : LocallyCompactSpace SL(2, ℂ) :=
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace

/-- The special linear group is unimodular. -/
instance : IsMulRightInvariant (haar : Measure SL(2, ℂ)) := by
  refine ⟨fun g => ?_⟩
  have h : modularCharacter g = 1 := by
    have hle : commutator SL(2, ℂ) ≤ (modularCharacter : SL(2, ℂ) →* NNReal).ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul]
      calc _ = modularCharacter (a * a⁻¹) * modularCharacter (b * b⁻¹) := by
            simp only [map_mul]; ring
        _ = 1 := by simp
    exact MonoidHom.mem_ker.1 (hle (by
      rw [Matrix.SL2.commutator_eq_top (F := ℂ) two_ne_zero (by norm_num)]; trivial))
  rw [map_right_mul_eq_modularCharacterFun_smul,
    show modularCharacterFun g = 1 from h, one_smul]

/-- The action is continuous in both variables. -/
theorem continuous_smul_point : Continuous fun x : SL(2, ℂ) × UpperHalfSpace3 => x.1 • x.2 := by
  have h : (fun x : SL(2, ℂ) × UpperHalfSpace3 => x.1 • x.2) = fun x =>
      IdealTetrahedron.formPoint (coordForm
        (congrMatrix (x.1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ lorentzPoint x.2)) :=
    funext fun x => by
      rw [← lorentzPoint_smul]
      simpa using (formPoint_lorentzPoint one_pos (x.1 • x.2)).symm
  rw [h]
  refine continuousOn_point.comp_continuous ?_ fun x => ?_
  · simp only [congrMatrix_mulVec]
    have hM : Continuous fun x : SL(2, ℂ) × UpperHalfSpace3 =>
        (x.1 : Matrix (Fin 2) (Fin 2) ℂ) * coordForm (lorentzPoint x.2) *
          (x.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      have h1 : Continuous fun x : SL(2, ℂ) × UpperHalfSpace3 =>
          (x.1 : Matrix (Fin 2) (Fin 2) ℂ) := continuous_subtype_val.comp continuous_fst
      have h2 : Continuous fun x : SL(2, ℂ) × UpperHalfSpace3 =>
          coordForm (lorentzPoint x.2) := by
        have := continuous_lorentzPoint.comp (continuous_snd (X := SL(2, ℂ)))
        refine continuous_matrix fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [coordForm, Complex.mk_eq_add_mul_I] <;>
          fun_prop
      exact (h1.matrix_mul h2).matrix_mul h1.matrix_conjTranspose
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp [formCoords] <;> fun_prop
  · rw [← lorentzPoint_smul]
    exact lorentzPoint_timelike _

/-- The orbit map at a point is continuous. -/
theorem continuous_orbitMap (q : UpperHalfSpace3) : Continuous fun g : SL(2, ℂ) => g • q := by
  have h : Continuous fun g : SL(2, ℂ) => (g, q) := Continuous.prodMk_left q
  have h' := @Continuous.comp _ _ _ _ _ _ _ _ continuous_smul_point h
  simpa only [Function.comp_def] using h'

/-- Every point can be exchanged with `(0, 1)`. -/
theorem exists_smul_swap (y : UpperHalfSpace3) :
    ∃ s : SL(2, ℂ), s • (default : UpperHalfSpace3) = y ∧ s • y = default := by
  obtain ⟨g, hg, hbase⟩ := exists_smul_default_and_base_eq_zero y
  set z := g • y
  have ht := z.height_pos
  have hs : (√z.height : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ht).ne'
  set w := dilationMatrix (Units.mk0 _ hs) * inversionMatrix
  have h1 : w • (default : UpperHalfSpace3) = z := by
    rw [mul_smul, inversionMatrix_smul_default]
    ext1
    · simp [dilationMatrix_smul_base, default, hbase]
    · simp [dilationMatrix_smul_height, default, Complex.normSq_ofReal,
        Real.mul_self_sqrt ht.le]
  have h2 : w • z = default := by
    rw [mul_smul]
    ext1
    · simp [dilationMatrix_smul_base, inversionMatrix_smul_base, default, hbase]
    · simp [dilationMatrix_smul_height, inversionMatrix_smul_height, default, hbase,
        Complex.normSq_ofReal, Real.mul_self_sqrt ht.le]
      field_simp
  refine ⟨g⁻¹ * w * g, ?_, ?_⟩
  · rw [mul_smul, mul_smul, hg, h1, inv_smul_smul]
  · rw [mul_smul, mul_smul, h2, inv_smul_eq_iff, hg]

/-- The orbit map at `(0, 1)` is proper. -/
theorem isCompact_orbit_preimage {K : Set UpperHalfSpace3} (hK : IsCompact K) :
    IsCompact {g : SL(2, ℂ) | g • (default : UpperHalfSpace3) ∈ K} := by
  have hc : Continuous fun g : SL(2, ℂ) => g • (default : UpperHalfSpace3) :=
    (continuous_orbitMap _)
  obtain ⟨R, hR⟩ := (hK.image (continuous_lorentzPoint)).isBounded.subset_closedBall 0
  set B : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
    {M | ∀ i j, M i j ∈ Metric.closedBall (0 : ℂ) √R}
  have hB : IsCompact B := by
    have h : IsCompact (univ.pi fun _ : Fin 2 => univ.pi fun _ : Fin 2 =>
        Metric.closedBall (0 : ℂ) √R) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    rw [show B = (univ.pi fun _ : Fin 2 => univ.pi fun _ : Fin 2 =>
      Metric.closedBall (0 : ℂ) √R) from
        Set.ext fun M => ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩]
    exact h
  refine ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2)
    (R := ℂ)).isCompact_preimage hB).of_isClosed_subset (hK.isClosed.preimage hc) ?_
  intro (g : SL(2, ℂ)) hg i j
  have h := hR ⟨_, hg, rfl⟩
  rw [mem_closedBall_zero_iff, lorentzPoint, toHermitian_smul, toHermitian_default,
    Matrix.mul_one] at h
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Complex.normSq_eq_norm_sq]
  have h0 := (abs_le.1 ((norm_le_pi_norm _ 0).trans h)).2
  have h1 := (abs_le.1 ((norm_le_pi_norm _ 1).trans h)).2
  simp [formCoords, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Complex.mul_conj] at h0 h1
  fin_cases i <;> fin_cases j <;> simp <;>
    linarith [Complex.normSq_nonneg (g 0 0), Complex.normSq_nonneg (g 0 1),
      Complex.normSq_nonneg (g 1 0), Complex.normSq_nonneg (g 1 1)]

/-- The orbit map carries the Haar measure to a multiple of the hyperbolic measure. -/
theorem exists_map_orbit_eq_smul : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    (haar : Measure SL(2, ℂ)).map (fun g => g • (default : UpperHalfSpace3)) =
      c • hyperbolicMeasure := by
  set o : UpperHalfSpace3 := default
  set μ : Measure SL(2, ℂ) := haar
  have hcont : Continuous fun x : SL(2, ℂ) × UpperHalfSpace3 => x.1 • x.2 := continuous_smul_point
  have ho : Continuous fun g : SL(2, ℂ) => g • o :=
    continuous_orbitMap o
  have hloc : IsFiniteMeasureOnCompacts hyperbolicMeasure :=
    ⟨fun K hK => (hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩
  have key : ∀ A B : Set UpperHalfSpace3, MeasurableSet A → MeasurableSet B →
      μ ((fun g => g • o) ⁻¹' A) * hyperbolicMeasure B =
        ∫⁻ y, μ {g | g • o ∈ A ∧ g • y ∈ B} ∂hyperbolicMeasure := by
    intro A B hA hB
    set S : Set (SL(2, ℂ) × UpperHalfSpace3) := {x | x.1 • o ∈ A ∧ x.1 • x.2 ∈ B}
    have hS : MeasurableSet S :=
      ((ho.comp continuous_fst).measurable hA).inter (hcont.measurable hB)
    have h1 := Measure.prod_apply (μ := μ) (ν := hyperbolicMeasure) hS
    rw [Measure.prod_apply_symm hS] at h1
    refine Eq.trans ?_ h1.symm
    rw [mul_comm, ← lintegral_indicator_const (ho.measurable hA)]
    refine lintegral_congr fun g => ?_
    by_cases hg : g • o ∈ A
    · rw [Set.indicator_of_mem (show g ∈ (fun g => g • o) ⁻¹' A from hg)]
      rw [← (measurePreserving_smul g).measure_preimage hB.nullMeasurableSet]
      congr 1
      ext y
      simp [S, hg, toIsometryEquiv_apply]
    · rw [Set.indicator_of_notMem (show g ∉ (fun g => g • o) ⁻¹' A from hg)]
      simp [S, hg]
  have hsymm : ∀ A B : Set UpperHalfSpace3, MeasurableSet A → MeasurableSet B →
      μ ((fun g => g • o) ⁻¹' A) * hyperbolicMeasure B =
        μ ((fun g => g • o) ⁻¹' B) * hyperbolicMeasure A := by
    intro A B hA hB
    rw [key A B hA hB, key B A hB hA]
    refine lintegral_congr fun y => ?_
    obtain ⟨s, hs, hs'⟩ := exists_smul_swap y
    rw [← measure_preimage_mul_right μ s {g | g • o ∈ B ∧ g • y ∈ A}]
    congr 1
    ext g
    simp [mul_smul, hs, hs', o, and_comm]
  set B := Metric.ball o 1
  have hB0 : hyperbolicMeasure B ≠ 0 :=
    (hyperbolicMeasure_pos_of_isOpen Metric.isOpen_ball ⟨o, Metric.mem_ball_self one_pos⟩).ne'
  have hK := isCompact_closedBall o (1 : ℝ)
  have hBt : hyperbolicMeasure B ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt hK.measure_lt_top).ne
  have hν0 : μ ((fun g => g • o) ⁻¹' B) ≠ 0 :=
    ((Metric.isOpen_ball.preimage ho).measure_pos μ ⟨1, by simp⟩).ne'
  have hνt : μ ((fun g => g • o) ⁻¹' B) ≠ ⊤ :=
    ((measure_mono (preimage_mono Metric.ball_subset_closedBall)).trans_lt
      (isCompact_orbit_preimage hK).measure_lt_top).ne
  refine ⟨μ ((fun g => g • o) ⁻¹' B) / hyperbolicMeasure B, ENNReal.div_ne_zero.2 ⟨hν0, hBt⟩,
    ENNReal.div_ne_top hνt hB0, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply ho.measurable hA, Measure.smul_apply, smul_eq_mul,
    ← ENNReal.mul_div_right_comm, ← hsymm A B hA Metric.isOpen_ball.measurableSet]
  exact (ENNReal.mul_div_cancel_right hB0 hBt).symm

end Canon.UpperHalfSpace3

end
