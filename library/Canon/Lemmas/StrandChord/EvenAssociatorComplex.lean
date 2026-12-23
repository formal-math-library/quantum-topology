/-
Associators without part of odd degree over the complex numbers.
-/
import Canon.Lemmas.KZAssociator.Rescale
import Mathlib.NumberTheory.LSeries.Dirichlet
import Canon.Lemmas.KZAssociator.DegreeThree
import Canon.Lemmas.StrandChord.ChordIndependence
import Canon.Lemmas.StrandChord.ColourWeight
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Canon.Lemmas.StrandChord.EvenAssociator
import Canon.Lemmas.StrandChord.EvenAssociatorExists

/-!
# Associators without part of odd degree over the complex numbers

A Drinfeld associator with parameter `1` gives, after twisting, an associator whose coproduct is
its square and which has no part of odd degree.  A further twist by `1 - u ^ 2` keeps the axioms
of an associator and the evenness, but the term of degree two is no longer primitive.

## Main results

* `StrandChord.exists_isAssociator_even_not_primitive`: one whose term of degree two is not
  primitive.
* `StrandChord.component_three_kzAssociator_ne_zero`: the Knizhnik–Zamolodchikov associator is
  not even.
-/

open scoped TensorProduct

namespace StrandChord

open CompletedChordAlgebra Diagram

/-- Over the complex numbers there is an associator without part of odd degree whose term of
degree two is not primitive. -/
theorem exists_isAssociator_even_not_primitive :
    ∃ Φ : CompletedChordAlgebra ℂ (Fin 3), IsAssociator ℂ Φ ∧
      (∀ d, (-1 : ℂ) ^ d • GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d Φ =
        GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d Φ) ∧
      ChordAlgebra.comul ℂ (Fin 3)
          (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 Φ) ≠
        GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 Φ ⊗ₜ[ℂ] 1 +
          1 ⊗ₜ[ℂ] GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 Φ := by
  obtain ⟨Φ, hΦ, hsq, heven⟩ := exists_isAssociator_even_complex
  obtain ⟨u, hu⟩ : ∃ u, u = ChordAlgebra.of ℂ (Fin 2) (chord 0 1) := ⟨_, rfl⟩
  have hu1 : u ∈ ChordAlgebra.degreePart ℂ (Fin 2) 1 := by
    rw [hu]
    exact ChordAlgebra.of_chord_mem_degreePart ℂ _ _
  have hu2 : u * u ∈ ChordAlgebra.degreePart ℂ (Fin 2) 2 := by
    rw [hu, ← map_mul]
    refine Submodule.subset_span ⟨chord 0 1 * chord 0 1, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, Diagram.degree_mul, Diagram.degree_chord]
  set z : CompletedChordAlgebra ℂ (Fin 2) :=
    1 - GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℂ (Fin 2)) 2 ⟨u * u, hu2⟩ with hz
  have hzc : ∀ d, GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) d z =
      (if d = 0 then 1 else 0) - if d = 2 then u * u else 0 := fun d => by
    rw [hz, map_sub, GradedCompletion.component_one, GradedCompletion.component_ofHomogeneous]
  have hz0 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 0 z = 1 := by
    rw [hzc]
    simp
  obtain ⟨G, hG⟩ := GradedCompletion.isUnit_of_component_zero_eq_one z hz0
  have hGm : G.val - 1 ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart ℂ (Fin 2)) 2 := by
    rw [GradedCompletion.mem_degreeGE]
    intro d hd
    rw [map_sub, hG, hzc, GradedCompletion.component_one, if_neg (show d ≠ 2 by omega), sub_zero,
      sub_self]
  have hGc : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 2)) 2 (G.val - 1) =
      -(u * u) := by
    rw [map_sub, hG, hzc, GradedCompletion.component_one]
    simp
  obtain ⟨htm, htc⟩ := component_twist_sub ℂ (Φ := Φ) G (u * u) (hG ▸ hz0) hGm hGc
    hΦ.component_zero
  have hsym : permute ℂ (Equiv.swap 0 1) G.val = G.val := by
    refine GradedCompletion.ext fun d => ?_
    rw [hG, permute]
    simp only [pull, GradedCompletion.component_map]
    rw [hzc, map_sub]
    split_ifs <;> simp only [map_one, map_zero, map_mul] <;>
      rw [hu, ChordAlgebra.pull_symm_of_chord ℂ _ (by decide), Equiv.swap_apply_left,
        Equiv.swap_apply_right, ChordAlgebra.of_chord_symm]
  have hdel : ∀ i : Fin 2, delete ℂ i G.val = 1 := by
    intro i
    refine GradedCompletion.ext fun d => ?_
    rw [hG, delete]
    simp only [pull, GradedCompletion.component_map]
    rw [hzc, map_sub, GradedCompletion.component_one,
      show ChordAlgebra.pull ℂ (fun a => some (i.succAbove a))
        (if d = 2 then u * u else 0) = 0 by
        split_ifs
        · rw [map_mul, hu, ChordAlgebra.pull_of_chord ℂ _ (by decide)]
          fin_cases i <;> simp +decide [Finset.sum_filter]
        · exact map_zero _, sub_zero]
    split_ifs
    · exact map_one _
    · exact map_zero _
  have hpar : CompletedChordAlgebra.parity ℂ (Fin 2) G.val = G.val := by
    refine GradedCompletion.ext fun d => ?_
    rw [component_parity, hG, hzc]
    rcases Nat.even_or_odd d with he | ho
    · rw [he.neg_one_pow, one_smul]
    · rw [if_neg (by rintro rfl; simp at ho), if_neg (by rintro rfl; simp +decide at ho),
        sub_zero, smul_zero]
  have hpari : CompletedChordAlgebra.parity ℂ (Fin 2) G⁻¹.val = G⁻¹.val := by
    refine G.isUnit.mul_left_cancel ?_
    conv_lhs => rw [← hpar, ← map_mul, Units.mul_inv, map_one]
    exact G.mul_inv.symm
  have hparΦ : CompletedChordAlgebra.parity ℂ (Fin 3) Φ = Φ :=
    GradedCompletion.ext fun d => by rw [component_parity, heven d]
  have hparT : CompletedChordAlgebra.parity ℂ (Fin 3) (twist ℂ G Φ) = twist ℂ G Φ := by
    simp only [twist, addStrand, double, map_mul, parity_pull, hpar, hpari, hparΦ]
  refine ⟨twist ℂ G Φ, isAssociator_twist ℂ hΦ G hsym ⟨1, by rw [hdel, map_one]⟩
    ⟨1, by rw [hdel, map_one]⟩, fun d => by rw [← component_parity, hparT], fun hprim => ?_⟩
  have h2 : ChordAlgebra.comul ℂ (Fin 3)
      (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 Φ) =
        GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 Φ ⊗ₜ[ℂ] 1 +
          1 ⊗ₜ[ℂ] GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 Φ := by
    have h1 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0 := by
      have := heven 1
      rw [pow_one, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℂ] at this
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    rw [hsq 2, show Finset.antidiagonal 2 = {((2 : ℕ), (0 : ℕ)), (1, 1), (0, 2)} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [h1, hΦ.component_zero, TensorProduct.zero_tmul, zero_add]
  rw [map_sub, sub_eq_iff_eq_add] at htc
  rw [htc, map_add, h2] at hprim
  obtain ⟨f, hf⟩ : ∃ f, f =
      ChordAlgebra.pull ℂ (Fin.insertNth (0 : Fin 3) none (fun a => some a)) (u * u)
        - ChordAlgebra.pull ℂ (fun a => some ((0 : Fin 2).predAbove a)) (u * u)
        + ChordAlgebra.pull ℂ (fun a => some ((1 : Fin 2).predAbove a)) (u * u)
        - ChordAlgebra.pull ℂ (Fin.insertNth (2 : Fin 3) none (fun a => some a)) (u * u) :=
    ⟨_, rfl⟩
  rw [← hf, TensorProduct.add_tmul, TensorProduct.tmul_add] at hprim
  have hf' : ChordAlgebra.comul ℂ (Fin 3) f = f ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] f := by
    linear_combination (norm := abel) hprim
  rw [hf] at hf'
  simp only [map_mul] at hf'
  rw [hu,
    pull_chord_of_filter (Fin.insertNth (0 : Fin 3) none (fun a => some a)) (by decide)
      (s := {1}) (t := {2}) (by decide) (by decide),
    pull_chord_of_filter (fun a : Fin 3 => some ((0 : Fin 2).predAbove a)) (by decide)
      (s := {0, 1}) (t := {2}) (by decide) (by decide),
    pull_chord_of_filter (fun a : Fin 3 => some ((1 : Fin 2).predAbove a)) (by decide)
      (s := {0}) (t := {1, 2}) (by decide) (by decide),
    pull_chord_of_filter (Fin.insertNth (2 : Fin 3) none (fun a => some a)) (by decide)
      (s := {0}) (t := {1}) (by decide) (by decide),
    Finset.sum_pair (by decide)] at hf'
  simp only [Finset.sum_singleton, Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)] at hf'
  simp only [map_add, map_sub, ChordAlgebra.comul_mul, ChordAlgebra.comul_of_chord, add_mul,
    mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.add_tmul,
    TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub] at hf'
  obtain ⟨L₁, hL₁⟩ : ∃ L : ChordAlgebra ℂ (Fin 3) →ₗ[ℂ] ℂ, ∀ x,
      L x = ChordAlgebra.braidFunctional ℂ (x * ChordAlgebra.of ℂ (Fin 3) (chord 0 1)) :=
    ⟨{ toFun := fun x => ChordAlgebra.braidFunctional ℂ
          (x * ChordAlgebra.of ℂ (Fin 3) (chord 0 1))
       map_add' := fun a b => by rw [add_mul, map_add]
       map_smul' := fun c a => by
        rw [smul_mul_assoc, ChordAlgebra.braidFunctional_smul]; rfl }, fun x => rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L : ChordAlgebra ℂ (Fin 3) →ₗ[ℂ] ℂ, ∀ x,
      L x = ChordAlgebra.braidFunctional ℂ (x * ChordAlgebra.of ℂ (Fin 3) (chord 1 2)) :=
    ⟨{ toFun := fun x => ChordAlgebra.braidFunctional ℂ
          (x * ChordAlgebra.of ℂ (Fin 3) (chord 1 2))
       map_add' := fun a b => by rw [add_mul, map_add]
       map_smul' := fun c a => by
        rw [smul_mul_assoc, ChordAlgebra.braidFunctional_smul]; rfl }, fun x => rfl⟩
  have h4 := congrArg (fun t => LinearMap.mul' ℂ ℂ (TensorProduct.map L₁ L₂ t)) hf'
  simp only [map_add, map_sub, TensorProduct.map_tmul, LinearMap.mul'_apply, hL₁, hL₂,
    one_mul, ← map_mul, ChordAlgebra.braidFunctional_of] at h4
  simp only [show braidWeight (chord (0 : Fin 3) 1) = 0 by decide,
    show braidWeight (chord (1 : Fin 3) 2) = 0 by decide,
    show braidWeight (chord (1 : Fin 3) 2 * chord 0 1) = 0 by decide,
    show braidWeight (chord (1 : Fin 3) 2 * chord 1 2) = 0 by decide,
    show braidWeight (chord (0 : Fin 3) 2 * chord 0 1) = 1 by decide,
    show braidWeight (chord (0 : Fin 3) 2 * chord 1 2) = -1 by decide,
    show braidWeight (chord (0 : Fin 3) 1 * chord 0 1) = 0 by decide,
    show braidWeight (chord (0 : Fin 3) 1 * chord 1 2) = 1 by decide,
    Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, zero_mul] at h4
  norm_num at h4

/-- The term of degree three of the Knizhnik–Zamolodchikov associator is not `0`. -/
theorem component_three_kzAssociator_ne_zero :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 3 kzAssociator ≠ 0 := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  have e : kzAssociator = KZAssociator.kzPhi
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) := by
    unfold kzAssociator evalChords
    exact KZAssociator.map_lift_phi
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) _
  have key : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 3 kzAssociator =
      (-riemannZeta 3 * (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 3) •
        ((ChordAlgebra.of ℂ (Fin 3) (chord 0 1) + ChordAlgebra.of ℂ (Fin 3) (chord 1 2)) *
            (ChordAlgebra.of ℂ (Fin 3) (chord 0 1) * ChordAlgebra.of ℂ (Fin 3) (chord 1 2) -
              ChordAlgebra.of ℂ (Fin 3) (chord 1 2) * ChordAlgebra.of ℂ (Fin 3) (chord 0 1)) -
          (ChordAlgebra.of ℂ (Fin 3) (chord 0 1) * ChordAlgebra.of ℂ (Fin 3) (chord 1 2) -
              ChordAlgebra.of ℂ (Fin 3) (chord 1 2) * ChordAlgebra.of ℂ (Fin 3) (chord 0 1)) *
            (ChordAlgebra.of ℂ (Fin 3) (chord 0 1) + ChordAlgebra.of ℂ (Fin 3) (chord 1 2))) := by
    rw [e, KZAssociator.component_three_kzPhi, ChordAlgebra.coe_chordPart,
      ChordAlgebra.coe_chordPart, KZAssociator.li3_one]
    generalize (2 * (Real.pi : ℂ) * Complex.I)⁻¹ = c
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    module
  rw [key]
  exact smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num)))
    (pow_ne_zero 3 hc)) (ChordAlgebra.chord_add_chord_bracket_ne_zero ℂ two_ne_zero)

end StrandChord
