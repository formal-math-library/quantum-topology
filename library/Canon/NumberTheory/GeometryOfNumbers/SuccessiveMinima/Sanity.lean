import Canon.NumberTheory.GeometryOfNumbers.SuccessiveMinima
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic

open ZLattice
open scoped ENNReal

namespace NumberTheory.GeometryOfNumbers.SuccessiveMinima.Sanity

/-- The lattice `2ℤ ⊆ ℝ`. -/
def evenLattice : Submodule ℤ ℝ := Submodule.span ℤ {(2 : ℝ)}

/-- The lattice `ℤ × 2ℤ ⊆ ℝ × ℝ`, spanned by `(1, 0)` and `(0, 2)`. -/
def rectLattice : Submodule ℤ (ℝ × ℝ) := Submodule.span ℤ {(1, 0), (0, 2)}

/-- An element of `ℤ × 2ℤ` has the form `(a, 2b)` with `a b : ℤ`. -/
theorem mem_rectLattice {x : ℝ × ℝ} (hx : x ∈ rectLattice) :
    ∃ a b : ℤ, x = ((a : ℝ), (b : ℝ) * 2) := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  exact ⟨a, b, by ext <;> simp [zsmul_eq_mul]⟩

/-- A nonzero integer multiple of `2` has absolute value at least `2`. -/
theorem two_le_abs_intCast_mul_two {m : ℤ} (hm : m ≠ 0) : (2 : ℝ) ≤ |(m : ℝ) * 2| := by
  have h : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rw [abs_mul, abs_two]
  linarith

/-- A norm bound gives an extended-norm bound. -/
theorem enorm_le_ofReal {E : Type*} [SeminormedAddCommGroup E] {x : E} {c : ℝ} (h : ‖x‖ ≤ c) :
    ‖x‖ₑ ≤ ENNReal.ofReal c := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- A lower norm bound gives a lower extended-norm bound. -/
theorem ofReal_le_enorm {E : Type*} [SeminormedAddCommGroup E] {x : E} {c : ℝ} (h : c ≤ ‖x‖) :
    ENNReal.ofReal c ≤ ‖x‖ₑ := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- A nonzero vector of `ℤ × 2ℤ` has sup norm at least `1`. -/
theorem one_le_norm_of_mem_rectLattice {x : ℝ × ℝ} (hx : x ∈ rectLattice) (h0 : x ≠ 0) :
    (1 : ℝ) ≤ ‖x‖ := by
  obtain ⟨a, b, rfl⟩ := mem_rectLattice hx
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      exact h0 (by simp [ha])
    calc (1 : ℝ) ≤ 2 := by norm_num
      _ ≤ |(b : ℝ) * 2| := two_le_abs_intCast_mul_two hb
      _ = ‖((a : ℝ), (b : ℝ) * 2).2‖ := (Real.norm_eq_abs _).symm
      _ ≤ _ := norm_snd_le _
  · calc (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
      _ = ‖((a : ℝ), (b : ℝ) * 2).1‖ := (Real.norm_eq_abs _).symm
      _ ≤ _ := norm_fst_le _

/-- Of two real-linearly independent vectors of `ℤ × 2ℤ`, one has sup norm at least `2`. -/
theorem exists_two_le_norm_of_linearIndependent (v : Fin 2 → rectLattice)
    (hv : LinearIndependent ℝ (fun k ↦ (v k : ℝ × ℝ))) : ∃ k, (2 : ℝ) ≤ ‖(v k : ℝ × ℝ)‖ := by
  have key : ∀ k, (v k : ℝ × ℝ).2 ≠ 0 → (2 : ℝ) ≤ ‖(v k : ℝ × ℝ)‖ := by
    intro k hk
    obtain ⟨a, b, hab⟩ := mem_rectLattice (v k).2
    have hb : b ≠ 0 := by
      rintro rfl
      exact hk (by simp [hab])
    calc (2 : ℝ) ≤ |(b : ℝ) * 2| := two_le_abs_intCast_mul_two hb
      _ = ‖(v k : ℝ × ℝ).2‖ := by rw [hab, Real.norm_eq_abs]
      _ ≤ _ := norm_snd_le _
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have h0 : (v 0 : ℝ × ℝ).2 = 0 := by
    by_contra h
    linarith [key 0 h, hcon 0]
  have h1 : (v 1 : ℝ × ℝ).2 = 0 := by
    by_contra h
    linarith [key 1 h, hcon 1]
  have hne := hv.ne_zero 0
  rw [Fintype.linearIndependent_iff] at hv
  have hsum : ∑ i, ![(v 1 : ℝ × ℝ).1, -(v 0 : ℝ × ℝ).1] i • (v i : ℝ × ℝ) = 0 := by
    rw [Fin.sum_univ_two]
    ext
    all_goals simp [h0, h1]
    all_goals ring
  have hz := hv _ hsum 1
  exact hne (Prod.ext_iff.mpr ⟨by simpa using hz, by simpa using h0⟩)

/-- `λ_0(L) = 0` for every lattice `L`: the empty family is independent, so every `r > 0` counts. -/
theorem successiveMinimum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) : successiveMinimum L 0 = 0 := by
  unfold successiveMinimum
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  exact sInf_le ⟨ENNReal.coe_pos.mpr hε, Fin.elim0, linearIndependent_empty_type,
    fun k ↦ k.elim0⟩

/-- `λ_2(L) = ⊤` for every subgroup `L` of the line `ℝ`: no two vectors of `ℝ` are independent. -/
theorem successiveMinimum_two_real (L : Submodule ℤ ℝ) : successiveMinimum L 2 = ⊤ := by
  unfold successiveMinimum
  refine top_unique (le_sInf ?_)
  rintro r ⟨-, v, hv, -⟩
  exact absurd hv.fintype_card_le_finrank (by simp)

/-- `λ_1(2ℤ) = 2` in `ℝ`: the shortest nonzero vectors of `2ℤ` are `±2`. -/
theorem successiveMinimum_one_evenLattice : successiveMinimum evenLattice 1 = 2 := by
  unfold successiveMinimum
  apply le_antisymm
  · refine sInf_le ⟨by norm_num, fun _ ↦ ⟨2, Submodule.mem_span_singleton_self 2⟩,
      linearIndependent_unique_iff.mpr (by norm_num), fun _ ↦ ?_⟩
    exact (enorm_le_ofReal (c := 2) (by norm_num)).trans_eq (by norm_num)
  · refine le_sInf ?_
    rintro r ⟨-, v, hv, hr⟩
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp (v 0).2
    have h0 : (v 0 : ℝ) ≠ 0 := hv.ne_zero 0
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact h0 (by rw [← hm, zero_smul])
    have h2 : (2 : ℝ) ≤ ‖(v 0 : ℝ)‖ := by
      rw [← hm, zsmul_eq_mul, Real.norm_eq_abs]
      exact two_le_abs_intCast_mul_two hm0
    calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      _ ≤ ‖(v 0 : ℝ)‖ₑ := ofReal_le_enorm h2
      _ ≤ r := hr 0

/-- `λ_1(ℤ × 2ℤ) = 1` in `ℝ × ℝ` with the sup norm, attained at `(1, 0)`. -/
theorem successiveMinimum_one_rectLattice : successiveMinimum rectLattice 1 = 1 := by
  unfold successiveMinimum
  apply le_antisymm
  · refine sInf_le ⟨by norm_num,
      fun _ ↦ ⟨(1, 0), Submodule.subset_span (Set.mem_insert _ _)⟩,
      linearIndependent_unique_iff.mpr (by simp), fun _ ↦ ?_⟩
    exact (enorm_le_ofReal (c := 1) (by simp)).trans_eq ENNReal.ofReal_one
  · refine le_sInf ?_
    rintro r ⟨-, v, hv, hr⟩
    have h1 : (1 : ℝ) ≤ ‖(v 0 : ℝ × ℝ)‖ :=
      one_le_norm_of_mem_rectLattice (v 0).2 (hv.ne_zero 0)
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ‖(v 0 : ℝ × ℝ)‖ₑ := ofReal_le_enorm h1
      _ ≤ r := hr 0

/-- `λ_2(ℤ × 2ℤ) = 2` in `ℝ × ℝ` with the sup norm: `(1, 0)` and `(0, 2)` are independent of
norm `≤ 2`, and every independent pair has a vector with second coordinate `≠ 0`. -/
theorem successiveMinimum_two_rectLattice : successiveMinimum rectLattice 2 = 2 := by
  unfold successiveMinimum
  apply le_antisymm
  · refine sInf_le ⟨by norm_num,
      ![⟨(1, 0), Submodule.subset_span (Set.mem_insert _ _)⟩,
        ⟨(0, 2), Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩],
      ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_two] at hg
      exact Fin.forall_fin_two.mpr ⟨by simpa using congrArg Prod.fst hg,
        by simpa using congrArg Prod.snd hg⟩
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        exact (enorm_le_ofReal (c := 2) (by norm_num)).trans_eq (by norm_num)
  · refine le_sInf ?_
    rintro r ⟨-, v, hv, hr⟩
    obtain ⟨k, hk⟩ := exists_two_le_norm_of_linearIndependent v hv
    calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      _ ≤ ‖(v k : ℝ × ℝ)‖ₑ := ofReal_le_enorm hk
      _ ≤ r := hr k

end NumberTheory.GeometryOfNumbers.SuccessiveMinima.Sanity
