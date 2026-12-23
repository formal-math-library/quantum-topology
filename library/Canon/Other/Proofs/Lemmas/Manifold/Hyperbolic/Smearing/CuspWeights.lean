import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspCover
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Weights on the cusps of a cusp cover

Over a lattice a product of two smooth bumps in the coordinates of a basis has translates summing
to one. A compact set has, under all elements of the group, bounded heights in every cusp, so a
weight supported between two heights and in bounded coordinates meets few translates of it.

## Main results

* `Canon.CuspCover.exists_forall_height_le`
* `Canon.CuspCover.finite_box_meets`
-/

noncomputable section

open Set Topology Filter
open scoped MatrixGroups ContDiff

namespace Canon

open UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {ι : Type*}

namespace CuspCover

variable (C : CuspCover Γ ι)

/-- The basis of translations of a cusp. -/
def basis (i : ι) : Module.Basis (Fin 2) ℝ ℂ :=
  basisOfLinearIndependentOfCardEqFinrank (C.linearIndependent i)
    (by simp [Complex.finrank_real_complex])

/-- The basis consists of the two translations. -/
theorem coe_basis (i : ι) : ⇑(C.basis i) = ![C.first i, C.second i] :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- The coordinates of a lattice vector added to a point. -/
theorem repr_add_lattice (i : ι) (z : ℂ) (m n : ℤ) :
    (C.basis i).repr (z + (m * C.first i + n * C.second i)) 0 = (C.basis i).repr z 0 + m ∧
      (C.basis i).repr (z + (m * C.first i + n * C.second i)) 1 = (C.basis i).repr z 1 + n := by
  have h : (m : ℂ) * C.first i + n * C.second i =
      (m : ℝ) • C.basis i 0 + (n : ℝ) • C.basis i 1 := by
    simp [coe_basis, Complex.real_smul]
  rw [h, map_add, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp

/-- A smooth bump whose integer translates sum to one. -/
def unitBump (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

/-- The bump is not negative. -/
theorem unitBump_nonneg (t : ℝ) : 0 ≤ unitBump t :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

/-- The bump vanishes outside `(-1, 1)`. -/
theorem unitBump_eq_zero {t : ℝ} (h : t ∉ Ioo (-1 : ℝ) 1) : unitBump t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [unitBump, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [unitBump, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h, sub_self]

/-- The bump is positive on `[0, 1)`. -/
theorem unitBump_pos {t : ℝ} (h : t ∈ Ico (0 : ℝ) 1) : 0 < unitBump t := by
  rw [unitBump, Real.smoothTransition.one_of_one_le (by linarith [h.1])]
  exact sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one h.2)

/-- The weight of a cusp: a step in the height times bumps in the coordinates. -/
def cuspWeight (i : ι) (h₁ h₂ : ℝ) (p : UpperHalfSpace3) : ℝ :=
  Real.smoothTransition ((((C.frame i)⁻¹ • p).height - h₁) / (h₂ - h₁)) *
    (unitBump ((C.basis i).repr ((C.frame i)⁻¹ • p).base 0) *
      unitBump ((C.basis i).repr ((C.frame i)⁻¹ • p).base 1))

/-- The weight is not negative. -/
theorem cuspWeight_nonneg (i : ι) (h₁ h₂ : ℝ) (p : UpperHalfSpace3) :
    0 ≤ C.cuspWeight i h₁ h₂ p :=
  mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg (unitBump_nonneg _) (unitBump_nonneg _))

/-- Where the weight does not vanish the point is high and its coordinates are bounded. -/
theorem of_cuspWeight_ne_zero {i : ι} {h₁ h₂ : ℝ} (h12 : h₁ < h₂) {p : UpperHalfSpace3}
    (hp : C.cuspWeight i h₁ h₂ p ≠ 0) : h₁ < ((C.frame i)⁻¹ • p).height ∧
      ∀ k, (C.basis i).repr ((C.frame i)⁻¹ • p).base k ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h0, h1, h2⟩ := (mul_ne_zero_iff.1 hp).imp id mul_ne_zero_iff.1
  refine ⟨?_, fun k => ?_⟩
  · by_contra hcon
    exact h0 (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hcon]) (by linarith)))
  · fin_cases k
    · exact Ioo_subset_Icc_self (not_not.1 fun h => h1 (unitBump_eq_zero h))
    · exact Ioo_subset_Icc_self (not_not.1 fun h => h2 (unitBump_eq_zero h))

/-- The element that keeps a cusp keeps its heights. -/
theorem height_eq_of_eq_translation {i : ι} {γ : Γ} {m n : ℤ}
    (hγ : γ.1 = frameTranslation (C.frame i) (m * C.first i + n * C.second i))
    (p : UpperHalfSpace3) :
    ((C.frame i)⁻¹ • γ • p).height = ((C.frame i)⁻¹ • p).height := by
  change ((C.frame i)⁻¹ • γ.1 p).height = _
  rw [hγ, inv_smul_frameTranslation, translationMatrix_smul_height]

/-- Translates of a compact set have bounded heights in the cusps. -/
theorem exists_forall_height_le [Finite ι] {K : Set UpperHalfSpace3} (hK : IsCompact K) :
    ∃ T : ℝ, ∀ (i : ι) (γ : Γ), ∀ p ∈ K, ((C.frame i)⁻¹ • γ • p).height ≤ T := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (default : UpperHalfSpace3)
  set q : UpperHalfSpace3 := default
  have hdist : ∀ (i : ι) (γ : Γ), ∀ p ∈ K,
      dist ((C.frame i)⁻¹ • γ • q) ((C.frame i)⁻¹ • γ • p) ≤ R := fun i γ p hp => by
    rw [dist_smul]
    change dist (γ.1 q) (γ.1 p) ≤ R
    rw [γ.1.dist_eq, dist_comm]
    exact hR hp
  -- above a threshold all translates of the base point have one height
  have hone : ∀ i, ∃ t : ℝ, ∀ γ : Γ, ((C.frame i)⁻¹ • γ • q).height ≤ t := by
    intro i
    by_cases hex : ∃ γ : Γ, C.height i < ((C.frame i)⁻¹ • γ • q).height
    · obtain ⟨γ₀, hγ₀⟩ := hex
      refine ⟨((C.frame i)⁻¹ • γ₀ • q).height, fun γ => ?_⟩
      rcases le_or_gt ((C.frame i)⁻¹ • γ • q).height (C.height i) with h | h
      · exact h.trans hγ₀.le
      · obtain ⟨-, m, n, hmn⟩ := C.eq_of_mem i i (γ * γ₀⁻¹) (γ₀ • q) hγ₀ (by
          rwa [mul_smul, inv_smul_smul])
        have := C.height_eq_of_eq_translation hmn (γ₀ • q)
        rw [mul_smul, inv_smul_smul] at this
        exact this.le
    · simp only [not_exists, not_lt] at hex
      exact ⟨C.height i, hex⟩
  choose t ht using hone
  refine ⟨∑ i, Real.exp R * |t i|, fun i γ p hp => ?_⟩
  refine (height_le_exp_dist ((C.frame i)⁻¹ • γ • q) _).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => Real.exp R * |t i|)
    (fun j _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (Finset.mem_univ i))
  exact mul_le_mul (Real.exp_le_exp.2 (hdist i γ p hp)) ((ht i γ).trans (le_abs_self _))
    ((C.frame i)⁻¹ • γ • q).height_pos.le (Real.exp_pos _).le

/-- Few elements carry a compact set into a box of a cusp above a height. -/
theorem finite_box_meets [Finite ι] [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] (i : ι) {h₁ : ℝ}
    (hh : 0 < h₁) {K : Set UpperHalfSpace3} (hK : IsCompact K) :
    {γ : Γ | ∃ p ∈ K, h₁ ≤ ((C.frame i)⁻¹ • γ • p).height ∧
      ∀ k, (C.basis i).repr ((C.frame i)⁻¹ • γ • p).base k ∈ Icc (-1 : ℝ) 1}.Finite := by
  obtain ⟨T, hT⟩ := C.exists_forall_height_le hK
  set L : Set UpperHalfSpace3 := (fun p => C.frame i • p) ''
    ((fun x : (ℝ × ℝ) × Icc h₁ (max h₁ T) =>
      (⟨x.1.1 * C.first i + x.1.2 * C.second i, x.2, hh.trans_le x.2.2.1⟩ : UpperHalfSpace3)) ''
        ((Icc (-1) 1 ×ˢ Icc (-1) 1) ×ˢ univ))
  have hL : IsCompact L := (((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ).image
    (continuous_mk (by fun_prop) (by fun_prop) _)).image (continuous_const_smul _)
  refine (finite_disjoint_inter_image (Γ := Γ) hK hL).subset ?_
  rintro γ ⟨p, hp, h1, hc⟩
  refine ⟨γ • p, ⟨p, hp, rfl⟩, (C.frame i)⁻¹ • γ • p, ⟨((_, _), ⟨_, h1,
    le_max_of_le_right (hT i γ p hp)⟩), ⟨⟨hc 0, hc 1⟩, trivial⟩, ?_⟩, smul_inv_smul _ _⟩
  ext1
  · conv_rhs => rw [← (C.basis i).sum_repr ((C.frame i)⁻¹ • γ • p).base]
    simp [Fin.sum_univ_two, coe_basis, Complex.real_smul]
  · rfl

/-- Some translate by the lattice has positive bumps. -/
theorem exists_translation_cuspWeight_pos (i : ι) {h₁ h₂ : ℝ} (h12 : h₁ < h₂)
    {p : UpperHalfSpace3} (hp : h₁ < ((C.frame i)⁻¹ • p).height) :
    ∃ γ : Γ, 0 < C.cuspWeight i h₁ h₂ (γ • p) := by
  set z := ((C.frame i)⁻¹ • p).base
  set m : ℤ := -⌊(C.basis i).repr z 0⌋
  set n : ℤ := -⌊(C.basis i).repr z 1⌋
  refine ⟨C.translation i m n, ?_⟩
  have e : (C.frame i)⁻¹ • C.translation i m n • p =
      translationMatrix (m * C.first i + n * C.second i) • (C.frame i)⁻¹ • p :=
    inv_smul_frameTranslation _ _ p
  obtain ⟨e0, e1⟩ := C.repr_add_lattice i z m n
  have hfrac : ∀ r : ℝ, r + ((-⌊r⌋ : ℤ) : ℝ) ∈ Ico (0 : ℝ) 1 := fun r =>
    ⟨by push_cast; linarith [Int.floor_le r], by push_cast; linarith [Int.lt_floor_add_one r]⟩
  rw [cuspWeight, e, translationMatrix_smul_base, translationMatrix_smul_height]
  refine mul_pos (Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith)))
    (mul_pos ?_ ?_)
  · rw [e0]; exact unitBump_pos (hfrac _)
  · rw [e1]; exact unitBump_pos (hfrac _)

end CuspCover

end Canon

end
