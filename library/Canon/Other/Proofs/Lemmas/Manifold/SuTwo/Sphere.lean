import Canon.Other.Proofs.Lemmas.Manifold.SuTwo.Killing
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# `SU(2)` is the three-sphere and `su(2)` is simple

The first column identifies `SU(2)` with the unit sphere of `ℂ² = ℝ⁴`, so it is simply connected.
Two brackets with a coordinate vector take the other coordinates out of a member of an ideal of
`su(2)`, so a non-zero ideal holds a coordinate vector and with it everything.
-/

noncomputable section

open Matrix Complex Metric
open scoped Matrix

namespace Canon

attribute [local instance] LieRing.ofAssociativeRing

/-- A special unitary matrix of size two is determined by its first column. -/
theorem specialUnitary_two_entries {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) :
    A 1 1 = star (A 0 0) ∧ A 0 1 = -star (A 1 0) ∧
      (A 0 0).re ^ 2 + (A 0 0).im ^ 2 + (A 1 0).re ^ 2 + (A 1 0).im ^ 2 = 1 := by
  obtain ⟨hU, hd⟩ := mem_specialUnitaryGroup_iff.1 hA
  rw [mem_unitaryGroup_iff'] at hU
  rw [det_fin_two] at hd
  have h00 := congrFun₂ hU 0 0
  have h01 := congrFun₂ hU 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply] at h00 h01
  simp only [Complex.star_def]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -(A 1 1) * h00 + (starRingEnd ℂ (A 0 0)) * hd + (A 1 0) * h01
  · linear_combination -(A 0 1) * h00 - (starRingEnd ℂ (A 1 0)) * hd + (A 0 0) * h01
  · have := congrArg Complex.re h00
    simp at this
    linarith [sq (A 0 0).re, sq (A 0 0).im, sq (A 1 0).re, sq (A 1 0).im]

/-- The special unitary matrix of a unit vector of `ℝ⁴`. -/
def suTwoOfVector (v : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v 0 : ℂ) + v 1 * I, -(v 2 : ℂ) + v 3 * I; (v 2 : ℂ) + v 3 * I, (v 0 : ℂ) - v 1 * I]

theorem sum_sq_eq_one {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at hv
  simpa using hv

theorem suTwoOfVector_mem {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    suTwoOfVector v ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h := sum_sq_eq_one hv
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [suTwoOfVector, Matrix.mul_apply, Fin.sum_univ_two, star_apply, Complex.ext_iff] <;>
      (try constructor) <;> nlinarith
  · simp [suTwoOfVector, det_fin_two, Complex.ext_iff]
    constructor <;> nlinarith

/-- The first column identifies `SU(2)` with the three-sphere. -/
def suTwoHomeomorphSphere :
    specialUnitaryGroup (Fin 2) ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun A := ⟨!₂[(A.1 0 0).re, (A.1 0 0).im, (A.1 1 0).re, (A.1 1 0).im], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simpa using (specialUnitary_two_entries A.2).2.2⟩
  invFun v := ⟨suTwoOfVector v.1, suTwoOfVector_mem v.2⟩
  left_inv A := Subtype.ext <| by
    obtain ⟨h1, h2, -⟩ := specialUnitary_two_entries A.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [suTwoOfVector, h1, h2, Complex.ext_iff]
  right_inv v := Subtype.ext <| PiLp.ext fun i ↦ by
    fin_cases i <;> simp [suTwoOfVector]
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    exacts [Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0),
      Complex.continuous_im.comp (continuous_subtype_val.matrix_elem 0 0),
      Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 1 0),
      Complex.continuous_im.comp (continuous_subtype_val.matrix_elem 1 0)]
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    fin_cases i <;> fin_cases j <;> simp [suTwoOfVector] <;> fun_prop

/-- `SU(2)` is simply connected. -/
theorem simplyConnectedSpace_suTwo : SimplyConnectedSpace (specialUnitaryGroup (Fin 2) ℂ) :=
  have := simplyConnectedSpace_sphere (E := EuclideanSpace ℝ (Fin 4)) (by simp)
  suTwoHomeomorphSphere.toHomotopyEquiv.simplyConnectedSpace

/-- The bracket of `su(2)` in coordinates is a cross product. -/
theorem lie_suCoordinates (a b : Fin 3 → ℝ) :
    ⁅suCoordinates a, suCoordinates b⁆ = suCoordinates ![2 * (a 2 * b 1 - a 1 * b 2),
      2 * (a 0 * b 2 - a 2 * b 0), 2 * (a 1 * b 0 - a 0 * b 1)] := Subtype.ext <| by
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, suCoordinates_coe, suCoordinates_coe,
    suCoordinates_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suElement, Complex.ext_iff] <;>
    (try constructor) <;> ring

/-- `su(2)` is simple. -/
theorem isSimple_skewTraceless_two : LieAlgebra.IsSimple ℝ (skewTraceless 2) := by
  refine { eq_bot_or_eq_top := fun J ↦ ?_, non_abelian := fun h ↦ ?_ }
  swap
  · have h01 := h.trivial (suCoordinates ![1, 0, 0]) (suCoordinates ![0, 1, 0])
    rw [lie_suCoordinates, LinearEquiv.map_eq_zero_iff] at h01
    simpa using congrFun h01 2
  by_contra hJ
  rw [not_or] at hJ
  have bracket : ∀ {a : Fin 3 → ℝ} (b c : Fin 3 → ℝ), suCoordinates a ∈ J →
      ![2 * (a 2 * b 1 - a 1 * b 2), 2 * (a 0 * b 2 - a 2 * b 0),
        2 * (a 1 * b 0 - a 0 * b 1)] = c → suCoordinates c ∈ J := fun b c ha e ↦ by
    rw [← e, ← lie_suCoordinates, ← lie_skew]
    exact neg_mem (J.lie_mem ha)
  have hne : ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ suCoordinates x ∈ J := by
    by_contra hno
    refine hJ.1 ((LieSubmodule.eq_bot_iff _).2 fun y hy ↦ ?_)
    by_contra hy0
    obtain ⟨x, rfl⟩ := suCoordinates.surjective y
    exact hno ⟨x, fun h ↦ hy0 (by simp [h]), hy⟩
  obtain ⟨x, hx0, hx⟩ := hne
  -- two brackets with a coordinate vector isolate a coordinate
  have single : ∀ j, suCoordinates (Pi.single j (x j)) ∈ J := fun j ↦ by
    have h1 := bracket (Pi.single j 1) _ hx rfl
    have h2 := bracket (Pi.single j 1) _ h1 rfl
    have h := J.add_mem (J.smul_mem (1 / 4 : ℝ) h2) hx
    rw [← map_smul, ← map_add] at h
    refine (congrArg suCoordinates ?_ : _ = _) ▸ h
    funext i
    fin_cases j <;> fin_cases i <;> simp [Pi.single_apply] <;> ring
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h
    exact hx0 (funext fun j ↦ by simpa using not_exists.1 h j)
  have hej : suCoordinates (Pi.single j 1) ∈ J := by
    have := J.smul_mem (x j)⁻¹ (single j)
    rwa [← map_smul, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hj] at this
  have all : ∀ k, suCoordinates (Pi.single k 1) ∈ J := fun k ↦ by
    fin_cases j <;> fin_cases k <;> first
      | exact hej
      | (refine bracket ![0, 0, 1 / 2] _ hej ?_; funext i; fin_cases i <;> simp <;> norm_num; done)
      | (refine bracket ![0, 0, -1 / 2] _ hej ?_; funext i; fin_cases i <;> simp <;> norm_num; done)
      | (refine bracket ![0, 1 / 2, 0] _ hej ?_; funext i; fin_cases i <;> simp <;> norm_num; done)
      | (refine bracket ![0, -1 / 2, 0] _ hej ?_; funext i; fin_cases i <;> simp <;> norm_num; done)
      | (refine bracket ![1 / 2, 0, 0] _ hej ?_; funext i; fin_cases i <;> simp <;> norm_num; done)
      | (refine bracket ![-1 / 2, 0, 0] _ hej ?_; funext i; fin_cases i <;> simp <;> norm_num; done)
  refine hJ.2 (eq_top_iff.2 fun y _ ↦ ?_)
  obtain ⟨a, rfl⟩ := suCoordinates.surjective y
  rw [pi_eq_sum_univ' a, map_sum]
  refine sum_mem fun k _ ↦ ?_
  rw [map_smul]
  exact J.smul_mem _ (all k)

end Canon

end
