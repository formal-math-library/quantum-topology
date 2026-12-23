import Canon.Lemmas.VonNeumann.SelfAdjointDensity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Kaplansky's density theorem

Let `ρ` be a representation of a unital C*-algebra `B`. A self-adjoint operator of the bicommutant
of the image is approximated on finitely many vectors by the images of self-adjoint elements of
`B`, and these may be taken in the unit ball of `B` if the operator has norm at most one.

The self-adjoint approximants are those of `Bicommutant.exists_isSelfAdjoint_forall_norm_apply_sub_lt`;
they are made bounded by the function `t ↦ 2 t / (1 + t ^ 2)`, which is strongly continuous.

## Main results

* `StarAlgHom.exists_isSelfAdjoint_forall_norm_apply_sub_lt`: strong density of the self-adjoint
  elements.
* `StarAlgHom.exists_isSelfAdjoint_norm_le_one_forall_norm_apply_sub_lt`: Kaplansky's density
  theorem.
-/

open scoped InnerProductSpace

namespace StarAlgHom

variable {B : Type*} [CStarAlgebra B] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K))

/-- The self-adjoint elements are strongly dense in the self-adjoint operators of the bicommutant
of the image. -/
theorem exists_isSelfAdjoint_forall_norm_apply_sub_lt {x : K →L[ℂ] K}
    (hxB : x ∈ Set.centralizer (Set.centralizer (ρ.range : Set (K →L[ℂ] K))))
    (hx : IsSelfAdjoint x) {ι : Type*} [Fintype ι] (v : ι → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : B, IsSelfAdjoint b ∧ ∀ i, ‖ρ b (v i) - x (v i)‖ < ε := by
  obtain ⟨_, ⟨b, rfl⟩, hb, hlt⟩ :=
    Bicommutant.exists_isSelfAdjoint_forall_norm_apply_sub_lt ρ.range hxB hx v hε
  refine ⟨(2⁻¹ : ℂ) • (b + star b), IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
    (.add_star_self b), fun i => ?_⟩
  rw [map_smul, map_add, map_star, show star (ρ b) = ρ b from hb.star_eq, ← two_smul ℂ (ρ b),
    inv_smul_smul₀ two_ne_zero, norm_sub_rev]
  exact hlt i

/-- **Kaplansky's density theorem**: a self-adjoint contraction of the bicommutant of the image is
strongly approximated by images of self-adjoint elements of the unit ball. -/
theorem exists_isSelfAdjoint_norm_le_one_forall_norm_apply_sub_lt {x : K →L[ℂ] K}
    (hxB : x ∈ Set.centralizer (Set.centralizer (ρ.range : Set (K →L[ℂ] K))))
    (hx : IsSelfAdjoint x) (hx1 : ‖x‖ ≤ 1) {ι : Type*} [Fintype ι] (v : ι → K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : B, IsSelfAdjoint b ∧ ‖b‖ ≤ 1 ∧ ∀ i, ‖ρ b (v i) - x (v i)‖ < ε := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · refine ⟨0, .zero B, by simp, fun i => ?_⟩
    rw [Subsingleton.elim (ρ 0 (v i) - x (v i)) 0, norm_zero]
    exact hε
  let f : ℝ → ℝ := fun t => 2 * t / (1 + t ^ 2)
  let g : ℝ → ℝ := fun t => t / (1 + √(1 - t ^ 2))
  let k : ℝ → ℝ := fun t => 1 / (1 + g t ^ 2)
  have hfc : Continuous f := by fun_prop (disch := intro; positivity)
  have hgc : Continuous g := by fun_prop (disch := intro; positivity)
  have hkc : Continuous k := by fun_prop (disch := intro; positivity)
  have hf1 : ∀ t, |f t| ≤ 1 := by
    intro t
    rw [abs_div, abs_of_pos (show 0 < 1 + t ^ 2 by positivity), div_le_one (by positivity), abs_mul,
      abs_two, ← sq_abs t]
    nlinarith [sq_nonneg (|t| - 1)]
  have hfg : ∀ t ∈ spectrum ℝ x, f (g t) = t := by
    intro t ht
    have ht1 : |t| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (spectrum.norm_le_norm_of_mem ht).trans hx1
    have hsq : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_abs t, abs_nonneg t])
    have hpos : 0 < 1 + √(1 - t ^ 2) := by positivity
    simp only [f, g]
    field_simp
    linear_combination (-t) * hsq
  set z := cfc g x with hz
  set r := cfc k x with hr
  have hzB : z ∈ Set.centralizer (Set.centralizer (ρ.range : Set (K →L[ℂ] K))) := fun y hy =>
    ((show Commute x y from (hxB y hy).symm).cfc_real g).symm.eq
  let w : ι → K := fun i => r (v i)
  obtain ⟨y, hy, hyv⟩ := ρ.exists_isSelfAdjoint_forall_norm_apply_sub_lt hzB (cfc_predicate _ _)
    (Sum.elim w fun i => z (w i)) (show 0 < ε / 8 by positivity)
  refine ⟨cfc f y, cfc_predicate _ _, norm_cfc_le zero_le_one fun t _ => hf1 t, fun i => ?_⟩
  set Y := ρ y with hY
  set F := ρ (cfc f y) with hF
  have hF1 : ‖F‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le ρ _).trans
    (norm_cfc_le zero_le_one fun t _ => hf1 t)
  have hFY : ‖F * Y‖ ≤ 2 := by
    have : F * Y = ρ (cfc (fun t => f t * t) y) := by
      rw [cfc_mul f (fun t => t) y hfc.continuousOn, cfc_id' ℝ y, map_mul]
    rw [this]
    refine (NonUnitalStarAlgHom.norm_apply_le ρ _).trans (norm_cfc_le (by norm_num) fun t _ => ?_)
    rw [Real.norm_eq_abs, show f t * t = 2 * (t ^ 2 / (1 + t ^ 2)) by simp only [f]; ring, abs_mul,
      abs_two, abs_of_nonneg (by positivity)]
    have : t ^ 2 / (1 + t ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  have hFeq : F + F * Y * Y = (2 : ℂ) • Y := by
    have h : cfc (fun t : ℝ => f t + f t * t * t) y = cfc (fun t : ℝ => 2 * t) y := by
      refine cfc_congr fun t _ => ?_
      simp only [f]
      field_simp
    rw [cfc_add y f (fun t => f t * t * t) hfc.continuousOn (hfc.mul continuous_id |>.mul
      continuous_id).continuousOn, cfc_mul (fun t => f t * t) (fun t => t) y
      (hfc.mul continuous_id).continuousOn, cfc_mul f (fun t => t) y hfc.continuousOn,
      cfc_id' ℝ y, cfc_const_mul_id (2 : ℝ) y] at h
    rw [hF, hY, ← map_mul, ← map_mul, ← map_add, h, ← map_smul, ← Complex.coe_smul]
    norm_num
  have hrv : w i + z (z (w i)) = v i ∧ (2 : ℂ) • z (w i) = x (v i) := by
    have h1 : cfc (fun t => k t + g t * (g t * k t)) x = 1 := by
      refine (cfc_congr fun t _ => ?_).trans (cfc_const_one ℝ x)
      simp only [k]
      field_simp
    have h2 : cfc (fun t => 2 * (g t * k t)) x = x := by
      refine (cfc_congr fun t ht => ?_).trans (cfc_id' ℝ x)
      rw [show 2 * (g t * k t) = f (g t) by simp only [k, f]; ring, hfg t ht]
    rw [cfc_add x k (fun t => g t * (g t * k t)) hkc.continuousOn
      (hgc.mul (hgc.mul hkc)).continuousOn, cfc_mul g (fun t => g t * k t) x hgc.continuousOn
      (hgc.mul hkc).continuousOn, cfc_mul g k x hgc.continuousOn hkc.continuousOn] at h1
    rw [cfc_const_mul 2 (fun t => g t * k t) x (hgc.mul hkc).continuousOn,
      cfc_mul g k x hgc.continuousOn hkc.continuousOn] at h2
    refine ⟨by simpa using DFunLike.congr_fun h1 (v i), ?_⟩
    have h3 := DFunLike.congr_fun h2 (v i)
    simpa [← Complex.coe_smul] using h3
  have hid : F (v i) - x (v i) = (2 : ℂ) • (Y (w i) - z (w i)) -
      F (Y (z (w i)) - z (z (w i))) - (F * Y) (Y (w i) - z (w i)) := by
    have h := DFunLike.congr_fun hFeq (w i)
    simp only [add_apply, mul_apply_eq_comp, smul_apply] at h
    rw [← hrv.2, ← hrv.1]
    simp only [map_sub, map_add, smul_sub, mul_apply_eq_comp]
    rw [← h]
    abel
  rw [hid]
  have h1 := (hyv (.inl i))
  have h2 := (hyv (.inr i))
  simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
  calc _ ≤ ‖(2 : ℂ) • (Y (w i) - z (w i))‖ + ‖F (Y (z (w i)) - z (z (w i)))‖ +
        ‖(F * Y) (Y (w i) - z (w i))‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 2 * (ε / 8) + 1 * (ε / 8) + 2 * (ε / 8) := by
      refine add_le_add (add_le_add ?_ ?_) ?_
      · rw [norm_smul, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left h1.le zero_le_two
      · exact (F.le_opNorm _).trans (mul_le_mul hF1 h2.le (norm_nonneg _) zero_le_one)
      · exact ((F * Y).le_opNorm _).trans (mul_le_mul hFY h1.le (norm_nonneg _) zero_le_two)
    _ < ε := by linarith

end StarAlgHom
