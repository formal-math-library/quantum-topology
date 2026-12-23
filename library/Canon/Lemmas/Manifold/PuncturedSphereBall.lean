/-
A sphere with holes is a ball with one hole fewer.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A sphere with holes is a ball with one hole fewer

Remove from the unit sphere of a real inner product space of dimension `m + 1` the open balls of
a common radius `r` about finitely many of its points, no two of these balls touching.  The
stereographic projection from one of the points, scaled, carries the rim about that point to the
unit sphere of `ℝᵐ` and the rims about the others to round spheres.  So what is left is
homeomorphic to the closed unit ball of `ℝᵐ` minus finitely many open balls, whose closures are
disjoint and lie in the interior.

## Main results

* `PuncturedSphereBall.exists_homeomorph_closedBall_diff`: the homeomorphism.
-/

open Set Metric Module
open scoped RealInnerProductSpace

noncomputable section

namespace PuncturedSphereBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- The point of the unit sphere that stereographic projection from `v`, scaled by `s`, sends to
`y`. -/
def unproject (J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E) (v : E) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : E :=
  (s ^ 2 * ‖y‖ ^ 2 + 1)⁻¹ • ((2 * s) • J y + (s ^ 2 * ‖y‖ ^ 2 - 1) • v)

variable (J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E) {v : E} (hv : ‖v‖ = 1)
  (hJ : ∀ y, ⟪v, J y⟫ = 0) {s : ℝ}

theorem continuous_unproject : Continuous (unproject J v s) := by
  have hd : ∀ y : EuclideanSpace ℝ (Fin m), s ^ 2 * ‖y‖ ^ 2 + 1 ≠ 0 := fun y => by positivity
  unfold unproject
  exact ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const).inv₀ hd |>.smul
    ((J.continuous.const_smul _).add
      (((continuous_const.mul (continuous_norm.pow 2)).sub continuous_const).smul continuous_const))

include hv hJ in
theorem inner_pole_unproject (y : EuclideanSpace ℝ (Fin m)) :
    ⟪v, unproject J v s y⟫ = (s ^ 2 * ‖y‖ ^ 2 - 1) / (s ^ 2 * ‖y‖ ^ 2 + 1) := by
  simp [unproject, inner_smul_right, inner_add_right, hJ, hv, div_eq_inv_mul]

include hv hJ in
theorem norm_unproject (y : EuclideanSpace ℝ (Fin m)) : ‖unproject J v s y‖ = 1 := by
  have hd : 0 < s ^ 2 * ‖y‖ ^ 2 + 1 := by positivity
  have h : ‖unproject J v s y‖ ^ 2 = 1 := by
    have h1 : ‖(2 * s) • J y + (s ^ 2 * ‖y‖ ^ 2 - 1) • v‖ ^ 2 =
        (s ^ 2 * ‖y‖ ^ 2 + 1) ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, real_inner_comm, hJ, norm_smul,
        norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        J.norm_map, hv]
      ring
    rw [unproject, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h1]
    field_simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

include hv hJ in
theorem unproject_injective (hs : s ≠ 0) : Function.Injective (unproject J v s) := by
  intro y z h
  have hy : 0 < s ^ 2 * ‖y‖ ^ 2 + 1 := by positivity
  have hz : 0 < s ^ 2 * ‖z‖ ^ 2 + 1 := by positivity
  have ht := inner_pole_unproject (s := s) J hv hJ y
  rw [h, inner_pole_unproject J hv hJ z, div_eq_div_iff hz.ne' hy.ne'] at ht
  have hq : s ^ 2 * ‖y‖ ^ 2 = s ^ 2 * ‖z‖ ^ 2 := by linarith
  unfold unproject at h
  rw [hq] at h
  have h' := smul_right_injective E (inv_ne_zero hz.ne') h
  exact J.injective (smul_right_injective E (mul_ne_zero two_ne_zero hs) (add_right_cancel h'))

include hv hJ in
/-- The height of an unprojected point over the plane `⟪c, ·⟫ = κ`, which cuts a hole, in terms of
the distance to the centre of the image of the hole. -/
theorem sub_inner_unproject {c : E} {κ : ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hc : c = (⟪v, c⟫ • v) + J p) (hs : 0 < s) (hκ : ⟪v, c⟫ < κ) (hc1 : ‖c‖ = 1)
    (hκ1 : κ ^ 2 ≤ 1) (y : EuclideanSpace ℝ (Fin m)) :
    (κ - ⟪c, unproject J v s y⟫) * ((s ^ 2 * ‖y‖ ^ 2 + 1) * (κ - ⟪v, c⟫)) =
      (s * (κ - ⟪v, c⟫)) ^ 2 * (‖y - (s * (κ - ⟪v, c⟫))⁻¹ • p‖ ^ 2 -
        (Real.sqrt (1 - κ ^ 2) / (s * (κ - ⟪v, c⟫))) ^ 2) := by
  have hd : 0 < s ^ 2 * ‖y‖ ^ 2 + 1 := by positivity
  set a := ⟪v, c⟫ with ha
  have hk : 0 < κ - a := sub_pos.2 hκ
  have hp : ‖p‖ ^ 2 = 1 - a ^ 2 := by
    have h1 : ‖c‖ ^ 2 = a ^ 2 + ‖p‖ ^ 2 := by
      conv_lhs => rw [hc]
      rw [norm_add_sq_real, inner_smul_left, hJ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        J.norm_map, hv]
      simp
    rw [hc1] at h1
    linarith
  have hin : ⟪c, unproject J v s y⟫ = (s ^ 2 * ‖y‖ ^ 2 + 1)⁻¹ *
      (2 * s * ⟪p, y⟫ + (s ^ 2 * ‖y‖ ^ 2 - 1) * a) := by
    conv_lhs => rw [hc]
    simp [unproject, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hv, hJ, real_inner_comm v, J.inner_map_map, mul_add]
  have hkp : ‖(s * (κ - a))⁻¹ • p‖ ^ 2 = ((s * (κ - a))⁻¹) ^ 2 * (1 - a ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hp]
  rw [hin, norm_sub_sq_real, inner_smul_right, hkp,
    div_pow, Real.sq_sqrt (by linarith), real_inner_comm y p]
  field_simp
  ring

theorem sq_norm_sub_eq {x c : E} (hx : ‖x‖ = 1) (hc : ‖c‖ = 1) :
    ‖x - c‖ ^ 2 = 2 - 2 * ⟪c, x⟫ := by
  rw [norm_sub_sq_real, hx, hc, real_inner_comm]
  ring

theorem le_norm_sub_iff {x c : E} (hx : ‖x‖ = 1) (hc : ‖c‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ ‖x - c‖ ↔ ⟪c, x⟫ ≤ 1 - r ^ 2 / 2 := by
  rw [← sq_le_sq₀ hr (norm_nonneg _), sq_norm_sub_eq hx hc]
  constructor <;> intro h <;> linarith

/-- **A sphere with holes is a ball with one hole fewer.** Outside the open balls of radius `r`
about `v` and about the `c i`, points of the unit sphere no two of which are within `2 r` of
each other, the sphere is homeomorphic to the closed unit ball of `ℝᵐ` minus open balls, one
for each `c i`, whose closures are disjoint and lie in the interior. -/
theorem exists_homeomorph_closedBall_diff [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = m + 1) {ι : Type*} {v : E} (hv : ‖v‖ = 1) (c : ι → E)
    (hc : ∀ i, ‖c i‖ = 1) {r : ℝ} (hr : 0 < r) (hr2 : r < 2)
    (hvc : ∀ i, 2 * r < ‖v - c i‖) (hcc : Pairwise fun i j => 2 * r < ‖c i - c j‖) :
    ∃ (p : ι → EuclideanSpace ℝ (Fin m)) (ρ : ι → ℝ), (∀ i, 0 < ρ i) ∧
      (∀ i, closedBall (p i) (ρ i) ⊆ ball 0 1) ∧
      (Pairwise fun i j => Disjoint (closedBall (p i) (ρ i)) (closedBall (p j) (ρ j))) ∧
      Nonempty ({x : E | ‖x‖ = 1 ∧ r ≤ ‖x - v‖ ∧ ∀ i, r ≤ ‖x - c i‖} ≃ₜ
        ↥(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 \ ⋃ i, ball (p i) (ρ i))) := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have : Fact (finrank ℝ E = m + 1) := ⟨hE⟩
  set B := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m hv0).repr with hB
  let J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E :=
    (ℝ ∙ v)ᗮ.subtypeₗᵢ.comp B.symm.toLinearIsometry
  have hJ : ∀ y, ⟪v, J y⟫ = 0 := fun y =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (B.symm y).2
  have hsplit : ∀ x : E, ∃ p, x = ⟪v, x⟫ • v + J p := fun x => by
    have hmem : x - ⟪v, x⟫ • v ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hv]
      ring
    exact ⟨B ⟨_, hmem⟩, by simp [J]⟩
  choose q hq using fun i => hsplit (c i)
  set κ := 1 - r ^ 2 / 2 with hκ
  have hκ1 : κ ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt]
    constructor <;> nlinarith
  set s := Real.sqrt (4 / r ^ 2 - 1) with hs_def
  have hs2 : 0 < 4 / r ^ 2 - 1 := by
    rw [sub_pos, one_lt_div (by positivity)]
    nlinarith
  have hs : 0 < s := Real.sqrt_pos.2 hs2
  have hsq : s ^ 2 = 4 / r ^ 2 - 1 := Real.sq_sqrt hs2.le
  have hlt : ∀ i, ⟪v, c i⟫ < κ := fun i => by
    by_contra h
    have h2 := sq_norm_sub_eq hv (hc i)
    have h3 := hvc i
    have h4 : r ^ 2 < ‖v - c i‖ ^ 2 := by nlinarith
    rw [h2, real_inner_comm] at h4
    exact h (by linarith)
  set σ := unproject J v s with hσ
  have hnorm : ∀ y, ‖σ y‖ = 1 := norm_unproject J hv hJ
  let p : ι → EuclideanSpace ℝ (Fin m) := fun i => (s * (κ - ⟪v, c i⟫))⁻¹ • q i
  let ρ : ι → ℝ := fun i => Real.sqrt (1 - κ ^ 2) / (s * (κ - ⟪v, c i⟫))
  have hρ : ∀ i, 0 < ρ i := fun i =>
    div_pos (Real.sqrt_pos.2 (by linarith)) (mul_pos hs (sub_pos.2 (hlt i)))
  have hsgn : ∀ y i, ∃ A > 0,
      (κ - ⟪c i, σ y⟫) * A = ‖y - p i‖ ^ 2 - ρ i ^ 2 := fun y i => by
    have h := sub_inner_unproject J hv hJ (hq i) hs (hlt i) (hc i) hκ1.le y
    have hk : 0 < κ - ⟪v, c i⟫ := sub_pos.2 (hlt i)
    refine ⟨(s ^ 2 * ‖y‖ ^ 2 + 1) * (κ - ⟪v, c i⟫) / (s * (κ - ⟪v, c i⟫)) ^ 2,
      by positivity, ?_⟩
    rw [mul_div_assoc', div_eq_iff (by positivity), h, mul_comm]
  have hout : ∀ y i, r ≤ ‖σ y - c i‖ ↔ ρ i ≤ ‖y - p i‖ := fun y i => by
    obtain ⟨A, hA, hAeq⟩ := hsgn y i
    rw [le_norm_sub_iff (hnorm y) (hc i) hr.le, ← hκ, ← sq_le_sq₀ (hρ i).le (norm_nonneg (y - p i))]
    constructor <;> intro h
    · have := mul_nonneg (sub_nonneg.2 h) hA.le
      linarith
    · exact sub_nonneg.1 (nonneg_of_mul_nonneg_left (by linarith) hA)
  have hball : ∀ y, r ≤ ‖σ y - v‖ ↔ ‖y‖ ≤ 1 := fun y => by
    rw [le_norm_sub_iff (hnorm y) hv hr.le, inner_pole_unproject J hv hJ,
      div_le_iff₀ (by positivity), ← sq_le_one_iff₀ (norm_nonneg y)]
    have hr' : r ^ 2 * (s ^ 2 + 1) = 4 := by
      rw [hsq]
      field_simp
      ring
    constructor <;> intro h
    · by_contra hy
      have : 0 < r ^ 2 * s ^ 2 * (‖y‖ ^ 2 - 1) :=
        mul_pos (by positivity) (sub_pos.2 (not_le.1 hy))
      nlinarith
    · have : 0 ≤ r ^ 2 * s ^ 2 * (1 - ‖y‖ ^ 2) := mul_nonneg (by positivity) (sub_nonneg.2 h)
      nlinarith
  -- a point of a closed ball lies in the closed hole
  have hnear : ∀ y i, y ∈ closedBall (p i) (ρ i) → ‖σ y - c i‖ ≤ r := by
    intro y i hy
    rw [mem_closedBall, dist_eq_norm] at hy
    obtain ⟨A, hA, hAeq⟩ := hsgn y i
    have h1 : κ ≤ ⟪c i, σ y⟫ := by
      by_contra h
      have := mul_pos (sub_pos.2 (not_le.1 h)) hA
      nlinarith [norm_nonneg (y - p i), hρ i]
    rw [← sq_le_sq₀ (norm_nonneg _) hr.le, sq_norm_sub_eq (hnorm y) (hc i)]
    linarith
  refine ⟨p, ρ, hρ, fun i y hy => ?_, fun i j hij => ?_, ⟨?_⟩⟩
  · rw [mem_ball, dist_zero_right]
    by_contra h
    have h1 := hnear y i hy
    have h2 : ‖σ y - v‖ ≤ r := by
      rcases (not_lt.1 h).eq_or_lt with e | e
      · have hb := (hball y).2 e.symm.le
        by_contra h'
        have h4 := sq_norm_sub_eq (hnorm y) hv
        rw [inner_pole_unproject J hv hJ, ← e] at h4
        have h5 : r ^ 2 < ‖σ y - v‖ ^ 2 := by nlinarith [not_le.1 h']
        rw [h4, one_pow, mul_one, hsq] at h5
        field_simp at h5
        nlinarith
      · exact (not_le.1 (mt (hball y).1 (not_le.2 e))).le
    have := norm_sub_le_norm_sub_add_norm_sub v (σ y) (c i)
    rw [norm_sub_rev v (σ y)] at this
    linarith [hvc i]
  · refine Set.disjoint_left.2 ?_
    intro y hi hj
    have := norm_sub_le_norm_sub_add_norm_sub (c i) (σ y) (c j)
    rw [norm_sub_rev (c i) (σ y)] at this
    linarith [hnear y i hi, hnear y j hj, hcc hij]
  · have hmem : ∀ y, y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 \ ⋃ i, ball (p i) (ρ i) ↔
        σ y ∈ {x : E | ‖x‖ = 1 ∧ r ≤ ‖x - v‖ ∧ ∀ i, r ≤ ‖x - c i‖} := fun y => by
      simp [hnorm, hball, hout, dist_eq_norm]
    let f : ↥(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 \ ⋃ i, ball (p i) (ρ i)) →
        {x : E | ‖x‖ = 1 ∧ r ≤ ‖x - v‖ ∧ ∀ i, r ≤ ‖x - c i‖} := fun y => ⟨σ y, (hmem y).1 y.2⟩
    have hf : Function.Bijective f := by
      refine ⟨fun y z h => Subtype.ext
        (unproject_injective J hv hJ hs.ne' (congrArg Subtype.val h)), ?_⟩
      rintro ⟨x, hx⟩
      obtain ⟨w, hw⟩ := hsplit x
      set t := ⟪v, x⟫ with ht
      have ht1 : t < 1 := by
        have := (le_norm_sub_iff hx.1 hv hr.le).1 hx.2.1
        have : 0 < r ^ 2 := by positivity
        linarith
      have hw2 : ‖w‖ ^ 2 = 1 - t ^ 2 := by
        have h1 : ‖x‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
          conv_lhs => rw [hw]
          rw [norm_add_sq_real, inner_smul_left, hJ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
            J.norm_map, hv]
          simp
        rw [hx.1] at h1
        linarith
      have hσx : σ ((s * (1 - t))⁻¹ • w) = x := by
        have h1 : (0 : ℝ) < 1 - t := by linarith
        have hq2 : s ^ 2 * ‖(s * (1 - t))⁻¹ • w‖ ^ 2 = (1 + t) / (1 - t) := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hw2]
          field_simp
          ring
        rw [hσ, unproject, hq2, map_smul, smul_add, smul_smul, smul_smul, smul_smul]
        conv_rhs => rw [hw, add_comm]
        congr 2
        all_goals field_simp; ring_nf; try simp
      exact ⟨⟨_, (hmem _).2 (hσx ▸ hx)⟩, Subtype.ext hσx⟩
    have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 \ ⋃ i, ball (p i) (ρ i)) :=
      (isCompact_closedBall _ _).diff (isOpen_iUnion fun i => isOpen_ball)
    have : CompactSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 \ ⋃ i, ball (p i) (ρ i)) :=
      isCompact_iff_compactSpace.1 hK
    exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
      ((continuous_unproject J).comp continuous_subtype_val |>.subtype_mk _)).symm

end PuncturedSphereBall
