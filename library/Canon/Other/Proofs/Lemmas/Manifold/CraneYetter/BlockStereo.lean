import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockModel
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The stereographic picture of the boundary of a 4-simplex

Radial projection from the barycentre identifies the boundary of a 4-simplex with the directions of
the hyperplane of zero sums, which stereographic projection from the direction of the vertex `0`,
followed by an affine map, takes to space and a point at infinity. The affine map is given by a
tetrahedron in space: it takes the centres of the facets other than the one opposite to `0` to the
vertices and that one to their centroid.

## Main definitions

* `Canon.CraneYetter.stereoNode`: the five points;
* `Canon.CraneYetter.stereoMap`, `stereoBack`: the map on directions and its inverse;
* `Canon.CraneYetter.stereoSphere`: the map of the boundary onto the sphere.

## Main results

* `Canon.CraneYetter.stereoMap_smul`;
* `Canon.CraneYetter.stereoMap_stereoBack`, `stereoBack_stereoMap`;
* `Canon.CraneYetter.continuousOn_stereoSphere_and_bijOn`;
* `Canon.CraneYetter.contDiffAt_stereoMap`.
-/

open Filter Set Finset
open scoped Topology ContDiff

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable (B : AffineBasis (Fin 4) ℝ E)

/-- The images of the centres of the facets. -/
def stereoNode : Fin 5 → E := Fin.cons ((4 : ℝ)⁻¹ • ∑ i, B i) B

/-- The linear part: it kills the direction of the centre of the facet opposite to `0`. -/
def stereoLinear : (Fin 5 → ℝ) →ₗ[ℝ] E :=
  (-3 : ℝ) • ∑ i : Fin 4, (LinearMap.proj i.succ).smulRight (B i - stereoNode B 0)

/-- The denominator of the stereographic projection. -/
def stereoDepth (z : Fin 5 → ℝ) : ℝ := √(20 * ∑ u, z u ^ 2) - 5 * z 0

/-- The picture of a direction. -/
def stereoMap (z : Fin 5 → ℝ) : E := stereoNode B 0 + (stereoDepth z)⁻¹ • stereoLinear B z

/-- The coordinates of a point of space across the direction of the pole. -/
def stereoFlat (x : E) : Fin 5 → ℝ := Fin.cons 0 fun i => (1 / 4 - B.coord i x) / 3

/-- A direction with a given picture. -/
def stereoBack (x : E) : Fin 5 → ℝ :=
  (40 : ℝ) • stereoFlat B x + (1 - 20 * ∑ u, stereoFlat B x u ^ 2) • centreDir 0

/-- The map of the boundary onto the sphere, the vertex `0` going to the north pole. -/
def stereoSphere (y : Fin 5 → ℝ) : SphereThree :=
  if stereoDepth (fun u => y u - 1 / 5) = 0 then SphereThree.northPole
  else toSphereThree (stereoMap B fun u => y u - 1 / 5)

variable {B}

theorem stereoNode_succ (i : Fin 4) : stereoNode B i.succ = B i := Fin.cons_succ ..

theorem stereoNode_zero : stereoNode B 0 = (4 : ℝ)⁻¹ • ∑ i, B i := Fin.cons_zero ..

theorem sum_sub_stereoNode_zero : ∑ i, (B i - stereoNode B 0) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, stereoNode_zero,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem stereoLinear_apply (z : Fin 5 → ℝ) :
    stereoLinear B z = (-3 : ℝ) • ∑ i : Fin 4, z i.succ • (B i - stereoNode B 0) := by
  simp [stereoLinear, LinearMap.sum_apply]

theorem sum_centreDir (k : Fin 5) : ∑ u, centreDir k u = 0 := by
  revert k
  simp [centreDir, Fin.sum_univ_five, Fin.forall_fin_succ]
  norm_num

theorem sum_sq_centreDir (k : Fin 5) : ∑ u, centreDir k u ^ 2 = 20 := by
  revert k
  simp [centreDir, Fin.sum_univ_five, Fin.forall_fin_succ]
  norm_num

theorem stereoLinear_centreDir (k : Fin 5) :
    stereoLinear B (centreDir k) = (15 : ℝ) • (stereoNode B k - stereoNode B 0) := by
  rw [stereoLinear_apply]
  have h : ∀ u, centreDir k u = 1 - 5 * if u = k then 1 else 0 := fun u => by
    unfold centreDir; split_ifs <;> norm_num
  simp only [h, sub_smul, one_smul, mul_smul]
  rw [sum_sub_distrib, sum_sub_stereoNode_zero, zero_sub, ← smul_sum, smul_neg]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · simp [Fin.succ_ne_zero]
  · simp only [Fin.succ_inj, ite_smul, one_smul, zero_smul, sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, stereoNode_succ, ← neg_smul, smul_smul]
    norm_num

/-- The linear part kills the direction of the pole. -/
theorem stereoLinear_centreDir_zero : stereoLinear B (centreDir 0) = 0 := by
  rw [stereoLinear_centreDir, sub_self, smul_zero]

theorem stereoDepth_smul {c : ℝ} (hc : 0 ≤ c) (z : Fin 5 → ℝ) :
    stereoDepth (c • z) = c * stereoDepth z := by
  simp only [stereoDepth, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  rw [mul_left_comm, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

/-- The picture depends on the direction only. -/
theorem stereoMap_smul {c : ℝ} (hc : 0 < c) (z : Fin 5 → ℝ) :
    stereoMap B (c • z) = stereoMap B z := by
  rw [stereoMap, stereoMap, stereoDepth_smul hc.le, map_smul, smul_smul, mul_inv, mul_comm c⁻¹,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- A vector of zero sum splits along the direction of the pole. -/
theorem sum_sq_flat {z : Fin 5 → ℝ} (hz : ∑ u, z u = 0) :
    ∑ i : Fin 4, (z i.succ + z 0 / 4) ^ 2 = ∑ u, z u ^ 2 - 5 / 4 * z 0 ^ 2 := by
  rw [Fin.sum_univ_succ (f := z)] at hz
  rw [Fin.sum_univ_succ (f := fun u => z u ^ 2)]
  simp only [Fin.sum_univ_four] at hz ⊢
  linear_combination (z 0 / 2) * hz

theorem stereoDepth_nonneg {z : Fin 5 → ℝ} (hz : ∑ u, z u = 0) : 0 ≤ stereoDepth z := by
  refine sub_nonneg.2 ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
  have := sum_sq_flat hz ▸ sum_nonneg fun (i : Fin 4) _ => sq_nonneg (z i.succ + z 0 / 4)
  linarith

/-- The projection is undefined exactly on the direction of the pole and at the origin. -/
theorem stereoDepth_eq_zero_iff {z : Fin 5 → ℝ} (hz : ∑ u, z u = 0) :
    stereoDepth z = 0 ↔ 0 ≤ z 0 ∧ ∀ i : Fin 4, z i.succ = -(z 0 / 4) := by
  have h := sum_sq_flat hz
  have h0 : 0 ≤ 20 * ∑ u, z u ^ 2 := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [stereoDepth, sub_eq_zero]
  constructor
  · intro he
    have hn : 0 ≤ 5 * z 0 := he ▸ Real.sqrt_nonneg _
    have hsq := (Real.sqrt_eq_iff_eq_sq h0 hn).1 he
    refine ⟨by linarith, fun i => ?_⟩
    have := (sum_eq_zero_iff_of_nonneg fun (i : Fin 4) _ => sq_nonneg (z i.succ + z 0 / 4)).1
      (by rw [h]; linarith) i (Finset.mem_univ i)
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · rintro ⟨hn, he⟩
    rw [Real.sqrt_eq_iff_eq_sq h0 (by linarith)]
    simp only [he, neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero] at h
    linarith

/-- Away from the direction of the pole and the origin the depth is positive. -/
theorem stereoDepth_pos {z : Fin 5 → ℝ} (hz : ∑ u, z u = 0)
    (h : ¬ (0 ≤ z 0 ∧ ∀ i : Fin 4, z i.succ = -(z 0 / 4))) : 0 < stereoDepth z :=
  (stereoDepth_nonneg hz).lt_of_ne fun e => h ((stereoDepth_eq_zero_iff hz).1 e.symm)

theorem sum_stereoFlat (x : E) : ∑ u, stereoFlat B x u = 0 := by
  have h := B.sum_coord_apply_eq_one x
  simp only [stereoFlat, Fin.sum_univ_succ (f := Fin.cons _ _), Fin.cons_zero, Fin.cons_succ,
    zero_add, ← sum_div, sum_sub_distrib, sum_const, Finset.card_univ, Fintype.card_fin, h]
  norm_num

theorem stereoBack_apply_zero (x : E) :
    stereoBack B x 0 = -4 * (1 - 20 * ∑ u, stereoFlat B x u ^ 2) := by
  simp [stereoBack, stereoFlat, centreDir]
  ring

theorem stereoBack_apply_succ (x : E) (i : Fin 4) :
    stereoBack B x i.succ =
      40 * stereoFlat B x i.succ + (1 - 20 * ∑ u, stereoFlat B x u ^ 2) := by
  simp [stereoBack, centreDir, Fin.succ_ne_zero]

theorem sum_stereoBack (x : E) : ∑ u, stereoBack B x u = 0 := by
  simp only [stereoBack, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_stereoFlat, sum_centreDir, mul_zero, add_zero]

theorem stereoDepth_stereoBack (x : E) : stereoDepth (stereoBack B x) = 40 := by
  have hsq : ∑ u, stereoBack B x u ^ 2 = 20 * (1 + 20 * ∑ u, stereoFlat B x u ^ 2) ^ 2 := by
    have h := sum_stereoFlat (B := B) x
    simp only [Fin.sum_univ_succ (f := fun u => stereoBack B x u ^ 2), stereoBack_apply_zero,
      stereoBack_apply_succ]
    simp only [Fin.sum_univ_succ (f := stereoFlat B x)] at h
    simp only [Fin.sum_univ_succ (f := fun u => stereoFlat B x u ^ 2)]
    simp only [stereoFlat, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_four] at h ⊢
    set a := (1 / 4 - B.coord 0 x) / 3
    set b := (1 / 4 - B.coord 1 x) / 3
    set c := (1 / 4 - B.coord 2 x) / 3
    set d := (1 / 4 - B.coord 3 x) / 3
    linear_combination (80 * (1 - 20 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2))) * h
  rw [stereoDepth, hsq, stereoBack_apply_zero, ← mul_assoc, ← sq, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (by norm_num)
      (add_nonneg zero_le_one (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))))]
  ring

/-- The inverse is a right inverse. -/
theorem stereoMap_stereoBack (x : E) : stereoMap B (stereoBack B x) = x := by
  have hx := B.affineCombination_coord_eq_self x
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (B.sum_coord_apply_eq_one x)] at hx
  have h : stereoLinear B (stereoFlat B x) = x - stereoNode B 0 := by
    simp only [stereoLinear_apply, stereoFlat, Fin.cons_succ, smul_sum, smul_smul]
    have : ∀ i : Fin 4, (-3 * ((1 / 4 - B.coord i x) / 3)) • (B i - stereoNode B 0) =
        B.coord i x • B i - B.coord i x • stereoNode B 0 - (1 / 4 : ℝ) • (B i - stereoNode B 0) :=
      fun i => by rw [show -3 * ((1 / 4 - B.coord i x) / 3) = B.coord i x - 1 / 4 by ring]; module
    simp only [this, sum_sub_distrib, ← smul_sum, ← sum_smul, hx, B.sum_coord_apply_eq_one,
      one_smul]
    rw [← sum_sub_distrib, sum_sub_stereoNode_zero, smul_zero, sub_zero]
  rw [stereoMap, stereoDepth_stereoBack, stereoBack, map_add, map_smul, map_smul,
    stereoLinear_centreDir_zero, smul_zero, add_zero, h, inv_smul_smul₀ (by norm_num : (40:ℝ) ≠ 0)]
  abel

/-- The inverse returns a positive multiple of the direction. -/
theorem stereoBack_stereoMap {z : Fin 5 → ℝ} (hz : ∑ u, z u = 0) (hd : stereoDepth z ≠ 0) :
    stereoBack B (stereoMap B z) = (40 / stereoDepth z) • z := by
  set d := stereoDepth z with hd'
  set t : Fin 4 → ℝ := fun i => z i.succ + z 0 / 4
  have hsum : ∑ i, t i = 0 := by
    have h := Fin.sum_univ_succ (f := z) ▸ hz
    simp only [t, sum_add_distrib, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  set w : Fin 4 → ℝ := fun i => 1 / 4 - 3 * t i / d
  have hw : ∑ i, w i = 1 := by
    simp only [w, sum_sub_distrib, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← sum_div, ← mul_sum, hsum]
    norm_num
  have hF : stereoMap B z = ∑ i, w i • B i := by
    have e : ∀ i, w i • B i = w i • stereoNode B 0 + (1 / 4 : ℝ) • (B i - stereoNode B 0) +
        d⁻¹ • ((-3 : ℝ) • (z i.succ • (B i - stereoNode B 0))) +
        (-3 * (z 0 / 4) / d) • (B i - stereoNode B 0) := fun i => by
      simp only [w, t]
      module
    simp only [e, sum_add_distrib, ← sum_smul, hw, ← smul_sum, sum_sub_stereoNode_zero, smul_zero,
      add_zero, one_smul, stereoMap, stereoLinear_apply, ← hd']
  have hco : ∀ i, B.coord i (stereoMap B z) = w i := fun i => by
    rw [hF, ← Finset.affineCombination_eq_linear_combination univ B w hw]
    exact B.coord_apply_combination_of_mem (Finset.mem_univ i) hw
  have hflat : stereoFlat B (stereoMap B z) = Fin.cons 0 fun i => t i / d := by
    rw [stereoFlat]
    congr 1
    funext i
    rw [hco]
    simp only [w]
    ring
  have hq : 20 * ∑ u, stereoFlat B (stereoMap B z) u ^ 2 = 1 + 10 * z 0 / d := by
    rw [hflat, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, div_pow, ← sum_div, t, sum_sq_flat hz]
    have hs : 20 * ∑ u, z u ^ 2 = (d + 5 * z 0) ^ 2 := by
      rw [hd', stereoDepth, sub_add_cancel,
        Real.sq_sqrt (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))]
    field_simp
    linear_combination 4 * hs
  funext u
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩
  · rw [stereoBack_apply_zero, hq, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [stereoBack_apply_succ, hq, hflat, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    simp only [t]
    ring

variable (B)

/-- The depth and picture are smooth away from the pole. -/
theorem contDiffAt_stereoMap {z : Fin 5 → ℝ} (hd : 0 < stereoDepth z) :
    ContDiffAt ℝ ∞ (stereoMap B) z := by
  have hne : 20 * ∑ u, z u ^ 2 ≠ 0 := fun h0 => by
    have h := hd
    rw [stereoDepth, h0, Real.sqrt_zero] at h
    have := (sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg (z u)).1
      (by linarith) 0 (Finset.mem_univ 0)
    nlinarith
  have hS : ContDiff ℝ ∞ fun z : Fin 5 → ℝ => 20 * ∑ u, z u ^ 2 := by fun_prop
  have h5 : ContDiff ℝ ∞ fun z : Fin 5 → ℝ => 5 * z 0 := by fun_prop
  have hD : ContDiffAt ℝ ∞ stereoDepth z := (hS.contDiffAt.sqrt hne).sub h5.contDiffAt
  exact contDiffAt_const.add ((hD.inv hd.ne').smul
    (LinearMap.toContinuousLinearMap (stereoLinear B)).contDiff.contDiffAt)

theorem contDiff_stereoBack : ContDiff ℝ ∞ (stereoBack B) := by
  have hco : ∀ i, ContDiff ℝ ∞ (B.coord i) := fun i => by
    rw [(B.coord i).decomp]
    exact (LinearMap.toContinuousLinearMap (B.coord i).linear).contDiff.add contDiff_const
  have hflat : ∀ u, ContDiff ℝ ∞ fun x => stereoFlat B x u := fun u => by
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩
    · simpa [stereoFlat] using contDiff_const
    · simpa [stereoFlat] using (contDiff_const.sub (hco i)).div_const 3
  refine contDiff_pi.2 fun u => ?_
  simp only [stereoBack, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (contDiff_const.mul (hflat u)).add ((contDiff_const.sub (contDiff_const.mul
    (ContDiff.sum fun v _ => (hflat v).pow 2))).mul contDiff_const)

private abbrev boundary : Set (Fin 5 → ℝ) := {y | y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0}

private theorem sum_shift {y : Fin 5 → ℝ} (hy : y ∈ boundary) : ∑ u, (y u - 1 / 5) = 0 := by
  simp [sum_sub_distrib, hy.1.2]

variable {B}

/-- The ray through a boundary point meets the boundary there. -/
theorem simplexProj_fifth_add_smul {y : Fin 5 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 5))
    {i : Fin 5} (hi : y i = 0) {c : ℝ} (hc : 0 < c) :
    simplexProj (fun u => 1 / 5 + c * (y u - 1 / 5)) = y := by
  set x : Fin 5 → ℝ := fun u => 1 / 5 + c * (y u - 1 / 5)
  obtain ⟨hle, j, hj⟩ := least_le (by simp) x
  have hm : least x = (1 - c) / 5 := by
    refine le_antisymm ((hle i).trans_eq ?_) (hj ▸ ?_)
    · simp only [x, hi]
      ring
    · simp only [x]
      nlinarith [mul_nonneg hc.le (hy.1 j)]
  funext u
  rw [simplexProj, hm, Fintype.card_fin]
  simp only [x]
  push_cast
  rw [div_eq_iff (by linarith)]
  ring

/-- The boundary point on a non-zero direction. -/
theorem exists_boundary_smul {z : Fin 5 → ℝ} (hz : ∑ u, z u = 0) (hne : z ≠ 0) :
    least (fun u => 1 / 5 + z u) < 1 / 5 ∧
      simplexProj (fun u => 1 / 5 + z u) ∈ boundary ∧
      (fun u => simplexProj (fun u => 1 / 5 + z u) u - 1 / 5) =
        (1 - 5 * least fun u => 1 / 5 + z u)⁻¹ • z := by
  set x : Fin 5 → ℝ := fun u => 1 / 5 + z u
  obtain ⟨hle, j, hj⟩ := least_le (by simp) x
  have hlt : least x < 1 / 5 := by
    by_contra! h
    refine hne (funext fun u =>
      (sum_eq_zero_iff_of_nonneg fun v _ => ?_).1 hz u (Finset.mem_univ u))
    have := h.trans (hle v)
    simp only [x] at this
    linarith
  have hpos : 0 < 1 - 5 * least x := by linarith
  refine ⟨hlt, ⟨⟨fun u => ?_, ?_⟩, j, ?_⟩, funext fun u => ?_⟩
  · rw [simplexProj, Fintype.card_fin]
    exact div_nonneg (by linarith [hle u]) (by push_cast; linarith)
  · simp only [simplexProj, ← sum_div, sum_sub_distrib, x, sum_add_distrib, hz, sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [div_eq_one_iff_eq hpos.ne']
    ring
  · rw [simplexProj, hj, sub_self, zero_div]
  · show simplexProj x u - 1 / 5 = ((1 - 5 * least x)⁻¹ • z) u
    rw [Pi.smul_apply, smul_eq_mul, simplexProj, Fintype.card_fin, show x u = 1 / 5 + z u from rfl]
    push_cast
    set m := least x
    field_simp
    ring

/-- On a boundary point given by any direction the map is the picture of the direction. -/
theorem stereoSphere_simplexProj {z : Fin 5 → ℝ} (hz : ∑ u, z u = 0)
    (hd : 0 < stereoDepth z) :
    stereoSphere B (simplexProj fun u => 1 / 5 + z u) = toSphereThree (stereoMap B z) := by
  have hne : z ≠ 0 := fun h => by simp [h, stereoDepth] at hd
  obtain ⟨hlt, -, he⟩ := exists_boundary_smul hz hne
  have hpos : 0 < (1 - 5 * least fun u => 1 / 5 + z u)⁻¹ := inv_pos.2 (by linarith)
  rw [stereoSphere, he, stereoMap_smul hpos, if_neg]
  rw [stereoDepth_smul hpos.le]
  exact (mul_pos hpos hd).ne'

variable (B)

/-- The inverse direction of a point of the sphere, normalised. -/
private def backDir (q : SphereThree) : Fin 5 → ℝ :=
  if q = SphereThree.northPole then -centreDir 0
  else (1 + 20 * ∑ u, stereoFlat B (ofSphereThree q) u ^ 2)⁻¹ • stereoBack B (ofSphereThree q)

private theorem backScale_pos (x : E) : 0 < 1 + 20 * ∑ u, stereoFlat B x u ^ 2 :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))

private theorem backDir_toSphereThree (x : E) : backDir B (toSphereThree x) =
    (1 + 20 * ∑ u, stereoFlat B x u ^ 2)⁻¹ • stereoBack B x := by
  rw [backDir, if_neg (toSphereThree_ne_northPole x), ofSphereThree_toSphereThree]

private theorem sum_backDir (q : SphereThree) : ∑ u, backDir B q u = 0 := by
  unfold backDir
  split_ifs
  · simp [sum_centreDir]
  · simp [← mul_sum, sum_stereoBack]

private theorem backDir_ne_zero (q : SphereThree) : backDir B q ≠ 0 := by
  unfold backDir
  split_ifs
  · exact fun h => by simpa [centreDir] using congrFun h 0
  · refine smul_ne_zero (inv_ne_zero (backScale_pos B _).ne') fun h => ?_
    simpa [h, stereoDepth] using stereoDepth_stereoBack (B := B) (ofSphereThree q)

/-- Far out the normalised direction is near the pole. -/
private theorem tendsto_backDir :
    Tendsto (fun x => (1 + 20 * ∑ u, stereoFlat B x u ^ 2)⁻¹ • stereoBack B x)
      (cocompact E) (𝓝 (-centreDir 0)) := by
  set v : Fin 5 → ℝ := centreDir 0
  set m : E → Fin 5 → ℝ := stereoFlat B
  set L := LinearMap.toContinuousLinearMap (stereoLinear B)
  -- the coordinates grow with the point
  have hlow : ∀ x, ‖x‖ - ‖stereoNode B 0‖ ≤ ‖L‖ * ‖m x‖ := fun x => by
    have h := stereoMap_stereoBack (B := B) x
    rw [stereoMap, stereoDepth_stereoBack, stereoBack, map_add, map_smul, map_smul,
      stereoLinear_centreDir_zero, smul_zero, add_zero,
      inv_smul_smul₀ (by norm_num : (40:ℝ) ≠ 0)] at h
    calc ‖x‖ - ‖stereoNode B 0‖ ≤ ‖x - stereoNode B 0‖ := norm_sub_norm_le _ _
      _ = ‖L (m x)‖ := congrArg _ (sub_eq_iff_eq_add'.2 h.symm)
      _ ≤ ‖L‖ * ‖m x‖ := L.le_opNorm _
  have hgrow : Tendsto (fun x => ‖m x‖) (cocompact E) atTop := by
    refine tendsto_atTop.2 fun C => ?_
    filter_upwards [tendsto_atTop.1 tendsto_norm_cocompact_atTop
      (‖stereoNode B 0‖ + (‖L‖ + 1) * max C 0 + 1)] with x hx
    by_contra! hC
    nlinarith [hlow x, norm_nonneg (m x), norm_nonneg L, le_max_left C 0, le_max_right C 0,
      mul_le_mul_of_nonneg_left (hC.le.trans (le_max_left C 0)) (norm_nonneg L)]
  have hsq : ∀ x, ‖m x‖ ^ 2 ≤ ∑ u, m x u ^ 2 := fun x => by
    refine (Real.le_sqrt (norm_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).1
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun u => ?_)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (single_le_sum (fun w _ => sq_nonneg (m x w)) (Finset.mem_univ u))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (g := fun x => (2 + 2 * ‖v‖) / ‖m x‖)
    (Tendsto.div_atTop tendsto_const_nhds hgrow)
  filter_upwards [tendsto_atTop.1 hgrow 1] with x hx
  set q := 20 * ∑ u, m x u ^ 2
  have hq : 20 * ‖m x‖ ^ 2 ≤ q := mul_le_mul_of_nonneg_left (hsq x) (by norm_num)
  have hq0 : 0 < 1 + q := backScale_pos B x
  have e : (1 + q)⁻¹ • stereoBack B x - -v =
      (1 + q)⁻¹ • ((40 : ℝ) • m x + (2 : ℝ) • v) := funext fun u => by
    show (1 + q)⁻¹ * (40 * m x u + (1 - q) * v u) - -v u = (1 + q)⁻¹ * (40 * m x u + 2 * v u)
    field_simp
    ring
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hq0.le]
  have h1 : ‖(40 : ℝ) • m x + (2 : ℝ) • v‖ ≤ 40 * ‖m x‖ + 2 * ‖v‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 40),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hq0.le)).trans ?_
  rw [inv_mul_le_iff₀ hq0, mul_div_assoc', le_div_iff₀ (by linarith)]
  nlinarith [norm_nonneg v, mul_nonneg (sub_nonneg.2 hx) (norm_nonneg v),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hx) (norm_nonneg v)) (norm_nonneg (m x)),
    mul_le_mul_of_nonneg_right hq (norm_nonneg v)]

private theorem continuous_backDir : Continuous (backDir B) := by
  have hc : Continuous fun x => (1 + 20 * ∑ u, stereoFlat B x u ^ 2)⁻¹ • stereoBack B x := by
    have hb := (contDiff_stereoBack B).continuous
    have hm : ∀ u, Continuous fun x => stereoFlat B x u := fun u => by
      rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩
      · simpa [stereoFlat] using continuous_const
      · have := (B.coord i).continuous_of_finiteDimensional
        simp only [stereoFlat, Fin.cons_succ]
        fun_prop
    exact ((continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun u _ =>
      (hm u).pow 2))).inv₀ fun x => (backScale_pos B x).ne').smul hb
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q = SphereThree.northPole
  · subst hq
    rw [ContinuousAt, backDir, if_pos rfl]
    refine tendsto_def.2 fun U hU => ?_
    obtain ⟨K, hK, hKU⟩ := mem_cocompact.1 (tendsto_backDir B hU)
    refine mem_of_superset ((hK.image continuous_toSphereThree).isClosed.isOpen_compl.mem_nhds
      ?_) fun y hy => ?_
    · rintro ⟨x, -, hx⟩
      exact toSphereThree_ne_northPole x hx
    · show backDir B y ∈ U
      by_cases hy' : y = SphereThree.northPole
      · rw [hy', backDir, if_pos rfl]
        exact mem_of_mem_nhds hU
      · rw [← toSphereThree_ofSphereThree hy', backDir_toSphereThree]
        exact hKU fun h => hy ⟨_, h, toSphereThree_ofSphereThree hy'⟩
  · exact ((hc.continuousAt.comp
      (continuousOn_ofSphereThree.continuousAt (isOpen_compl_singleton.mem_nhds hq)))
      ).congr_of_eventuallyEq
        ((isOpen_compl_singleton.eventually_mem hq).mono fun y hy => if_neg hy)

/-- The map of the boundary onto the sphere is continuous and bijective. -/
theorem continuousOn_stereoSphere_and_bijOn :
    ContinuousOn (stereoSphere B) {y | y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0} ∧
      BijOn (stereoSphere B) {y | y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0} univ := by
  let G : SphereThree → boundary := fun q => ⟨simplexProj fun u => 1 / 5 + backDir B q u,
    (exists_boundary_smul (sum_backDir B q) (backDir_ne_zero B q)).2.1⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    have hx : Continuous fun q => fun u : Fin 5 => 1 / 5 + backDir B q u :=
      continuous_pi fun u => continuous_const.add ((continuous_apply u).comp (continuous_backDir B))
    exact ((continuous_apply u).comp hx |>.sub (continuous_least.comp hx)).div
      (continuous_const.sub (continuous_const.mul (continuous_least.comp hx))) fun q => by
        have := (exists_boundary_smul (sum_backDir B q) (backDir_ne_zero B q)).1
        simp only [Fintype.card_fin]
        push_cast
        linarith
  have hleft : ∀ q, stereoSphere B (G q).1 = q := fun q => by
    obtain ⟨hlt, -, he⟩ := exists_boundary_smul (sum_backDir B q) (backDir_ne_zero B q)
    have hs : 0 < (1 - 5 * least fun u => 1 / 5 + backDir B q u)⁻¹ := inv_pos.2 (by linarith)
    show stereoSphere B (simplexProj fun u => 1 / 5 + backDir B q u) = q
    by_cases hq : q = SphereThree.northPole
    · rw [stereoSphere, he, stereoDepth_smul hs.le, if_pos, hq]
      rw [(stereoDepth_eq_zero_iff (sum_backDir B q)).2, mul_zero]
      simp [backDir, hq, centreDir, Fin.succ_ne_zero]
    · have hb := inv_pos.2 (backScale_pos B (ofSphereThree q))
      rw [stereoSphere_simplexProj (sum_backDir B q), backDir, if_neg hq, stereoMap_smul hb,
        stereoMap_stereoBack, toSphereThree_ofSphereThree hq]
      rw [backDir, if_neg hq, stereoDepth_smul hb.le, stereoDepth_stereoBack]
      positivity
  have hright : ∀ y : boundary, G (stereoSphere B y.1) = y := fun ⟨y, hy⟩ => by
    refine Subtype.ext ?_
    show simplexProj (fun u => 1 / 5 + backDir B (stereoSphere B y) u) = y
    obtain ⟨i, hi⟩ := hy.2
    set z : Fin 5 → ℝ := fun u => y u - 1 / 5 with hzdef
    have hz : ∑ u, z u = 0 := sum_shift hy
    suffices ∃ c : ℝ, 0 < c ∧ backDir B (stereoSphere B y) = c • z by
      obtain ⟨c, hc, e⟩ := this
      simp only [e, Pi.smul_apply, smul_eq_mul, hzdef]
      exact simplexProj_fifth_add_smul hy.1 hi hc
    by_cases hd : stereoDepth z = 0
    · obtain ⟨h0, hs⟩ := (stereoDepth_eq_zero_iff hz).1 hd
      have hpos : 0 < z 0 := h0.lt_of_ne fun e => by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · have : z 0 = -(1 / 5) := by simp [hzdef, hi]
          linarith
        · have := hs j
          simp only [hzdef, hi] at this e
          linarith
      refine ⟨4 / z 0, by positivity, ?_⟩
      rw [stereoSphere, if_pos hd, backDir, if_pos rfl]
      funext u
      rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩
      · simp only [Pi.neg_apply, centreDir, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        field_simp
      · simp only [Pi.neg_apply, centreDir, Fin.succ_ne_zero, ↓reduceIte, Pi.smul_apply,
          smul_eq_mul, hs j]
        field_simp
    · have hd' := (stereoDepth_nonneg hz).lt_of_ne' hd
      refine ⟨(1 + 20 * ∑ u, stereoFlat B (stereoMap B z) u ^ 2)⁻¹ * (40 / stereoDepth z),
        mul_pos (inv_pos.2 (backScale_pos B _)) (div_pos (by norm_num) hd'), ?_⟩
      rw [stereoSphere, if_neg hd, backDir_toSphereThree, stereoBack_stereoMap hz hd, smul_smul]
  let e : SphereThree ≃ boundary := ⟨G, fun y => stereoSphere B y.1, hleft, hright⟩
  refine ⟨continuousOn_iff_continuous_domRestrict.2
      (Continuous.homeoOfEquivCompactToT2 (f := e) hG).symm.continuous,
    mapsTo_univ _ _, fun y hy y' hy' h => ?_, fun q _ => ⟨(G q).1, (G q).2, hleft q⟩⟩
  have := hright ⟨y, hy⟩
  rw [show stereoSphere B y = stereoSphere B y' from h, hright ⟨y', hy'⟩] at this
  exact (congrArg Subtype.val this).symm

end Canon.CraneYetter

end
