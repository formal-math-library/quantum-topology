/-
A planar wedge of round circles inside a polyhedral sphere.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CubeMoves
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.Polyhedra
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut
import Canon.Manifold3.WaldhausenSphere
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Planar wedges of round circles are polyhedra for suitable coordinates

The circles of a planar wedge pass through one point `p` and are tangent there, so the inversion at
`p` carries them to parallel lines.  A shear that grows along these lines bends their ends into rays
from `0`.  The boundary of a pyramid over a cube is space with one more point, the apex, at which
the segments over all rays from `0` end.  Together these maps carry the one-point compactification
of space onto the boundary of the pyramid, `p` to the apex, the point at infinity to the centre of
the base and every circle to the part of the boundary in a plane, which is a triangle.

## Main definitions

* `Supplements.RegularNeighbourhood.Wedge.pyramid`: the boundary of the pyramid.
* `Supplements.RegularNeighbourhood.Wedge.sphereMap`: the homeomorphism.

## Main result

* `Supplements.RegularNeighbourhood.Wedge.exists_homeomorph_polyhedron`: the one-point
  compactification of space is homeomorphic to a compact polyhedron in which a planar wedge of round
  circles is a compact polyhedron.
-/

open Set Filter Topology Metric Geometry.SimplicialComplex Canon.GluingSpines PLTopology

noncomputable section

namespace Supplements.RegularNeighbourhood.Wedge

section Pyramid

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The boundary of the pyramid with apex `(0, 1)` over the unit ball of a normed space. -/
def pyramid (V : Type*) [NormedAddCommGroup V] : Set (V × ℝ) :=
  {q | min q.2 (1 - q.2 - ‖q.1‖) = 0}

/-- The map from a normed space to the boundary of the pyramid that rests on the unit ball and
carries the rest of every ray from `0` onto a segment that ends at the apex. -/
def toPyramid (u : V) : V × ℝ := ((max 1 ‖u‖)⁻¹ ^ 2 • u, 1 - (max 1 ‖u‖)⁻¹)

/-- The map to the pyramid is continuous. -/
theorem continuous_toPyramid : Continuous (toPyramid : V → V × ℝ) := by
  have h : Continuous fun u : V => (max 1 ‖u‖)⁻¹ :=
    (continuous_const.max continuous_norm).inv₀ fun u => (one_pos.trans_le (le_max_left _ _)).ne'
  exact ((h.pow 2).smul continuous_id).prodMk (continuous_const.sub h)

/-- The map to the pyramid fixes `0`. -/
theorem toPyramid_zero : toPyramid (0 : V) = 0 := by simp [toPyramid]

/-- The map to the pyramid is injective. -/
theorem injective_toPyramid : Function.Injective (toPyramid : V → V × ℝ) := fun u u' h => by
  have h2 : (max 1 ‖u‖)⁻¹ = (max 1 ‖u'‖)⁻¹ := sub_right_injective (congrArg Prod.snd h)
  have h1 := congrArg Prod.fst h
  simp only [toPyramid, h2] at h1
  exact smul_right_injective V
    (pow_ne_zero 2 (inv_ne_zero (one_pos.trans_le (le_max_left 1 ‖u'‖)).ne')) h1

/-- Far points go near the apex. -/
theorem dist_toPyramid_le (u : V) : dist (toPyramid u) (0, 1) ≤ (max 1 ‖u‖)⁻¹ := by
  have h0 : 0 < max 1 ‖u‖ := one_pos.trans_le (le_max_left _ _)
  rw [Prod.dist_eq, toPyramid, dist_zero_right, Real.dist_eq, sub_sub_cancel_left, abs_neg,
    abs_of_pos (inv_pos.2 h0), norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg h0.le, sq,
    mul_assoc]
  exact max_le (mul_le_of_le_one_right (inv_pos.2 h0).le
    ((inv_mul_le_one₀ h0).2 (le_max_right _ _))) le_rfl

/-- The map takes every point of the boundary but the apex as a value. -/
theorem range_toPyramid : range (toPyramid : V → V × ℝ) = pyramid V \ {(0, 1)} := by
  refine Subset.antisymm (range_subset_iff.2 fun u => ⟨?_, fun h => ?_⟩) fun q hq => ?_
  · have h0 : 0 < max 1 ‖u‖ := one_pos.trans_le (le_max_left _ _)
    rw [pyramid, mem_ofPred_eq, toPyramid, norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg h0.le]
    rcases le_total ‖u‖ 1 with h | h
    · simp [h]
    · rw [max_eq_right h] at h0 ⊢
      have : ‖u‖⁻¹ ^ 2 * ‖u‖ = ‖u‖⁻¹ := by field_simp
      rw [this, sub_sub_cancel, sub_self, min_eq_right (sub_nonneg.2 (inv_le_one_of_one_le₀ h))]
  · have := congrArg Prod.snd (mem_singleton_iff.1 h)
    simp only [toPyramid, sub_eq_self, inv_eq_zero] at this
    exact (one_pos.trans_le (le_max_left 1 ‖u‖)).ne' this
  · obtain ⟨⟨y, h⟩, rfl⟩ : ∃ x, q = x := ⟨q, rfl⟩
    obtain ⟨hq : min h (1 - h - ‖y‖) = 0, hv⟩ := hq
    have h1 : 0 ≤ h := hq.ge.trans (min_le_left _ _)
    have h2 : 0 ≤ 1 - h - ‖y‖ := hq.ge.trans (min_le_right _ _)
    have hh : 0 < 1 - h := by
      refine lt_of_le_of_ne (by linarith [norm_nonneg y]) fun h0 => hv ?_
      rw [← h0, zero_sub, neg_nonneg, norm_le_zero_iff] at h2
      rw [mem_singleton_iff, h2, ← sub_eq_zero.1 h0.symm]
    have hm : max 1 ‖(1 - h)⁻¹ ^ 2 • y‖ = (1 - h)⁻¹ := by
      rw [norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg hh.le]
      rcases min_eq_iff.1 hq with ⟨h0, -⟩ | ⟨h0, -⟩
      · rw [h0] at h2 ⊢
        simpa using h2
      · rw [← sub_eq_zero.1 h0, sq, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one,
          max_eq_right ((one_le_inv₀ hh).2 (sub_le_self 1 h1))]
    exact ⟨(1 - h)⁻¹ ^ 2 • y, by rw [toPyramid, hm, inv_inv, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hh.ne', one_pow, one_smul, sub_sub_cancel]⟩

end Pyramid

section Shear

/-- The homeomorphism of space that stretches the horizontal planes, so that vertical lines end in
pieces of rays from `0`. -/
def shear (w : Fin 3 → ℝ) : Fin 3 → ℝ := ![max 1 |w 1| * w 0, w 1, max 1 |w 1| * w 2]

/-- The stretching is continuous. -/
theorem continuous_shear : Continuous shear := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [shear] <;> fun_prop

/-- The stretching fixes `0`. -/
theorem shear_zero : shear 0 = 0 := by
  ext i
  fin_cases i <;> simp [shear]

/-- The stretching is injective. -/
theorem injective_shear : Function.Injective shear := fun w w' h => by
  have h1 : w 1 = w' 1 := congrFun h 1
  have hm : max 1 |w' 1| ≠ 0 := (one_pos.trans_le (le_max_left _ _)).ne'
  have h0 : max 1 |w 1| * w 0 = max 1 |w' 1| * w' 0 := congrFun h 0
  have h2 : max 1 |w 1| * w 2 = max 1 |w' 1| * w' 2 := congrFun h 2
  rw [h1] at h0 h2
  ext i
  fin_cases i
  exacts [mul_left_cancel₀ hm h0, h1, mul_left_cancel₀ hm h2]

/-- The stretching is surjective. -/
theorem surjective_shear : Function.Surjective shear := fun u =>
  ⟨![(max 1 |u 1|)⁻¹ * u 0, u 1, (max 1 |u 1|)⁻¹ * u 2], by
    have hm : max 1 |u 1| ≠ 0 := (one_pos.trans_le (le_max_left _ _)).ne'
    ext i
    fin_cases i <;> simp [shear, mul_inv_cancel_left₀ hm]⟩

/-- The stretching brings no point nearer to `0`. -/
theorem norm_le_norm_shear (w : Fin 3 → ℝ) : ‖w‖ ≤ ‖shear w‖ := by
  have h (i : Fin 3) (hi : shear w i = max 1 |w 1| * w i) : ‖w i‖ ≤ ‖shear w‖ := by
    refine le_trans ?_ (norm_le_pi_norm (shear w) i)
    rw [hi, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) ((le_max_left _ _).trans (le_abs_self _))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  fin_cases i
  exacts [h 0 rfl, norm_le_pi_norm (shear w) 1, h 2 rfl]

/-- The part of the boundary of the pyramid in a plane through a tangent at the apex. -/
def planeSection (b : ℝ) : Set ((Fin 3 → ℝ) × ℝ) :=
  {q | q ∈ pyramid (Fin 3 → ℝ) ∧ q.1 2 = 0 ∧ q.1 0 = b * (1 - q.2)}

/-- The vertical lines near the axis are carried into planes. -/
theorem toPyramid_shear_mem_planeSection_iff {b : ℝ} (hb : |b| < 1) (w : Fin 3 → ℝ) :
    toPyramid (shear w) ∈ planeSection b ↔ w 0 = b ∧ w 2 = 0 := by
  have hm : 0 < max 1 |w 1| := one_pos.trans_le (le_max_left _ _)
  have hM : 0 < max 1 ‖shear w‖ := one_pos.trans_le (le_max_left _ _)
  have hmem : toPyramid (shear w) ∈ pyramid (Fin 3 → ℝ) :=
    (range_toPyramid.subset (mem_range_self _)).1
  rw [planeSection, mem_ofPred_eq, and_iff_right hmem, and_comm,
    show (toPyramid (shear w)).1 2 = (max 1 ‖shear w‖)⁻¹ ^ 2 * (max 1 |w 1| * w 2) from rfl,
    show (toPyramid (shear w)).1 0 = (max 1 ‖shear w‖)⁻¹ ^ 2 * (max 1 |w 1| * w 0) from rfl,
    toPyramid, sub_sub_cancel, mul_eq_zero_iff_left (pow_ne_zero 2 (inv_ne_zero hM.ne')),
    mul_eq_zero_iff_left hm.ne']
  refine and_congr_left fun hw => ?_
  have hnorm : max 1 ‖shear w‖ = max 1 |w 1| * max 1 |w 0| := by
    refine le_antisymm (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)) ?_
    · fin_cases i
      · simp [shear, abs_of_pos hm]
      · exact (le_max_right 1 |w 1|).trans (le_mul_of_one_le_right hm.le (le_max_left _ _))
      · simp [shear, hw]
    · rw [mul_max_of_nonneg _ _ hm.le, mul_one]
      refine max_le (max_le_max le_rfl (norm_le_pi_norm (shear w) 1))
        (le_trans ?_ ((norm_le_pi_norm (shear w) 0).trans (le_max_right _ _)))
      simp [shear, abs_of_pos hm]
  have hk : 0 < max 1 |w 0| := one_pos.trans_le (le_max_left _ _)
  have key : (max 1 ‖shear w‖)⁻¹ ^ 2 * (max 1 |w 1| * w 0) = b * (max 1 ‖shear w‖)⁻¹ ↔
      w 0 = b * max 1 |w 0| := by
    rw [hnorm]
    field_simp
  rw [key]
  constructor
  · intro h
    rcases le_total |w 0| 1 with h1 | h1
    · rwa [max_eq_left h1, mul_one] at h
    · rw [max_eq_right h1] at h
      have := congrArg abs h
      rw [abs_mul, abs_abs] at this
      nlinarith
  · rintro rfl
    rw [max_eq_left hb.le, mul_one]

end Shear

section Polyhedra

open Canon in
/-- The boundary of the pyramid over a cube is a compact polyhedron. -/
theorem isCompactPolyhedron_pyramid : IsCompactPolyhedron (pyramid (Fin 3 → ℝ)) := by
  have hbox : IsCompactPolyhedron (Icc (-1 : Fin 3 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine isCompactPolyhedron_prod (isCompactPolyhedron_Icc _ _) ?_
    rw [← segment_eq_Icc zero_le_one, ← convexHull_pair]
    exact isCompactPolyhedron_convexHull (by simp)
  have hf : IsPiecewiseAffineOn (fun q : (Fin 3 → ℝ) × ℝ => (q.2, ‖q.1‖)) univ :=
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).toContinuousAffineMap univ).prodMk
      ((Ends.isPiecewiseAffineOn_norm univ).comp (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).toContinuousAffineMap univ) (mapsTo_univ _ _))
  have hg : IsPiecewiseAffineOn (fun r : ℝ × ℝ => min r.1 (1 - r.1 - r.2)) univ :=
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap univ).min
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ (ℝ × ℝ) 1 -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap) univ)
  convert isCompactPolyhedron_level hbox ((hg.comp hf (mapsTo_univ _ _)).mono (subset_univ _))
    using 1
  ext ⟨y, h⟩
  refine (and_iff_right_of_imp fun hq : min h (1 - h - ‖y‖) = 0 => ?_).symm
  have h1 : 0 ≤ h := hq.ge.trans (min_le_left _ _)
  have h2 : 0 ≤ 1 - h - ‖y‖ := hq.ge.trans (min_le_right _ _)
  have hy (i) := abs_le.1 ((norm_le_pi_norm y i).trans (show ‖y‖ ≤ 1 by linarith))
  exact ⟨⟨fun i => (hy i).1, fun i => (hy i).2⟩, h1, by linarith [norm_nonneg y]⟩

open Canon in
/-- A plane section of the boundary of the pyramid is a compact polyhedron. -/
theorem isCompactPolyhedron_planeSection (b : ℝ) : IsCompactPolyhedron (planeSection b) := by
  have key (l : (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ) (c : ℝ) {X : Set ((Fin 3 → ℝ) × ℝ)}
      (hX : IsCompactPolyhedron X) : IsCompactPolyhedron {q | q ∈ X ∧ l q = c} := by
    convert isCompactPolyhedron_level hX (isPiecewiseAffineOn_continuousAffineMap
      (l.toContinuousAffineMap - ContinuousAffineMap.const ℝ ((Fin 3 → ℝ) × ℝ) c) X) using 3
    simp [sub_eq_zero]
  convert key ((ContinuousLinearMap.proj 0).comp (.fst ℝ (Fin 3 → ℝ) ℝ) + b • .snd ℝ (Fin 3 → ℝ) ℝ)
    b (key ((ContinuousLinearMap.proj 2).comp (.fst ℝ (Fin 3 → ℝ) ℝ)) 0 isCompactPolyhedron_pyramid)
    using 1
  ext q
  rw [planeSection, mem_ofPred_eq, ← and_assoc, mul_one_sub, eq_sub_iff_add_eq]
  rfl

end Polyhedra

section Sphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (p : E3) (A : E3 ≃L[ℝ] (Fin 3 → ℝ))

/-- The inversion at `p`, in linear coordinates. -/
def invertAt (x : E3) : Fin 3 → ℝ := ‖x - p‖⁻¹ ^ 2 • A (x - p)

/-- The inversion, with `p` sent to `0`, is bijective. -/
theorem bijective_invertAt : Function.Bijective (invertAt p A) := by
  have h : Function.Involutive fun z : E3 => ‖z‖⁻¹ ^ 2 • z := fun z => by
    rcases eq_or_ne ‖z‖ 0 with hz | hz
    · simp [norm_eq_zero.1 hz]
    · simp only [norm_smul, norm_pow, norm_inv, norm_norm, smul_smul]
      rw [show (‖z‖⁻¹ ^ 2 * ‖z‖)⁻¹ ^ 2 * ‖z‖⁻¹ ^ 2 = 1 by field_simp, one_smul]
  have he : invertAt p A = A ∘ (fun z => ‖z‖⁻¹ ^ 2 • z) ∘ fun x => x - p := by
    ext1 x
    simp [invertAt]
  exact he ▸ A.bijective.comp (h.bijective.comp (Equiv.subRight p).bijective)

/-- The centre of the inversion is sent to `0`. -/
theorem invertAt_self : invertAt p A p = 0 := by simp [invertAt]

open Classical in
/-- The map from the one-point compactification of space to the boundary of the pyramid that sends
`p` to the apex and the point at infinity to `0`. -/
def sphereMap (x : OnePoint E3) : (Fin 3 → ℝ) × ℝ :=
  x.elim 0 fun x => if x = p then (0, 1) else toPyramid (shear (invertAt p A x))

/-- The value at a point of space other than `p`. -/
theorem sphereMap_coe_of_ne {x : E3} (hx : x ≠ p) :
    sphereMap p A x = toPyramid (shear (invertAt p A x)) := if_neg hx

/-- The value at `p` is the apex. -/
theorem sphereMap_self : sphereMap p A p = (0, 1) := if_pos rfl

/-- The map from the one-point compactification is continuous. -/
theorem continuous_sphereMap : Continuous (sphereMap p A) := by
  have hA (x : E3) : ‖invertAt p A x‖ = ‖x - p‖⁻¹ ^ 2 * ‖A (x - p)‖ := by
    rw [invertAt, norm_smul, norm_pow, norm_inv, norm_norm]
  refine (OnePoint.continuous_iff _).2 ⟨?_, continuous_iff_continuousAt.2 fun x => ?_⟩
  · rw [coclosedCompact_eq_cocompact]
    have h : Tendsto (invertAt p A) (cocompact E3) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun x => ‖(A : E3 →L[ℝ] Fin 3 → ℝ)‖ * (dist x p)⁻¹)
        (fun x => ?_) ?_
      · rw [hA, dist_eq_norm]
        refine (mul_le_mul_of_nonneg_left ((A : E3 →L[ℝ] Fin 3 → ℝ).le_opNorm (x - p))
          (by positivity)).trans_eq ?_
        rcases eq_or_ne ‖x - p‖ 0 with h | h
        · simp [h]
        · field_simp
      · simpa using (tendsto_dist_right_cocompact_atTop p).inv_tendsto_atTop.const_mul
          ‖(A : E3 →L[ℝ] Fin 3 → ℝ)‖
    have h2 := ((continuous_toPyramid.comp continuous_shear).tendsto 0).comp h
    rw [Function.comp_apply, shear_zero, toPyramid_zero] at h2
    exact h2.congr' (mem_of_superset isCompact_singleton.compl_mem_cocompact
      fun x (hx : x ≠ p) => (sphereMap_coe_of_ne p A hx).symm)
  · rcases eq_or_ne x p with rfl | hx
    · rw [ContinuousAt, tendsto_iff_dist_tendsto_zero, sphereMap_self]
      refine squeeze_zero (g := fun y => ‖(A.symm : (Fin 3 → ℝ) →L[ℝ] E3)‖ * ‖y - x‖)
        (fun _ => dist_nonneg) (fun y => ?_) ?_
      · rcases eq_or_ne y x with rfl | hy
        · simp [sphereMap_self]
        rw [sphereMap_coe_of_ne x A hy]
        refine (dist_toPyramid_le _).trans ?_
        have hy' : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
        rw [inv_le_iff_one_le_mul₀ (one_pos.trans_le (le_max_left _ _))]
        have h1 := (A.symm : (Fin 3 → ℝ) →L[ℝ] E3).le_opNorm (A (y - x))
        have h2 : ‖invertAt x A y‖ ≤ max 1 ‖shear (invertAt x A y)‖ :=
          (norm_le_norm_shear _).trans (le_max_right _ _)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
        rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] at h1
        rw [hA]
        field_simp
        exact h1
      · have : Continuous fun y => ‖(A.symm : (Fin 3 → ℝ) →L[ℝ] E3)‖ * ‖y - x‖ := by fun_prop
        simpa using this.tendsto x
    · refine ContinuousAt.congr (f := fun x => toPyramid (shear (invertAt p A x))) ?_
        ((eventually_ne_nhds hx).mono fun y hy => (sphereMap_coe_of_ne p A hy).symm)
      refine (continuous_toPyramid.comp continuous_shear).continuousAt.comp ?_
      have : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
      unfold invertAt
      fun_prop (disch := assumption)

/-- The map from the one-point compactification is injective. -/
theorem injective_sphereMap : Function.Injective (sphereMap p A) := by
  have hi : sphereMap p A OnePoint.infty = 0 := rfl
  have h0 (x : E3) : sphereMap p A x ≠ 0 := by
    rcases eq_or_ne x p with rfl | hx
    · simp [sphereMap_self]
    · rw [sphereMap_coe_of_ne p A hx, ← toPyramid_zero, ← shear_zero]
      exact fun h => hx ((bijective_invertAt p A).1 ((injective_shear (injective_toPyramid h)).trans
        (invertAt_self p A).symm))
  have h1 {x : E3} (hx : x ≠ p) : sphereMap p A x ≠ (0, 1) := by
    rw [sphereMap_coe_of_ne p A hx]
    exact fun h => (range_toPyramid.subset (mem_range_self _)).2 h
  intro x y h
  induction x with
  | infty =>
    induction y with
    | infty => rfl
    | coe y => exact absurd (h.symm.trans hi) (h0 y)
  | coe x =>
    induction y with
    | infty => exact absurd (h.trans hi) (h0 x)
    | coe y =>
      rcases eq_or_ne x p with rfl | hx
      · by_contra! hxy
        exact h1 (fun h => hxy (congrArg _ h.symm)) (h.symm.trans (sphereMap_self x A))
      · rcases eq_or_ne y p with rfl | hy
        · exact absurd (h.trans (sphereMap_self y A)) (h1 hx)
        · rw [sphereMap_coe_of_ne p A hx, sphereMap_coe_of_ne p A hy] at h
          exact congrArg _ ((bijective_invertAt p A).1 (injective_shear (injective_toPyramid h)))

/-- The map from the one-point compactification takes every point of the boundary of the pyramid as
a value. -/
theorem range_sphereMap : range (sphereMap p A) = pyramid (Fin 3 → ℝ) := by
  refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun q hq => ?_
  · induction x with
    | infty => exact show min (0 : ℝ) (1 - 0 - ‖(0 : Fin 3 → ℝ)‖) = 0 by simp
    | coe x =>
      rcases eq_or_ne x p with rfl | hx
      · rw [sphereMap_self]
        exact show min (1 : ℝ) (1 - 1 - ‖(0 : Fin 3 → ℝ)‖) = 0 by simp
      · exact sphereMap_coe_of_ne p A hx ▸ (range_toPyramid.subset (mem_range_self _)).1
  · rcases eq_or_ne q (0, 1) with rfl | h1
    · exact ⟨p, sphereMap_self p A⟩
    obtain ⟨u, rfl⟩ := range_toPyramid.ge ⟨hq, h1⟩
    obtain ⟨w, rfl⟩ := surjective_shear u
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨OnePoint.infty, by rw [shear_zero, toPyramid_zero]; rfl⟩
    · obtain ⟨x, rfl⟩ := (bijective_invertAt p A).2 w
      exact ⟨x, sphereMap_coe_of_ne p A fun hx => hw (hx ▸ invertAt_self p A)⟩

/-- Equidistance from a centre, seen from one of the points. -/
theorem dist_eq_dist_iff {x p c : E3} :
    dist x c = dist p c ↔ ‖x - p‖ ^ 2 = 2 * inner ℝ (x - p) (c - p) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm, norm_sub_rev p,
    ← sub_sub_sub_cancel_right x c p, norm_sub_sq_real, add_eq_right, sub_eq_zero]

/-- A horizontal vector other than `0` has a coordinate other than `0`. -/
theorem sq_add_sq_ne_zero {e : E3} (he : e 2 = 0) (hne : e ≠ 0) : e 0 ^ 2 + e 1 ^ 2 ≠ 0 :=
  fun h => hne (by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    ext i
    fin_cases i
    exacts [pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2, he])

/-- Two circles of the plane `z = 0` through `p` that meet nowhere else have centres on one line
through `p`. -/
theorem exists_eq_smul_of_inter_eq {p c c' : E3} (hp : p 2 = 0) (hc : c 2 = 0) (hc' : c' 2 = 0)
    (hne : c' ≠ p) (h : {x : E3 | x 2 = 0 ∧ dist x c = dist p c} ∩
      {x | x 2 = 0 ∧ dist x c' = dist p c'} = {p}) : ∃ a : ℝ, c - p = a • (c' - p) := by
  -- a second common point, if the centres are not in line with `p`
  set d := (c - p) 0 * (c' - p) 1 - (c - p) 1 * (c' - p) 0
  set q : E3 := !₂[(c' - p) 1 - (c - p) 1, (c - p) 0 - (c' - p) 0, 0]
  have hq : inner ℝ q (c - p) = d ∧ inner ℝ q (c' - p) = d := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, q, d]
    constructor <;> simp <;> ring
  have hx (c : E3) (h : inner ℝ q (c - p) = d) :
      dist (p + (2 * d / ‖q‖ ^ 2) • q) c = dist p c := by
    rw [dist_eq_dist_iff, add_sub_cancel_left, inner_smul_left, h, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    rcases eq_or_ne ‖q‖ 0 with h0 | h0
    · simp [h0]
    · simp
      field_simp
  have hd : d = 0 := by
    have hx2 : (p + (2 * d / ‖q‖ ^ 2) • q) 2 = 0 := by simp [hp, q]
    have h0 := h.subset ⟨⟨hx2, hx c hq.1⟩, hx2, hx c' hq.2⟩
    by_cases hq0 : q = 0
    · rw [← hq.1, hq0, inner_zero_left]
    · simpa [hq0] using h0
  have hne' := sq_add_sq_ne_zero (e := c' - p) (by simp [hc', hp]) (sub_ne_zero.2 hne)
  refine ⟨((c - p) 0 * (c' - p) 0 + (c - p) 1 * (c' - p) 1) /
    ((c' - p) 0 ^ 2 + (c' - p) 1 ^ 2), ?_⟩
  ext i
  fin_cases i
  · change (c - p) 0 = _ / _ * (c' - p) 0
    rw [div_mul_eq_mul_div, eq_div_iff hne']
    linear_combination (c' - p) 1 * hd
  · change (c - p) 1 = _ / _ * (c' - p) 1
    rw [div_mul_eq_mul_div, eq_div_iff hne']
    linear_combination -(c' - p) 0 * hd
  · simp [hc, hc', hp]

/-- Coordinates of space, the first of them the product with a given horizontal vector. -/
theorem exists_coordinates {e : E3} (he : e 2 = 0) (hne : e ≠ 0) :
    ∃ A : E3 ≃L[ℝ] (Fin 3 → ℝ), ∀ x, A x 0 = inner ℝ x e ∧ A x 2 = x 2 := by
  let π (i : Fin 3) : E3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)
  let f : E3 →ₗ[ℝ] Fin 3 → ℝ :=
    LinearMap.pi ![innerₗ E3 e, e 0 • π 1 - e 1 • π 0, π 2]
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    have h0 : inner ℝ e x = 0 := congrFun hx 0
    have h1 : e 0 * x 1 - e 1 * x 0 = 0 := congrFun hx 1
    have h2 : x 2 = 0 := congrFun hx 2
    have h4 : x 0 * e 0 + x 1 * e 1 = 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_three, h2] using h0
    have h5 : x 0 = 0 := (mul_eq_zero_iff_left (sq_add_sq_ne_zero he hne)).1
      (by linear_combination e 0 * h4 - e 1 * h1)
    have h6 : x 1 = 0 := (mul_eq_zero_iff_left (sq_add_sq_ne_zero he hne)).1
      (by linear_combination e 1 * h4 + e 0 * h1)
    ext i
    fin_cases i
    exacts [h5, h6, h2]
  exact ⟨(LinearMap.linearEquivOfInjective f hf (by simp)).toContinuousLinearEquiv, fun x =>
    ⟨real_inner_comm x e, rfl⟩⟩

/-- The circles of a wedge are given by one linear function. -/
theorem exists_direction {g : ℕ} {p : E3} {c : Fin g → E3} (hp : p 2 = 0)
    (hc : ∀ i, c i 2 = 0 ∧ c i ≠ p)
    (h : ∀ i j, i ≠ j → {x | x 2 = 0 ∧ dist x (c i) = dist p (c i)} ∩
      {x | x 2 = 0 ∧ dist x (c j) = dist p (c j)} = {p}) :
    ∃ e : E3, e 2 = 0 ∧ e ≠ 0 ∧ ∀ i, ∃ b : ℝ, b ≠ 0 ∧ |b| < 1 ∧ e = (2 * b) • (c i - p) := by
  rcases g with _ | g
  · exact ⟨EuclideanSpace.single 0 1, by simp, by simp, fun i => i.elim0⟩
  have ha (i) : ∃ a : ℝ, c 0 - p = a • (c i - p) := by
    rcases eq_or_ne 0 i with rfl | hi
    · exact ⟨1, (one_smul ℝ _).symm⟩
    · exact exists_eq_smul_of_inter_eq hp (hc 0).1 (hc i).1 (hc i).2 (h 0 i hi)
  choose a ha using ha
  have h0 : c 0 - p ≠ 0 := sub_ne_zero.2 (hc 0).2
  have hs : 0 < 1 + ∑ j, |a j| := by positivity
  refine ⟨(1 + ∑ j, |a j|)⁻¹ • (c 0 - p), by simp [(hc 0).1, hp],
    smul_ne_zero (inv_ne_zero hs.ne') h0, fun i => ⟨(1 + ∑ j, |a j|)⁻¹ * a i / 2, ?_, ?_, ?_⟩⟩
  · have : a i ≠ 0 := fun h => h0 (by rw [ha i, h, zero_smul])
    positivity
  · rw [abs_div, abs_mul, abs_inv, abs_of_pos hs, abs_two, div_lt_one two_pos, inv_mul_lt_iff₀ hs]
    linarith [Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i),
      abs_nonneg (a i)]
  · rw [mul_div_cancel₀ _ two_ne_zero, mul_smul, ← ha i]

/-- **A planar wedge of round circles is piecewise linear in a polyhedral sphere.**  The one-point
compactification of space is homeomorphic to a compact polyhedron, the boundary of a pyramid over a
cube, in which the wedge is a compact polyhedron. -/
theorem exists_homeomorph_polyhedron {g : ℕ} {Γ : Set E3}
    (h : Manifold3.IsPlanarCircleWedge g Γ) :
    ∃ (S P : Set (EuclideanSpace ℝ (Fin 4))) (Θ : OnePoint E3 ≃ₜ S), IsCompactPolyhedron S ∧
      IsCompactPolyhedron P ∧ Subtype.val '' (Θ '' ((↑) '' Γ)) = P := by
  have key : ∃ (S P : Set ((Fin 3 → ℝ) × ℝ)) (Θ : OnePoint E3 ≃ₜ S), IsCompactPolyhedron S ∧
      IsCompactPolyhedron P ∧ Subtype.val '' (Θ '' ((↑) '' Γ)) = P := by
    obtain ⟨p, c, hp, hc, hcc, rfl⟩ := h
    obtain ⟨e, he, hne, hb⟩ := exists_direction hp hc hcc
    obtain ⟨A, hA⟩ := exists_coordinates he hne
    choose b hb0 hb1 hbe using hb
    have hbij : Function.Bijective (codRestrict (sphereMap p A) (pyramid (Fin 3 → ℝ)) fun x =>
        (range_sphereMap p A).subset (mem_range_self x)) :=
      ⟨(injective_sphereMap p A).codRestrict _, fun ⟨q, hq⟩ => by
        obtain ⟨x, rfl⟩ := (range_sphereMap p A).ge hq
        exact ⟨x, rfl⟩⟩
    refine ⟨pyramid (Fin 3 → ℝ), insert (0, 1) (⋃ i, planeSection (b i)),
      Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ hbij)
        ((continuous_sphereMap p A).codRestrict _), isCompactPolyhedron_pyramid, ?_, ?_⟩
    · have := isCompactPolyhedron_iUnion fun i => isCompactPolyhedron_planeSection (b i)
      have h1 := isCompactPolyhedron_convexHull (finite_singleton ((0, 1) : (Fin 3 → ℝ) × ℝ))
      rw [convexHull_singleton] at h1
      exact isCompactPolyhedron_union h1 this
    · have key (x : OnePoint E3) : sphereMap p A x ∈ insert (0, 1) (⋃ i, planeSection (b i)) ↔
          x ∈ ((↑) '' insert p (⋃ i, {x : E3 | x 2 = 0 ∧ dist x (c i) = dist p (c i)}) :
            Set (OnePoint E3)) := by
        induction x with
        | infty =>
          refine iff_of_false ?_ (by simp)
          rintro (h | h)
          · exact zero_ne_one (congrArg Prod.snd h)
          · obtain ⟨i, -, -, h⟩ := mem_iUnion.1 h
            exact hb0 i (by simpa [sphereMap] using h.symm)
        | coe x =>
          rw [OnePoint.coe_injective.mem_set_image]
          rcases eq_or_ne x p with rfl | hx
          · exact iff_of_true (.inl (sphereMap_self x A)) (.inl rfl)
          rw [sphereMap_coe_of_ne p A hx, mem_insert_iff, mem_insert_iff, or_iff_right hx,
            or_iff_right fun h : toPyramid _ = _ => (range_toPyramid.subset (mem_range_self _)).2 h,
            mem_iUnion, mem_iUnion]
          refine exists_congr fun i => ?_
          have h1 : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
          have h2 : invertAt p A x 2 = 0 ↔ x 2 = 0 := by simp [invertAt, hA, h1, hp]
          have h3 : invertAt p A x 0 = ‖x - p‖⁻¹ ^ 2 * (2 * b i * inner ℝ (x - p) (c i - p)) := by
            rw [invertAt, Pi.smul_apply, (hA _).1, ← real_inner_smul_right, ← hbe i, smul_eq_mul]
          rw [toPyramid_shear_mem_planeSection_iff (hb1 i), h2, and_comm, mem_ofPred_eq,
            dist_eq_dist_iff, h3]
          refine and_congr_right fun _ => ?_
          have := hb0 i
          field_simp
          exact eq_comm
      rw [image_image]
      refine Subset.antisymm (image_subset_iff.2 fun x hx => (key x).2 hx) fun q hq => ?_
      have hq' : q ∈ range (sphereMap p A) := by
        rcases hq with rfl | hq
        · exact ⟨p, sphereMap_self p A⟩
        · exact (range_sphereMap p A).ge (mem_iUnion.1 hq).choose_spec.1
      obtain ⟨x, rfl⟩ := hq'
      exact ⟨x, (key x).1 hq, rfl⟩
  obtain ⟨S, P, Θ, hS, hP, h⟩ := key
  let φ : ((Fin 3 → ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := .ofFinrankEq (by simp)
  have hφ (X) : Canon.IsPiecewiseAffineOn φ X := Canon.isPiecewiseAffineOn_continuousAffineMap
    (φ : (Fin 3 → ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)).toContinuousAffineMap X
  refine ⟨φ '' S, φ '' P, Θ.trans (φ.toHomeomorph.image S), isCompactPolyhedron_image hS (hφ S),
    isCompactPolyhedron_image hP (hφ P), ?_⟩
  rw [← h]
  simp only [image_image]
  rfl

end Sphere

end Supplements.RegularNeighbourhood.Wedge
