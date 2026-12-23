import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Discs with holes for composing pieces

The composing piece of a connected sum of knots is a circle bundle over a disc with one hole for
each summand. Here is the planar part: a pattern of compact holes in the open unit disc, each with
a collared circle, closed under putting two patterns side by side in the two halves of the disc.

## Main definitions

* `Canon.CompositeExterior.PlanarPattern`: the holes, their circles and collars.
* `Canon.CompositeExterior.PlanarPattern.annulus`: one round hole.
* `Canon.CompositeExterior.PlanarPattern.conj`: the mirror image.
* `Canon.CompositeExterior.PlanarPattern.sum`: two patterns in the two halves of the disc.
-/

noncomputable section

open Metric Set Function Topology

namespace Canon.CompositeExterior

/-- Half the width of the unit disc at height `y`. -/
def halfWidth (y : ℝ) : ℝ := √(1 - y ^ 2)

@[fun_prop] theorem continuous_halfWidth : Continuous halfWidth := by
  unfold halfWidth; fun_prop

theorem halfWidth_nonneg (y : ℝ) : 0 ≤ halfWidth y := Real.sqrt_nonneg _

private theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem mem_ball_iff_abs_re_lt {z : ℂ} : z ∈ ball (0 : ℂ) 1 ↔ |z.re| < halfWidth z.im := by
  rw [halfWidth, Real.lt_sqrt (abs_nonneg _), sq_abs, mem_ball_zero_iff,
    ← pow_lt_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, norm_sq_eq]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem mem_closedBall_iff_abs_re_le {z : ℂ} :
    z ∈ closedBall (0 : ℂ) 1 ↔ |z.im| ≤ 1 ∧ |z.re| ≤ halfWidth z.im := by
  rw [mem_closedBall_zero_iff, ← pow_le_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, norm_sq_eq]
  constructor
  · intro h
    have hy : |z.im| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    refine ⟨hy, (Real.le_sqrt (abs_nonneg _) ?_).2 ?_⟩
    · nlinarith
    · rw [sq_abs]; linarith
  · rintro ⟨hy, hx⟩
    have h1 : z.im ^ 2 ≤ 1 := by simpa using (sq_le_one_iff_abs_le_one _).2 hy
    have := (Real.le_sqrt (abs_nonneg _) (by linarith)).1 hx
    rw [sq_abs] at this
    linarith

theorem mem_sphere_iff_abs_re_eq {z : ℂ} :
    z ∈ sphere (0 : ℂ) 1 ↔ |z.im| ≤ 1 ∧ |z.re| = halfWidth z.im := by
  rw [← closedBall_sdiff_ball, mem_sdiff, mem_closedBall_iff_abs_re_le, mem_ball_iff_abs_re_lt,
    not_lt]
  exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2.ge⟩⟩

/-- The plane squeezed along horizontal lines: the unit disc goes to its left half, the left
semicircle stays and the right one goes straight across to the vertical diameter. -/
def toLeftHalf : ℂ ≃ₜ ℂ where
  toFun z := ⟨(z.re - halfWidth z.im) / 2, z.im⟩
  invFun z := ⟨2 * z.re + halfWidth z.im, z.im⟩
  left_inv z := Complex.ext (by dsimp only; ring) rfl
  right_inv z := Complex.ext (by dsimp only; ring) rfl
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => ((z.re - halfWidth z.im) / 2, z.im)) (by fun_prop)
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => (2 * z.re + halfWidth z.im, z.im)) (by fun_prop)

/-- The mirror image of `toLeftHalf`: the unit disc goes to its right half. -/
def toRightHalf : ℂ ≃ₜ ℂ where
  toFun z := ⟨(z.re + halfWidth z.im) / 2, z.im⟩
  invFun z := ⟨2 * z.re - halfWidth z.im, z.im⟩
  left_inv z := Complex.ext (by dsimp only; ring) rfl
  right_inv z := Complex.ext (by dsimp only; ring) rfl
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => ((z.re + halfWidth z.im) / 2, z.im)) (by fun_prop)
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => (2 * z.re - halfWidth z.im, z.im)) (by fun_prop)

@[simp] theorem toLeftHalf_re (z : ℂ) : (toLeftHalf z).re = (z.re - halfWidth z.im) / 2 := rfl
@[simp] theorem toLeftHalf_im (z : ℂ) : (toLeftHalf z).im = z.im := rfl
@[simp] theorem toRightHalf_re (z : ℂ) : (toRightHalf z).re = (z.re + halfWidth z.im) / 2 := rfl
@[simp] theorem toRightHalf_im (z : ℂ) : (toRightHalf z).im = z.im := rfl

theorem toLeftHalf_mem_ball {z : ℂ} (h : z ∈ ball (0 : ℂ) 1) :
    toLeftHalf z ∈ ball (0 : ℂ) 1 ∧ (toLeftHalf z).re < 0 := by
  rw [mem_ball_iff_abs_re_lt] at h ⊢
  simp only [toLeftHalf_re, toLeftHalf_im, abs_lt] at h ⊢
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem toRightHalf_mem_ball {z : ℂ} (h : z ∈ ball (0 : ℂ) 1) :
    toRightHalf z ∈ ball (0 : ℂ) 1 ∧ 0 < (toRightHalf z).re := by
  rw [mem_ball_iff_abs_re_lt] at h ⊢
  simp only [toRightHalf_re, toRightHalf_im, abs_lt] at h ⊢
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem toLeftHalf_mem_closedBall {z : ℂ} (h : z ∈ closedBall (0 : ℂ) 1) :
    toLeftHalf z ∈ closedBall (0 : ℂ) 1 ∧ (toLeftHalf z).re ≤ 0 := by
  rw [mem_closedBall_iff_abs_re_le] at h ⊢
  simp only [toLeftHalf_re, toLeftHalf_im, abs_le] at h ⊢
  exact ⟨⟨h.1, by linarith, by linarith⟩, by linarith⟩

theorem toRightHalf_mem_closedBall {z : ℂ} (h : z ∈ closedBall (0 : ℂ) 1) :
    toRightHalf z ∈ closedBall (0 : ℂ) 1 ∧ 0 ≤ (toRightHalf z).re := by
  rw [mem_closedBall_iff_abs_re_le] at h ⊢
  simp only [toRightHalf_re, toRightHalf_im, abs_le] at h ⊢
  exact ⟨⟨h.1, by linarith, by linarith⟩, by linarith⟩

theorem toLeftHalf_of_mem_sphere {z : ℂ} (h : z ∈ sphere (0 : ℂ) 1) :
    (z.re ≤ 0 → toLeftHalf z = z) ∧ (0 ≤ z.re → toLeftHalf z = ⟨0, z.im⟩) := by
  obtain ⟨-, hw⟩ := mem_sphere_iff_abs_re_eq.1 h
  refine ⟨fun hr => ?_, fun hr => ?_⟩ <;> refine Complex.ext ?_ rfl <;>
    rw [toLeftHalf_re, ← hw]
  · rw [abs_of_nonpos hr]; ring
  · rw [abs_of_nonneg hr]; ring

theorem toRightHalf_of_mem_sphere {z : ℂ} (h : z ∈ sphere (0 : ℂ) 1) :
    (0 ≤ z.re → toRightHalf z = z) ∧ (z.re ≤ 0 → toRightHalf z = ⟨0, z.im⟩) := by
  obtain ⟨-, hw⟩ := mem_sphere_iff_abs_re_eq.1 h
  refine ⟨fun hr => ?_, fun hr => ?_⟩ <;> refine Complex.ext ?_ rfl <;>
    rw [toRightHalf_re, ← hw]
  · rw [abs_of_nonneg hr]; ring
  · rw [abs_of_nonpos hr]; ring

/-- The two squeezed discs meet in the vertical diameter only, where mirror images are glued. -/
theorem eq_of_toLeftHalf_eq_toRightHalf {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) (h : toLeftHalf a = toRightHalf b) :
    a ∈ sphere (0 : ℂ) 1 ∧ 0 ≤ a.re ∧ b ∈ sphere (0 : ℂ) 1 ∧ b = -starRingEnd ℂ a := by
  obtain ⟨ha1, ha2⟩ := mem_closedBall_iff_abs_re_le.1 ha
  obtain ⟨hb1, hb2⟩ := mem_closedBall_iff_abs_re_le.1 hb
  have him : a.im = b.im := by simpa using congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [toLeftHalf_re, toRightHalf_re, ← him] at hre
  rw [← him, abs_le] at hb2
  rw [abs_le] at ha2
  have h0 := halfWidth_nonneg a.im
  have e1 : a.re = halfWidth a.im := by linarith
  have e2 : b.re = -halfWidth a.im := by linarith
  refine ⟨mem_sphere_iff_abs_re_eq.2 ⟨ha1, by rw [e1, abs_of_nonneg h0]⟩, e1 ▸ h0,
    mem_sphere_iff_abs_re_eq.2 ⟨hb1, by rw [e2, ← him, abs_neg, abs_of_nonneg h0]⟩,
    Complex.ext ?_ ?_⟩
  · simp [e1, e2]
  · simp [him]

/-- Finitely many disjoint compact holes in the open unit disc, each with a circle in it and a
collar of the circle outside the holes, such that the disc without the holes is path connected
and becomes closed when the circles are added. -/
structure PlanarPattern (ι : Type*) where
  /-- The holes. -/
  hole : ι → Set ℂ
  isCompact_hole : ∀ i, IsCompact (hole i)
  hole_subset : ∀ i, hole i ⊆ ball 0 1
  disjoint_hole : Pairwise fun i j => Disjoint (hole i) (hole j)
  /-- The collars of the circles. -/
  collar : ι → C(Circle × unitInterval, ℂ)
  collar_injective : ∀ i, Injective (collar i)
  collar_zero_mem : ∀ i z, collar i (z, 0) ∈ hole i
  collar_mem : ∀ i z t, t ≠ 0 → collar i (z, t) ∈ ball (0 : ℂ) 1 \ ⋃ j, hole j
  isPathConnected : IsPathConnected (ball (0 : ℂ) 1 \ ⋃ j, hole j)
  isClosed : IsClosed (sphere (0 : ℂ) 1 ∪ ((ball (0 : ℂ) 1 \ ⋃ j, hole j) ∪
    ⋃ j, range fun z => collar j (z, 0)))

namespace PlanarPattern

variable {ι κ : Type*} (P : PlanarPattern ι)

/-- The open disc without the holes. -/
def body : Set ℂ := ball (0 : ℂ) 1 \ ⋃ j, P.hole j

/-- The circle in a hole. -/
def circle (i : ι) : C(Circle, ℂ) := (P.collar i).comp ⟨fun z => (z, 0), by fun_prop⟩

/-- The disc without the holes, with its boundary circle and the circles in the holes. -/
def domain : Set ℂ := sphere (0 : ℂ) 1 ∪ (P.body ∪ ⋃ j, range (P.circle j))

theorem circle_apply (i : ι) (z : Circle) : P.circle i z = P.collar i (z, 0) := rfl

theorem circle_mem_hole (i : ι) (z : Circle) : P.circle i z ∈ P.hole i := P.collar_zero_mem i z

theorem circle_mem_ball (i : ι) (z : Circle) : P.circle i z ∈ ball (0 : ℂ) 1 :=
  P.hole_subset i (P.circle_mem_hole i z)

theorem circle_notMem_body (i : ι) (z : Circle) : P.circle i z ∉ P.body := fun h =>
  h.2 (mem_iUnion.2 ⟨i, P.circle_mem_hole i z⟩)

theorem circle_notMem_sphere (i : ι) (z : Circle) : P.circle i z ∉ sphere (0 : ℂ) 1 := fun h => by
  have := mem_ball.1 (P.circle_mem_ball i z)
  rw [mem_sphere.1 h] at this
  exact lt_irrefl _ this

theorem body_subset_domain : P.body ⊆ P.domain := fun _ h => Or.inr (Or.inl h)

theorem circle_mem_domain (i : ι) (z : Circle) : P.circle i z ∈ P.domain :=
  Or.inr (Or.inr (mem_iUnion.2 ⟨i, mem_range_self z⟩))

theorem coe_mem_domain (z : Circle) : (z : ℂ) ∈ P.domain := Or.inl z.2

theorem domain_subset : P.domain ⊆ closedBall (0 : ℂ) 1 := by
  rintro z (h | h | h)
  · exact sphere_subset_closedBall h
  · exact ball_subset_closedBall h.1
  · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 h
    exact ball_subset_closedBall (P.circle_mem_ball i w)

theorem isCompact_domain : IsCompact P.domain :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset P.isClosed P.domain_subset

theorem isOpen_body [Finite ι] : IsOpen P.body :=
  isOpen_ball.sdiff (isClosed_iUnion_of_finite fun i => (P.isCompact_hole i).isClosed)

/-- The holes keep away from the boundary circle. -/
theorem exists_radius [Finite ι] : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ i, P.hole i ⊆ ball (0 : ℂ) r := by
  obtain ⟨r, hr, h⟩ := exists_pos_lt_subset_ball one_pos
    (isCompact_iUnion P.isCompact_hole).isClosed (iUnion_subset P.hole_subset)
  exact ⟨r, hr, fun i => (subset_iUnion P.hole i).trans h⟩

/-- Every point of the boundary circle is joined to the body by a path in it and that point. -/
theorem exists_joinedIn_of_mem_sphere [Finite ι] {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) :
    ∃ q ∈ P.body, JoinedIn (insert p P.body) p q := by
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := P.exists_radius
  have hn : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  have hmem : ∀ t : ℝ, r ≤ t → t < 1 → (t : ℂ) * p ∈ P.body := fun t ht ht1 => by
    have hnt : ‖(t : ℂ) * p‖ = t := by
      rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    refine ⟨mem_ball_zero_iff.2 (by rw [hnt]; exact ht1), fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have := mem_ball_zero_iff.1 (hr i hi)
    rw [hnt] at this
    linarith
  refine ⟨(r : ℂ) * p, hmem r le_rfl hr1, JoinedIn.of_segment_subset ?_⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rcases eq_or_ne b 0 with rfl | hb0
  · obtain rfl : a = 1 := by linarith
    simp
  · refine Or.inr ?_
    rw [show a • p + b • ((r : ℂ) * p) = ((a + b * r : ℝ) : ℂ) * p by
      simp only [Complex.real_smul]; push_cast; ring]
    have hb' : 0 < b := lt_of_le_of_ne hb hb0.symm
    refine hmem _ ?_ ?_ <;> nlinarith

/-- The pattern with a single round hole about the centre. -/
def annulus : PlanarPattern Unit where
  hole _ := closedBall 0 (1 / 2)
  isCompact_hole _ := isCompact_closedBall _ _
  hole_subset _ := closedBall_subset_ball (by norm_num)
  disjoint_hole i j h := absurd (Subsingleton.elim i j) h
  collar _ := ⟨fun p => ((1 / 2 + p.2 / 4 : ℝ) : ℂ) * p.1, by fun_prop⟩
  collar_injective _ := fun p q h => by
    have hp : (0 : ℝ) < 1 / 2 + p.2 / 4 := by linarith [p.2.2.1]
    have hq : (0 : ℝ) < 1 / 2 + q.2 / 4 := by linarith [q.2.2.1]
    have hn := congrArg (‖·‖) h
    simp only [ContinuousMap.coe_mk, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hq] at hn
    refine Prod.ext (Circle.ext ?_) (Subtype.ext (by linarith))
    simp only [ContinuousMap.coe_mk, hn] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hq.ne') h
  collar_zero_mem _ z := by simp [Circle.norm_coe]
  collar_mem _ z t ht := by
    have ht0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm)
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hn : ‖((1 / 2 + t / 4 : ℝ) : ℂ) * (z : ℂ)‖ = 1 / 2 + t / 4 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    simp only [iUnion_const, mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      ContinuousMap.coe_mk, hn]
    exact ⟨by linarith, by linarith⟩
  isPathConnected := by
    rw [iUnion_const]
    have h : ball (0 : ℂ) 1 \ closedBall 0 (1 / 2) =
        (fun p : ℝ × ℝ => ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I))) ''
          (Ioo (1 / 2) 1 ×ˢ univ) := by
      ext z
      simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_image,
        mem_prod, mem_Ioo, mem_univ, and_true, Prod.exists]
      refine ⟨fun h => ⟨‖z‖, z.arg, ⟨h.2, h.1⟩, Complex.norm_mul_exp_arg_mul_I z⟩, ?_⟩
      rintro ⟨r, θ, ⟨h1, h2⟩, rfl⟩
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      exact ⟨h2, h1⟩
    rw [h]
    exact (((convex_Ioo (1 / 2 : ℝ) 1).prod (convex_univ (𝕜 := ℝ) (E := ℝ))).isPathConnected
      ⟨((3 / 4 : ℝ), (0 : ℝ)), ⟨by norm_num, by norm_num⟩, mem_univ _⟩).image (by fun_prop)
  isClosed := by
    refine (congrArg IsClosed (?_ : closedBall (0 : ℂ) 1 ∩ {z | 1 / 2 ≤ ‖z‖} = _)).mp
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    symm
    ext z
    simp only [iUnion_const, mem_union, mem_sphere_zero_iff_norm, mem_sdiff, mem_ball_zero_iff,
      mem_closedBall_zero_iff, mem_range, mem_inter_iff, mem_ofPred_eq, ContinuousMap.coe_mk,
      Set.Icc.coe_zero, zero_div,
      add_zero, not_le]
    constructor
    · rintro (h | h | ⟨w, rfl⟩)
      · exact ⟨h.le, by linarith⟩
      · exact ⟨h.1.le, h.2.le⟩
      · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]; norm_num
    · rintro ⟨h1, h2⟩
      rcases h1.eq_or_lt with h1 | h1
      · exact Or.inl h1
      rcases h2.eq_or_lt with h2 | h2
      · refine Or.inr (Or.inr ⟨Circle.exp z.arg, ?_⟩)
        rw [Circle.coe_exp, h2, Complex.norm_mul_exp_arg_mul_I]
      · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- The mirror image of a pattern in the real axis, with the circles turned round. -/
def conj : PlanarPattern ι :=
  have hbody : Complex.conjLIE '' P.body = ball (0 : ℂ) 1 \ ⋃ j, Complex.conjLIE '' P.hole j := by
    rw [body, image_sdiff Complex.conjLIE.injective, image_iUnion, LinearIsometryEquiv.image_ball,
      map_zero]
  { hole := fun i => Complex.conjLIE '' P.hole i
    isCompact_hole := fun i => (P.isCompact_hole i).image Complex.conjLIE.continuous
    hole_subset := fun i => (image_mono (P.hole_subset i)).trans (by simp)
    disjoint_hole := fun i j h => (disjoint_image_iff Complex.conjLIE.injective).2
      (P.disjoint_hole h)
    collar := fun i => ⟨fun p => Complex.conjLIE (P.collar i (p.1⁻¹, p.2)), by fun_prop⟩
    collar_injective := fun i p q h => by
      have := Prod.ext_iff.1 (P.collar_injective i (Complex.conjLIE.injective h))
      exact Prod.ext (inv_injective this.1) this.2
    collar_zero_mem := fun i z => mem_image_of_mem _ (P.collar_zero_mem i _)
    collar_mem := fun i z t ht => hbody ▸ mem_image_of_mem _ (P.collar_mem i _ t ht)
    isPathConnected := hbody ▸ P.isPathConnected.image Complex.conjLIE.continuous
    isClosed := by
      have h := Complex.conjLIE.toHomeomorph.isClosedMap _ P.isClosed
      simp only [LinearIsometryEquiv.coe_toHomeomorph, image_union, image_iUnion,
        LinearIsometryEquiv.image_sphere, map_zero] at h
      rw [← body, hbody] at h
      refine (congrArg IsClosed ?_).mp h
      refine congrArg _ (congrArg _ (iUnion_congr fun j => ?_))
      rw [← range_comp]
      ext z
      exact ⟨fun ⟨w, hw⟩ => ⟨w⁻¹, by simpa using hw⟩, fun ⟨w, hw⟩ => ⟨w⁻¹, by simpa using hw⟩⟩ }

theorem conj_circle (i : ι) (z : Circle) :
    P.conj.circle i z = starRingEnd ℂ (P.circle i z⁻¹) := rfl

variable (Q : PlanarPattern κ)

/-- The holes of two patterns in the two halves of the disc. -/
def sumHole : ι ⊕ κ → Set ℂ :=
  Sum.elim (fun i => toLeftHalf '' P.hole i) fun j => toRightHalf '' Q.hole j

theorem toLeftHalf_mem_sum_body {z : ℂ} (h : z ∈ P.body) :
    toLeftHalf z ∈ ball (0 : ℂ) 1 \ ⋃ j, P.sumHole Q j := by
  obtain ⟨hb, hn⟩ := toLeftHalf_mem_ball h.1
  refine ⟨hb, fun hu => ?_⟩
  obtain ⟨j | j, w, hw, e⟩ := mem_iUnion.1 hu
  · exact h.2 (mem_iUnion.2 ⟨j, toLeftHalf.injective e ▸ hw⟩)
  · have := (toRightHalf_mem_ball (Q.hole_subset j hw)).2
    rw [e] at this
    linarith

theorem toRightHalf_mem_sum_body {z : ℂ} (h : z ∈ Q.body) :
    toRightHalf z ∈ ball (0 : ℂ) 1 \ ⋃ j, P.sumHole Q j := by
  obtain ⟨hb, hn⟩ := toRightHalf_mem_ball h.1
  refine ⟨hb, fun hu => ?_⟩
  obtain ⟨j | j, w, hw, e⟩ := mem_iUnion.1 hu
  · have := (toLeftHalf_mem_ball (P.hole_subset j hw)).2
    rw [e] at this
    linarith
  · exact h.2 (mem_iUnion.2 ⟨j, toRightHalf.injective e ▸ hw⟩)

/-- A point of the diameter is outside the holes of two patterns in the halves of the disc. -/
theorem mem_sum_body_of_re_eq_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h0 : z.re = 0) :
    z ∈ ball (0 : ℂ) 1 \ ⋃ j, P.sumHole Q j := by
  refine ⟨hz, fun hu => ?_⟩
  obtain ⟨j | j, w, hw, rfl⟩ := mem_iUnion.1 hu
  · exact absurd h0 (toLeftHalf_mem_ball (P.hole_subset j hw)).2.ne
  · exact absurd h0 (toRightHalf_mem_ball (Q.hole_subset j hw)).2.ne'

/-- The body of two patterns in the halves of the disc: the two bodies and the open diameter. -/
theorem eq_or_mem_of_mem_sum_body {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ ⋃ j, P.sumHole Q j) :
    z ∈ toLeftHalf '' P.body ∨ z ∈ toRightHalf '' Q.body ∨ z.re = 0 := by
  have hb := mem_ball_iff_abs_re_lt.1 hz.1
  rw [abs_lt] at hb
  rcases lt_trichotomy z.re 0 with h | h | h
  · refine Or.inl ⟨toLeftHalf.symm z, ⟨mem_ball_iff_abs_re_lt.2 ?_, fun hu => ?_⟩,
      toLeftHalf.apply_symm_apply z⟩
    · show |2 * z.re + halfWidth z.im| < halfWidth z.im
      rw [abs_lt]; constructor <;> linarith
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      exact hz.2 (mem_iUnion.2 ⟨.inl i, _, hi, toLeftHalf.apply_symm_apply z⟩)
  · exact Or.inr (Or.inr h)
  · refine Or.inr (Or.inl ⟨toRightHalf.symm z, ⟨mem_ball_iff_abs_re_lt.2 ?_, fun hu => ?_⟩,
      toRightHalf.apply_symm_apply z⟩)
    · show |2 * z.re - halfWidth z.im| < halfWidth z.im
      rw [abs_lt]; constructor <;> linarith
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      exact hz.2 (mem_iUnion.2 ⟨.inr i, _, hi, toRightHalf.apply_symm_apply z⟩)

/-- The domain of two patterns in the halves of the disc is made of the two domains. -/
theorem sum_domain_eq {c : ι ⊕ κ → C(Circle, ℂ)}
    (hl : ∀ i z, c (.inl i) z = toLeftHalf (P.circle i z))
    (hr : ∀ j z, c (.inr j) z = toRightHalf (Q.circle j z)) :
    sphere (0 : ℂ) 1 ∪ ((ball (0 : ℂ) 1 \ ⋃ j, P.sumHole Q j) ∪ ⋃ j, range (c j)) =
      toLeftHalf '' P.domain ∪ toRightHalf '' Q.domain := by
  apply subset_antisymm
  · rintro z (hz | hz | hz)
    · rcases le_total z.re 0 with h | h
      · exact Or.inl ⟨z, Or.inl hz, (toLeftHalf_of_mem_sphere hz).1 h⟩
      · exact Or.inr ⟨z, Or.inl hz, (toRightHalf_of_mem_sphere hz).1 h⟩
    · rcases P.eq_or_mem_of_mem_sum_body Q hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | h
      · exact Or.inl ⟨w, P.body_subset_domain hw, rfl⟩
      · exact Or.inr ⟨w, Q.body_subset_domain hw, rfl⟩
      · have hb := mem_closedBall_iff_abs_re_le.1 (ball_subset_closedBall hz.1)
        let p : ℂ := ⟨halfWidth z.im, z.im⟩
        have hp : p ∈ sphere (0 : ℂ) 1 :=
          mem_sphere_iff_abs_re_eq.2 ⟨hb.1, abs_of_nonneg (halfWidth_nonneg _)⟩
        exact Or.inl ⟨p, Or.inl hp,
          ((toLeftHalf_of_mem_sphere hp).2 (halfWidth_nonneg _)).trans (Complex.ext h.symm rfl)⟩
    · obtain ⟨j | j, w, rfl⟩ := mem_iUnion.1 hz
      · exact Or.inl ⟨_, P.circle_mem_domain j w, (hl j w).symm⟩
      · exact Or.inr ⟨_, Q.circle_mem_domain j w, (hr j w).symm⟩
  · rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · rcases hz with hz | hz | hz
      · obtain ⟨hcb, -⟩ := toLeftHalf_mem_closedBall (sphere_subset_closedBall hz)
        rcases (mem_closedBall_zero_iff.1 hcb).eq_or_lt with h | h
        · exact Or.inl (mem_sphere_zero_iff_norm.2 h)
        rcases le_total z.re 0 with h' | h'
        · rw [(toLeftHalf_of_mem_sphere hz).1 h']; exact Or.inl hz
        · refine Or.inr (Or.inl (P.mem_sum_body_of_re_eq_zero Q (mem_ball_zero_iff.2 h) ?_))
          rw [(toLeftHalf_of_mem_sphere hz).2 h']
      · exact Or.inr (Or.inl (P.toLeftHalf_mem_sum_body Q hz))
      · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hz
        exact Or.inr (Or.inr (mem_iUnion.2 ⟨.inl i, w, hl i w⟩))
    · rcases hz with hz | hz | hz
      · obtain ⟨hcb, -⟩ := toRightHalf_mem_closedBall (sphere_subset_closedBall hz)
        rcases (mem_closedBall_zero_iff.1 hcb).eq_or_lt with h | h
        · exact Or.inl (mem_sphere_zero_iff_norm.2 h)
        rcases le_total 0 z.re with h' | h'
        · rw [(toRightHalf_of_mem_sphere hz).1 h']; exact Or.inl hz
        · refine Or.inr (Or.inl (P.mem_sum_body_of_re_eq_zero Q (mem_ball_zero_iff.2 h) ?_))
          rw [(toRightHalf_of_mem_sphere hz).2 h']
      · exact Or.inr (Or.inl (P.toRightHalf_mem_sum_body Q hz))
      · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hz
        exact Or.inr (Or.inr (mem_iUnion.2 ⟨.inr i, w, hr i w⟩))

/-- Two patterns side by side, squeezed into the two halves of the disc. -/
def sum [Finite ι] [Finite κ] : PlanarPattern (ι ⊕ κ) where
  hole := P.sumHole Q
  isCompact_hole := Sum.rec (fun i => (P.isCompact_hole i).image toLeftHalf.continuous)
    fun j => (Q.isCompact_hole j).image toRightHalf.continuous
  hole_subset := Sum.rec
    (fun i => image_subset_iff.2 fun z hz => (toLeftHalf_mem_ball (P.hole_subset i hz)).1)
    fun j => image_subset_iff.2 fun z hz => (toRightHalf_mem_ball (Q.hole_subset j hz)).1
  disjoint_hole := by
    rintro (i | i) (j | j) h
    · exact (disjoint_image_iff toLeftHalf.injective).2 (P.disjoint_hole fun e => h (e ▸ rfl))
    · refine disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
      have h1 := (toLeftHalf_mem_ball (P.hole_subset i ha)).2
      have h2 := (toRightHalf_mem_ball (Q.hole_subset j hb)).2
      rw [e] at h2
      linarith
    · refine disjoint_left.2 ?_
      rintro _ ⟨b, hb, rfl⟩ ⟨a, ha, e⟩
      have h1 := (toLeftHalf_mem_ball (P.hole_subset j ha)).2
      have h2 := (toRightHalf_mem_ball (Q.hole_subset i hb)).2
      rw [e] at h1
      linarith
    · exact (disjoint_image_iff toRightHalf.injective).2 (Q.disjoint_hole fun e => h (e ▸ rfl))
  collar := Sum.elim (fun i => (toLeftHalf : C(ℂ, ℂ)).comp (P.collar i))
    fun j => (toRightHalf : C(ℂ, ℂ)).comp (Q.collar j)
  collar_injective := Sum.rec (fun i => toLeftHalf.injective.comp (P.collar_injective i))
    fun j => toRightHalf.injective.comp (Q.collar_injective j)
  collar_zero_mem := Sum.rec (fun i z => mem_image_of_mem _ (P.collar_zero_mem i z))
    fun j z => mem_image_of_mem _ (Q.collar_zero_mem j z)
  collar_mem := Sum.rec (fun i z t ht => P.toLeftHalf_mem_sum_body Q (P.collar_mem i z t ht))
    fun j z t ht => P.toRightHalf_mem_sum_body Q (Q.collar_mem j z t ht)
  isPathConnected := by
    set S := ball (0 : ℂ) 1 \ ⋃ j, P.sumHole Q j
    -- a point of the open diameter is joined to both bodies
    have key : ∀ z ∈ S, z.re = 0 →
        ∃ a ∈ P.body, ∃ b ∈ Q.body, JoinedIn S z (toLeftHalf a) ∧ JoinedIn S z (toRightHalf b) := by
      intro z hz hz0
      have hb := mem_closedBall_iff_abs_re_le.1 (ball_subset_closedBall hz.1)
      have hw := halfWidth_nonneg z.im
      let p : ℂ := ⟨halfWidth z.im, z.im⟩
      let q : ℂ := ⟨-halfWidth z.im, z.im⟩
      have hp : p ∈ sphere (0 : ℂ) 1 := mem_sphere_iff_abs_re_eq.2 ⟨hb.1, abs_of_nonneg hw⟩
      have hq : q ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_iff_abs_re_eq.2 ⟨hb.1, (abs_neg _).trans (abs_of_nonneg hw)⟩
      obtain ⟨a, ha, ja⟩ := P.exists_joinedIn_of_mem_sphere hp
      obtain ⟨b, hb', jb⟩ := Q.exists_joinedIn_of_mem_sphere hq
      have hL : toLeftHalf p = z :=
        ((toLeftHalf_of_mem_sphere hp).2 hw).trans (Complex.ext hz0.symm rfl)
      have hR : toRightHalf q = z :=
        ((toRightHalf_of_mem_sphere hq).2 (neg_nonpos.2 hw)).trans (Complex.ext hz0.symm rfl)
      refine ⟨a, ha, b, hb', ?_, ?_⟩
      · refine hL ▸ (ja.map toLeftHalf.continuous).mono (image_subset_iff.2 ?_)
        rintro w (rfl | hw')
        · show toLeftHalf p ∈ S
          rwa [hL]
        · exact P.toLeftHalf_mem_sum_body Q hw'
      · refine hR ▸ (jb.map toRightHalf.continuous).mono (image_subset_iff.2 ?_)
        rintro w (rfl | hw')
        · show toRightHalf q ∈ S
          rwa [hR]
        · exact P.toRightHalf_mem_sum_body Q hw'
    have hLc : ∀ a ∈ P.body, ∀ a' ∈ P.body, JoinedIn S (toLeftHalf a) (toLeftHalf a') :=
      fun a ha a' ha' => ((P.isPathConnected.joinedIn a ha a' ha').map toLeftHalf.continuous).mono
        (image_subset_iff.2 fun w hw => P.toLeftHalf_mem_sum_body Q hw)
    have hRc : ∀ a ∈ Q.body, ∀ a' ∈ Q.body, JoinedIn S (toRightHalf a) (toRightHalf a') :=
      fun a ha a' ha' => ((Q.isPathConnected.joinedIn a ha a' ha').map toRightHalf.continuous).mono
        (image_subset_iff.2 fun w hw => P.toRightHalf_mem_sum_body Q hw)
    have h0 : (0 : ℂ) ∈ S := P.mem_sum_body_of_re_eq_zero Q (by simp) rfl
    obtain ⟨a₀, ha₀, b₀, hb₀, ja₀, jb₀⟩ := key 0 h0 rfl
    refine ⟨0, h0, fun {z} hz => ?_⟩
    rcases P.eq_or_mem_of_mem_sum_body Q hz with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | h
    · exact ja₀.trans (hLc _ ha₀ _ ha)
    · exact jb₀.trans (hRc _ hb₀ _ hb)
    · obtain ⟨a, ha, -, -, ja, -⟩ := key z hz h
      exact ja₀.trans ((hLc _ ha₀ _ ha).trans ja.symm)
  isClosed := by
    refine (congrArg IsClosed (P.sum_domain_eq Q (c := fun j => ((Sum.elim
        (fun i => (toLeftHalf : C(ℂ, ℂ)).comp (P.collar i))
        fun j => (toRightHalf : C(ℂ, ℂ)).comp (Q.collar j)) j).comp ⟨fun z => (z, 0), by fun_prop⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)).symm).mp ?_
    exact (toLeftHalf.isClosedMap _ P.isClosed).union (toRightHalf.isClosedMap _ Q.isClosed)

variable [Finite ι] [Finite κ]

theorem sum_circle_inl (i : ι) (z : Circle) :
    (P.sum Q).circle (.inl i) z = toLeftHalf (P.circle i z) := rfl

theorem sum_circle_inr (j : κ) (z : Circle) :
    (P.sum Q).circle (.inr j) z = toRightHalf (Q.circle j z) := rfl

theorem sum_domain : (P.sum Q).domain = toLeftHalf '' P.domain ∪ toRightHalf '' Q.domain :=
  P.sum_domain_eq Q (P.sum_circle_inl Q) (P.sum_circle_inr Q)

end PlanarPattern

end Canon.CompositeExterior

end
