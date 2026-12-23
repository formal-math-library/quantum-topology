import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ExteriorChart
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.HandleTubes
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.DehnFilling
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# A filling of the exterior of blocks about meridian circles

Tubes in the sphere are given of which one is about the first coordinate circle, with the second
coordinate as its disc coordinate, and the others lie in solid tori of meridian circles over
round discs, the blocks. A filling of their exterior is the product of the circle and the sphere
less the open discs of the blocks, the filled outer tube giving the outer disc, together with the
fillings of the blocks.

## Main definitions

* `Canon.exteriorPoint`: the point of the sphere over a point of the closed disc;
* `Canon.IsBlockTubes`, `Canon.IsBlockFilling`: the data;
* `Canon.surgeredMap`: the map of the product into the filling.

## Main results

* `Canon.IsBlockTubes.continuousOn_surgeredMap`, `Canon.IsBlockTubes.injOn_surgeredMap`;
* `Canon.IsBlockTubes.surgeredMap_eq_filling`, `Canon.IsBlockTubes.exists_of_surgeredMap_eq`;
* `Canon.IsBlockTubes.disjoint_range`, `Canon.IsBlockTubes.union_eq_univ`;
* `Canon.isTube_blockPoint`.
-/

noncomputable section

open Set Metric Complex Topology Filter
open scoped ComplexConjugate

namespace Canon

/-- The point of the sphere on the meridian circle over the nearest point of the closed disc in
the direction `z`. -/
def exteriorPoint (z : Circle) (w : ℂ) : SphereThree :=
  SphereThree.ofCoords (w / (max 1 ‖w‖ : ℝ))
    (fibreHeight (w / (max 1 ‖w‖ : ℝ)) * (I * z)) (by
      have hm : 0 < max 1 ‖w‖ := one_pos.trans_le (le_max_left _ _)
      have h1 : ‖w / (max 1 ‖w‖ : ℝ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le, div_le_one hm]
        exact le_max_right _ _
      rw [map_mul, map_mul, normSq_ofReal, fibreHeight,
        Real.mul_self_sqrt (by nlinarith [norm_nonneg (w / (max 1 ‖w‖ : ℝ))]), normSq_I,
        Circle.normSq_coe, Complex.sq_norm]
      ring)

theorem continuous_exteriorPoint : Continuous fun p : Circle × ℂ => exteriorPoint p.1 p.2 := by
  have hm : Continuous fun p : Circle × ℂ => ((max 1 ‖p.2‖ : ℝ) : ℂ) := by fun_prop
  have hw : Continuous fun p : Circle × ℂ => p.2 / (max 1 ‖p.2‖ : ℝ) :=
    continuous_snd.div hm fun p => ofReal_ne_zero.2 (one_pos.trans_le (le_max_left _ _)).ne'
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have hs : Continuous fun p : Circle × ℂ =>
      (fibreHeight (p.2 / (max 1 ‖p.2‖ : ℝ)) : ℂ) * (I * p.1) :=
    (continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_const.sub (hw.norm.pow 2)))).mul
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  fin_cases i
  exacts [continuous_re.comp hw, continuous_im.comp hw, continuous_re.comp hs,
    continuous_im.comp hs]

variable {z : Circle} {w : ℂ}

theorem firstCoord_exteriorPoint (hw : ‖w‖ ≤ 1) :
    SphereThree.firstCoord (exteriorPoint z w) = w := by
  simp [exteriorPoint, max_eq_left hw]

theorem secondCoord_exteriorPoint (hw : ‖w‖ ≤ 1) :
    SphereThree.secondCoord (exteriorPoint z w) = (fibreHeight w : ℂ) * (I * z) := by
  simp [exteriorPoint, max_eq_left hw]

theorem exteriorPoint_injective {z' : Circle} {w' : ℂ} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1)
    (h : exteriorPoint z w = exteriorPoint z' w') : z = z' ∧ w = w' := by
  have e : w = w' := by
    simpa [firstCoord_exteriorPoint hw.le, firstCoord_exteriorPoint hw'.le] using
      congrArg SphereThree.firstCoord h
  subst e
  have h2 := congrArg SphereThree.secondCoord h
  rw [secondCoord_exteriorPoint hw.le, secondCoord_exteriorPoint hw.le] at h2
  exact ⟨Circle.ext (mul_left_cancel₀ I_ne_zero
    (mul_left_cancel₀ (ofReal_ne_zero.2 (fibreHeight_pos hw).ne') h2)), rfl⟩

/-- Over the punctured disc the point is the one of the chart of the exterior. -/
theorem exteriorPoint_eq_exteriorChart (h : (z, w) ∈ chartDomain) :
    exteriorPoint z w = toSphereThree (exteriorChart (z, w)) := by
  refine SphereThree.ext_coord ?_ ?_
  · rw [firstCoord_exteriorPoint h.2.le, firstCoord_exteriorChart h]
  · rw [secondCoord_exteriorPoint h.2.le, secondCoord_exteriorChart h]

/-- Off the first coordinate circle every point is one of these. -/
theorem exists_exteriorPoint_eq {q : SphereThree} (hq : SphereThree.secondCoord q ≠ 0) :
    ∃ z, exteriorPoint z (SphereThree.firstCoord q) = q := by
  set a := SphereThree.firstCoord q
  set b := SphereThree.secondCoord q
  have hn := SphereThree.normSq_firstCoord_add q
  have hb : 0 < normSq b := normSq_pos.2 hq
  have ha : ‖a‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm]
    linarith
  have hs : fibreHeight a = ‖b‖ := by
    rw [fibreHeight, Complex.sq_norm, show (1 : ℝ) - normSq a = normSq b by linarith,
      Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨Circle.exp (b / I).arg, SphereThree.ext_coord (firstCoord_exteriorPoint ha.le) ?_⟩
  rw [secondCoord_exteriorPoint ha.le, hs, Circle.coe_exp, ← mul_assoc, mul_comm _ I, mul_assoc,
    show ‖b‖ = ‖b / I‖ by simp, norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ I_ne_zero]

/-- The point of the sphere of a point of the solid torus of a block. -/
def blockPoint (c : ℂ) (ρ : ℝ) (p : SolidTorus) : SphereThree :=
  exteriorPoint p.1 (c + ρ * p.2)

/-- One of the tubes is about the first coordinate circle, the others are in the blocks. -/
structure IsBlockTubes {κ ι : Type*} (c : κ → ℂ) (ρ R : ℝ) (T : ι → SolidTorus → SphereThree)
    (o : ι) (block : {x // x ≠ o} → κ) : Prop where
  radius_pos : 0 < ρ
  pos : 0 < R
  lt_one : R < 1
  disjoint : Pairwise fun a b => Disjoint (closedBall (c a) ρ) (closedBall (c b) ρ)
  subset_ball : ∀ a, closedBall (c a) ρ ⊆ ball 0 R
  family : IsTubeFamily T
  firstCoord_outer : ∀ p, SphereThree.firstCoord (T o p) =
    (√(1 - (1 - R ^ 2) * ‖(p.2 : ℂ)‖ ^ 2) : ℝ) * (p.1 : ℂ)
  secondCoord_outer : ∀ p, SphereThree.secondCoord (T o p) = (√(1 - R ^ 2) : ℝ) * (p.2 : ℂ)
  mem_block : ∀ x p, ∃ s ∈ SolidTorus.openPart, T x.1 p = blockPoint (c (block x)) ρ s

variable {κ ι : Type*} [Finite ι] {c : κ → ℂ} {ρ R : ℝ} {T : ι → SolidTorus → SphereThree} {o : ι}
  {block : {x // x ≠ o} → κ}

/-- A filled block: a closed embedding of a piece whose boundary is glued to the boundary of the
block and which covers its part of the exterior and its filling tori. -/
structure IsBlockFilling {N P : Type*} [TopologicalSpace N] [TopologicalSpace P]
    (c : κ → ℂ) (ρ : ℝ) (block : {x // x ≠ o} → κ) (j : tubeExterior T → N)
    (h : ι → SolidTorus → N) (b : κ) (φ : Torus → P) (F : P → N) : Prop where
  isClosedEmbedding : IsClosedEmbedding F
  apply_torus : ∀ t, ∃ hm, F (φ t) = j ⟨blockPoint (c b) ρ (SolidTorus.boundaryMap t), hm⟩
  range_eq : range F = j '' (Subtype.val ⁻¹' range (blockPoint (c b) ρ)) ∪
    ⋃ (x : {x // x ≠ o}) (_ : block x = b), range (h x)

/-- The discs of the blocks removed from the sphere. -/
def blocksComplement (c : κ → ℂ) (ρ : ℝ) : Set (OnePoint ℂ) :=
  (⋃ b, (↑) '' ball (c b) ρ)ᶜ

/-- The disc coordinate of the outer tube over a point outside the disc of radius `R`. -/
def rimCoord (R : ℝ) : OnePoint ℂ → ℂ :=
  fun w => w.elim 0 fun u => (R / max R ‖u‖ ^ 2 : ℝ) * u

theorem norm_rimCoord_le (hR : 0 < R) : ∀ w, ‖rimCoord R w‖ ≤ 1
  | .infty => by simp [rimCoord]
  | (u : ℂ) => by
    have hm : 0 < max R ‖u‖ := hR.trans_le (le_max_left _ _)
    simp only [rimCoord, OnePoint.elim_some, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_one (by positivity), sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) hm.le

theorem rimCoord_coe {u : ℂ} (hu : R ≤ ‖u‖) : rimCoord R u = (R / ‖u‖ ^ 2 : ℝ) * u := by
  simp [rimCoord, max_eq_right hu]

theorem continuous_rimCoord (hR : 0 < R) : Continuous (rimCoord R) := by
  have hc : Continuous fun u : ℂ => ((R / max R ‖u‖ ^ 2 : ℝ) : ℂ) * u :=
    (continuous_ofReal.comp (continuous_const.div ((continuous_const.max continuous_norm).pow 2)
      fun u => (pow_pos (hR.trans_le (le_max_left _ _)) 2).ne')).mul continuous_id
  refine continuous_iff_continuousAt.2 fun w => ?_
  induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
    show Tendsto _ _ (𝓝 0)
    refine squeeze_zero_norm' (a := fun u : ℂ => R * ‖u‖⁻¹) ?_ ?_
    · filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop R] with u hu
      have h0 : 0 < ‖u‖ := hR.trans_le hu
      rw [Function.comp_apply, rimCoord_coe hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact le_of_eq (by field_simp)
    · simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_norm_cocompact_atTop (E := ℂ))).const_mul R
  | coe u => exact OnePoint.continuousAt_coe.2 hc.continuousAt

variable {N : Type*} [TopologicalSpace N]

variable (R) in
/-- The map of the product of the sphere and the circle into the filling: over the disc of radius
`R` the exterior, over the rest the filled outer tube. -/
def surgeredMap (hR : 0 < R) (j : tubeExterior T → N) (h : SolidTorus → N)
    (x : OnePoint ℂ × Circle) : N :=
  open Classical in
  if hx : ∃ u : ℂ, ‖u‖ < R ∧ x.1 = u ∧ exteriorPoint x.2 u ∈ tubeExterior T then
    j ⟨exteriorPoint x.2 hx.choose, hx.choose_spec.2.2⟩
  else h (Circle.exp (Real.pi / 2) * x.2, ⟨rimCoord R x.1,
    mem_closedBall_zero_iff.2 (norm_rimCoord_le hR x.1)⟩)

theorem isClosed_blocksComplement (c : κ → ℂ) (ρ : ℝ) : IsClosed (blocksComplement c ρ) :=
  (isOpen_iUnion fun _ => OnePoint.isOpen_image_coe.2 isOpen_ball).isClosed_compl

namespace IsBlockTubes

variable (H : IsBlockTubes c ρ R T o block)
include H

omit [Finite ι] in
theorem norm_lt {b : κ} {u : ℂ} (hu : u ∈ closedBall (c b) ρ) : ‖u‖ < R :=
  mem_ball_zero_iff.1 (H.subset_ball b hu)

omit [Finite ι] in
theorem add_mem {b : κ} {x : ℂ} (hx : ‖x‖ ≤ 1) : c b + ρ * x ∈ closedBall (c b) ρ := by
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos H.radius_pos]
  nlinarith [H.radius_pos]

omit [Finite ι] in
theorem sqrt_pos : 0 < √(1 - R ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [H.pos, H.lt_one])

omit [Finite ι] in
theorem le_norm_firstCoord (p : SolidTorus) :
    R ≤ ‖SphereThree.firstCoord (T o p)‖ ∧
      (R = ‖SphereThree.firstCoord (T o p)‖ ↔ ‖(p.2 : ℂ)‖ = 1) := by
  have hp := mem_closedBall_zero_iff.1 p.2.2
  have hR : R ^ 2 < 1 := by nlinarith [H.pos, H.lt_one]
  have hsq := pow_le_one₀ (n := 2) (norm_nonneg (p.2 : ℂ)) hp
  have h0 : (0 : ℝ) ≤ 1 - (1 - R ^ 2) * ‖(p.2 : ℂ)‖ ^ 2 := by nlinarith [sq_nonneg R]
  rw [H.firstCoord_outer, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), fun e => ?_, fun e => ?_⟩
  · have := congrArg (· ^ 2) e
    rw [Real.sq_sqrt h0] at this
    have h1 : ‖(p.2 : ℂ)‖ ^ 2 = 1 := mul_left_cancel₀ (show 1 - R ^ 2 ≠ 0 by linarith) (by linarith)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  · rw [e, show 1 - (1 - R ^ 2) * 1 ^ 2 = R ^ 2 by ring, Real.sqrt_sq H.pos.le]

omit [Finite ι] in
theorem firstCoord_blockPoint (b : κ) (p : SolidTorus) :
    SphereThree.firstCoord (blockPoint (c b) ρ p) = c b + ρ * (p.2 : ℂ) ∧
      ‖c b + ρ * (p.2 : ℂ)‖ < R :=
  have h := H.norm_lt (H.add_mem (b := b) (mem_closedBall_zero_iff.1 p.2.2))
  ⟨firstCoord_exteriorPoint (h.trans H.lt_one).le, h⟩

omit [Finite ι] in
/-- The outer tube misses every block. -/
theorem outer_ne_blockPoint (p : SolidTorus) (b : κ) (q : SolidTorus) :
    T o p ≠ blockPoint (c b) ρ q := fun e => by
  have := (H.le_norm_firstCoord p).1
  rw [e, (H.firstCoord_blockPoint b q).1] at this
  exact absurd (H.firstCoord_blockPoint b q).2 (not_lt.2 this)

omit [Finite ι] in
theorem eq_of_blockPoint_eq {b b' : κ} {p q : SolidTorus}
    (e : blockPoint (c b) ρ p = blockPoint (c b') ρ q) : b = b' ∧ p = q := by
  obtain ⟨h1, h2⟩ := exteriorPoint_injective ((H.firstCoord_blockPoint b p).2.trans H.lt_one)
    ((H.firstCoord_blockPoint b' q).2.trans H.lt_one) e
  obtain rfl : b = b' := by
    by_contra hne
    exact disjoint_left.1 (H.disjoint hne) (H.add_mem (mem_closedBall_zero_iff.1 p.2.2))
      (h2 ▸ H.add_mem (mem_closedBall_zero_iff.1 q.2.2))
  refine ⟨rfl, Prod.ext h1 (Subtype.ext ?_)⟩
  exact mul_left_cancel₀ (ofReal_ne_zero.2 H.radius_pos.ne') (add_left_cancel h2)

omit [Finite ι] in
theorem exteriorPoint_mem {u : ℂ} (hu : ‖u‖ ≤ R) (hP : (u : OnePoint ℂ) ∈ blocksComplement c ρ)
    (z : Circle) : exteriorPoint z u ∈ tubeExterior T := by
  rintro hm
  obtain ⟨x, p, hp, e⟩ := mem_iUnion.1 hm
  have hu1 : ‖u‖ < 1 := hu.trans_lt H.lt_one
  rcases eq_or_ne x o with rfl | hx
  · obtain ⟨h1, h2⟩ := H.le_norm_firstCoord p
    rw [e, firstCoord_exteriorPoint hu1.le] at h1 h2
    exact (ne_of_lt hp) (h2.1 (le_antisymm h1 hu))
  · obtain ⟨s, hs, es⟩ := H.mem_block ⟨x, hx⟩ p
    obtain ⟨-, h⟩ := exteriorPoint_injective hu1
      ((H.firstCoord_blockPoint _ s).2.trans H.lt_one) (e.symm.trans es)
    refine hP (mem_iUnion.2 ⟨block ⟨x, hx⟩, mem_image_of_mem _ ?_⟩)
    rw [mem_ball_iff_norm, h, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos H.radius_pos]
    exact mul_lt_of_lt_one_right H.radius_pos hs

omit [Finite ι] in
/-- A point of the exterior is over the disc less the blocks, or in a block. -/
theorem exists_of_mem_tubeExterior {q : SphereThree} (hq : q ∈ tubeExterior T) :
    (∃ (z : Circle) (u : ℂ), ‖u‖ ≤ R ∧ (u : OnePoint ℂ) ∈ blocksComplement c ρ ∧
      exteriorPoint z u = q) ∨
      ∃ b p, blockPoint (c b) ρ p = q := by
  set a := SphereThree.firstCoord q
  set b := SphereThree.secondCoord q
  have hR : R ^ 2 < 1 := by nlinarith [H.pos, H.lt_one]
  have hn : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using SphereThree.normSq_firstCoord_add q
  by_cases haR : R < ‖a‖
  · refine absurd (mem_iUnion.2 ⟨o, ?_⟩) hq
    have hk := H.sqrt_pos
    have hk2 : √(1 - R ^ 2) ^ 2 = 1 - R ^ 2 := Real.sq_sqrt (by linarith)
    have hb : ‖b / (√(1 - R ^ 2) : ℝ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le, div_lt_one hk]
      nlinarith [norm_nonneg b, H.pos]
    refine ⟨(Circle.exp a.arg, ⟨_, mem_closedBall_zero_iff.2 hb.le⟩), hb,
      SphereThree.ext_coord ?_ ?_⟩
    · rw [H.firstCoord_outer]
      show ((√(1 - (1 - R ^ 2) * ‖b / (√(1 - R ^ 2) : ℝ)‖ ^ 2) : ℝ) : ℂ) *
        (Circle.exp a.arg : ℂ) = a
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le, div_pow, hk2,
        mul_div_cancel₀ _ (by linarith), show 1 - ‖b‖ ^ 2 = ‖a‖ ^ 2 by linarith,
        Real.sqrt_sq (norm_nonneg _), Circle.coe_exp, norm_mul_exp_arg_mul_I]
    · rw [H.secondCoord_outer]
      exact mul_div_cancel₀ _ (ofReal_ne_zero.2 hk.ne')
  · rw [not_lt] at haR
    have hb : b ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hn
      nlinarith [norm_nonneg a, H.pos, H.lt_one]
    obtain ⟨z, hz⟩ := exists_exteriorPoint_eq hb
    by_cases hP : (a : OnePoint ℂ) ∈ blocksComplement c ρ
    · exact .inl ⟨z, a, haR, hP, hz⟩
    · obtain ⟨k, u, hu, e⟩ := mem_iUnion.1 (not_not.1 hP)
      obtain rfl := OnePoint.coe_injective e
      have hx : ‖(a - c k) / ρ‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg H.radius_pos.le,
          div_lt_one H.radius_pos]
        exact mem_ball_iff_norm.1 hu
      refine .inr ⟨k, (z, ⟨_, mem_closedBall_zero_iff.2 hx.le⟩), ?_⟩
      show exteriorPoint z _ = q
      convert hz using 2
      rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 H.radius_pos.ne'), add_sub_cancel]

variable {j : tubeExterior T → N} {h : ι → SolidTorus → N}
  (hf : IsDehnFillingBy H.family.boundaryTorus
    (fun _ => Slope.ofCoprime 0 1 isCoprime_one_right) j h)
  (hglue : ∀ t, j (H.family.boundaryTorus o (t.2, t.1)) = h o (SolidTorus.boundaryMap t))

omit [Finite ι] [TopologicalSpace N] in
theorem surgeredMap_of_lt {x : OnePoint ℂ × Circle} {u : ℂ} (hu : ‖u‖ < R) (hx : x.1 = u)
    (hm : exteriorPoint x.2 u ∈ tubeExterior T) :
    surgeredMap R H.pos j (h o) x = j ⟨exteriorPoint x.2 u, hm⟩ := by
  have hx' : ∃ v : ℂ, ‖v‖ < R ∧ x.1 = v ∧ exteriorPoint x.2 v ∈ tubeExterior T :=
    ⟨u, hu, hx, hm⟩
  rw [surgeredMap, dif_pos hx']
  have e : hx'.choose = u := OnePoint.coe_injective (hx'.choose_spec.2.1.symm.trans hx)
  simp only [e]

omit [Finite ι] [TopologicalSpace N] in
theorem surgeredMap_of_ge {x : OnePoint ℂ × Circle}
    (hx : x.1 ∉ ((↑) '' ball (0 : ℂ) R : Set (OnePoint ℂ))) :
    surgeredMap R H.pos j (h o) x = h o (Circle.exp (Real.pi / 2) * x.2,
      ⟨rimCoord R x.1, mem_closedBall_zero_iff.2 (norm_rimCoord_le H.pos x.1)⟩) := by
  rw [surgeredMap, dif_neg]
  rintro ⟨u, hu, e, -⟩
  exact hx ⟨u, mem_ball_zero_iff.2 hu, e.symm⟩

include hglue in
omit [Finite ι] [TopologicalSpace N] in
/-- Up to the rim the map is the exterior's. -/
theorem surgeredMap_of_le {x : OnePoint ℂ × Circle} {u : ℂ} (hu : ‖u‖ ≤ R) (hx : x.1 = u)
    (hm : exteriorPoint x.2 u ∈ tubeExterior T) :
    surgeredMap R H.pos j (h o) x = j ⟨exteriorPoint x.2 u, hm⟩ := by
  rcases hu.lt_or_eq with hlt | heq
  · exact H.surgeredMap_of_lt hlt hx hm
  rw [H.surgeredMap_of_ge (by
    rw [hx]
    rintro ⟨v, hv, e⟩
    exact (mem_ball_zero_iff.1 hv).ne (by rw [OnePoint.coe_injective e, heq]))]
  have hu0 : u ≠ 0 := norm_pos_iff.1 (heq ▸ H.pos)
  let v : Circle := ⟨u / (R : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg H.pos.le, heq, div_self H.pos.ne'])⟩
  have e1 : ((Circle.exp (Real.pi / 2) * x.2, (⟨rimCoord R x.1, mem_closedBall_zero_iff.2
      (norm_rimCoord_le H.pos x.1)⟩ : ClosedDisc)) : SolidTorus) =
      SolidTorus.boundaryMap (Circle.exp (Real.pi / 2) * x.2, v) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    show rimCoord R x.1 = u / (R : ℂ)
    rw [hx, rimCoord_coe heq.ge, heq]
    push_cast
    field_simp [ofReal_ne_zero.2 H.pos.ne']
  rw [e1, ← hglue]
  congr 1
  refine Subtype.ext (SphereThree.ext_coord ?_ ?_)
  · show SphereThree.firstCoord (T o _) = _
    rw [H.firstCoord_outer, firstCoord_exteriorPoint (hu.trans H.lt_one.le)]
    simp only [SolidTorus.boundaryMap, Circle.norm_coe, one_pow, mul_one]
    rw [show 1 - (1 - R ^ 2) = R ^ 2 by ring, Real.sqrt_sq H.pos.le]
    exact mul_div_cancel₀ _ (ofReal_ne_zero.2 H.pos.ne')
  · show SphereThree.secondCoord (T o _) = _
    rw [H.secondCoord_outer, secondCoord_exteriorPoint (hu.trans H.lt_one.le)]
    simp [SolidTorus.boundaryMap, fibreHeight, heq, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]

include hf hglue in
theorem continuousOn_surgeredMap :
    ContinuousOn (surgeredMap R H.pos j (h o)) (blocksComplement c ρ ×ˢ univ) := by
  set S₁ : Set (OnePoint ℂ × Circle) :=
    (blocksComplement c ρ ∩ (↑) '' closedBall (0 : ℂ) R) ×ˢ univ
  set S₂ : Set (OnePoint ℂ × Circle) := ((↑) '' ball (0 : ℂ) R)ᶜ ×ˢ univ
  have hS₁ : IsClosed S₁ := ((isClosed_blocksComplement c ρ).inter (OnePoint.isClosed_image_coe.2
    ⟨isClosed_closedBall, isCompact_closedBall _ _⟩)).prod isClosed_univ
  have hS₂ : IsClosed S₂ :=
    (OnePoint.isOpen_image_coe.2 isOpen_ball).isClosed_compl.prod isClosed_univ
  refine ContinuousOn.mono (s := S₁ ∪ S₂) (ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂) ?_
  · let v : OnePoint ℂ → ℂ := fun y => y.elim 0 id
    have hmem : ∀ y ∈ S₁, exteriorPoint y.2 (v y.1) ∈ tubeExterior T ∧ ‖v y.1‖ ≤ R ∧ y.1 = v y.1 ∧
        ContinuousAt v y.1 := by
      rintro ⟨_, z⟩ ⟨⟨hP, u, hu, rfl⟩, -⟩
      exact ⟨H.exteriorPoint_mem (mem_closedBall_zero_iff.1 hu) hP z,
        mem_closedBall_zero_iff.1 hu, rfl, OnePoint.continuousAt_coe.2 continuousAt_id⟩
    have hv : Continuous fun y : S₁ => v y.1.1 := continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp' (g := v) (f := fun y : S₁ => y.1.1) (hmem y.1 y.2).2.2.2
        (continuous_fst.comp continuous_subtype_val).continuousAt
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun y : S₁ => j ⟨exteriorPoint y.1.2 (v y.1.1), (hmem y.1 y.2).1⟩)
      (hf.isClosedEmbedding.continuous.comp ((continuous_exteriorPoint.comp
        ((continuous_snd.comp continuous_subtype_val).prodMk hv)).subtype_mk _)) fun y => ?_
    exact (H.surgeredMap_of_le hglue (hmem y.1 y.2).2.1 (hmem y.1 y.2).2.2.1 (hmem y.1 y.2).1).symm
  · refine ContinuousOn.congr (Continuous.continuousOn ((hf.isClosedEmbedding_solidTorus o).continuous.comp
      ((show Continuous fun x : OnePoint ℂ × Circle => Circle.exp (Real.pi / 2) * x.2 from
        continuous_const.mul continuous_snd).prodMk
        (((continuous_rimCoord H.pos).comp continuous_fst).subtype_mk fun x =>
          mem_closedBall_zero_iff.2 (norm_rimCoord_le H.pos x.1))))) fun x hx => ?_
    exact H.surgeredMap_of_ge hx.1
  · rintro ⟨x, z⟩ ⟨hP, -⟩
    by_cases hx : x ∈ ((↑) '' ball (0 : ℂ) R : Set (OnePoint ℂ))
    · exact .inl ⟨⟨hP, image_mono ball_subset_closedBall hx⟩, mem_univ _⟩
    · exact .inr ⟨hx, mem_univ _⟩

omit [Finite ι] in
theorem notMem_ball_of_le {u : ℂ} (hu : R ≤ ‖u‖) :
    (u : OnePoint ℂ) ∈ blocksComplement c ρ := by
  intro hm
  obtain ⟨b, v, hv, e⟩ := mem_iUnion.1 hm
  obtain rfl := OnePoint.coe_injective e
  exact absurd (H.norm_lt (ball_subset_closedBall hv)) (not_lt.2 hu)

include hf in
/-- The exterior meets a filling torus only in the corresponding boundary torus. -/
theorem exists_boundary_of_apply_eq {a : tubeExterior T} {k : ι} {p : SolidTorus}
    (e : j a = h k p) : ∃ t, a = H.family.boundaryTorus k t := by
  have hm : j a ∈ h k '' SolidTorus.boundary :=
    hf.inter_eq k ▸ ⟨mem_range_self a, ⟨p, e.symm⟩⟩
  rw [← hf.image_torus k] at hm
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hm
  exact ⟨t, (hf.isClosedEmbedding.injective ht).symm⟩

omit [Finite ι] in
/-- A point of the exterior over the disc less the blocks is on no tube of a block. -/
theorem exteriorPoint_ne_tube {u : ℂ} (hu : ‖u‖ ≤ R)
    (hP : (u : OnePoint ℂ) ∈ blocksComplement c ρ) (z : Circle) (x : {x // x ≠ o})
    (p : SolidTorus) : exteriorPoint z u ≠ T x p := fun e => by
  obtain ⟨s, hs, es⟩ := H.mem_block x p
  obtain ⟨-, h⟩ := exteriorPoint_injective (hu.trans_lt H.lt_one)
    ((H.firstCoord_blockPoint _ s).2.trans H.lt_one) (e.trans es)
  refine hP (mem_iUnion.2 ⟨block x, mem_image_of_mem _ ?_⟩)
  rw [mem_ball_iff_norm, h, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos H.radius_pos]
  exact mul_lt_of_lt_one_right H.radius_pos hs

omit [Finite ι] [TopologicalSpace N] in
/-- The map is the exterior's over the open disc and the outer tube's over the rest. -/
theorem surgeredMap_cases {x : OnePoint ℂ × Circle} (hx : x.1 ∈ blocksComplement c ρ) :
    (∃ u : ℂ, ‖u‖ < R ∧ x.1 = u ∧ ∃ hm : exteriorPoint x.2 u ∈ tubeExterior T,
      surgeredMap R H.pos j (h o) x = j ⟨exteriorPoint x.2 u, hm⟩) ∨
    (x.1 ∉ ((↑) '' ball (0 : ℂ) R : Set (OnePoint ℂ)) ∧
      surgeredMap R H.pos j (h o) x = h o (Circle.exp (Real.pi / 2) * x.2,
        ⟨rimCoord R x.1, mem_closedBall_zero_iff.2 (norm_rimCoord_le H.pos x.1)⟩)) := by
  by_cases hb : x.1 ∈ ((↑) '' ball (0 : ℂ) R : Set (OnePoint ℂ))
  · obtain ⟨u, hu, e⟩ := hb
    rw [mem_ball_zero_iff] at hu
    have hm := H.exteriorPoint_mem hu.le (e ▸ hx) x.2
    exact .inl ⟨u, hu, e.symm, hm, H.surgeredMap_of_lt hu e.symm hm⟩
  · exact .inr ⟨hb, H.surgeredMap_of_ge hb⟩

omit [Finite ι] in
theorem rimCoord_injOn : InjOn (rimCoord R) ((↑) '' ball (0 : ℂ) R : Set (OnePoint ℂ))ᶜ := by
  have key : ∀ u : ℂ, R ≤ ‖u‖ → rimCoord R u ≠ 0 ∧ ‖rimCoord R (u : OnePoint ℂ)‖ = R / ‖u‖ :=
    fun u hu => by
      have h0 : 0 < ‖u‖ := H.pos.trans_le hu
      rw [rimCoord_coe hu]
      refine ⟨mul_ne_zero (ofReal_ne_zero.2 (by have := H.pos; positivity)) (norm_pos_iff.1 h0), ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by have := H.pos; positivity)]
      field_simp
  have hout : ∀ u : ℂ, (u : OnePoint ℂ) ∈ ((↑) '' ball (0 : ℂ) R : Set (OnePoint ℂ))ᶜ →
      R ≤ ‖u‖ := fun u hu => not_lt.1 fun hlt => hu ⟨u, mem_ball_zero_iff.2 hlt, rfl⟩
  intro x hx y hy e
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe v => exact absurd e.symm (key v (hout v hy)).1
  | coe u =>
    induction y using OnePoint.rec with
    | infty => exact absurd e (key u (hout u hx)).1
    | coe v =>
      have hn := congrArg norm e
      rw [(key u (hout u hx)).2, (key v (hout v hy)).2,
        div_eq_div_iff (H.pos.trans_le (hout u hx)).ne' (H.pos.trans_le (hout v hy)).ne'] at hn
      have hn' : ‖u‖ = ‖v‖ := (mul_left_cancel₀ H.pos.ne' hn).symm
      rw [rimCoord_coe (hout u hx), rimCoord_coe (hout v hy), hn'] at e
      exact congrArg _ (mul_left_cancel₀ (ofReal_ne_zero.2 (by
        have := H.pos; have := H.pos.trans_le (hout v hy); positivity)) e)

include hf in
/-- The map is injective on the complement of the blocks. -/
theorem injOn_surgeredMap :
    InjOn (surgeredMap R H.pos j (h o)) (blocksComplement c ρ ×ˢ univ) := by
  have hmeet : ∀ {u : ℂ} {z : Circle} {hm : exteriorPoint z u ∈ tubeExterior T} {p : SolidTorus},
      ‖u‖ < R → j ⟨exteriorPoint z u, hm⟩ ≠ h o p := by
    intro u z hm p hu e
    obtain ⟨t, ht⟩ := H.exists_boundary_of_apply_eq hf e
    have h1 := (H.le_norm_firstCoord (SolidTorus.boundaryMap t)).1
    rw [show T o _ = exteriorPoint z u from (congrArg Subtype.val ht).symm,
      firstCoord_exteriorPoint (hu.trans H.lt_one).le] at h1
    exact absurd hu (not_lt.2 h1)
  intro x hx y hy e
  rcases H.surgeredMap_cases (j := j) (h := h) hx.1 with ⟨u, hu, ex, hm, e₁⟩ | ⟨hb, e₁⟩ <;>
    rcases H.surgeredMap_cases (j := j) (h := h) hy.1 with ⟨v, hv, ey, hm', e₂⟩ | ⟨hb', e₂⟩
  · rw [e₁, e₂] at e
    obtain ⟨h1, rfl⟩ := exteriorPoint_injective (hu.trans H.lt_one) (hv.trans H.lt_one)
      (congrArg Subtype.val (hf.isClosedEmbedding.injective e))
    exact Prod.ext (ex.trans ey.symm) h1
  · exact absurd (e₁.symm.trans (e.trans e₂)) (hmeet hu)
  · exact absurd (e₂.symm.trans (e.symm.trans e₁)) (hmeet hv)
  · rw [e₁, e₂] at e
    have := (hf.isClosedEmbedding_solidTorus o).injective e
    simp only [Prod.mk.injEq, mul_right_inj, Subtype.mk.injEq] at this
    exact Prod.ext (H.rimCoord_injOn hb hb' this.2) this.1

variable {P : κ → Type*} [∀ b, TopologicalSpace (P b)] {φ : ∀ b, Torus → P b} {F : ∀ b, P b → N}
  (hF : ∀ b, IsBlockFilling c ρ block j h b (φ b) (F b))

include hF in
omit [Finite ι] in
/-- On the rim of a block the map is its filling's. -/
theorem surgeredMap_eq_filling (b : κ) (t : Torus) :
    surgeredMap R H.pos j (h o) (((c b + ρ * t.2 : ℂ) : OnePoint ℂ), t.1) = F b (φ b t) := by
  obtain ⟨hm, e⟩ := (hF b).apply_torus t
  have hu : ‖c b + ρ * (t.2 : ℂ)‖ < R := H.norm_lt (H.add_mem (Circle.norm_coe _).le)
  have hm' : exteriorPoint t.1 (c b + ρ * (t.2 : ℂ)) ∈ tubeExterior T := hm
  rw [e, H.surgeredMap_of_lt (x := (((c b + ρ * t.2 : ℂ) : OnePoint ℂ), t.1)) hu rfl hm']
  rfl

include hf hF in
/-- The map meets the filling of a block only on the rim of the block. -/
theorem exists_of_surgeredMap_eq {x : OnePoint ℂ × Circle}
    (hx : x.1 ∈ blocksComplement c ρ) {b : κ} {p : P b}
    (e : surgeredMap R H.pos j (h o) x = F b p) :
    ∃ t : Torus, x = (((c b + ρ * t.2 : ℂ) : OnePoint ℂ), t.1) ∧ p = φ b t := by
  have hp : F b p ∈ range (F b) := mem_range_self p
  rw [(hF b).range_eq, ← e] at hp
  rcases H.surgeredMap_cases (j := j) (h := h) hx with ⟨u, hu, ex, hm, e₁⟩ | ⟨hb, e₁⟩ <;>
    rcases hp with ⟨a, ⟨s, hs⟩, ea⟩ | hp
  · rw [e₁] at ea
    obtain ⟨h1, h2⟩ := exteriorPoint_injective ((H.firstCoord_blockPoint b s).2.trans H.lt_one)
      (hu.trans H.lt_one) (hs.trans (congrArg Subtype.val (hf.isClosedEmbedding.injective ea)))
    have hs1 : ‖(s.2 : ℂ)‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 s.2.2) (not_lt.1 fun hlt => ?_)
      refine (ex ▸ hx) (mem_iUnion.2 ⟨b, mem_image_of_mem _ ?_⟩)
      rw [mem_ball_iff_norm, ← h2, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos H.radius_pos]
      exact mul_lt_of_lt_one_right H.radius_pos hlt
    let t : Torus := (x.2, ⟨s.2, mem_sphere_zero_iff_norm.2 hs1⟩)
    have hxt : x = (((c b + ρ * t.2 : ℂ) : OnePoint ℂ), t.1) :=
      Prod.ext (by rw [ex, ← h2]) rfl
    refine ⟨t, hxt, (hF b).isClosedEmbedding.injective (e.symm.trans ?_)⟩
    rw [hxt]
    exact H.surgeredMap_eq_filling hF b t
  · simp only [mem_iUnion] at hp
    obtain ⟨k, -, q, hq⟩ := hp
    obtain ⟨t, ht⟩ := H.exists_boundary_of_apply_eq hf (e₁.symm.trans hq.symm)
    exact absurd (congrArg Subtype.val ht) (H.exteriorPoint_ne_tube hu.le (ex ▸ hx) x.2 k _)
  · rw [e₁] at ea
    obtain ⟨t, ht⟩ := H.exists_boundary_of_apply_eq hf ea
    exact absurd (hs.trans (congrArg Subtype.val ht)).symm (H.outer_ne_blockPoint _ b s)
  · simp only [mem_iUnion] at hp
    obtain ⟨k, -, q, hq⟩ := hp
    exact absurd ⟨q, hq.trans e₁⟩ (disjoint_left.1 (hf.disjoint k.2.symm) ⟨_, rfl⟩)

include hf hF in
/-- The fillings of different blocks are disjoint. -/
theorem disjoint_range : Pairwise fun b b' => Disjoint (range (F b)) (range (F b')) := by
  intro b b' hne
  rw [disjoint_left, (hF b).range_eq, (hF b').range_eq]
  simp only [mem_union, mem_image, mem_iUnion, mem_preimage]
  have hmeet : ∀ {b b' : κ} {a : tubeExterior T} {s : SolidTorus} {k : {x // x ≠ o}} {q : SolidTorus},
      blockPoint (c b) ρ s = a → j a = h k q → block k = b := by
    intro b b' a s k q hs e
    obtain ⟨t, rfl⟩ := H.exists_boundary_of_apply_eq hf e
    obtain ⟨r, -, hr⟩ := H.mem_block k (SolidTorus.boundaryMap t)
    exact (H.eq_of_blockPoint_eq (hs.trans hr)).1.symm
  rintro x (⟨a, ⟨s, hs⟩, rfl⟩ | ⟨k, hk, q, rfl⟩) (⟨a', ⟨s', hs'⟩, e⟩ | ⟨k', hk', q', e⟩)
  · obtain rfl := hf.isClosedEmbedding.injective e
    exact hne (H.eq_of_blockPoint_eq (hs.trans hs'.symm)).1
  · exact hne ((hmeet (b' := b') hs e.symm).symm.trans hk')
  · exact hne (hk.symm.trans (hmeet (b' := b) hs' e))
  · rcases eq_or_ne k k' with rfl | h'
    · exact hne (hk.symm.trans hk')
    · exact disjoint_left.1 (hf.disjoint fun h => h' (Subtype.ext h)) ⟨q, rfl⟩ ⟨q', e⟩

include hf hglue hF in
/-- The map and the fillings of the blocks cover the filling. -/
theorem union_eq_univ :
    surgeredMap R H.pos j (h o) '' (blocksComplement c ρ ×ˢ univ) ∪ ⋃ b, range (F b) = univ := by
  refine eq_univ_of_forall fun y => ?_
  rcases (hf.union_eq_univ ▸ mem_univ y : y ∈ range j ∪ ⋃ i, range (h i)) with ⟨a, rfl⟩ | hy
  · rcases H.exists_of_mem_tubeExterior a.2 with ⟨z, u, hu, hP, hz⟩ | ⟨b, p, hp⟩
    · refine .inl ⟨((u : OnePoint ℂ), z), ⟨hP, mem_univ _⟩, ?_⟩
      rw [H.surgeredMap_of_le hglue (x := ((u : OnePoint ℂ), z)) hu rfl (hz ▸ a.2)]
      exact congrArg j (Subtype.ext hz)
    · refine .inr (mem_iUnion.2 ⟨b, ?_⟩)
      rw [(hF b).range_eq]
      exact .inl ⟨a, ⟨p, hp⟩, rfl⟩
  · obtain ⟨k, p, rfl⟩ := mem_iUnion.1 hy
    rcases eq_or_ne k o with rfl | hk
    · let z : Circle := (Circle.exp (Real.pi / 2))⁻¹ * p.1
      rcases eq_or_ne (p.2 : ℂ) 0 with h0 | h0
      · refine .inl ⟨(OnePoint.infty, z), ⟨fun hm => ?_, mem_univ _⟩, ?_⟩
        · obtain ⟨b, u, -, e⟩ := mem_iUnion.1 hm
          exact OnePoint.coe_ne_infty u e
        · rw [H.surgeredMap_of_ge (by rintro ⟨u, -, e⟩; exact OnePoint.coe_ne_infty u e)]
          congr 1
          exact Prod.ext (by simp [z]) (Subtype.ext (by simpa [rimCoord] using h0.symm))
      · have hn : 0 < ‖(p.2 : ℂ)‖ := norm_pos_iff.2 h0
        have hR := H.pos
        set u : ℂ := (R / ‖(p.2 : ℂ)‖ ^ 2 : ℝ) * (p.2 : ℂ) with hu
        have hnu : ‖u‖ = R / ‖(p.2 : ℂ)‖ := by
          rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          field_simp
        have hle : R ≤ ‖u‖ := by
          rw [hnu, le_div_iff₀ hn]
          exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.1 p.2.2)
        refine .inl ⟨((u : OnePoint ℂ), z), ⟨H.notMem_ball_of_le hle, mem_univ _⟩, ?_⟩
        rw [H.surgeredMap_of_ge (by
          rintro ⟨v, hv, e⟩
          obtain rfl := OnePoint.coe_injective e
          exact absurd (mem_ball_zero_iff.1 hv) (not_lt.2 hle))]
        congr 1
        refine Prod.ext (by simp [z]) (Subtype.ext ?_)
        show rimCoord R u = (p.2 : ℂ)
        rw [rimCoord_coe hle, hnu, hu, ← mul_assoc, ← ofReal_mul]
        convert one_mul (p.2 : ℂ) using 2
        rw [← ofReal_one]
        congr 1
        field_simp
    · refine .inr (mem_iUnion.2 ⟨block ⟨k, hk⟩, ?_⟩)
      rw [(hF _).range_eq]
      exact .inr (mem_iUnion₂.2 ⟨⟨k, hk⟩, rfl, p, rfl⟩)

end IsBlockTubes

/-- The block is a tube if twice its disc is inside the unit disc. -/
theorem isTube_blockPoint {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : closedBall c (2 * ρ) ⊆ ball 0 1) :
    IsTube (blockPoint c ρ) := by
  let f : Circle × ℂ → SphereThree := fun q => exteriorPoint q.1 (c + ρ * q.2)
  have hlt : ∀ q ∈ (univ : Set Circle) ×ˢ ball (0 : ℂ) 2, ‖c + ρ * q.2‖ < 1 := fun q hq => by
    refine mem_ball_zero_iff.1 (hc ?_)
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    nlinarith [mem_ball_zero_iff.1 hq.2]
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hfc : Continuous f :=
    continuous_exteriorPoint.comp (continuous_fst.prodMk
      (continuous_const.add (continuous_const.mul continuous_snd)))
  refine isTube_of_isOpenEmbedding (f := f) hfc.continuousOn (fun p hp q hq e => ?_)
    fun U hU hsub => ?_
  · obtain ⟨h1, h2⟩ := exteriorPoint_injective (hlt p hp) (hlt q hq) e
    exact Prod.ext h1 (mul_left_cancel₀ hρ0 (add_left_cancel h2))
  let dir : SphereThree → Circle := fun q =>
    Circle.exp ((SphereThree.secondCoord q / I).arg)
  let g : SphereThree → Circle × ℂ := fun q => (dir q, (SphereThree.firstCoord q - c) / ρ)
  have hfirst : Continuous SphereThree.firstCoord := SphereThree.continuous_firstCoord
  have hsecond : Continuous SphereThree.secondCoord := SphereThree.continuous_secondCoord
  have hg : ContinuousOn g {q | SphereThree.secondCoord q ≠ 0} := by
    refine ContinuousOn.prodMk ?_ ((hfirst.sub continuous_const).div_const _).continuousOn
    intro q hq
    have hd : ContinuousAt (fun q => SphereThree.secondCoord q / I /
        (‖SphereThree.secondCoord q / I‖ : ℂ)) q :=
      ((hsecond.div_const _).continuousAt).div
        (continuous_ofReal.comp (hsecond.div_const _).norm).continuousAt (by simpa using hq)
    refine ContinuousAt.continuousWithinAt (Topology.IsInducing.subtypeVal.continuousAt_iff.2
      (hd.congr ?_))
    filter_upwards [(isOpen_ne.preimage hsecond).mem_nhds hq] with x hx
    show _ = ((Circle.exp _ : Circle) : ℂ)
    rw [Circle.coe_exp, eq_comm, eq_div_iff (by simpa using hx), mul_comm]
    exact norm_mul_exp_arg_mul_I _
  have hgf : ∀ q ∈ (univ : Set Circle) ×ˢ ball (0 : ℂ) 2, g (f q) = q := fun q hq => by
    have h := hlt q hq
    refine Prod.ext (Circle.ext ?_) ?_
    · show ((Circle.exp _ : Circle) : ℂ) = _
      rw [secondCoord_exteriorPoint h.le, show (fibreHeight (c + ρ * q.2) : ℂ) * (I * q.1) / I =
        ((fibreHeight (c + ρ * q.2) : ℝ) : ℂ) * q.1 by field_simp,
        arg_real_mul _ (fibreHeight_pos h), Circle.exp_arg]
    · show (SphereThree.firstCoord (exteriorPoint _ _) - c) / ρ = q.2
      rw [firstCoord_exteriorPoint h.le, add_sub_cancel_left, mul_div_cancel_left₀ _ hρ0]
  convert (hg.isOpen_inter_preimage (isOpen_ne.preimage hsecond) hU) using 1
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, show g (f p) ∈ U by rw [hgf p (hsub hp)]; exact hp⟩
    show SphereThree.secondCoord (exteriorPoint _ _) ≠ 0
    rw [secondCoord_exteriorPoint (hlt p (hsub hp)).le]
    exact mul_ne_zero (ofReal_ne_zero.2 (fibreHeight_pos (hlt p (hsub hp))).ne')
      (mul_ne_zero I_ne_zero (Circle.coe_ne_zero _))
  · rintro ⟨hq, hU'⟩
    refine ⟨g q, hU', ?_⟩
    obtain ⟨z, hz⟩ := exists_exteriorPoint_eq hq
    have h := hlt _ (hsub hU')
    have hfz : c + ρ * (g q).2 = SphereThree.firstCoord q := by
      simp only [g]
      rw [mul_div_cancel₀ _ hρ0, add_sub_cancel]
    rw [hfz] at h
    show exteriorPoint (dir q) _ = q
    rw [hfz]
    conv_rhs => rw [← hz]
    congr 1
    refine Circle.ext ?_
    show ((Circle.exp _ : Circle) : ℂ) = _
    conv_lhs => rw [← hz]
    rw [secondCoord_exteriorPoint h.le, show (fibreHeight (SphereThree.firstCoord q) : ℂ) * (I * z) / I =
      ((fibreHeight (SphereThree.firstCoord q) : ℝ) : ℂ) * z by field_simp,
      arg_real_mul _ (fibreHeight_pos h), Circle.exp_arg]

end Canon

end
