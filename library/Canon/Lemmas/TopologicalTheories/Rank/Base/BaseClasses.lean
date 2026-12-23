/-
The explicit classes of the base model on the solid torus times the circle.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Collapse
import Canon.Lemmas.TopologicalTheories.Rank.Base.LocalClass
import Canon.Lemmas.TopologicalTheories.Rank.Base.SolidRotation
import Canon.Lemmas.TopologicalTheories.Rank.Base.TorusPoint
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyBasic

/-!
# The explicit classes on the solid torus times the circle

The circle is read with the cocycle of the collapse.  A meridian class is supported at the
meridian disc `a = 0` of the solid torus times a point `arcPoint c`; a rim class at an annulus
which meets the surface in the rim times the two points `arcPoint (± c)` and avoids the point `1`
of the circle.  The classes of two parameters differ by coboundaries supported in the sweeps
between them, and in tubes about the two curves of the surface they are integral classes with the
winding number one, twisted by the generator and reversed at the lower point of the rim class.

## Main definitions

* `FarTopology.Rank.Base.meridianSweep`, `FarTopology.Rank.Base.rimSweep`: the supports.
* `FarTopology.Rank.Base.meridianFun`, `FarTopology.Rank.Base.rimFun`: the functions cutting them.

## Main results

* `exists_meridianClass`, `exists_rimClass`, `exists_meridianPrimitive`, `exists_rimPrimitive`.
* `exists_meridian_local`, `exists_rim_local_upper`, `exists_rim_local_lower`: the local values.
* `mem_meridianSweep_standard`, `mem_rimSweep_standard`: the traces on the surface.
-/

open Set Real AlgebraicTopology GroupRing SingularSimplex CategoryTheory Simplicial
open Surface (standard)
open Manifold3 (smoothHandlebody)
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour.InfiniteRank
open Knot.SliceBoundary (arcPoint arcPoint_injective exists_arcPoint re_arcPoint im_arcPoint
  re_arcPoint_ge continuous_arcPoint)

noncomputable section

namespace FarTopology.Rank.Base

/-- The product of the solid torus and the circle. -/
abbrev SolidCircle : Type := smoothHandlebody 1 × Circle

/-- The cocycle of the collapse on the product. -/
abbrev solidCocycle : singularCochain SolidCircle (Multiplicative ℤ) 1 :=
  pullCochain ContinuousMap.snd collapseCochain

/-- The cocycle of the collapse on the product is a group cocycle. -/
theorem isGroupCocycle_solidCocycle : IsGroupCocycle solidCocycle := fun σ =>
  isGroupCocycle_collapseCochain
    ((TopCat.toSSet.map (TopCat.ofHom ContinuousMap.snd)).app (Opposite.op ⦋2⦌) σ)

/-- Coordinate `i` of the point of space. -/
def solidCoord (i : Fin 3) : C(SolidCircle, ℝ) :=
  ⟨fun p => (p.1 : EuclideanSpace ℝ (Fin 3)) i, by fun_prop⟩

/-- The distance from the axis of the point of space. -/
def solidRadius (p : SolidCircle) : ℝ := √(solidCoord 0 p ^ 2 + solidCoord 1 p ^ 2)

/-- The distance from the axis is continuous. -/
theorem continuous_solidRadius : Continuous solidRadius := by
  unfold solidRadius
  fun_prop

/-- The solid torus is a third away from the axis. -/
theorem one_third_le_solidRadius (p : SolidCircle) : 1 / 3 ≤ solidRadius p := by
  have h : Surface.StandardModel.defect 1 (p.1 : EuclideanSpace ℝ (Fin 3)) ≤ 0 :=
    (Manifold3.smoothHandlebody_eq 1).subset p.1.2
  obtain ⟨-, hh⟩ := Surface.StandardModel.profile_nonneg_iff.1
    ((sq_nonneg _).trans (sub_nonpos.1 h))
  have h0 := hh 0
  simp [Surface.StandardModel.hole] at h0
  exact Real.le_sqrt_of_sq_le (by
    show _ ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2
    linarith)

/-- **The torus coordinates cover the standard surface.** -/
theorem exists_torusPoint_eq {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard 1) :
    ∃ a s : ℝ, torusPoint (a, s) = q := by
  obtain ⟨⟨u, α⟩, hu⟩ :=
    exists_rotate_discPoint_eq (Surface.StandardSolid.standard_subset_solid 1 hq)
  rw [← hu, rotate_mem_standard_iff, Surface.StandardSolid.discPoint_mem_standard_iff 0
    abs_zero_le_bandWidth (mem_closedBall_zero_iff.1 u.2)] at hq
  obtain ⟨s, hs⟩ : ∃ s, Circle.exp s = ⟨(u : ℂ), mem_sphere_zero_iff_norm.2 hq⟩ :=
    ⟨_, Circle.exp_arg _⟩
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = α := ⟨_, Circle.exp_arg _⟩
  refine ⟨a, s, ?_⟩
  have e : Surface.StandardSolid.discPoint (0 : Fin 1) 0 u = torusPoint (0, s) := by
    rw [torusPoint_zero_eq, Surface.StandardSolid.meridianPoint, hs]
  rw [← hu]
  show _ = rotate _ (Surface.StandardSolid.discPoint (0 : Fin 1) 0 u)
  rw [e]
  ext i
  fin_cases i <;>
    simp [rotate, torusPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] <;> ring

/-- The real part of the points of the arc falls with the distance from the middle. -/
theorem re_arcPoint_le_iff {s t : ℝ} :
    (arcPoint s : ℂ).re ≤ (arcPoint t : ℂ).re ↔ |t| ≤ |s| := by
  rw [re_arcPoint, re_arcPoint, one_div_le_one_div (by positivity) (by positivity),
    Real.sqrt_le_sqrt_iff (by positivity), add_le_add_iff_left, sq_le_sq]

/-- The real part of the points of the arc falls strictly with the distance from the middle. -/
theorem re_arcPoint_lt_iff {s t : ℝ} :
    (arcPoint s : ℂ).re < (arcPoint t : ℂ).re ↔ |t| < |s| := by
  rw [lt_iff_not_ge, re_arcPoint_le_iff, not_le]

/-- The points of the open band lie in the open arc. -/
theorem one_div_sqrt_two_lt_re_arcPoint {s : ℝ} (h : |s| < 1) :
    1 / √2 < (arcPoint s : ℂ).re := by
  rw [re_arcPoint]
  refine one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_lt_sqrt
    (by positivity) ?_)
  nlinarith [sq_abs s, abs_nonneg s]

/-- The imaginary part of the points of the arc grows with the parameter. -/
theorem strictMono_im_arcPoint : StrictMono fun s => (arcPoint s : ℂ).im := fun s t h => by
  simp only [im_arcPoint, ← Real.sin_arctan]
  exact Real.strictMonoOn_sin ⟨(neg_pi_div_two_lt_arctan s).le, (arctan_lt_pi_div_two s).le⟩
    ⟨(neg_pi_div_two_lt_arctan t).le, (arctan_lt_pi_div_two t).le⟩ (arctan_strictMono h)

/-! ### Supports and functions -/

/-- The meridian disc `a = 0` times the points of the arc between `c` and `c'`. -/
def meridianSweep (c c' : ℝ) : Set SolidCircle :=
  {p | solidCoord 0 p = 0 ∧ 0 ≤ solidCoord 1 p ∧ p.2 ∈ arcPoint '' uIcc c c'}

/-- The chart around the meridian disc and the middle of the arc. -/
def meridianChart : Set SolidCircle := {p | 0 < solidCoord 1 p ∧ 1 / √2 < (p.2 : ℂ).re}

/-- The function whose zero in the chart is the meridian disc at `arcPoint c`. -/
def meridianFun (c : ℝ) : C(SolidCircle, ℂ) :=
  ⟨fun p => ((-solidCoord 0 p : ℝ) : ℂ) +
    (((p.2 : ℂ).im - (arcPoint c : ℂ).im : ℝ) : ℂ) * Complex.I, by fun_prop⟩

/-- An annulus over the middle level of the solid torus swept between the parameters `c`, `c'`. -/
def rimSweep (c c' : ℝ) : Set SolidCircle :=
  {p | solidCoord 2 p = 0 ∧ (p.2 : ℂ).re + 2 * (3 * solidRadius p - 1) ∈
    uIcc (arcPoint c : ℂ).re (arcPoint c' : ℂ).re}

/-- The part of the product off the point `1` of the circle. -/
def rimChart : Set SolidCircle := {p | p.2 ≠ 1}

/-- The gauge off the point `1`. -/
def rimGauge (p : SolidCircle) : Multiplicative ℤ := Multiplicative.ofAdd (-level p.2)

/-- The function whose zeros are the rim annulus of parameter `c`. -/
def rimFun (c : ℝ) : C(SolidCircle, ℂ) :=
  ⟨fun p => ((solidCoord 2 p : ℝ) : ℂ) + ((3 * solidRadius p - 1 -
    ((arcPoint c : ℂ).re - (p.2 : ℂ).re) / 2 : ℝ) : ℂ) * Complex.I, by
      have := continuous_solidRadius
      fun_prop⟩

/-- The real part of the meridian function is minus the first coordinate. -/
theorem meridianFun_re (c : ℝ) (p : SolidCircle) : (meridianFun c p).re = -solidCoord 0 p := by
  simp [meridianFun]

/-- The imaginary part of the meridian function compares heights on the circle. -/
theorem meridianFun_im (c : ℝ) (p : SolidCircle) :
    (meridianFun c p).im = (p.2 : ℂ).im - (arcPoint c : ℂ).im := by
  simp [meridianFun]

/-- The real part of the rim function is the third coordinate. -/
theorem rimFun_re (c : ℝ) (p : SolidCircle) : (rimFun c p).re = solidCoord 2 p := by
  simp [rimFun]

/-- The imaginary part of the rim function compares the radius with the level on the circle. -/
theorem rimFun_im (c : ℝ) (p : SolidCircle) : (rimFun c p).im =
    3 * solidRadius p - 1 - ((arcPoint c : ℂ).re - (p.2 : ℂ).re) / 2 := by
  simp [rimFun]

/-- Meridian sweeps are closed. -/
theorem isClosed_meridianSweep (c c' : ℝ) : IsClosed (meridianSweep c c') :=
  (isClosed_eq (solidCoord 0).continuous continuous_const).inter
    ((isClosed_le continuous_const (solidCoord 1).continuous).inter
      ((isCompact_uIcc.image continuous_arcPoint).isClosed.preimage continuous_snd))

/-- Rim sweeps are closed. -/
theorem isClosed_rimSweep (c c' : ℝ) : IsClosed (rimSweep c c') :=
  (isClosed_eq (solidCoord 2).continuous continuous_const).inter
    (isClosed_Icc.preimage ((by have := continuous_solidRadius; fun_prop) :
      Continuous fun p : SolidCircle => (p.2 : ℂ).re + 2 * (3 * solidRadius p - 1)))

/-- The meridian chart is open. -/
theorem isOpen_meridianChart : IsOpen meridianChart :=
  (isOpen_lt continuous_const (solidCoord 1).continuous).inter
    (isOpen_lt continuous_const
      ((by fun_prop) : Continuous fun p : SolidCircle => (p.2 : ℂ).re))

/-- The rim chart is open. -/
theorem isOpen_rimChart : IsOpen rimChart := isOpen_ne.preimage continuous_snd

/-- The parameters between two of absolute value less than one have absolute value less than one. -/
theorem abs_lt_one_of_mem_uIcc {c c' s : ℝ} (hc : |c| < 1) (hc' : |c'| < 1)
    (hs : s ∈ uIcc c c') : |s| < 1 := by
  rw [abs_lt] at *
  rcases mem_uIcc.1 hs with h | h <;> constructor <;> linarith

/-- The meridian sweeps of the open band lie in the meridian chart. -/
theorem meridianSweep_subset_chart {c c' : ℝ} (hc : |c| < 1) (hc' : |c'| < 1) :
    meridianSweep c c' ⊆ meridianChart := by
  rintro p ⟨h0, h1, s, hs, hp⟩
  refine ⟨h1.lt_of_ne fun h => ?_, hp ▸ one_div_sqrt_two_lt_re_arcPoint
    (abs_lt_one_of_mem_uIcc hc hc' hs)⟩
  have := one_third_le_solidRadius p
  rw [solidRadius, h0, ← h] at this
  norm_num at this

/-- The rim sweeps of parameters other than zero lie in the rim chart. -/
theorem rimSweep_subset_chart {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    rimSweep c c' ⊆ rimChart := by
  rintro p ⟨-, h⟩ (h1 : p.2 = 1)
  rw [h1, Circle.coe_one, Complex.one_re] at h
  have hlt : ∀ {d : ℝ}, d ≠ 0 → (arcPoint d : ℂ).re < 1 := fun {d} hd => by
    have e : (arcPoint 0 : ℂ).re = 1 := by simp [re_arcPoint]
    rw [← e, re_arcPoint_lt_iff, abs_zero]
    exact abs_pos.2 hd
  have := one_third_le_solidRadius p
  rcases mem_uIcc.1 h with h | h <;> linarith [hlt hc, hlt hc']

/-- The sweeps hold the supports at their ends. -/
theorem meridianSweep_self_subset {c c' d : ℝ} (hd : d ∈ uIcc c c') :
    meridianSweep d d ⊆ meridianSweep c c' := fun _ ⟨h0, h1, h2⟩ =>
  ⟨h0, h1, image_mono (uIcc_subset_uIcc hd hd) h2⟩

/-- A rim sweep holds the support at its first end. -/
theorem rimSweep_self_subset_left (c c' : ℝ) : rimSweep c c ⊆ rimSweep c c' := fun _ ⟨h0, h⟩ =>
  ⟨h0, uIcc_subset_uIcc left_mem_uIcc left_mem_uIcc h⟩

/-- A rim sweep holds the support at its second end. -/
theorem rimSweep_self_subset_right (c c' : ℝ) : rimSweep c' c' ⊆ rimSweep c c' := fun _ ⟨h0, h⟩ =>
  ⟨h0, uIcc_subset_uIcc right_mem_uIcc right_mem_uIcc h⟩

/-- Meridian supports of different parameters are disjoint. -/
theorem disjoint_meridianSweep_self {c c' : ℝ} (h : c ≠ c') :
    Disjoint (meridianSweep c c) (meridianSweep c' c') := by
  refine Set.disjoint_left.2 fun p hp hp' => h (arcPoint_injective ?_)
  obtain ⟨-, -, s, hs, e⟩ := hp
  obtain ⟨-, -, s', hs', e'⟩ := hp'
  rw [uIcc_self, mem_singleton_iff] at hs hs'
  rw [← hs, ← hs', e, e']

/-- Rim supports of parameters of different absolute values are disjoint. -/
theorem disjoint_rimSweep_self {c c' : ℝ} (h : |c| ≠ |c'|) :
    Disjoint (rimSweep c c) (rimSweep c' c') := by
  refine Set.disjoint_left.2 fun p ⟨_, hp⟩ ⟨_, hp'⟩ => h ?_
  rw [uIcc_self, mem_singleton_iff] at hp hp'
  exact le_antisymm (re_arcPoint_le_iff.1 (hp.symm.trans hp').ge)
    (re_arcPoint_le_iff.1 (hp.symm.trans hp').le)

/-- A meridian sweep misses the rim sweeps further out. -/
theorem disjoint_meridianSweep_rimSweep {c c' d d' : ℝ}
    (h : ∀ s ∈ uIcc c c', |s| < |d| ∧ |s| < |d'|) :
    Disjoint (meridianSweep c c') (rimSweep d d') := by
  refine Set.disjoint_left.2 fun p ⟨_, _, s, hs, e⟩ ⟨_, hp⟩ => ?_
  rw [← e] at hp
  have := one_third_le_solidRadius p
  rcases mem_uIcc.1 hp with h' | h' <;>
    linarith [re_arcPoint_lt_iff.2 (h s hs).1, re_arcPoint_lt_iff.2 (h s hs).2]

/-- **The trace of a meridian sweep on the surface.** -/
theorem mem_meridianSweep_standard {c c' : ℝ} {p : SolidCircle} (hp : p ∈ meridianSweep c c')
    (hs : (p.1 : EuclideanSpace ℝ (Fin 3)) ∈ standard 1) :
    ∃ τ : Circle, ∃ s ∈ uIcc c c', p.2 = arcPoint s ∧
      (p.1 : EuclideanSpace ℝ (Fin 3)) = torusMap (1, τ) := by
  obtain ⟨h0, h1, s, hs', e⟩ := hp
  obtain ⟨a, b, hab⟩ := exists_torusPoint_eq hs
  refine ⟨Circle.exp b, s, hs', e.symm, ?_⟩
  change (p.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0 at h0
  change 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 1 at h1
  rw [← hab] at h0 h1
  have hd : 0 < axisDist b := by linarith [(axisDist_mem b).1]
  have h0' : sin a = 0 := by simpa [torusPoint, hd.ne'] using h0
  have h1' : 0 ≤ cos a := by
    simpa [torusPoint, mul_nonneg_iff_of_pos_left hd] using h1
  have hc : cos a = 1 := by nlinarith [sin_sq_add_cos_sq a]
  rw [← Circle.exp_zero, torusMap_exp, ← hab]
  ext i
  fin_cases i <;> simp [torusPoint, h0', hc]

/-- **The trace of a rim sweep on the surface.** -/
theorem mem_rimSweep_standard {c c' : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hc' : c' ∈ Icc (-1 : ℝ) 1)
    {p : SolidCircle} (hp : p ∈ rimSweep c c')
    (hs : (p.1 : EuclideanSpace ℝ (Fin 3)) ∈ standard 1) :
    ∃ τ : Circle, ∃ s : ℝ, |s| ∈ uIcc |c| |c'| ∧ p.2 = arcPoint s ∧
      (p.1 : EuclideanSpace ℝ (Fin 3)) = torusMap (τ, Circle.exp π) := by
  obtain ⟨h2, hr⟩ := hp
  obtain ⟨a, b, hab⟩ := exists_torusPoint_eq hs
  have hρ : solidRadius p = axisDist b := by
    show √((p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) = _
    rw [← hab, sq_add_sq_torusPoint, sqrt_sq (by linarith [(axisDist_mem b).1])]
  change (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 at h2
  rw [← hab] at h2
  have hsin : sin b = 0 := by
    have h3 : sin b / 3 * √((1 + axisDist b) * (axisDist b + 1 / 3)) = 0 := h2
    linarith [(mul_eq_zero.1 h3).resolve_right (sqrt_pos.2 (axisFactor_pos b)).ne']
  have hre : ∀ z : Circle, (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := fun z =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le)
  have hcos : cos b = -1 := by
    rcases sq_eq_one_iff.1 (show cos b ^ 2 = 1 by nlinarith [sin_sq_add_cos_sq b]) with h | h
    · rw [hρ, axisDist, h] at hr
      rcases mem_uIcc.1 hr with h' | h' <;>
        linarith [(hre p.2).1, (hre (arcPoint c)).2, (hre (arcPoint c')).2]
    · exact h
  have hd : axisDist b = 1 / 3 := by rw [axisDist, hcos]; norm_num
  rw [hρ, hd, show (p.2 : ℂ).re + 2 * (3 * (1 / 3 : ℝ) - 1) = (p.2 : ℂ).re by ring] at hr
  obtain ⟨s, e⟩ := exists_arcPoint (z := p.2) (by
    rcases mem_uIcc.1 hr with h | h <;>
      linarith [re_arcPoint_ge ⟨c, hc⟩, re_arcPoint_ge ⟨c', hc'⟩])
  refine ⟨Circle.exp a, s, ?_, e.symm, ?_⟩
  · rw [← e] at hr
    simp only [mem_uIcc, re_arcPoint_le_iff] at hr ⊢
    tauto
  · rw [torusMap_exp, ← hab]
    ext i
    fin_cases i <;> simp [torusPoint, axisDist, axisHeight, hsin, hcos]

/-! ### The classes -/

/-- In the meridian chart the cocycle is trivial. -/
theorem solidCocycle_meridianChart (e : (TopCat.toSSet.obj (TopCat.of SolidCircle)) _⦋1⦌)
    (he : ∀ t, toMap e t ∈ meridianChart) : solidCocycle e = 1 * (1 : Multiplicative ℤ)⁻¹ := by
  rw [inv_one, one_mul]
  exact pullCochain_collapseCochain_eq_one _ fun t => collapse_eq_one (he t).2.le

/-- Off the point `1` the cocycle is a change of gauge. -/
theorem solidCocycle_rimChart (e : (TopCat.toSSet.obj (TopCat.of SolidCircle)) _⦋1⦌)
    (he : ∀ t, toMap e t ∈ rimChart) : solidCocycle e =
      rimGauge (toMap e (stdSimplex.vertex 0)) * (rimGauge (toMap e (stdSimplex.vertex 1)))⁻¹ := by
  refine (pullCochain_collapseCochain (ContinuousMap.snd : C(SolidCircle, Circle)) he).trans ?_
  rw [rimGauge, rimGauge, ← ofAdd_neg, ← ofAdd_add]
  congr 1
  simp only [ContinuousMap.snd_apply]
  ring

/-- **A meridian class.** -/
theorem exists_meridianClass {c : ℝ} (hc : |c| < 1) :
    ∃ x, IsWindingCocycle solidCocycle (fun _ => 1) meridianChart (meridianSweep c c)
      (meridianFun c) x := by
  refine exists_isWindingCocycle isGroupCocycle_solidCocycle isOpen_meridianChart
    (isClosed_meridianSweep c c) (meridianSweep_subset_chart hc hc) solidCocycle_meridianChart
    fun p hp h => ⟨?_, hp.1.le, c, left_mem_uIcc, ?_⟩
  · simpa [meridianFun_re] using congrArg Complex.re h
  · obtain ⟨s, hs⟩ := exists_arcPoint hp.2.le
    have e := congrArg Complex.im h
    rw [meridianFun_im, Complex.zero_im, sub_eq_zero, ← hs] at e
    rw [← hs, strictMono_im_arcPoint.injective e]

/-- **A rim class.** -/
theorem exists_rimClass {c : ℝ} (hc : c ≠ 0) :
    ∃ x, IsWindingCocycle solidCocycle rimGauge rimChart (rimSweep c c) (rimFun c) x := by
  refine exists_isWindingCocycle isGroupCocycle_solidCocycle isOpen_rimChart
    (isClosed_rimSweep c c) (rimSweep_subset_chart hc hc) solidCocycle_rimChart
    fun p _ h => ⟨?_, ?_⟩
  · simpa [rimFun_re] using congrArg Complex.re h
  · have e := congrArg Complex.im h
    rw [rimFun_im, Complex.zero_im] at e
    rw [uIcc_self, mem_singleton_iff]
    linarith

/-- Two numbers of equal real part not both on the axis on opposite sides have a quotient off the
negative axis. -/
theorem ne_zero_and_div_mem_slitPlane {z w : ℂ} (h : z.re = w.re)
    (h' : z.re = 0 → 0 < z.im * w.im) : z ≠ 0 ∧ w / z ∈ Complex.slitPlane := by
  have hz : z ≠ 0 := fun e => by simp [e] at h'
  refine ⟨hz, ?_⟩
  by_contra hr
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hr
  have hw : w = w / z * z := (div_mul_cancel₀ _ hz).symm
  have hre : w.re = (w / z).re * z.re := by
    conv_lhs => rw [hw, Complex.mul_re, hr.2, zero_mul, sub_zero]
  have him : w.im = (w / z).re * z.im := by
    conv_lhs => rw [hw, Complex.mul_im, hr.2, zero_mul, add_zero]
  rcases eq_or_ne z.re 0 with e | e
  · have := h' e
    rw [him] at this
    nlinarith [sq_nonneg z.im]
  · have h1 : (w / z).re = 1 := by
      rw [← h] at hre
      exact mul_right_cancel₀ e (by rw [← hre, one_mul])
    linarith [hr.1]

/-- Numbers on one side of an interval differ from a point outside it with the same sign. -/
theorem sub_mul_sub_pos {x a b : ℝ} (h : x ∉ uIcc a b) : 0 < (x - a) * (x - b) := by
  rw [mem_uIcc] at h
  push Not at h
  rcases le_total a b with hab | hab <;> rcases lt_or_ge x a with h' | h'
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact mul_pos (by linarith [h.1 h']) (by linarith [h.1 h'])
  · rcases lt_or_ge x b with hb | hb
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · linarith [h.2 hb]
  · rcases h'.eq_or_lt with rfl | ha
    · linarith [h.2 hab]
    · exact mul_pos (by linarith) (by linarith)

/-- **Two meridian classes differ by a coboundary in the sweep between them.** -/
theorem exists_meridianPrimitive {c c' : ℝ} (hc : |c| < 1) (hc' : |c'| < 1)
    {x x' : singularCochain SolidCircle (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hx : IsWindingCocycle solidCocycle (fun _ => 1) meridianChart (meridianSweep c c)
      (meridianFun c) x)
    (hx' : IsWindingCocycle solidCocycle (fun _ => 1) meridianChart (meridianSweep c' c')
      (meridianFun c') x') :
    ∃ h, equivariantCoboundary solidCocycle h = x' - x ∧ IsVanishingOn h (meridianSweep c c')ᶜ := by
  refine hx.exists_primitive isGroupCocycle_solidCocycle isOpen_meridianChart
    solidCocycle_meridianChart hx' (isClosed_meridianSweep c c')
    (meridianSweep_subset_chart hc hc') (meridianSweep_self_subset left_mem_uIcc)
    (meridianSweep_self_subset right_mem_uIcc) fun p hp hpW => ?_
  refine ne_zero_and_div_mem_slitPlane (by rw [meridianFun_re, meridianFun_re]) fun h => ?_
  rw [meridianFun_im, meridianFun_im]
  obtain ⟨s, hs⟩ := exists_arcPoint hp.2.le
  rw [← hs]
  refine sub_mul_sub_pos fun hm => hpW ⟨by simpa [meridianFun_re] using h, hp.1.le, s, ?_, hs⟩
  simpa only [mem_uIcc, strictMono_im_arcPoint.le_iff_le] using hm

/-- **Two rim classes differ by a coboundary in the sweep between them.** -/
theorem exists_rimPrimitive {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    {x x' : singularCochain SolidCircle (MonoidAlgebra ℂ (Multiplicative ℤ)) 2}
    (hx : IsWindingCocycle solidCocycle rimGauge rimChart (rimSweep c c) (rimFun c) x)
    (hx' : IsWindingCocycle solidCocycle rimGauge rimChart (rimSweep c' c') (rimFun c') x') :
    ∃ h, equivariantCoboundary solidCocycle h = x' - x ∧ IsVanishingOn h (rimSweep c c')ᶜ := by
  refine hx.exists_primitive isGroupCocycle_solidCocycle isOpen_rimChart solidCocycle_rimChart hx'
    (isClosed_rimSweep c c') (rimSweep_subset_chart hc hc') (rimSweep_self_subset_left c c')
    (rimSweep_self_subset_right c c') fun p _ hpW => ?_
  refine ne_zero_and_div_mem_slitPlane (by rw [rimFun_re, rimFun_re]) fun h => ?_
  rw [rimFun_im, rimFun_im]
  have hm := sub_mul_sub_pos fun hm => hpW ⟨by simpa [rimFun_re] using h, hm⟩
  nlinarith [hm]

/-! ### Local values -/

/-- A strictly increasing function leaves its value at zero with the sign of the argument. -/
theorem mul_sub_pos {f : ℝ → ℝ} (hf : StrictMono f) {x : ℝ} (hx : x ≠ 0) :
    0 < x * (f x - f 0) := by
  rcases hx.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg h (sub_neg.2 (hf h))
  · exact mul_pos h (sub_pos.2 (hf h))

/-- Within half a turn the sine keeps the sign of its argument. -/
theorem mul_sin_pos {x r : ℝ} (h : 0 < x * r) (hr : |r| < π) : 0 < x * sin r := by
  rw [abs_lt] at hr
  rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos h1 (sin_pos_of_pos_of_lt_pi h2 hr.2)
  · exact mul_pos_of_neg_of_neg h1 (sin_neg_of_neg_of_neg_pi_lt h2 hr.1)

variable {x : singularCochain SolidCircle (MonoidAlgebra ℂ (Multiplicative ℤ)) 2} {c : ℝ}
  {ρ υ : ℝ → ℝ} {Φ : C(Circle × ℂ, SolidCircle)}

/-- **A meridian class in a tube about its curve.** -/
theorem exists_meridian_local
    (hx : IsWindingCocycle solidCocycle (fun _ => 1) meridianChart (meridianSweep c c)
      (meridianFun c) x) (hρ : StrictMono ρ) (hρ0 : ρ 0 = 0) (hρb : ∀ r, |ρ r| < 1 / 2)
    (hυ : StrictMono υ) (hυ0 : υ 0 = c) (hυb : ∀ r, |υ r| < 1)
    (hΦ : ∀ τ ζ, ((Φ (τ, ζ)).1 : EuclideanSpace ℝ (Fin 3)) =
      torusMap (Circle.exp (ρ ζ.re), τ) ∧ (Φ (τ, ζ)).2 = arcPoint (υ ζ.im)) :
    ∃ v : singularCochain (Circle × ℂ) ℤ 2, singularCoboundary ℤ _ ℤ 2 v = 0 ∧
      IsVanishingOn v (univ ×ˢ ({0} : Set ℂ))ᶜ ∧
      (∀ σ, pullCochain Φ x σ = MonoidAlgebra.single 1 ((v σ : ℤ) : ℂ)) ∧
      ∀ (τ : Circle) (R : ℝ), 0 < R → ∀ A : singularChain (Circle × ℂ) 2,
        singularChainBoundary _ 2 A = loopChain ⟨fun z => (τ, (R : ℂ) * z), by fun_prop⟩ →
          Finsupp.linearCombination ℤ v A = 1 := by
  have hπ : (1 / 2 : ℝ) < π := by linarith [pi_gt_three]
  have hco : ∀ τ ζ, ∃ b, solidCoord 0 (Φ (τ, ζ)) = -(axisDist b * sin (ρ ζ.re)) ∧
      solidCoord 1 (Φ (τ, ζ)) = axisDist b * cos (ρ ζ.re) := fun τ ζ => by
    obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = τ := ⟨_, Circle.exp_arg τ⟩
    have h := (hΦ (Circle.exp b) ζ).1
    rw [torusMap_exp] at h
    exact ⟨b, congrArg (fun q => q 0) h, congrArg (fun q => q 1) h⟩
  have hU : ∀ y, Φ y ∈ meridianChart := fun ⟨τ, ζ⟩ => by
    refine ⟨?_, ?_⟩
    · obtain ⟨b, -, hb⟩ := hco τ ζ
      rw [hb]
      have := abs_lt.1 (hρb ζ.re)
      exact mul_pos (by linarith [(axisDist_mem b).1])
        (cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩)
    · rw [(hΦ τ ζ).2]
      exact one_div_sqrt_two_lt_re_arcPoint (hυb _)
  refine (hx.exists_local_value hU (g := 1) (fun _ => rfl) (s := 1) (t := 1) (Or.inl rfl)
    (Or.inl rfl) fun τ ζ hζ => ?_).imp fun v h =>
      ⟨h.1, h.2.1, h.2.2.1, fun τ R hR A hA => by simpa using h.2.2.2 τ R hR A hA⟩
  obtain ⟨b, hb, -⟩ := hco τ ζ
  rw [meridianFun_re, meridianFun_im, hb, (hΦ τ ζ).2, Int.cast_one, one_mul, one_mul]
  rcases eq_or_ne ζ.re 0 with h | h
  · have hi : ζ.im ≠ 0 := fun hi => hζ (Complex.ext h hi)
    refine Or.inr ⟨h, by simp [h, hρ0], ?_⟩
    simpa [hυ0] using mul_sub_pos (strictMono_im_arcPoint.comp hυ) hi
  · have h' := mul_sin_pos (by simpa [hρ0] using mul_sub_pos hρ h) ((hρb _).trans hπ)
    refine Or.inl ?_
    have := (axisDist_mem b).1
    rw [neg_neg]
    nlinarith

/-- **A rim class in a tube about one of its curves**, with the gauge `g` and the sign `t`. -/
theorem exists_rim_local (hx : IsWindingCocycle solidCocycle rimGauge rimChart (rimSweep c c)
      (rimFun c) x) (hρ : StrictMono ρ) (hρ0 : ρ 0 = 0) (hρb : ∀ r, |ρ r| < 1 / 2)
    (hΦ : ∀ τ ζ, ((Φ (τ, ζ)).1 : EuclideanSpace ℝ (Fin 3)) =
      torusMap (τ, Circle.exp (π + ρ ζ.re)) ∧ (Φ (τ, ζ)).2 = arcPoint (υ ζ.im))
    (hυ : ∀ r, υ r ≠ 0) {g : Multiplicative ℤ}
    (hg : ∀ r, Multiplicative.ofAdd (-level (arcPoint (υ r))) = g) {t : ℤ} (ht : t = 1 ∨ t = -1)
    (hsign : ∀ r, r ≠ 0 → 0 < t * r * ((arcPoint (υ r) : ℂ).re - (arcPoint c : ℂ).re)) :
    ∃ v : singularCochain (Circle × ℂ) ℤ 2, singularCoboundary ℤ _ ℤ 2 v = 0 ∧
      IsVanishingOn v (univ ×ˢ ({0} : Set ℂ))ᶜ ∧
      (∀ σ, pullCochain Φ x σ = MonoidAlgebra.single g ((v σ : ℤ) : ℂ)) ∧
      ∀ (τ : Circle) (R : ℝ), 0 < R → ∀ A : singularChain (Circle × ℂ) 2,
        singularChainBoundary _ 2 A = loopChain ⟨fun z => (τ, (R : ℂ) * z), by fun_prop⟩ →
          Finsupp.linearCombination ℤ v A = -t := by
  have hU : ∀ y, Φ y ∈ rimChart := by
    rintro ⟨τ, ζ⟩ (h : (Φ (τ, ζ)).2 = 1)
    rw [(hΦ τ ζ).2, show (1 : Circle) = arcPoint 0 by simp [arcPoint]] at h
    exact hυ _ (arcPoint_injective h)
  refine (hx.exists_local_value hU (g := g) (fun y => ?_) (s := -1) (t := t) (Or.inr rfl) ht
    fun τ ζ hζ => ?_).imp fun v h =>
      ⟨h.1, h.2.1, h.2.2.1, fun τ R hR A hA => by simpa using h.2.2.2 τ R hR A hA⟩
  · rw [rimGauge, (hΦ y.1 y.2).2, hg]
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = τ := ⟨_, Circle.exp_arg τ⟩
  have h := (hΦ (Circle.exp a) ζ).1
  rw [torusMap_exp] at h
  have h2 : solidCoord 2 (Φ (Circle.exp a, ζ)) = axisHeight (π + ρ ζ.re) :=
    congrArg (fun q => q 2) h
  have hr : solidRadius (Φ (Circle.exp a, ζ)) = axisDist (π + ρ ζ.re) := by
    show √(((Φ (Circle.exp a, ζ)).1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      ((Φ (Circle.exp a, ζ)).1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) = _
    rw [h, sq_add_sq_torusPoint, sqrt_sq (by linarith [(axisDist_mem (π + ρ ζ.re)).1])]
  rw [rimFun_re, rimFun_im, h2, hr, (hΦ _ ζ).2, axisHeight, add_comm π, sin_add_pi]
  rcases eq_or_ne ζ.re 0 with e | e
  · have hi : ζ.im ≠ 0 := fun hi => hζ (Complex.ext e hi)
    refine Or.inr ⟨e, by simp [e, hρ0], ?_⟩
    rw [e, hρ0, zero_add, axisDist, cos_pi]
    have := hsign _ hi
    nlinarith
  · have h' := mul_sin_pos (by simpa [hρ0] using mul_sub_pos hρ e)
      ((hρb _).trans (by linarith [pi_gt_three]))
    refine Or.inl ?_
    have hp := sqrt_pos.2 (axisFactor_pos (ρ ζ.re + π))
    push_cast
    nlinarith [mul_pos h' hp]

/-- **The upper rim curve**: trivial gauge and winding number one. -/
theorem exists_rim_local_upper (hx : IsWindingCocycle solidCocycle rimGauge rimChart (rimSweep c c)
      (rimFun c) x) (hρ : StrictMono ρ) (hρ0 : ρ 0 = 0) (hρb : ∀ r, |ρ r| < 1 / 2)
    (hυ : StrictMono υ) (hυ0 : υ 0 = c) (hυp : ∀ r, 0 < υ r)
    (hΦ : ∀ τ ζ, ((Φ (τ, ζ)).1 : EuclideanSpace ℝ (Fin 3)) =
      torusMap (τ, Circle.exp (π + ρ ζ.re)) ∧ (Φ (τ, ζ)).2 = arcPoint (υ ζ.im)) :
    ∃ v : singularCochain (Circle × ℂ) ℤ 2, singularCoboundary ℤ _ ℤ 2 v = 0 ∧
      IsVanishingOn v (univ ×ˢ ({0} : Set ℂ))ᶜ ∧
      (∀ σ, pullCochain Φ x σ = MonoidAlgebra.single 1 ((v σ : ℤ) : ℂ)) ∧
      ∀ (τ : Circle) (R : ℝ), 0 < R → ∀ A : singularChain (Circle × ℂ) 2,
        singularChainBoundary _ 2 A = loopChain ⟨fun z => (τ, (R : ℂ) * z), by fun_prop⟩ →
          Finsupp.linearCombination ℤ v A = 1 := by
  refine (exists_rim_local hx hρ hρ0 hρb hΦ (fun r => (hυp r).ne') (g := 1) (t := -1)
    (fun r => by simp [level_arcPoint_of_pos (hυp r)]) (Or.inr rfl) fun r hr => ?_).imp
      fun v h => ⟨h.1, h.2.1, h.2.2.1, fun τ R hR A hA => by simpa using h.2.2.2 τ R hR A hA⟩
  push_cast
  rw [← hυ0]
  rcases hr.lt_or_gt with h | h
  · have := re_arcPoint_lt_iff.2 (show |υ r| < |υ 0| by
      rw [abs_of_pos (hυp r), abs_of_pos (hυp 0)]; exact hυ h)
    nlinarith
  · have := re_arcPoint_lt_iff.2 (show |υ 0| < |υ r| by
      rw [abs_of_pos (hυp r), abs_of_pos (hυp 0)]; exact hυ h)
    nlinarith

/-- **The lower rim curve**: the gauge `g⁻¹` and winding number minus one. -/
theorem exists_rim_local_lower (hx : IsWindingCocycle solidCocycle rimGauge rimChart (rimSweep c c)
      (rimFun c) x) (hρ : StrictMono ρ) (hρ0 : ρ 0 = 0) (hρb : ∀ r, |ρ r| < 1 / 2)
    (hυ : StrictMono υ) (hυ0 : υ 0 = -c) (hυn : ∀ r, υ r < 0)
    (hΦ : ∀ τ ζ, ((Φ (τ, ζ)).1 : EuclideanSpace ℝ (Fin 3)) =
      torusMap (τ, Circle.exp (π + ρ ζ.re)) ∧ (Φ (τ, ζ)).2 = arcPoint (υ ζ.im)) :
    ∃ v : singularCochain (Circle × ℂ) ℤ 2, singularCoboundary ℤ _ ℤ 2 v = 0 ∧
      IsVanishingOn v (univ ×ˢ ({0} : Set ℂ))ᶜ ∧
      (∀ σ, pullCochain Φ x σ =
        MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) ((v σ : ℤ) : ℂ)) ∧
      ∀ (τ : Circle) (R : ℝ), 0 < R → ∀ A : singularChain (Circle × ℂ) 2,
        singularChainBoundary _ 2 A = loopChain ⟨fun z => (τ, (R : ℂ) * z), by fun_prop⟩ →
          Finsupp.linearCombination ℤ v A = -1 := by
  refine (exists_rim_local hx hρ hρ0 hρb hΦ (fun r => (hυn r).ne) (t := 1)
    (fun r => by rw [level_arcPoint_of_neg (hυn r)]) (Or.inl rfl) fun r hr => ?_).imp
      fun v h => ⟨h.1, h.2.1, h.2.2.1, fun τ R hR A hA => by simpa using h.2.2.2 τ R hR A hA⟩
  push_cast
  rw [one_mul, show (arcPoint c : ℂ).re = (arcPoint (υ 0) : ℂ).re by simp [hυ0, re_arcPoint]]
  rcases hr.lt_or_gt with h | h
  · have := re_arcPoint_lt_iff.2 (show |υ 0| < |υ r| by
      rw [abs_of_neg (hυn r), abs_of_neg (hυn 0)]; linarith [hυ h])
    nlinarith
  · have := re_arcPoint_lt_iff.2 (show |υ r| < |υ 0| by
      rw [abs_of_neg (hυn r), abs_of_neg (hυn 0)]; linarith [hυ h])
    nlinarith

end FarTopology.Rank.Base

end
