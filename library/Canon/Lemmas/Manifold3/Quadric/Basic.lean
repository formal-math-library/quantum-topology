/-
A thickening of the real sphere in the complex affine quadric, as a flat four-manifold.
-/
import Canon.Lemmas.Manifold.EtaleAtlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.IsLocalHomeomorph

/-!
# A flat thickening of the two-sphere in the complex quadric

The affine quadric `z₀² + z₁² + z₂² = 1` of complex three-space, with `z = a + i b`, is the set
of the pairs `(a, b)` of vectors of `ℝ³` with `a ⬝ b = 0` and `|a|² = 1 + |b|²`: the cotangent
bundle of the two-sphere `b = 0`.  On the part `|b| < 1/4` of the quadric the holomorphic map

`w (z) = ((1 + i z₂) z₀, (1 + i z₂) z₁)`

to `ℂ² = ℝ⁴`, which restricts to the Whitney immersion of the sphere, is a local homeomorphism.
This file proves that, and makes this part of the quadric, `Manifold3.Quadric.Space`, a smooth
oriented four-manifold whose charts are the restrictions of the map `w`, moved into the open
upper half-space.

## Main definitions and results

* `Manifold3.Quadric.region`, `Manifold3.Quadric.Space`: the part `|b| < 1/4` of the quadric.
* `Manifold3.Quadric.flatMap`: the map `w` in real coordinates.
* `Manifold3.Quadric.chartMap`: the map `w` moved into the half-space, on `Space`.
* `Manifold3.Quadric.isLocalHomeomorph_chartMap`: it is a local homeomorphism.
* `Manifold3.Quadric.Space.orientation`: the orientation of `Space` that `chartMap` carries to
  the standard orientation of `ℝ⁴`.
-/

open Complex Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

namespace Quadric

/-! ### The complex model -/

/-- The map `z ↦ ((1 + i z₂) z₀, (1 + i z₂) z₁, z₀² + z₁² + z₂²)` of complex three-space: the
map `w` together with the equation of the quadric. -/
def complexModel (z : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  ((1 + I * z.2.2) * z.1, (1 + I * z.2.2) * z.2.1, z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2)

/-- The complex model map is strictly differentiable, with the expected derivative. -/
theorem exists_hasStrictFDerivAt_complexModel (z : ℂ × ℂ × ℂ) :
    ∃ L : ℂ × ℂ × ℂ →L[ℂ] ℂ × ℂ × ℂ, HasStrictFDerivAt complexModel L z ∧ ∀ h : ℂ × ℂ × ℂ,
      L h = ((1 + I * z.2.2) * h.1 + I * z.1 * h.2.2,
        (1 + I * z.2.2) * h.2.1 + I * z.2.1 * h.2.2,
        2 * z.1 * h.1 + 2 * z.2.1 * h.2.1 + 2 * z.2.2 * h.2.2) := by
  have h1 : HasStrictFDerivAt (fun z : ℂ × ℂ × ℂ => z.1)
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)) z := hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun z : ℂ × ℂ × ℂ => z.2.1)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) z :=
    hasStrictFDerivAt_fst.comp z hasStrictFDerivAt_snd
  have h3 : HasStrictFDerivAt (fun z : ℂ × ℂ × ℂ => z.2.2)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) z :=
    hasStrictFDerivAt_snd.comp z hasStrictFDerivAt_snd
  have h4 : HasStrictFDerivAt (fun z : ℂ × ℂ × ℂ => 1 + I * z.2.2)
      (I • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) z :=
    (h3.const_mul I).const_add 1
  have e1 := h4.mul h1
  have e2 := h4.mul h2
  have e3 := ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)
  refine ⟨_, e1.prodMk (e2.prodMk e3), fun h => ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- On the quadric, where the imaginary part of `z₂` is less than `1/4` in absolute value, the
two factors of the Jacobian determinant of the complex model map do not vanish. -/
theorem factors_ne_zero {z : ℂ} (hz : z.im ^ 2 < 1 / 16) :
    1 + I * z ≠ 0 ∧ I - z - 2 * I * z ^ 2 ≠ 0 := by
  have him : |z.im| < 1 / 4 := by
    rw [show (1 / 4 : ℝ) = |1 / 4| by norm_num]
    exact sq_lt_sq.1 (by norm_num; linarith)
  obtain ⟨hl, hu⟩ := abs_lt.1 him
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    simp at h1
    linarith
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [pow_two] at h1 h2
    have hx : z.re = 0 := by
      have : z.re * (4 * z.im - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact h0
      · linarith
    rw [hx] at h2
    nlinarith [sq_nonneg (z.im - 1 / 4)]

/-- At a point of the quadric where the imaginary part of `z₂` is less than `1/4` in absolute
value, the derivative of the complex model map is injective. -/
theorem eq_zero_of_derivative_eq_zero {z h : ℂ × ℂ × ℂ}
    (hq : z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 = 1) (hz : z.2.2.im ^ 2 < 1 / 16)
    (h1 : (1 + I * z.2.2) * h.1 + I * z.1 * h.2.2 = 0)
    (h2 : (1 + I * z.2.2) * h.2.1 + I * z.2.1 * h.2.2 = 0)
    (h3 : 2 * z.1 * h.1 + 2 * z.2.1 * h.2.1 + 2 * z.2.2 * h.2.2 = 0) : h = 0 := by
  obtain ⟨hA, hB⟩ := factors_ne_zero hz
  have key : h.2.2 * (I - z.2.2 - 2 * I * z.2.2 ^ 2) = 0 := by
    linear_combination z.1 * h1 + z.2.1 * h2 - (1 + I * z.2.2) / 2 * h3 - I * h.2.2 * hq
  have h22 : h.2.2 = 0 := (mul_eq_zero.1 key).resolve_right hB
  rw [h22, mul_zero, add_zero] at h1 h2
  have h11 : h.1 = 0 := (mul_eq_zero.1 h1).resolve_left hA
  have h21 : h.2.1 = 0 := (mul_eq_zero.1 h2).resolve_left hA
  exact Prod.ext h11 (Prod.ext h21 h22)

/-- At a point of the quadric where the imaginary part of `z₂` is less than `1/4` in absolute
value, the complex model map is a local homeomorphism of complex three-space: it agrees with an
open partial homeomorphism whose source contains the point. -/
theorem exists_openPartialHomeomorph_complexModel {z : ℂ × ℂ × ℂ}
    (hq : z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 = 1) (hz : z.2.2.im ^ 2 < 1 / 16) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℂ × ℂ) (ℂ × ℂ × ℂ), z ∈ e.source ∧ ⇑e = complexModel := by
  obtain ⟨L, hL, hLapp⟩ := exists_hasStrictFDerivAt_complexModel z
  have hinj : LinearMap.ker (L : ℂ × ℂ × ℂ →ₗ[ℂ] ℂ × ℂ × ℂ) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun h hh => ?_
    have h0 : L h = 0 := hh
    rw [hLapp h] at h0
    exact eq_zero_of_derivative_eq_zero hq hz (congrArg Prod.fst h0)
      (congrArg (fun p => p.2.1) h0) (congrArg (fun p => p.2.2) h0)
  let L' : (ℂ × ℂ × ℂ) ≃L[ℂ] ℂ × ℂ × ℂ :=
    (LinearEquiv.ofInjectiveEndo (L : ℂ × ℂ × ℂ →ₗ[ℂ] ℂ × ℂ × ℂ)
      (LinearMap.ker_eq_bot.1 hinj)).toContinuousLinearEquiv
  have hL' : HasStrictFDerivAt complexModel (L' : ℂ × ℂ × ℂ →L[ℂ] ℂ × ℂ × ℂ) z := by
    have : (L' : ℂ × ℂ × ℂ →L[ℂ] ℂ × ℂ × ℂ) = L := ContinuousLinearMap.ext fun _ => rfl
    rwa [this]
  exact ⟨hL'.toOpenPartialHomeomorph complexModel, hL'.mem_toOpenPartialHomeomorph_source,
    hL'.toOpenPartialHomeomorph_coe⟩

/-! ### The real model -/

/-- The part `|b| < 1/4` of the quadric, as a set of pairs `(a, b)` of vectors of `ℝ³`:
`a ⬝ b = 0`, `|a|² = 1 + |b|²` and `|b|² < 1/16`. -/
def region : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {p | p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2 = 0 ∧
    p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 + (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2) ∧
    p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 < 1 / 16}

/-- The complex coordinates `a + i b` of a pair `(a, b)` of vectors of `ℝ³`. -/
def toComplex (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℂ × ℂ × ℂ :=
  (⟨p.1 0, p.2 0⟩, ⟨p.1 1, p.2 1⟩, ⟨p.1 2, p.2 2⟩)

/-- The complex coordinates depend continuously on the pair. -/
theorem continuous_toComplex : Continuous toComplex := by
  have hc : ∀ i : Fin 3, Continuous
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => (⟨p.1 i, p.2 i⟩ : ℂ) :=
    fun i => Complex.equivRealProdCLM.symm.continuous.comp
      (((EuclideanSpace.proj i).continuous.comp continuous_fst).prodMk
        ((EuclideanSpace.proj i).continuous.comp continuous_snd))
  exact (hc 0).prodMk ((hc 1).prodMk (hc 2))

/-- The pair of the real parts and of the imaginary parts of a point of complex three-space. -/
def ofComplex (z : ℂ × ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (!₂[z.1.re, z.2.1.re, z.2.2.re], !₂[z.1.im, z.2.1.im, z.2.2.im])

/-- The pair of real and imaginary parts depends continuously on the point. -/
theorem continuous_ofComplex : Continuous ofComplex := by
  have h : ∀ f : ℂ × ℂ × ℂ → Fin 3 → ℝ, (∀ i, Continuous fun z => f z i) →
      Continuous fun z => (WithLp.toLp 2 (f z) : EuclideanSpace ℝ (Fin 3)) := fun f hf =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi hf)
  refine (h _ fun i => ?_).prodMk (h _ fun i => ?_) <;> fin_cases i <;> simp <;> fun_prop

/-- The pair of the real and imaginary parts of the complex coordinates of a pair is the
pair. -/
theorem ofComplex_toComplex (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ofComplex (toComplex p) = p := by
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> rfl

/-- The complex coordinates of the pair of the real and imaginary parts of a point are the
point. -/
theorem toComplex_ofComplex (z : ℂ × ℂ × ℂ) : toComplex (ofComplex z) = z := rfl

/-- The complex coordinates determine the pair. -/
theorem toComplex_injective : Function.Injective toComplex :=
  Function.LeftInverse.injective ofComplex_toComplex

/-- A pair lies in the region exactly when its complex coordinates satisfy the equation of the
quadric and its imaginary part has square norm less than `1/16`. -/
theorem mem_region_iff (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    p ∈ region ↔ (toComplex p).1 ^ 2 + (toComplex p).2.1 ^ 2 + (toComplex p).2.2 ^ 2 = 1 ∧
      p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 < 1 / 16 := by
  have h : (toComplex p).1 ^ 2 + (toComplex p).2.1 ^ 2 + (toComplex p).2.2 ^ 2 = 1 ↔
      p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2 = 0 ∧
        p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 + (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2) := by
    rw [Complex.ext_iff]
    simp only [toComplex, pow_two, Complex.add_re, Complex.mul_re, Complex.one_re,
      Complex.add_im, Complex.mul_im, Complex.one_im]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  unfold region
  rw [Set.mem_ofPred_eq, h, and_assoc]

/-- The complex coordinates of a point of the region satisfy the equation of the quadric. -/
theorem toComplex_sq_add {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ region) :
    (toComplex p).1 ^ 2 + (toComplex p).2.1 ^ 2 + (toComplex p).2.2 ^ 2 = 1 :=
  ((mem_region_iff p).1 hp).1

/-- The imaginary part of the third complex coordinate of a point of the region is less than
`1/4` in absolute value. -/
theorem toComplex_im_sq_lt {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ region) : (toComplex p).2.2.im ^ 2 < 1 / 16 := by
  obtain ⟨-, -, h3⟩ := hp
  change p.2 2 ^ 2 < 1 / 16
  nlinarith [sq_nonneg (p.2 0), sq_nonneg (p.2 1)]

/-- The map `w (z) = ((1 + i z₂) z₀, (1 + i z₂) z₁)` in real coordinates: the pair `(a, b)` goes
to the real and imaginary parts of the two components. -/
def flatMap (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[(1 - p.2 2) * p.1 0 - p.1 2 * p.2 0, (1 - p.2 2) * p.2 0 + p.1 2 * p.1 0,
    (1 - p.2 2) * p.1 1 - p.1 2 * p.2 1, (1 - p.2 2) * p.2 1 + p.1 2 * p.1 1]

/-- The map `w` in real coordinates is continuous. -/
theorem continuous_flatMap : Continuous flatMap := by
  have h0 : ∀ i : Fin 3, Continuous
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => p.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_fst
  have h1 : ∀ i : Fin 3, Continuous
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((continuous_const.sub (h1 2)).mul (h0 0)).sub ((h0 2).mul (h1 0))
  · exact ((continuous_const.sub (h1 2)).mul (h1 0)).add ((h0 2).mul (h0 0))
  · exact ((continuous_const.sub (h1 2)).mul (h0 1)).sub ((h0 2).mul (h1 1))
  · exact ((continuous_const.sub (h1 2)).mul (h1 1)).add ((h0 2).mul (h0 1))

/-- The first coordinate of the map `w` is larger than `-4` on the region. -/
theorem neg_four_lt_flatMap_zero {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ region) : -4 < flatMap p 0 := by
  obtain ⟨-, h2, h3⟩ := hp
  have e0 := sq_nonneg (p.1 0)
  have e1 := sq_nonneg (p.1 1)
  have e2 := sq_nonneg (p.1 2)
  have f0 := sq_nonneg (p.2 0)
  have f1 := sq_nonneg (p.2 1)
  have f2 := sq_nonneg (p.2 2)
  have ha0 : |p.1 0| < 2 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
  have ha2 : |p.1 2| < 2 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
  have hb0 : |p.2 0| < 1 / 4 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
  have hb2 : |p.2 2| < 1 / 4 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
  rw [abs_lt] at ha0 ha2 hb0 hb2
  change -4 < (1 - p.2 2) * p.1 0 - p.1 2 * p.2 0
  nlinarith [ha0.1, ha0.2, ha2.1, ha2.2, hb0.1, hb0.2, hb2.1, hb2.2]

/-- The part `|b| < 1/4` of the complex affine quadric `z₀² + z₁² + z₂² = 1`, `z = a + i b`: the
space of the pairs `(a, b)` of vectors of `ℝ³` with `a ⬝ b = 0`, `|a|² = 1 + |b|²` and
`|b|² < 1/16`, a neighbourhood of the zero section in the cotangent bundle of the sphere. -/
def Space : Type := region

namespace Space

instance : TopologicalSpace Space := instTopologicalSpaceSubtype

instance : T2Space Space := inferInstanceAs (T2Space region)

/-- The pair `(a, b)` of a point of the quadric. -/
def val (x : Space) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := Subtype.val x

/-- The pair of a point of the quadric lies in the region. -/
theorem val_mem (x : Space) : x.val ∈ region := Subtype.property x

/-- The pair of a point of the quadric depends continuously on the point. -/
theorem continuous_val : Continuous val := continuous_subtype_val

/-- A point of the quadric is determined by its pair. -/
theorem val_injective : Function.Injective val := Subtype.val_injective

/-- The quadric carries the topology of the pairs. -/
theorem isEmbedding_val : Topology.IsEmbedding val := Topology.IsEmbedding.subtypeVal

/-- The point of the quadric with a given pair in the region. -/
def mk (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (hp : p ∈ region) : Space :=
  ⟨p, hp⟩

/-- The pair of the point with a given pair. -/
@[simp]
theorem val_mk (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (hp : p ∈ region) :
    (mk p hp).val = p := rfl

end Space

/-- The map `w` on the quadric, moved by `4` along the first coordinate axis into the closed
upper half-space of `ℝ⁴`, in whose interior its values lie. -/
def chartMap (x : Space) : EuclideanHalfSpace 4 :=
  ⟨flatMap x.val + EuclideanSpace.single 0 4, by
    have h := neg_four_lt_flatMap_zero x.val_mem
    simp only [PiLp.add_apply, PiLp.single_apply, if_true]
    linarith⟩

/-- The chart map is the map `w` in real coordinates, moved by `4` along the first axis. -/
theorem chartMap_val (x : Space) :
    (chartMap x).val = flatMap x.val + EuclideanSpace.single 0 4 := rfl

/-- The values of the chart map lie in the open upper half-space. -/
theorem chartMap_val_zero_pos (x : Space) : 0 < (chartMap x).val 0 := by
  have h := neg_four_lt_flatMap_zero x.val_mem
  rw [chartMap_val]
  simp only [PiLp.add_apply, PiLp.single_apply, if_true]
  linarith

/-- The chart map is continuous. -/
theorem continuous_chartMap : Continuous chartMap :=
  ((continuous_flatMap.comp Space.continuous_val).add continuous_const).subtype_mk _

/-- The point of complex three-space with third coordinate `1` whose first two coordinates are
those of a point of the half-space, moved back by `4`. -/
def halfSpaceToComplex (y : EuclideanHalfSpace 4) : ℂ × ℂ × ℂ :=
  (⟨y.val 0 - 4, y.val 1⟩, ⟨y.val 2, y.val 3⟩, 1)

/-- The map from the half-space to complex three-space is continuous. -/
theorem continuous_halfSpaceToComplex : Continuous halfSpaceToComplex := by
  have h : ∀ i : Fin 4, Continuous fun y : EuclideanHalfSpace 4 => y.val i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  have hc : ∀ f g : EuclideanHalfSpace 4 → ℝ, Continuous f → Continuous g →
      Continuous fun y => (⟨f y, g y⟩ : ℂ) := fun f g hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  exact (hc _ _ ((h 0).sub continuous_const) (h 1)).prodMk
    ((hc _ _ (h 2) (h 3)).prodMk continuous_const)

/-- The complex model map at a point of the quadric is the chart map, with `1` as third
coordinate. -/
theorem complexModel_toComplex (x : Space) :
    complexModel (toComplex x.val) = halfSpaceToComplex (chartMap x) := by
  have h0 : (chartMap x).val 0 - 4 = flatMap x.val 0 := by
    rw [chartMap_val]
    simp
  have hi : ∀ i : Fin 4, i ≠ 0 → (chartMap x).val i = flatMap x.val i := fun i hi => by
    rw [chartMap_val]
    simp [hi]
  refine Prod.ext ?_ (Prod.ext ?_ (toComplex_sq_add x.val_mem))
  · apply Complex.ext
    · change ((1 + I * (toComplex x.val).2.2) * (toComplex x.val).1).re = (chartMap x).val 0 - 4
      rw [h0]
      change _ = (1 - x.val.2 2) * x.val.1 0 - x.val.1 2 * x.val.2 0
      simp only [toComplex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      ring
    · change ((1 + I * (toComplex x.val).2.2) * (toComplex x.val).1).im = (chartMap x).val 1
      rw [hi 1 (by decide)]
      change _ = (1 - x.val.2 2) * x.val.2 0 + x.val.1 2 * x.val.1 0
      simp only [toComplex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      ring
  · apply Complex.ext
    · change ((1 + I * (toComplex x.val).2.2) * (toComplex x.val).2.1).re = (chartMap x).val 2
      rw [hi 2 (by decide)]
      change _ = (1 - x.val.2 2) * x.val.1 1 - x.val.1 2 * x.val.2 1
      simp only [toComplex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      ring
    · change ((1 + I * (toComplex x.val).2.2) * (toComplex x.val).2.1).im = (chartMap x).val 3
      rw [hi 3 (by decide)]
      change _ = (1 - x.val.2 2) * x.val.2 1 + x.val.1 2 * x.val.1 1
      simp only [toComplex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      ring

/-- **The map `w` is a local homeomorphism** from the part `|b| < 1/4` of the quadric to the
half-space of `ℝ⁴`. -/
theorem isLocalHomeomorph_chartMap : IsLocalHomeomorph chartMap := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨e, hxe, he⟩ := exists_openPartialHomeomorph_complexModel
    (toComplex_sq_add x.val_mem) (toComplex_im_sq_lt x.val_mem)
  have hcont : Continuous fun y : Space => toComplex y.val :=
    continuous_toComplex.comp Space.continuous_val
  set N : Set Space := {y | toComplex y.val ∈ e.source} with hN
  have hNo : IsOpen N := e.open_source.preimage hcont
  refine ⟨N, hNo.mem_nhds hxe, ?_⟩
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_chartMap.comp continuous_subtype_val) ?_ ?_
  · rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
    have h1 : complexModel (toComplex y.val) = complexModel (toComplex y'.val) := by
      rw [complexModel_toComplex, complexModel_toComplex]
      have h2 : chartMap y = chartMap y' := h
      rw [h2]
    rw [← he] at h1
    have h3 := e.injOn hy hy' h1
    exact Subtype.ext (Space.val_injective (toComplex_injective h3))
  · intro O hO
    obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨O₂, hO₂, rfl⟩ := Space.isEmbedding_val.isInducing.isOpen_iff.1 hO₁
    -- the open set of complex three-space that gives the open set of the quadric
    set V : Set (ℂ × ℂ × ℂ) := e.source ∩ (ofComplex ⁻¹' O₂ ∩
      {z | z.1.im ^ 2 + z.2.1.im ^ 2 + z.2.2.im ^ 2 < 1 / 16}) with hV
    have hVo : IsOpen V := by
      refine e.open_source.inter ((hO₂.preimage continuous_ofComplex).inter ?_)
      exact isOpen_lt (by fun_prop) continuous_const
    have himg : IsOpen (e '' V) := e.isOpen_image_of_subset_source hVo Set.inter_subset_left
    have hset : N.domRestrict chartMap '' (Subtype.val ⁻¹' (Space.val ⁻¹' O₂)) =
        halfSpaceToComplex ⁻¹' (e '' V) := by
      ext u
      constructor
      · rintro ⟨⟨y, hy⟩, hyO, rfl⟩
        refine ⟨toComplex y.val, ⟨hy, ?_, ?_⟩, ?_⟩
        · change ofComplex (toComplex y.val) ∈ O₂
          rw [ofComplex_toComplex]
          exact hyO
        · exact ((mem_region_iff _).1 y.val_mem).2
        · rw [he]
          exact complexModel_toComplex y
      · rintro ⟨z, ⟨hz, hzO, hzb⟩, hzu⟩
        rw [he] at hzu
        have hq : z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 = 1 := congrArg (fun p => p.2.2) hzu
        have hreg : ofComplex z ∈ region := (mem_region_iff _).2 ⟨hq, hzb⟩
        refine ⟨⟨Space.mk (ofComplex z) hreg, hz⟩, hzO, ?_⟩
        have h1 : halfSpaceToComplex (chartMap (Space.mk (ofComplex z) hreg)) =
            halfSpaceToComplex u := by
          rw [← complexModel_toComplex, Space.val_mk, toComplex_ofComplex]
          exact hzu
        apply Subtype.ext
        have h10 := congrArg (fun p : ℂ × ℂ × ℂ => p.1.re) h1
        have h11 := congrArg (fun p : ℂ × ℂ × ℂ => p.1.im) h1
        have h12 := congrArg (fun p : ℂ × ℂ × ℂ => p.2.1.re) h1
        have h13 := congrArg (fun p : ℂ × ℂ × ℂ => p.2.1.im) h1
        simp only [halfSpaceToComplex] at h10 h11 h12 h13
        ext i
        fin_cases i
        · exact sub_left_injective h10
        · exact h11
        · exact h12
        · exact h13
    rw [hset]
    exact himg.preimage continuous_halfSpaceToComplex

/-! ### The manifold -/

/-- The charts of the quadric: the local homeomorphisms to the half-space of `ℝ⁴` that the map
`w` restricts to. -/
instance : ChartedSpace (EuclideanHalfSpace 4) Space :=
  isLocalHomeomorph_chartMap.etaleChartedSpace

/-- Every chart of the quadric is a restriction of the chart map. -/
theorem atlas_eq : ∀ e ∈ atlas (EuclideanHalfSpace 4) Space, ⇑e = chartMap :=
  fun _ h => h

instance : IsManifold (𝓡∂ 4) ∞ Space :=
  Manifold.isManifold_of_atlas_eq atlas_eq _ _

/-- Every point of the quadric is an interior point: the chart map takes its values in the open
half-space. -/
theorem isInteriorPoint (x : Space) : (𝓡∂ 4).IsInteriorPoint x := by
  change extChartAt (𝓡∂ 4) x x ∈ interior (Set.range (𝓡∂ 4))
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  have h : extChartAt (𝓡∂ 4) x x = (chartMap x).val := by
    rw [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      atlas_eq _ (chart_mem_atlas (EuclideanHalfSpace 4) x)]
    rfl
  rw [h]
  exact chartMap_val_zero_pos x

/-- The orientation of the quadric that the chart map carries to the standard orientation of
`ℝ⁴`: at every point, the orientation of the standard basis of the model vector space. -/
def Space.orientation : Manifold.Orientation (𝓡∂ 4) Space :=
  Manifold.orientationOfAtlasEq atlas_eq
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)

end Quadric

end Manifold3
