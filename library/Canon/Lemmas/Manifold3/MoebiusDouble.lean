/-
The boundary of a tubular neighbourhood of the Möbius band in the open solid torus.
-/
import Canon.Lemmas.Manifold3.MoebiusChart
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Order.IntermediateValue

/-!
# The orientable double of the Möbius band

The open solid torus is `ℂ × Circle` and `Manifold3.moebiusBand` is the Möbius band in it. Every
point of the solid torus is `(ζ u, u²)` for a complex number `ζ` and a point `u` of the circle,
unique up to changing the signs of both; the band is the locus where `ζ` is real, and the
imaginary part of `ζ` is the normal coordinate, defined up to sign. Its square is the function
`Manifold3.moebiusNormalSq`.

The surface `Manifold3.moebiusDouble` is the level set `1` of the squared normal coordinate: the
boundary of the tubular neighbourhood of radius `1` of the band. It is an open annulus, the
image of `ℝ × Circle` under `(r, u) ↦ ((r + i) u, u²)`, and it covers the band twice.

## Main results

* `moebiusDoubleSwap`, `moebiusDoubleRetract`: the reflection in the band and the segments of
  the tubular neighbourhood, with the properties that make `moebiusDouble` the boundary of an
  interval bundle neighbourhood of the band (`moebiusDoubleRetract_eq_iff`,
  `range_moebiusDoubleRetract_zero`, `isClosedMap_moebiusDoubleRetract`,
  `frontier_range_moebiusDoubleRetract`).
* `exists_flat_chart_moebiusDouble`: the surface is locally flat.
* `moebiusDouble_exists_extension`: a map of the closed disc into the solid torus that sends the
  boundary circle into `moebiusDouble` can be changed, without changing it on the boundary
  circle, into a map of the disc into `moebiusDouble`.
* `moebiusDouble_twoSided`: the surface has a bicollar neighbourhood, while the band has none.
-/

open Topology Set

namespace Manifold3

/-- Every point of the open solid torus is of the form `(ζ u, u²)`. -/
theorem exists_eq_mul_sq (p : ℂ × Circle) : ∃ ζ : ℂ, ∃ u : Circle, p = (ζ * u, u ^ 2) := by
  obtain ⟨u, hu⟩ := exists_circle_sq_eq p.2
  refine ⟨p.1 / u, u, Prod.ext ?_ hu.symm⟩
  simp

/-- Every point of the open solid torus is of the form `(ζ u, u²)` with the imaginary part of `ζ`
not negative. -/
theorem exists_eq_mul_sq_im_nonneg (p : ℂ × Circle) :
    ∃ ζ : ℂ, ∃ u : Circle, 0 ≤ ζ.im ∧ p = (ζ * u, u ^ 2) := by
  obtain ⟨ζ, u, rfl⟩ := exists_eq_mul_sq p
  rcases le_total 0 ζ.im with h | h
  · exact ⟨ζ, u, h, rfl⟩
  · refine ⟨-ζ, -u, by simpa using h, Prod.ext ?_ ?_⟩
    · simp
    · simp

/-- The square of the normal coordinate of a point of the open solid torus with respect to the
Möbius band: at `(ζ u, u²)` it is the square of the imaginary part of `ζ`. -/
noncomputable def moebiusNormalSq (p : ℂ × Circle) : ℝ :=
  (‖p.1‖ ^ 2 - (p.1 ^ 2 * (starRingEnd ℂ) (p.2 : ℂ)).re) / 2

/-- The squared normal coordinate is continuous. -/
theorem continuous_moebiusNormalSq : Continuous moebiusNormalSq := by
  unfold moebiusNormalSq
  have h1 : Continuous fun p : ℂ × Circle => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  fun_prop

/-- The squared normal coordinate of `(ζ u, u²)` is the square of the imaginary part of `ζ`. -/
theorem moebiusNormalSq_mul_sq (ζ : ℂ) (u : Circle) :
    moebiusNormalSq (ζ * u, u ^ 2) = ζ.im ^ 2 := by
  have hu : (u : ℂ) * (starRingEnd ℂ) (u : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe]; simp
  have h1 : (ζ * (u : ℂ)) ^ 2 * (starRingEnd ℂ) ((u ^ 2 : Circle) : ℂ) = ζ ^ 2 := by
    rw [Circle.coe_pow, map_pow]
    calc (ζ * (u : ℂ)) ^ 2 * (starRingEnd ℂ) (u : ℂ) ^ 2
        = ζ ^ 2 * ((u : ℂ) * (starRingEnd ℂ) (u : ℂ)) ^ 2 := by ring
      _ = ζ ^ 2 := by rw [hu]; ring
  unfold moebiusNormalSq
  rw [h1, norm_mul, Circle.norm_coe, mul_one, Complex.sq_norm, Complex.normSq_apply]
  have : (ζ ^ 2).re = ζ.re * ζ.re - ζ.im * ζ.im := by
    rw [pow_two, Complex.mul_re]
  rw [this]
  ring

/-- The Möbius band is the zero locus of the squared normal coordinate. -/
theorem mem_moebiusBand_iff_normalSq {p : ℂ × Circle} :
    p ∈ moebiusBand ↔ moebiusNormalSq p = 0 := by
  obtain ⟨ζ, u, rfl⟩ := exists_eq_mul_sq p
  rw [moebiusNormalSq_mul_sq]
  constructor
  · intro h
    obtain ⟨r, u', h1, h2⟩ := mem_moebiusBand_iff.mp h
    have h3 : (u : ℂ) ^ 2 = (u' : ℂ) ^ 2 := by
      have := congrArg (fun c : Circle => (c : ℂ)) h2
      simpa using this
    have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h4 | h4
    · rw [← h4] at h1
      have : ζ = (r : ℂ) := mul_right_cancel₀ hu h1
      rw [this]; simp
    · rw [← neg_eq_iff_eq_neg] at h4
      rw [← h4] at h1
      have : ζ = -(r : ℂ) := by
        apply mul_right_cancel₀ hu
        rw [h1]; ring
      rw [this]; simp
  · intro h
    have him : ζ.im = 0 := by simpa using h
    have : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [him])
    exact mem_moebiusBand_iff.mpr ⟨ζ.re, u, by rw [← this], rfl⟩

/-- The boundary of the tubular neighbourhood of radius `1` of the Möbius band in the open solid
torus: the image of `ℝ × Circle` under `(r, u) ↦ ((r + i) u, u²)`, the points at distance `1`
from the band along its normal lines. It is an open annulus that winds twice around the solid
torus. -/
def moebiusDouble : Set (ℂ × Circle) :=
  range fun p : ℝ × Circle => ((((p.1 : ℂ) + Complex.I) * (p.2 : ℂ)), p.2 ^ 2)

/-- The point `((r + i) u, u²)` lies on the surface `moebiusDouble`. -/
theorem mul_sq_mem_moebiusDouble (r : ℝ) (u : Circle) :
    (((r : ℂ) + Complex.I) * (u : ℂ), u ^ 2) ∈ moebiusDouble :=
  ⟨(r, u), rfl⟩

/-- The surface `moebiusDouble` is the level set `1` of the squared normal coordinate. -/
theorem mem_moebiusDouble_iff {p : ℂ × Circle} :
    p ∈ moebiusDouble ↔ moebiusNormalSq p = 1 := by
  constructor
  · rintro ⟨⟨r, u⟩, rfl⟩
    rw [moebiusNormalSq_mul_sq]
    simp
  · obtain ⟨ζ, u, hζ, rfl⟩ := exists_eq_mul_sq_im_nonneg p
    rw [moebiusNormalSq_mul_sq]
    intro h
    have h1 : ζ.im = 1 := by nlinarith
    have : ζ = (ζ.re : ℂ) + Complex.I := Complex.ext (by simp) (by simp [h1])
    rw [this]
    exact mul_sq_mem_moebiusDouble ζ.re u

/-- The surface `moebiusDouble` is a closed subset of the open solid torus. -/
theorem isClosed_moebiusDouble : IsClosed moebiusDouble := by
  have : moebiusDouble = moebiusNormalSq ⁻¹' {1} := by
    ext p
    exact mem_moebiusDouble_iff
  rw [this]
  exact isClosed_singleton.preimage continuous_moebiusNormalSq

/-- The surface `moebiusDouble` does not meet the Möbius band. -/
theorem disjoint_moebiusBand_moebiusDouble : Disjoint moebiusBand moebiusDouble := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [mem_moebiusBand_iff_normalSq] at hp
  rw [mem_moebiusDouble_iff, hp] at hq
  exact zero_ne_one hq

/-- Scaling of the normal coordinate by the factor `s`: the point `(ζ u, u²)` goes to
`((Re ζ + s Im ζ i) u, u²)`. At `s = 1` this is the identity, at `s = 0` the projection onto the
Möbius band along its normal lines, at `s = -1` the reflection in the band. -/
noncomputable def moebiusScale (s : ℝ) (p : ℂ × Circle) : ℂ × Circle :=
  ((((1 + s) / 2 : ℝ) : ℂ) * p.1 + (((1 - s) / 2 : ℝ) : ℂ) * ((starRingEnd ℂ) p.1 * (p.2 : ℂ)),
    p.2)

/-- The scaling of the normal coordinate is continuous in the factor and the point together. -/
theorem continuous_moebiusScale :
    Continuous fun q : ℝ × (ℂ × Circle) => moebiusScale q.1 q.2 := by
  unfold moebiusScale
  have h1 : Continuous fun q : ℝ × (ℂ × Circle) => (q.2.2 : ℂ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have h2 : Continuous fun q : ℝ × (ℂ × Circle) => (starRingEnd ℂ) q.2.1 :=
    Complex.continuous_conj.comp (continuous_fst.comp continuous_snd)
  refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
  refine Continuous.add ?_ ?_
  · exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (continuous_fst.comp continuous_snd)
  · exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (h2.mul h1)

/-- The scaling by `s` sends `(ζ u, u²)` to `((Re ζ + s Im ζ i) u, u²)`. -/
theorem moebiusScale_mul_sq (s : ℝ) (ζ : ℂ) (u : Circle) :
    moebiusScale s (ζ * u, u ^ 2) =
      (((ζ.re : ℂ) + ((s * ζ.im : ℝ) : ℂ) * Complex.I) * u, u ^ 2) := by
  have hu : (starRingEnd ℂ) (u : ℂ) * (u : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Circle.normSq_coe]; simp
  unfold moebiusScale
  refine Prod.ext ?_ rfl
  simp only [Circle.coe_pow, map_mul]
  have h1 : (starRingEnd ℂ) ζ * (starRingEnd ℂ) (u : ℂ) * (u : ℂ) ^ 2 =
      (starRingEnd ℂ) ζ * u := by
    calc (starRingEnd ℂ) ζ * (starRingEnd ℂ) (u : ℂ) * (u : ℂ) ^ 2
        = (starRingEnd ℂ) ζ * ((starRingEnd ℂ) (u : ℂ) * (u : ℂ)) * u := by ring
      _ = (starRingEnd ℂ) ζ * u := by rw [hu, mul_one]
  rw [h1]
  have h2 : (((1 + s) / 2 : ℝ) : ℂ) * ζ + (((1 - s) / 2 : ℝ) : ℂ) * (starRingEnd ℂ) ζ =
      (ζ.re : ℂ) + ((s * ζ.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
      ring
    · simp
      ring
  rw [← h2]
  ring

/-- The scaling of the normal coordinate by the factor `1` is the identity. -/
theorem moebiusScale_one (p : ℂ × Circle) : moebiusScale 1 p = p := by
  unfold moebiusScale
  refine Prod.ext ?_ rfl
  simp

/-- The scaling by `s` multiplies the squared normal coordinate by `s²`. -/
theorem moebiusNormalSq_moebiusScale (s : ℝ) (p : ℂ × Circle) :
    moebiusNormalSq (moebiusScale s p) = s ^ 2 * moebiusNormalSq p := by
  obtain ⟨ζ, u, rfl⟩ := exists_eq_mul_sq p
  rw [moebiusScale_mul_sq, moebiusNormalSq_mul_sq, moebiusNormalSq_mul_sq]
  simp
  ring

/-- The scaling by `s` sends `((r + i) u, u²)` to `((r + s i) u, u²)`. -/
theorem moebiusScale_add_I_mul (s r : ℝ) (u : Circle) :
    moebiusScale s (((r : ℂ) + Complex.I) * u, u ^ 2) =
      (((r : ℂ) + (s : ℂ) * Complex.I) * u, u ^ 2) := by
  rw [moebiusScale_mul_sq]
  simp

/-- The equality of two points `((r + s i) u, u²)` with `s ≥ 0`, spelled out. -/
theorem mul_sq_eq_mul_sq_iff {r r' s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u u' : Circle) :
    ((((r : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ), u ^ 2) : ℂ × Circle) =
        (((r' : ℂ) + (t : ℂ) * Complex.I) * (u' : ℂ), u' ^ 2) ↔
      s = t ∧ ((r = r' ∧ u = u') ∨ (s = 0 ∧ r' = -r ∧ u' = -u)) := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    have h3 : (u : ℂ) ^ 2 = (u' : ℂ) ^ 2 := by
      have := congrArg (fun c : Circle => (c : ℂ)) h2
      simpa using this
    have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h4 | h4
    · have hu' : u = u' := Circle.ext h4
      subst hu'
      have h5 : (r : ℂ) + (s : ℂ) * Complex.I = (r' : ℂ) + (t : ℂ) * Complex.I :=
        mul_right_cancel₀ hu h1
      have hre := congrArg Complex.re h5
      have him := congrArg Complex.im h5
      simp at hre him
      exact ⟨him, Or.inl ⟨hre, rfl⟩⟩
    · have hu' : u' = -u := by
        apply Circle.ext
        rw [Circle.coe_neg, h4, neg_neg]
      subst hu'
      have h5 : (r : ℂ) + (s : ℂ) * Complex.I = -((r' : ℂ) + (t : ℂ) * Complex.I) := by
        apply mul_right_cancel₀ hu
        rw [h1, Circle.coe_neg]
        ring
      have hre := congrArg Complex.re h5
      have him := congrArg Complex.im h5
      simp at hre him
      have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      exact ⟨by rw [hs0, ht0], Or.inr ⟨hs0, by linarith, rfl⟩⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · rfl
    · refine Prod.ext ?_ ?_
      · simp
      · simp

/-- The surface `moebiusDouble` is connected. -/
theorem isConnected_moebiusDouble : IsConnected moebiusDouble := by
  have hc : Continuous fun p : ℝ × Circle =>
      ((((p.1 : ℂ) + Complex.I) * (p.2 : ℂ), p.2 ^ 2) : ℂ × Circle) :=
    Continuous.prodMk
      (((Complex.continuous_ofReal.comp continuous_fst).add continuous_const).mul
        (continuous_subtype_val.comp continuous_snd))
      (continuous_snd.pow 2)
  exact isConnected_range hc

/-- Two points `((r + i) u, u²)` of the surface `moebiusDouble` are equal only if the parameters
are equal. -/
theorem add_I_mul_sq_eq_iff {r r' : ℝ} (u u' : Circle) :
    ((((r : ℂ) + Complex.I) * (u : ℂ), u ^ 2) : ℂ × Circle) =
        (((r' : ℂ) + Complex.I) * (u' : ℂ), u' ^ 2) ↔ r = r' ∧ u = u' := by
  have h := mul_sq_eq_mul_sq_iff (r := r) (r' := r') (s := 1) (t := 1) zero_le_one zero_le_one
    u u'
  simp only [Complex.ofReal_one, one_mul, one_ne_zero, false_and, or_false, true_and] at h
  exact h

/-- A point of the open solid torus fixed by a scaling of the normal coordinate with factor
other than `1` lies on the Möbius band. -/
theorem mem_moebiusBand_of_moebiusScale_eq {s : ℝ} (hs : s ≠ 1) {p : ℂ × Circle}
    (h : moebiusScale s p = p) : p ∈ moebiusBand := by
  obtain ⟨ζ, u, rfl⟩ := exists_eq_mul_sq p
  rw [moebiusScale_mul_sq] at h
  have h1 : ((ζ.re : ℂ) + ((s * ζ.im : ℝ) : ℂ) * Complex.I) * (u : ℂ) = ζ * u :=
    congrArg Prod.fst h
  have h2 := congrArg Complex.im (mul_right_cancel₀ (Circle.coe_ne_zero u) h1)
  have h2' : s * ζ.im = ζ.im := by simpa using h2
  have h3 : ζ.im = 0 := by
    have h4 : (s - 1) * ζ.im = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd (sub_eq_zero.mp h5) hs
    · exact h5
  rw [mem_moebiusBand_iff_normalSq, moebiusNormalSq_mul_sq, h3]
  norm_num

/-- The reflection in the Möbius band maps the surface `moebiusDouble` to itself. -/
theorem moebiusScale_neg_one_mem {p : ℂ × Circle} (hp : p ∈ moebiusDouble) :
    moebiusScale (-1) p ∈ moebiusDouble := by
  rw [mem_moebiusDouble_iff, moebiusNormalSq_moebiusScale, mem_moebiusDouble_iff.mp hp]
  norm_num

/-- The reflection in the Möbius band, as a self-map of the surface `moebiusDouble`: it sends
`((r + i) u, u²)` to `((r - i) u, u²)`. -/
noncomputable def moebiusDoubleSwap (x : moebiusDouble) : moebiusDouble :=
  ⟨moebiusScale (-1) x, moebiusScale_neg_one_mem x.2⟩

/-- The reflection in the Möbius band is continuous on the surface `moebiusDouble`. -/
theorem continuous_moebiusDoubleSwap : Continuous moebiusDoubleSwap :=
  Continuous.subtype_mk
    (continuous_moebiusScale.comp (continuous_const.prodMk continuous_subtype_val)) _

/-- The reflection in the Möbius band has no fixed point on the surface `moebiusDouble`. -/
theorem moebiusDoubleSwap_ne (x : moebiusDouble) : moebiusDoubleSwap x ≠ x := by
  intro h
  have h1 : moebiusScale (-1) (x : ℂ × Circle) = x := congrArg Subtype.val h
  have h2 := mem_moebiusBand_of_moebiusScale_eq (by norm_num) h1
  exact Set.disjoint_left.mp disjoint_moebiusBand_moebiusDouble h2 x.2

/-- The segments of the tubular neighbourhood of the Möbius band: the point `x` of the surface
`moebiusDouble` moves to the band along its normal line, being at normal distance `s` at time
`s`. -/
noncomputable def moebiusDoubleRetract (q : moebiusDouble × unitInterval) : ℂ × Circle :=
  moebiusScale (q.2 : ℝ) (q.1 : ℂ × Circle)

/-- The segments of the tubular neighbourhood depend continuously on the point and the time. -/
theorem continuous_moebiusDoubleRetract : Continuous moebiusDoubleRetract :=
  continuous_moebiusScale.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))

/-- The segment of the tubular neighbourhood from `x` is at `x` at time `1`. -/
theorem moebiusDoubleRetract_one (x : moebiusDouble) : moebiusDoubleRetract (x, 1) = x := by
  unfold moebiusDoubleRetract
  simp [moebiusScale_one]

/-- The segment from `((r + i) u, u²)` is at `((r + s i) u, u²)` at time `s`. -/
theorem moebiusDoubleRetract_mk (r : ℝ) (u : Circle) (s : unitInterval) :
    moebiusDoubleRetract (⟨_, mul_sq_mem_moebiusDouble r u⟩, s) =
      (((r : ℂ) + ((s : ℝ) : ℂ) * Complex.I) * u, u ^ 2) :=
  moebiusScale_add_I_mul s r u

/-- The reflection in the Möbius band sends `((r + i) u, u²)` to `((-r + i) (-u), (-u)²)`. -/
theorem moebiusDoubleSwap_mk (r : ℝ) (u : Circle) :
    moebiusDoubleSwap ⟨_, mul_sq_mem_moebiusDouble r u⟩ =
      ⟨_, mul_sq_mem_moebiusDouble (-r) (-u)⟩ := by
  apply Subtype.ext
  change moebiusScale (-1) (((r : ℂ) + Complex.I) * u, u ^ 2) = _
  rw [moebiusScale_add_I_mul]
  refine Prod.ext ?_ ?_
  · simp
    ring
  · simp

/-- Every point of the surface `moebiusDouble` is `((r + i) u, u²)` for some parameters. -/
theorem exists_eq_mk_moebiusDouble (x : moebiusDouble) :
    ∃ r : ℝ, ∃ u : Circle, x = ⟨_, mul_sq_mem_moebiusDouble r u⟩ := by
  obtain ⟨⟨r, u⟩, h⟩ := x.2
  exact ⟨r, u, Subtype.ext h.symm⟩

/-- Two segments of the tubular neighbourhood of the Möbius band meet only at the same time, and
then only if they are the same segment or end at the same point of the band, coming from the two
sides. -/
theorem moebiusDoubleRetract_eq_iff (x y : moebiusDouble) (s t : unitInterval) :
    moebiusDoubleRetract (x, s) = moebiusDoubleRetract (y, t) ↔
      s = t ∧ (x = y ∨ (s = 0 ∧ y = moebiusDoubleSwap x)) := by
  obtain ⟨r, u, rfl⟩ := exists_eq_mk_moebiusDouble x
  obtain ⟨r', u', rfl⟩ := exists_eq_mk_moebiusDouble y
  have h1 : ((s : ℝ) = (t : ℝ)) ↔ s = t := Subtype.ext_iff.symm
  have h2 : ((s : ℝ) = 0) ↔ s = 0 := by
    rw [Subtype.ext_iff]; rfl
  have h3 : (⟨_, mul_sq_mem_moebiusDouble r u⟩ : moebiusDouble) =
      ⟨_, mul_sq_mem_moebiusDouble r' u'⟩ ↔ r = r' ∧ u = u' := by
    rw [Subtype.mk.injEq]
    exact add_I_mul_sq_eq_iff u u'
  have h4 : (⟨_, mul_sq_mem_moebiusDouble r' u'⟩ : moebiusDouble) =
      ⟨_, mul_sq_mem_moebiusDouble (-r) (-u)⟩ ↔ r' = -r ∧ u' = -u := by
    rw [Subtype.mk.injEq]
    exact add_I_mul_sq_eq_iff u' (-u)
  rw [moebiusDoubleRetract_mk, moebiusDoubleRetract_mk, moebiusDoubleSwap_mk,
    mul_sq_eq_mul_sq_iff s.2.1 t.2.1, h1, h2, h3, h4]

/-- The end points of the segments of the tubular neighbourhood make up the Möbius band. -/
theorem range_moebiusDoubleRetract_zero :
    range (fun x : moebiusDouble => moebiusDoubleRetract (x, 0)) = moebiusBand := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rw [mem_moebiusBand_iff_normalSq]
    change moebiusNormalSq (moebiusScale _ _) = 0
    rw [moebiusNormalSq_moebiusScale]
    simp
  · rintro ⟨⟨r, u⟩, rfl⟩
    refine ⟨⟨_, mul_sq_mem_moebiusDouble r u⟩, ?_⟩
    change moebiusDoubleRetract (⟨_, mul_sq_mem_moebiusDouble r u⟩, 0) = _
    rw [moebiusDoubleRetract_mk]
    simp

/-- The segments of the tubular neighbourhood sweep out the points of the open solid torus
whose squared normal coordinate is at most `1`. -/
theorem range_moebiusDoubleRetract :
    range moebiusDoubleRetract = {p | moebiusNormalSq p ≤ 1} := by
  ext p
  constructor
  · rintro ⟨⟨x, s⟩, rfl⟩
    change moebiusNormalSq (moebiusScale _ _) ≤ 1
    rw [moebiusNormalSq_moebiusScale, mem_moebiusDouble_iff.mp x.2, mul_one]
    have h0 := s.2.1
    have h1 := s.2.2
    change (s : ℝ) ^ 2 ≤ 1
    nlinarith
  · obtain ⟨ζ, u, hζ, rfl⟩ := exists_eq_mul_sq_im_nonneg p
    intro h
    change moebiusNormalSq _ ≤ 1 at h
    rw [moebiusNormalSq_mul_sq] at h
    have h1 : ζ.im ≤ 1 := by nlinarith
    refine ⟨(⟨_, mul_sq_mem_moebiusDouble ζ.re u⟩, ⟨ζ.im, hζ, h1⟩), ?_⟩
    rw [moebiusDoubleRetract_mk]
    simp

/-- The surface `moebiusDouble` is the frontier of the tubular neighbourhood swept out by the
segments: stretching a point of the surface along its normal line leaves the neighbourhood. -/
theorem frontier_range_moebiusDoubleRetract :
    frontier (range moebiusDoubleRetract) = moebiusDouble := by
  rw [range_moebiusDoubleRetract]
  refine Subset.antisymm (fun p hp => mem_moebiusDouble_iff.2
    (frontier_le_subset_eq continuous_moebiusNormalSq continuous_const hp)) ?_
  intro p hp
  refine ⟨subset_closure (le_of_eq (mem_moebiusDouble_iff.mp hp)), fun hint => ?_⟩
  have hc : Continuous fun c : ℝ => moebiusScale c p :=
    continuous_moebiusScale.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) 1
    (by simpa [moebiusScale_one] using hint)
  have h1 := interior_subset (hball (show (1 + δ / 2 : ℝ) ∈ Metric.ball 1 δ by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ))
  change moebiusNormalSq (moebiusScale _ _) ≤ 1 at h1
  rw [moebiusNormalSq_moebiusScale, mem_moebiusDouble_iff.mp hp, mul_one] at h1
  nlinarith

/-- On the surface `moebiusDouble`, the first coordinate of a point is bounded in terms of the
first coordinate of any point of its segment. -/
theorem norm_sq_le_moebiusDoubleRetract (x : moebiusDouble) (s : unitInterval) :
    ‖(x : ℂ × Circle).1‖ ^ 2 ≤ ‖(moebiusDoubleRetract (x, s)).1‖ ^ 2 + 1 := by
  obtain ⟨r, u, rfl⟩ := exists_eq_mk_moebiusDouble x
  rw [moebiusDoubleRetract_mk]
  simp only [norm_mul, Circle.norm_coe, mul_one]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have h0 := s.2.1
  simp
  nlinarith

/-- The map of the segments of the tubular neighbourhood is proper. -/
theorem isProperMap_moebiusDoubleRetract : IsProperMap moebiusDoubleRetract := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_moebiusDoubleRetract, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ p ∈ K, ‖p.1‖ ≤ R := by
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
    exact ⟨R, fun p hp => hR _ (mem_image_of_mem _ hp)⟩
  have hc : IsCompact ((Subtype.val : moebiusDouble → ℂ × Circle) ⁻¹'
      (Metric.closedBall (0 : ℂ) (Real.sqrt (R ^ 2 + 1)) ×ˢ (univ : Set Circle))) :=
    isClosed_moebiusDouble.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((isCompact_closedBall 0 _).prod isCompact_univ)
  refine IsCompact.of_isClosed_subset (hc.prod isCompact_univ)
    (hK.isClosed.preimage continuous_moebiusDoubleRetract) ?_
  rintro ⟨x, s⟩ hxs
  refine ⟨⟨?_, mem_univ _⟩, mem_univ _⟩
  have h1 := norm_sq_le_moebiusDoubleRetract x s
  have h2 : ‖(moebiusDoubleRetract (x, s)).1‖ ≤ R := hR _ hxs
  have h3 : ‖(x : ℂ × Circle).1‖ ^ 2 ≤ R ^ 2 + 1 := by
    have h4 := norm_nonneg (moebiusDoubleRetract (x, s)).1
    nlinarith
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le h3

/-- The map of the segments of the tubular neighbourhood is a closed map. -/
theorem isClosedMap_moebiusDoubleRetract : IsClosedMap moebiusDoubleRetract :=
  isProperMap_moebiusDoubleRetract.isClosedMap

/-- A chart carries the part of a set in its domain onto the slice of its image by a model set
as soon as membership in the set is read off in the chart. -/
theorem image_source_inter_eq_target_inter {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y) (S : Set X) (P : Set Y)
    (h : ∀ p ∈ e.source, p ∈ S ↔ e p ∈ P) : e '' (e.source ∩ S) = e.target ∩ P := by
  ext y
  constructor
  · rintro ⟨p, ⟨hp, hS⟩, rfl⟩
    exact ⟨e.map_source hp, (h p hp).mp hS⟩
  · rintro ⟨hy, hP⟩
    refine ⟨e.symm y, ⟨e.map_target hy, ?_⟩, e.right_inv hy⟩
    rw [h _ (e.map_target hy), e.right_inv hy]
    exact hP

/-- The squared normal coordinate is the square of the last coordinate of a flattening chart of
the Möbius band. -/
theorem moebiusNormalSq_eq_moebiusChart_sq (s : Circle) (p : ℂ × Circle) :
    moebiusNormalSq p = (moebiusChart s p 2) ^ 2 := by
  have hne : (moebiusRoot s p.2 : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hp : p = (p.1 / (moebiusRoot s p.2 : ℂ) * (moebiusRoot s p.2 : ℂ), moebiusRoot s p.2 ^ 2) :=
    Prod.ext (div_mul_cancel₀ _ hne).symm (moebiusRoot_sq s p.2).symm
  rw [moebiusChart_apply_two]
  conv_lhs => rw [hp]
  rw [moebiusNormalSq_mul_sq]

/-- The surface `moebiusDouble` is locally flat in the open solid torus: every point of it lies
in the domain of a chart to `ℝ³` that carries the surface onto a coordinate plane. -/
theorem exists_flat_chart_moebiusDouble {x : ℂ × Circle} (hx : x ∈ moebiusDouble) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × Circle) (EuclideanSpace ℝ (Fin 3)),
      x ∈ Φ.source ∧ Φ '' (Φ.source ∩ moebiusDouble) = Φ.target ∩ {y | y 2 = 0} := by
  obtain ⟨s, hs⟩ := exists_circle_sq_eq x.2
  have hxs : x ∈ (moebiusChart s).source := by
    rw [moebiusChart_source]
    change x.2 / s ^ 2 ≠ -1
    rw [hs, div_self']
    intro h1
    have : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h1
    norm_num at this
  have hc : (moebiusChart s x 2) ^ 2 = 1 := by
    rw [← moebiusNormalSq_eq_moebiusChart_sq]
    exact mem_moebiusDouble_iff.mp hx
  have hU : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 0 < y 2 * moebiusChart s x 2} :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 2).mul continuous_const)
  let e := (moebiusChart s).restrOpen
    ((moebiusChart s).source ∩ moebiusChart s ⁻¹'
      {y : EuclideanSpace ℝ (Fin 3) | 0 < y 2 * moebiusChart s x 2})
    ((moebiusChart s).isOpen_inter_preimage hU)
  let Φ := e.transHomeomorph
    (Homeomorph.addRight (EuclideanSpace.single (2 : Fin 3) (-(moebiusChart s x 2))))
  refine ⟨Φ, ?_, ?_⟩
  · refine ⟨hxs, hxs, ?_⟩
    change 0 < moebiusChart s x 2 * moebiusChart s x 2
    nlinarith
  · apply image_source_inter_eq_target_inter
    intro p hp
    have hpos : 0 < moebiusChart s p 2 * moebiusChart s x 2 := hp.2.2
    have hΦ : Φ p 2 = moebiusChart s p 2 - moebiusChart s x 2 := by
      change (moebiusChart s p +
        EuclideanSpace.single (2 : Fin 3) (-(moebiusChart s x 2))) 2 = _
      simp
      ring
    change p ∈ moebiusDouble ↔ Φ p 2 = 0
    rw [hΦ, mem_moebiusDouble_iff, moebiusNormalSq_eq_moebiusChart_sq s p]
    constructor
    · intro h
      have h1 : (moebiusChart s p 2 - moebiusChart s x 2) *
          (moebiusChart s p 2 + moebiusChart s x 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact h2
      · exfalso
        have h3 : moebiusChart s p 2 = -(moebiusChart s x 2) := by linarith
        rw [h3] at hpos
        nlinarith
    · intro h
      have h1 : moebiusChart s p 2 = moebiusChart s x 2 := by linarith
      rw [h1]
      exact hc

/-- A continuous map of the closed disc to the circle has a continuous square root. -/
theorem exists_continuous_sqrt_closedBall (w : Metric.closedBall (0 : ℂ) 1 → Circle)
    (hw : Continuous w) :
    ∃ v : Metric.closedBall (0 : ℂ) 1 → Circle, Continuous v ∧ ∀ z, v z ^ 2 = w z := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  have : LocallyPathConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let a₀ : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (w a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨w, hw⟩ : C(Metric.closedBall (0 : ℂ) 1, Circle)) a₀ t₀ ht₀
  refine ⟨fun z => Circle.exp (F z / 2), ?_, fun z => ?_⟩
  · exact Circle.exp.continuous.comp (F.continuous.div_const 2)
  · have h1 : Circle.exp (F z) = w z := congrFun hF z
    rw [pow_two, ← Circle.exp_add, add_halves, h1]

/-- A continuous real function on the circle whose square is `1` is constant. -/
theorem eq_of_continuous_sq_eq_one (f : Circle → ℝ) (hf : Continuous f)
    (h : ∀ u, f u ^ 2 = 1) (u u' : Circle) : f u = f u' := by
  by_contra hne
  have h0 : (0 : ℝ) ∈ range f := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · apply intermediate_value_univ u u' hf
      have h1 := h u
      have h2 := h u'
      constructor
      · nlinarith
      · nlinarith
    · apply intermediate_value_univ u' u hf
      have h1 := h u
      have h2 := h u'
      constructor
      · nlinarith
      · nlinarith
  obtain ⟨u₀, hu₀⟩ := h0
  have := h u₀
  rw [hu₀] at this
  norm_num at this

/-- A map of the closed disc into the open solid torus that sends the boundary circle into the
surface `moebiusDouble` agrees on the boundary circle with a map of the disc into that surface.
So every loop of the surface that is null-homotopic in the solid torus is null-homotopic in the
surface: the surface is incompressible. -/
theorem moebiusDouble_exists_extension (d : Metric.closedBall (0 : ℂ) 1 → ℂ × Circle)
    (hd : Continuous d)
    (hbd : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ moebiusDouble) :
    ∃ g : Metric.closedBall (0 : ℂ) 1 → ℂ × Circle, Continuous g ∧ range g ⊆ moebiusDouble ∧
      ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = d z := by
  obtain ⟨v, hv, hvw⟩ := exists_continuous_sqrt_closedBall (fun z => (d z).2)
    (continuous_snd.comp hd)
  have hvc : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (v z : ℂ) :=
    continuous_subtype_val.comp hv
  have hζ : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (d z).1 / (v z : ℂ) :=
    (continuous_fst.comp hd).div hvc fun z => Circle.coe_ne_zero _
  have hdz : ∀ z, d z = ((d z).1 / (v z : ℂ) * (v z : ℂ), v z ^ 2) := fun z =>
    Prod.ext (div_mul_cancel₀ _ (Circle.coe_ne_zero _)).symm (hvw z).symm
  have hone : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ((d z).1 / (v z : ℂ)).im ^ 2 = 1 := by
    intro z hz
    have h1 := mem_moebiusDouble_iff.mp (hbd z hz)
    rw [hdz z, moebiusNormalSq_mul_sq] at h1
    exact h1
  let bd : Circle → Metric.closedBall (0 : ℂ) 1 := fun u =>
    ⟨(u : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩
  have hbdc : Continuous bd := Continuous.subtype_mk continuous_subtype_val _
  have hbdn : ∀ u, ‖(bd u : ℂ)‖ = 1 := fun u => Circle.norm_coe u
  have hconst : ∀ u u' : Circle, ((d (bd u)).1 / (v (bd u) : ℂ)).im =
      ((d (bd u')).1 / (v (bd u') : ℂ)).im :=
    eq_of_continuous_sq_eq_one (fun u => ((d (bd u)).1 / (v (bd u) : ℂ)).im)
      (Complex.continuous_im.comp (hζ.comp hbdc)) (fun u => hone (bd u) (hbdn u))
  set ε : ℝ := ((d (bd 1)).1 / (v (bd 1) : ℂ)).im with hε
  have hε2 : ε ^ 2 = 1 := hone (bd 1) (hbdn 1)
  have him : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ((d z).1 / (v z : ℂ)).im = ε := by
    intro z hz
    have hzu : z = bd ⟨(z : ℂ), by simp [Submonoid.unitSphere, hz]⟩ := Subtype.ext rfl
    rw [hzu]
    exact hconst _ 1
  refine ⟨fun z => (((((d z).1 / (v z : ℂ)).re : ℂ) + (ε : ℂ) * Complex.I) * (v z : ℂ),
    v z ^ 2), ?_, ?_, ?_⟩
  · refine Continuous.prodMk ?_ (hv.pow 2)
    exact ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp hζ)).add
      continuous_const).mul hvc
  · rintro _ ⟨z, rfl⟩
    rw [mem_moebiusDouble_iff, moebiusNormalSq_mul_sq]
    simpa using hε2
  · intro z hz
    conv_rhs => rw [hdz z]
    refine Prod.ext ?_ rfl
    have h1 : (((d z).1 / (v z : ℂ)).re : ℂ) + (ε : ℂ) * Complex.I = (d z).1 / (v z : ℂ) := by
      rw [← him z hz]
      exact Complex.re_add_im _
    change ((((d z).1 / (v z : ℂ)).re : ℂ) + (ε : ℂ) * Complex.I) * (v z : ℂ) = _
    rw [h1]

/-- A bicollar of the surface `moebiusDouble`: the point `x` moves along its normal line, being
at normal distance `1 + t / 2` at the parameter `t` of `[-1, 1]`. -/
noncomputable def moebiusDoubleCollar (q : moebiusDouble × Icc (-1 : ℝ) 1) : ℂ × Circle :=
  moebiusScale (1 + (q.2 : ℝ) / 2) (q.1 : ℂ × Circle)

/-- The bicollar of the surface `moebiusDouble` is continuous. -/
theorem continuous_moebiusDoubleCollar : Continuous moebiusDoubleCollar :=
  continuous_moebiusScale.comp
    ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 2)).prodMk
      (continuous_subtype_val.comp continuous_fst))

/-- The bicollar sends `((r + i) u, u²)` at the parameter `t` to `((r + (1 + t / 2) i) u, u²)`. -/
theorem moebiusDoubleCollar_mk (r : ℝ) (u : Circle) (t : Icc (-1 : ℝ) 1) :
    moebiusDoubleCollar (⟨_, mul_sq_mem_moebiusDouble r u⟩, t) =
      (((r : ℂ) + ((1 + (t : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * u, u ^ 2) :=
  moebiusScale_add_I_mul _ r u

/-- The bicollar of the surface `moebiusDouble` is the inclusion at the parameter `0`. -/
theorem moebiusDoubleCollar_zero (x : moebiusDouble) (t : Icc (-1 : ℝ) 1) (ht : (t : ℝ) = 0) :
    moebiusDoubleCollar (x, t) = x := by
  unfold moebiusDoubleCollar
  simp [ht, moebiusScale_one]

/-- The bicollar of the surface `moebiusDouble` is injective. -/
theorem injective_moebiusDoubleCollar : Function.Injective moebiusDoubleCollar := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  obtain ⟨r, u, rfl⟩ := exists_eq_mk_moebiusDouble x
  obtain ⟨r', u', rfl⟩ := exists_eq_mk_moebiusDouble y
  have hs : (0 : ℝ) < 1 + (s : ℝ) / 2 := by linarith [s.2.1]
  have ht : (0 : ℝ) < 1 + (t : ℝ) / 2 := by linarith [t.2.1]
  rw [moebiusDoubleCollar_mk, moebiusDoubleCollar_mk, mul_sq_eq_mul_sq_iff hs.le ht.le] at h
  obtain ⟨hst, ⟨hr, hu⟩ | ⟨h0, -⟩⟩ := h
  · subst hr hu
    have : s = t := Subtype.ext (by linarith)
    rw [this]
  · exact absurd h0 hs.ne'

/-- The bicollar of the surface `moebiusDouble` is a proper map. -/
theorem isProperMap_moebiusDoubleCollar : IsProperMap moebiusDoubleCollar := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_moebiusDoubleCollar, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ p ∈ K, ‖p.1‖ ≤ R := by
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
    exact ⟨R, fun p hp => hR _ (mem_image_of_mem _ hp)⟩
  have hc : IsCompact ((Subtype.val : moebiusDouble → ℂ × Circle) ⁻¹'
      (Metric.closedBall (0 : ℂ) (Real.sqrt (R ^ 2 + 1)) ×ˢ (univ : Set Circle))) :=
    isClosed_moebiusDouble.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((isCompact_closedBall 0 _).prod isCompact_univ)
  refine IsCompact.of_isClosed_subset (hc.prod isCompact_univ)
    (hK.isClosed.preimage continuous_moebiusDoubleCollar) ?_
  rintro ⟨x, s⟩ hxs
  refine ⟨⟨?_, mem_univ _⟩, mem_univ _⟩
  have h2 : ‖(moebiusDoubleCollar (x, s)).1‖ ≤ R := hR _ hxs
  have h1 : ‖(x : ℂ × Circle).1‖ ^ 2 ≤ ‖(moebiusDoubleCollar (x, s)).1‖ ^ 2 + 1 := by
    obtain ⟨r, u, rfl⟩ := exists_eq_mk_moebiusDouble x
    rw [moebiusDoubleCollar_mk]
    simp only [norm_mul, Circle.norm_coe, mul_one]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith [sq_nonneg (1 + (s : ℝ) / 2)]
  have h3 : ‖(x : ℂ × Circle).1‖ ^ 2 ≤ R ^ 2 + 1 := by
    have h4 := norm_nonneg (moebiusDoubleCollar (x, s)).1
    nlinarith
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le h3

/-- The bicollar of the surface `moebiusDouble` is a topological embedding. -/
theorem isEmbedding_moebiusDoubleCollar : IsEmbedding moebiusDoubleCollar :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_moebiusDoubleCollar
    injective_moebiusDoubleCollar isProperMap_moebiusDoubleCollar.isClosedMap).isEmbedding

/-- The bicollar of the surface `moebiusDouble` covers the points of the open solid torus
whose squared normal coordinate lies strictly between `1 / 4` and `9 / 4`. -/
theorem subset_range_moebiusDoubleCollar :
    {p : ℂ × Circle | 1 / 4 < moebiusNormalSq p ∧ moebiusNormalSq p < 9 / 4} ⊆
      range moebiusDoubleCollar := by
  intro p
  obtain ⟨ζ, u, hζ, rfl⟩ := exists_eq_mul_sq_im_nonneg p
  rintro ⟨h1, h2⟩
  rw [moebiusNormalSq_mul_sq] at h1 h2
  have h3 : 1 / 2 < ζ.im := by nlinarith
  have h4 : ζ.im < 3 / 2 := by nlinarith
  refine ⟨(⟨_, mul_sq_mem_moebiusDouble ζ.re u⟩,
    ⟨2 * (ζ.im - 1), by constructor <;> linarith⟩), ?_⟩
  rw [moebiusDoubleCollar_mk]
  have h5 : ((1 + (2 * (ζ.im - 1)) / 2 : ℝ) : ℂ) = (ζ.im : ℂ) := by
    congr 1
    ring
  rw [h5, Complex.re_add_im]

/-- The surface `moebiusDouble` is two-sided in the open solid torus, whose boundary is empty:
it has a bicollar neighbourhood. -/
theorem moebiusDouble_twoSided :
    ∃ h : moebiusDouble × Icc (-1 : ℝ) 1 → ℂ × Circle, IsEmbedding h ∧
      (∀ (x : moebiusDouble) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      range h ∈ 𝓝ˢ moebiusDouble ∧
      h '' {p | (p.1 : ℂ × Circle) ∈ (∅ : Set (ℂ × Circle))} = range h ∩ ∅ := by
  refine ⟨moebiusDoubleCollar, isEmbedding_moebiusDoubleCollar, moebiusDoubleCollar_zero, ?_, ?_⟩
  · have hopen : IsOpen
        {p : ℂ × Circle | 1 / 4 < moebiusNormalSq p ∧ moebiusNormalSq p < 9 / 4} :=
      (isOpen_lt continuous_const continuous_moebiusNormalSq).inter
        (isOpen_lt continuous_moebiusNormalSq continuous_const)
    refine Filter.mem_of_superset (hopen.mem_nhdsSet.mpr ?_) subset_range_moebiusDoubleCollar
    intro p hp
    have h1 := mem_moebiusDouble_iff.mp hp
    change 1 / 4 < moebiusNormalSq p ∧ moebiusNormalSq p < 9 / 4
    rw [h1]
    constructor <;> norm_num
  · simp

/-- The half of the bicollar away from the band is a collar of the surface `moebiusDouble` outside
the neighbourhood swept out by the segments. -/
theorem exists_outerCollar_moebiusDouble :
    ∃ g : moebiusDouble × unitInterval → ℂ × Circle, Continuous g ∧ IsClosedMap g ∧
      Function.Injective g ∧ (∀ x, g (x, 0) = x) ∧
      range g ∩ range moebiusDoubleRetract = moebiusDouble ∧
      moebiusDouble ⊆ interior (range g ∪ range moebiusDoubleRetract) := by
  let ι : unitInterval → Icc (-1 : ℝ) 1 := fun t => ⟨t, by linarith [t.2.1], t.2.2⟩
  have hι : Topology.IsClosedEmbedding ι :=
    (show Continuous ι by fun_prop).isClosedEmbedding fun s t h =>
      Subtype.ext (congrArg (fun u : Icc (-1 : ℝ) 1 => (u : ℝ)) h)
  have hC : Topology.IsClosedEmbedding moebiusDoubleCollar :=
    .of_continuous_injective_isClosedMap continuous_moebiusDoubleCollar
      injective_moebiusDoubleCollar isProperMap_moebiusDoubleCollar.isClosedMap
  have hid : Topology.IsClosedEmbedding (id : moebiusDouble → moebiusDouble) :=
    Topology.IsClosedEmbedding.id
  have hg := hC.comp (hid.prodMap hι)
  have hval : ∀ x t, moebiusNormalSq ((moebiusDoubleCollar ∘ Prod.map id ι) (x, t)) =
      (1 + (t : ℝ) / 2) ^ 2 := fun x t => by
    show moebiusNormalSq (moebiusScale (1 + (t : ℝ) / 2) x) = _
    rw [moebiusNormalSq_moebiusScale, mem_moebiusDouble_iff.mp x.2, mul_one]
  have hzero : ∀ x, (moebiusDoubleCollar ∘ Prod.map id ι) (x, 0) = x := fun x =>
    moebiusDoubleCollar_zero x _ rfl
  refine ⟨_, hg.continuous, hg.isClosedMap, hg.injective, hzero, Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨⟨⟨x, t⟩, rfl⟩, hp⟩
    rw [range_moebiusDoubleRetract] at hp
    have hp' : (1 + (t : ℝ) / 2) ^ 2 ≤ 1 := hval x t ▸ hp
    have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by nlinarith [t.2.1])
    rw [ht, hzero]
    exact x.2
  · exact fun p hp => ⟨⟨(⟨p, hp⟩, 0), hzero _⟩, ⟨(⟨p, hp⟩, 1), moebiusDoubleRetract_one _⟩⟩
  · intro p hp
    refine interior_maximal (t := {p | 1 / 4 < moebiusNormalSq p ∧ moebiusNormalSq p < 9 / 4}) ?_
      ((isOpen_lt continuous_const continuous_moebiusNormalSq).inter
        (isOpen_lt continuous_moebiusNormalSq continuous_const)) ?_
    · intro q hq
      by_cases h1 : moebiusNormalSq q ≤ 1
      · exact Or.inr (range_moebiusDoubleRetract ▸ h1)
      obtain ⟨⟨x, t⟩, rfl⟩ := subset_range_moebiusDoubleCollar hq
      have hv : moebiusNormalSq (moebiusDoubleCollar (x, t)) = (1 + (t : ℝ) / 2) ^ 2 := by
        show moebiusNormalSq (moebiusScale (1 + (t : ℝ) / 2) x) = _
        rw [moebiusNormalSq_moebiusScale, mem_moebiusDouble_iff.mp x.2, mul_one]
      rw [hv] at h1
      have ht : 0 ≤ (t : ℝ) := by nlinarith [t.2.1]
      exact Or.inl ⟨(x, ⟨t, ht, t.2.2⟩), rfl⟩
    · have h1 := mem_moebiusDouble_iff.mp hp
      show 1 / 4 < moebiusNormalSq p ∧ moebiusNormalSq p < 9 / 4
      rw [h1]
      constructor <;> norm_num

end Manifold3
