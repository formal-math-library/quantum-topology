/-
Surgery with coefficient zero on the unknot of the 3-sphere is not a homology sphere.
-/
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.FundamentalGroup.Abelianization
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.HomologySphere

/-!
# Surgery with coefficient zero on the unknot

The complement of the great circle `w = 0` of the 3-sphere, the unit sphere of `ℂ²`, maps to the
unit circle by `(z, w) ↦ w / |w|`.  On the untwisted standard tube `(t, w) ↦ (e^{it}, w) / ρ` of
the great circle this map is the direction of the disc coordinate, so it is constant along the
parallels of the tube.  A surgery whose coefficient `p / q` has `p = 0` glues the meridian discs
of the new solid torus along these parallels, and the map extends over the new solid torus: on
the point with coordinates `(t, w)` it takes the value `e^{irt}`, where `r = ±1` completes the
gluing matrix.  The new core is therefore sent to a loop that winds once around the circle, and
the new manifold has a non-trivial abelianised fundamental group: it is not simply connected
and not an integral homology sphere.

The statements are about the bare gluing data and do not refer to a definition of surgery.

## Main results

* `Manifold3.UnknotSurgery.angle`: the angular coordinate of the complement of the great circle.
* `Manifold3.UnknotSurgery.exists_circle_map`: its extension to the result of a surgery with
  numerator zero.
* `Manifold3.UnknotSurgery.not_subsingleton_abelianization`: the abelianised fundamental group of
  the result is not trivial.
* `Manifold3.SurgeryData.not_simplyConnectedSpace_unknot`,
  `Manifold3.SurgeryData.not_isIntegralHomologySphere_unknot`: the result is not simply connected
  and not an integral homology sphere, for smooth gluing data.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric unitInterval

noncomputable section

namespace Manifold3.UnknotSurgery

open Knot.SphereTube

/-- The angular coordinate of the complement of the great circle: the direction `w / |w|` of the
second complex coordinate, a continuous map to the unit circle. -/
def angle : C(greatCircle.complement, Circle) :=
  Circle.unitVectorMap
    (fun x : greatCircle.complement => wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)))
    (contDiff_wCoord.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
    wCoord_ne_zero

/-- The angular coordinate of the point of the untwisted tube with disc coordinate
`exp (u + b i)` is `exp (b i)`. -/
theorem angle_eq_exp {y : greatCircle.complement} {a u b : ℝ}
    (hy : (y : S3) = tubeMap 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I))) :
    angle y = Circle.exp b := by
  apply Circle.ext
  rw [angle, Circle.unitVectorMap_apply, Circle.coe_unitVector, Circle.coe_exp, hy, coe_tubeMap,
    wCoord_tubeFun, twist_zero]
  change phase (_ * _) = _
  rw [phase_real_mul (inv_pos.2 (rho_pos _)), phase_exp]

variable {M : Type*} {e : greatCircle.complement → M}
  {h : Fin 1 → ℝ × ℂ → M} {p q r s : Fin 1 → ℤ}

/-- In a surgery on the great circle along the untwisted tube whose coefficient has numerator
zero, every point of the new solid torus off the core comes from a point of the complement of the
great circle whose angular coordinate is `exp (r t i)`, where `t` is the coordinate along the
new core. -/
theorem exists_angle_eq (hp : p 0 = 0)
    (hglue : ∀ (i : Fin 1) (y : greatCircle.complement) (t u θ : ℝ),
      (y : S3) = tube 0 i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ∃ y : greatCircle.complement, h 0 (t, w) = e y ∧ angle y = Circle.exp ((r 0 : ℝ) * t) := by
  obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
  refine ⟨SurgeryData.gluePoint (tube 0) 0 (p 0) (q 0) (r 0) (s 0) t u θ,
    SurgeryData.apply_exp hglue 0 t u θ, ?_⟩
  refine angle_eq_exp (a := (q 0 : ℝ) * θ + (s 0 : ℝ) * t) (u := u) ?_
  have h0 : ((0 : ℤ) : ℝ) * θ + (r 0 : ℝ) * t = (r 0 : ℝ) * t := by simp
  rw [SurgeryData.coe_gluePoint, hp, h0]
  rfl

variable [TopologicalSpace M]

/-- Near a point of the new core, the angular coordinate of the complement of the great circle,
read through the embedding `e`, is close to `exp (r t i)`: it has a limit along the trace on the
complement of the neighbourhoods of the core point. -/
theorem tendsto_angle_core (hp : p 0 = 0) (he : Topology.IsEmbedding e)
    (hh : ∀ i, Continuous (h i)) (hho : ∀ i, IsOpenMap (h i))
    (hglue : ∀ (i : Fin 1) (y : greatCircle.complement) (t u θ : ℝ),
      (y : S3) = tube 0 i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (t : ℝ) :
    Tendsto angle (comap e (𝓝 (h 0 (t, 0)))) (𝓝 (Circle.exp ((r 0 : ℝ) * t))) := by
  intro V hV
  have hc : Continuous fun τ : ℝ => Circle.exp ((r 0 : ℝ) * τ) :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have hU : (fun x : ℝ × ℂ => Circle.exp ((r 0 : ℝ) * x.1)) ⁻¹' V ∈ 𝓝 ((t, 0) : ℝ × ℂ) :=
    (hc.comp continuous_fst).continuousAt hV
  refine mem_map.2 (mem_comap.2 ⟨_, (hho 0).image_mem_nhds hU, ?_⟩)
  intro y hy
  obtain ⟨⟨τ, w⟩, hτ, hx⟩ := hy
  have hw : w ≠ 0 := by
    rintro rfl
    exact SurgeryData.core_notMem_range he.isInducing hh hglue 0 τ ⟨y, hx.symm⟩
  obtain ⟨y', hy', ha⟩ := exists_angle_eq hp hglue τ hw
  have hyy : y = y' := he.injective (hx.symm.trans hy')
  change angle y ∈ V
  rw [hyy, ha]
  exact hτ

/-- In a surgery on the great circle along the untwisted tube whose coefficient has numerator
zero, the angular coordinate of the complement of the great circle extends to a continuous map
of the new manifold to the unit circle, which on the new solid torus is `(t, w) ↦ exp (r t i)`:
the new meridian discs are its level sets. -/
theorem exists_circle_map (hp : p 0 = 0) (he : Topology.IsEmbedding e)
    (hh : ∀ i, Continuous (h i)) (hho : ∀ i, IsOpenMap (h i))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hglue : ∀ (i : Fin 1) (y : greatCircle.complement) (t u θ : ℝ),
      (y : S3) = tube 0 i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ F : C(M, Circle), (∀ y, F (e y) = angle y) ∧
      ∀ (t : ℝ) (w : ℂ), F (h 0 (t, w)) = Circle.exp ((r 0 : ℝ) * t) := by
  have hd : IsDenseInducing e := ⟨he.isInducing, SurgeryData.denseRange hh hcov hglue⟩
  have hlim : ∀ m : M, ∃ c, Tendsto angle (comap e (𝓝 m)) (𝓝 c) := by
    intro m
    by_cases hm : m ∈ range e
    · obtain ⟨y, rfl⟩ := hm
      refine ⟨angle y, ?_⟩
      rw [← he.isInducing.nhds_eq_comap]
      exact angle.continuous.continuousAt
    · have hm' : m ∈ ⋃ i, range (h i) := by
        have hu : m ∈ range e ∪ ⋃ i, range (h i) := hcov ▸ mem_univ m
        exact hu.resolve_left hm
      obtain ⟨i, ⟨τ, w⟩, rfl⟩ := mem_iUnion.1 hm'
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hw : w = 0 := by
        by_contra hw
        obtain ⟨y, hy, -⟩ := exists_angle_eq hp hglue τ hw
        exact hm ⟨y, hy.symm⟩
      subst hw
      exact ⟨_, tendsto_angle_core hp he hh hho hglue τ⟩
  refine ⟨⟨hd.extend angle, hd.continuous_extend hlim⟩,
    fun y => hd.extend_eq angle.continuous y, fun t w => ?_⟩
  by_cases hw : w = 0
  · subst hw
    exact hd.extend_eq_of_tendsto (tendsto_angle_core hp he hh hho hglue t)
  · obtain ⟨y, hy, ha⟩ := exists_angle_eq hp hglue t hw
    change hd.extend angle (h 0 (t, w)) = _
    rw [hy, hd.extend_eq angle.continuous, ha]

omit [TopologicalSpace M] in
/-- The new solid torus of a surgery is periodic along the core at the points with disc
coordinate `1`. -/
theorem apply_two_pi_one
    (hglue : ∀ (i : Fin 1) (y : greatCircle.complement) (t u θ : ℝ),
      (y : S3) = tube 0 i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    h 0 (2 * Real.pi, 1) = h 0 (0, 1) := by
  have h1 : (1 : ℂ) = Complex.exp (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by simp
  rw [h1, SurgeryData.apply_exp hglue 0 (2 * Real.pi) 0 0, SurgeryData.apply_exp hglue 0 0 0 0]
  have h2 := SurgeryData.gluePoint_add_two_pi (tube 0) 0 (p 0) (q 0) (r 0) (s 0) 0 0 0
  rw [zero_add] at h2
  rw [h2]

/-- **The surgery with coefficient `0 / 1` on the unknot is not a homology sphere.**  If the
numerator `p` of the coefficient of a surgery on the great circle of the 3-sphere along the
untwisted tube is zero, and `r ≠ 0` (as it is when `s p - q r = 1`), then the abelianised
fundamental group of the new manifold is not trivial: the loop `x ↦ h (2πx, 1)`, a parallel of
the new core, is sent by a continuous map to the circle to a loop that winds `r` times. -/
theorem not_subsingleton_abelianization (hp : p 0 = 0) (hr : r 0 ≠ 0)
    (he : Topology.IsEmbedding e) (hh : ∀ i, Continuous (h i)) (hho : ∀ i, IsOpenMap (h i))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hglue : ∀ (i : Fin 1) (y : greatCircle.complement) (t u θ : ℝ),
      (y : S3) = tube 0 i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ¬ Subsingleton (Abelianization (FundamentalGroup M (h 0 (0, 1)))) := by
  obtain ⟨F, -, hFh⟩ := exists_circle_map hp he hh hho hcov hglue
  let γ : Path (h 0 (0, 1)) (h 0 (0, 1)) :=
    { toFun := fun x => h 0 (2 * Real.pi * x, 1)
      continuous_toFun := (hh 0).comp (by fun_prop)
      source' := by simp
      target' := by simp [apply_two_pi_one hglue] }
  intro hsub
  let Φ : FundamentalGroup M (h 0 (0, 1)) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (F (h 0 (0, 1)))).toMonoidHom.comp
      (FundamentalGroup.map F (h 0 (0, 1)))
  have hΦ : Φ = 1 := Abelianization.eq_one_of_subsingleton Φ
  have hval : Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (r 0) := by
    change Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map F.continuous))) = _
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map F.continuous)
      ⟨fun x => (r 0 : ℝ) * (2 * Real.pi * x), by fun_prop⟩ (fun x => ?_) (r 0)).2 ?_
    · exact (hFh _ _).symm
    · simp
  rw [hΦ] at hval
  exact hr (by simpa using hval.symm)

/-- The new manifold of a surgery on the great circle along the untwisted tube whose coefficient
has numerator zero is not simply connected. -/
theorem not_simplyConnectedSpace (hp : p 0 = 0) (hr : r 0 ≠ 0)
    (he : Topology.IsEmbedding e) (hh : ∀ i, Continuous (h i)) (hho : ∀ i, IsOpenMap (h i))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hglue : ∀ (i : Fin 1) (y : greatCircle.complement) (t u θ : ℝ),
      (y : S3) = tube 0 i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ¬ SimplyConnectedSpace M := fun _ =>
  not_subsingleton_abelianization hp hr he hh hho hcov hglue
    (FundamentalGroup.subsingleton_abelianization_of_simplyConnectedSpace _)

end Manifold3.UnknotSurgery

namespace Manifold3.SurgeryData

open Knot.SphereTube Manifold3.UnknotSurgery

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : greatCircle.complement → M} {h : Fin 1 → ℝ × ℂ → M} {p q r s : Fin 1 → ℤ}

/-- The determinant condition of a surgery whose coefficient has numerator zero forces the
integer `r` to be `1` or `-1`, in particular not zero. -/
theorem ne_zero_of_det (hp : p 0 = 0) (hdet : ∀ i, s i * p i - q i * r i = 1) : r 0 ≠ 0 := by
  intro h0
  have h1 := hdet 0
  rw [hp, h0] at h1
  simp at h1

/-- **Surgery with coefficient `0 / 1` on the unknot: the first homology is not trivial.**  Let
`e`, `h`, `r`, `s` be the data of a surgery on the great circle of the 3-sphere along the
untwisted standard tube, with coefficient `p / q` where `p = 0`, in a 3-manifold `M`.  Then the
abelianised fundamental group of `M` at the point `h (0, 1)` is not trivial. -/
theorem not_subsingleton_abelianization_unknot (hp : p 0 = 0) (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin 1) (y : greatCircle.complement) (t u θ : ℝ),
      (y : S3) = tube 0 i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ¬ Subsingleton (Abelianization (FundamentalGroup M (h 0 (0, 1)))) :=
  not_subsingleton_abelianization hp (ne_zero_of_det hp hdet) he (fun i => (hhs i).continuous)
    (fun i => Manifold.isOpenMap_of_bijective_mfderiv ((hhs i).of_le (by simp)) (hbh i)) hcov
    hglue

/-- **Surgery with coefficient `0 / 1` on the unknot is not simply connected.**  The same data
as in `Manifold3.SurgeryData.not_subsingleton_abelianization_unknot` cannot exist in a simply
connected 3-manifold, for instance in the 3-sphere. -/
theorem not_simplyConnectedSpace_unknot (hp : p 0 = 0) (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin 1) (y : greatCircle.complement) (t u θ : ℝ),
      (y : S3) = tube 0 i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ¬ SimplyConnectedSpace M := fun _ =>
  not_subsingleton_abelianization_unknot hp he hhs hbh hcov hdet hglue
    (FundamentalGroup.subsingleton_abelianization_of_simplyConnectedSpace _)

/-- **Surgery with coefficient `0 / 1` on the unknot is not an integral homology sphere.**  The
same data as in `Manifold3.SurgeryData.not_subsingleton_abelianization_unknot` cannot exist in an
integral homology sphere: its first homology group would be trivial, and by the theorem of
Hurewicz so would be its abelianised fundamental group. -/
theorem not_isIntegralHomologySphere_unknot (hp : p 0 = 0) (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin 1) (y : greatCircle.complement) (t u θ : ℝ),
      (y : S3) = tube 0 i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ¬ IsIntegralHomologySphere (𝓡 3) M := by
  intro hM
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  exact not_subsingleton_abelianization_unknot hp he hhs hbh hcov hdet hglue
    ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv _).mp hM.2.2.2.2.2)

end Manifold3.SurgeryData
