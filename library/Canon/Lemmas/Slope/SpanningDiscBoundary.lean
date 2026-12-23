/-
The disc spanned by the great circle of the 3-sphere and a meridional annulus in the exteriors of
the tubes of the circle, and their boundaries as curves on the boundary torus.
-/
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.UnknotSpanningDisc
import Canon.Lemmas.Manifold3.BoundaryCompressible
import Canon.Lemmas.Manifold3.BoundaryIncompressiblePath
import Canon.Lemmas.Manifold3.DiameterAnnulus
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.Slope.TorusCurve
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Manifold3.EssentialSurface

/-!
# The spanning disc of the unknot and the tubes of the great circle

The half `x₃ = 0`, `x₂ > 0` of a great 2-sphere is a disc spanned by the great circle of the
3-sphere.  Its part in the exterior of the standard tube is the spanning disc
`Knot.SphereTube.spanningDisc`, an essential surface of the exterior whose boundary is the
parallel `t ↦ tube 0 0 (t, 1)` of the standard tube.

The twisted tubes `Knot.SphereTube.tube k` and the conjugate `(Knot.SphereTube.tube 0).conj` of
the standard tube have the same exterior and the same boundary torus as the standard tube, so
the same disc is an essential surface of their exteriors.  In the coordinates of the `k` times
twisted tube its boundary is the line `t ↦ tube k 0 (t, e^{-ikt})`, and in those of the conjugate
tube it is the parallel.

The great 2-sphere `x₀ = 0` crosses the great circle in two points.  Its part in the exterior of
the standard tube is an annulus whose boundary consists of the two meridians
`θ ↦ tube 0 0 (± π/2, e^{iθ})`.  The annulus is properly embedded, two-sided and incompressible,
but an arc across it can be pushed into the boundary torus, so it is not an essential surface.
-/

open scoped Manifold
open Set Metric

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The conjugate tube has the same image as the tube on every set `ℝ × S` with `S` invariant
under complex conjugation. -/
theorem conj_image (T : Tube L) (i : Fin n) {S : Set ℂ}
    (hS : ∀ w, w ∈ S → (starRingEnd ℂ) w ∈ S) :
    T.conj i '' (univ ×ˢ S) = T i '' (univ ×ˢ S) := by
  ext y
  constructor
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(t, (starRingEnd ℂ) w), ⟨mem_univ _, hS w hw⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(t, (starRingEnd ℂ) w), ⟨mem_univ _, hS w hw⟩, by simp⟩

/-- The conjugate tube has the same exterior as the tube. -/
theorem exterior_conj (T : Tube L) : T.conj.exterior = T.exterior := by
  unfold exterior openTube
  congr 1
  exact iUnion_congr fun i => T.conj_image i fun w hw => by simpa using hw

/-- The conjugate tube has the same boundary tori as the tube. -/
theorem boundaryTorus_conj (T : Tube L) (i : Fin n) :
    T.conj.boundaryTorus i = T.boundaryTorus i :=
  T.conj_image i fun w hw => by simpa using hw

/-- A subset of the exterior of a tube, given as the part in the exterior of a set `D`, meets the
boundary torus where `D` does. -/
theorem image_preimage_inter_boundaryTorus (T : Tube L) (i : Fin n) (D : Set M) :
    Subtype.val '' (Subtype.val ⁻¹' D : Set ↥T.exterior) ∩ T.boundaryTorus i =
      D ∩ T.boundaryTorus i := by
  rw [Subtype.image_preimage_coe, inter_comm T.exterior, inter_assoc,
    inter_eq_right.2 (T.boundaryTorus_subset_exterior i)]

end Knot.Tube

namespace Knot.SphereTube

/-- The half `x₃ = 0`, `x₂ > 0` of a great 2-sphere: an open disc of the 3-sphere spanned by the
great circle. -/
def halfSphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {x | x.1 3 = 0 ∧ 0 < x.1 2}

/-- The spanning disc of the great circle is the part of the half-sphere in the exterior of the
standard tube. -/
theorem spanningDisc_eq_preimage : spanningDisc = Subtype.val ⁻¹' halfSphere := rfl

/-- The half-sphere meets the boundary torus of the standard tube in the parallel of the
tube. -/
theorem halfSphere_inter_boundaryTorus :
    halfSphere ∩ (tube 0).boundaryTorus 0 = range fun t : ℝ => tube 0 0 (t, 1) := by
  rw [← (tube 0).image_preimage_inter_boundaryTorus 0 halfSphere]
  exact image_spanningDisc_inter_boundaryTorus

/-- The spanning disc of the unknot is an essential surface of the exterior of the standard
tube. -/
theorem isEssentialSurface_spanningDisc : Manifold3.IsEssentialSurface spanningDisc :=
  ⟨isProperSubmanifold_spanningDisc, nonempty_spanningDisc,
    fun _ => ⟨isLoopIncompressible_spanningDisc,
      isBoundaryIncompressibleRel_spanningDisc.isBoundaryIncompressible_of_isProperSubmanifold
        isProperSubmanifold_spanningDisc boundary_exterior⟩,
    fun h => absurd isTwoSided_spanningDisc h, (tube 0).isTopologicalManifold_exterior⟩

/-- In the exterior of a tube of the great circle with the same exterior as the standard tube,
the part of the half-sphere is an essential surface. -/
theorem isEssentialSurface_preimage_halfSphere (T : Tube greatCircle)
    (he : T.exterior = (tube 0).exterior) :
    Manifold3.IsEssentialSurface (Subtype.val ⁻¹' halfSphere : Set ↥T.exterior) := by
  have key : ∀ s : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), s = (tube 0).exterior →
      Manifold3.IsEssentialSurface (Subtype.val ⁻¹' halfSphere : Set ↥s) := by
    rintro s rfl
    exact isEssentialSurface_spanningDisc
  exact key _ he

/-- In the exterior of a tube of the great circle that has the exterior of the standard tube,
the part of the half-sphere is a properly embedded surface. -/
theorem isProperSubmanifold_preimage_halfSphere (T : Tube greatCircle)
    (he : T.exterior = (tube 0).exterior) :
    TopManifold.IsProperSubmanifold 3 2 (Subtype.val ⁻¹' halfSphere : Set ↥T.exterior) := by
  have key : ∀ s : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), s = (tube 0).exterior →
      TopManifold.IsProperSubmanifold 3 2 (Subtype.val ⁻¹' halfSphere : Set ↥s) := by
    rintro s rfl
    exact isProperSubmanifold_spanningDisc
  exact key _ he

/-- The parallel of the standard tube of the great circle is the line
`t ↦ tube k 0 (t, e^{-ikt})` in the coordinates of the `k` times twisted tube. -/
theorem range_parallel_eq_twisted_line (k : ℤ) :
    (range fun t : ℝ => tube 0 0 (t, 1)) = range fun t : ℝ =>
      tube k 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((-k : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)) := by
  congr 1
  funext t
  show tubeMap 0 (t, 1) = tubeMap k _
  rw [Surgery.Unknot.tubeMap_zero_eq_tubeMap k]
  congr 2
  · simp
  · unfold twist
    push_cast
    ring_nf

/-- The parallel of the standard tube of the great circle is the parallel of the conjugate
tube. -/
theorem range_parallel_eq_conj_line :
    (range fun t : ℝ => tube 0 0 (t, 1)) = range fun t : ℝ =>
      (tube 0).conj 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((0 : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)) := by
  congr 1
  funext t
  simp

/-- The part of the half-sphere in the exterior of the `k` times twisted tube of the great
circle meets the boundary torus in the line `t ↦ tube k 0 (t, e^{-ikt})`. -/
theorem image_preimage_halfSphere_inter_tube (k : ℤ) :
    Subtype.val '' (Subtype.val ⁻¹' halfSphere : Set ↥(tube k).exterior) ∩
        (tube k).boundaryTorus 0 = range fun t : ℝ =>
      tube k 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((-k : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)) := by
  rw [(tube k).image_preimage_inter_boundaryTorus 0 halfSphere,
    Surgery.Unknot.boundaryTorus_tube k 0, halfSphere_inter_boundaryTorus,
    range_parallel_eq_twisted_line k]

/-- The part of the half-sphere in the exterior of the conjugate of the standard tube of the
great circle meets the boundary torus in the parallel. -/
theorem image_preimage_halfSphere_inter_conj :
    Subtype.val '' (Subtype.val ⁻¹' halfSphere : Set ↥(tube 0).conj.exterior) ∩
        (tube 0).conj.boundaryTorus 0 = range fun t : ℝ =>
      (tube 0).conj 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((0 : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)) := by
  rw [(tube 0).conj.image_preimage_inter_boundaryTorus 0 halfSphere,
    (tube 0).boundaryTorus_conj 0, halfSphere_inter_boundaryTorus, range_parallel_eq_conj_line]

/-- The part of the half-sphere in the exterior of the `k` times twisted tube of the great circle
is an essential surface. -/
theorem isEssentialSurface_preimage_halfSphere_tube (k : ℤ) :
    Manifold3.IsEssentialSurface (Subtype.val ⁻¹' halfSphere : Set ↥(tube k).exterior) :=
  isEssentialSurface_preimage_halfSphere (tube k) (Surgery.Unknot.exterior_tube k)

/-- The part of the half-sphere in the exterior of the conjugate of the standard tube of the
great circle is an essential surface. -/
theorem isEssentialSurface_preimage_halfSphere_conj :
    Manifold3.IsEssentialSurface (Subtype.val ⁻¹' halfSphere : Set ↥(tube 0).conj.exterior) :=
  isEssentialSurface_preimage_halfSphere (tube 0).conj (tube 0).exterior_conj

/-- The points `tube 0 0 (t, c)` of the standard tube with `c` real and positive lie on the
half-sphere. -/
theorem apply_real_mem_halfSphere {c : ℝ} (hc : 0 < c) (t : ℝ) :
    tube 0 0 (t, (c : ℂ)) ∈ halfSphere := by
  have htw : twist 0 (t, (c : ℂ)) = (c : ℂ) := by simp [twist]
  constructor
  · show tubeFun 0 (t, (c : ℂ)) 3 = 0
    rw [tubeFun_apply_three, htw]
    simp
  · show 0 < tubeFun 0 (t, (c : ℂ)) 2
    rw [tubeFun_apply_two, htw]
    exact mul_pos (inv_pos.2 (rho_pos _)) (by simpa using hc)

/-- The half-sphere without the point `tube 0 0 (0, 2)`, a punctured disc, still meets the
boundary torus of the standard tube in the parallel: the point removed is not on the torus. -/
theorem image_preimage_punctured_inter_tube :
    Subtype.val '' (Subtype.val ⁻¹' (halfSphere \ {tube 0 0 (0, 2)}) : Set ↥(tube 0).exterior) ∩
        (tube 0).boundaryTorus 0 = range fun t : ℝ =>
      tube 0 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((0 : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)) := by
  have hx : tube 0 0 (0, 2) ∉ (tube 0).boundaryTorus 0 := fun h => by
    have h1 := ((tube 0).apply_mem_boundaryTorus_iff.1 h).2
    norm_num at h1
  rw [(tube 0).image_preimage_inter_boundaryTorus 0, ← (tube 0).range_parallel_eq_line 0]
  show _ = range fun t : ℝ => tube 0 0 (t, 1)
  rw [← halfSphere_inter_boundaryTorus]
  ext y
  constructor
  · rintro ⟨⟨hy, -⟩, hb⟩
    exact ⟨hy, hb⟩
  · rintro ⟨hy, hb⟩
    exact ⟨⟨hy, fun h => hx (h ▸ hb)⟩, hb⟩

/-- The punctured disc, the part in the exterior of the standard tube of the half-sphere without
the point `tube 0 0 (0, 2)`, is not closed in the exterior: the points `tube 0 0 (0, 1 + e^r)` of
the disc tend to the point removed as `r` tends to `0`. -/
theorem not_isClosed_preimage_punctured :
    ¬ IsClosed (Subtype.val ⁻¹' (halfSphere \ {tube 0 0 (0, 2)}) : Set ↥(tube 0).exterior) := by
  intro hcl
  have hmem : ∀ r : ℝ, tube 0 0 (0, ((1 + Real.exp r : ℝ) : ℂ)) ∈ (tube 0).exterior := fun r =>
    (tube 0).apply_mem_exterior_iff.2 (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [Real.exp_pos r])
  let g : ℝ → ↥(tube 0).exterior := fun r =>
    ⟨tube 0 0 (0, ((1 + Real.exp r : ℝ) : ℂ)), hmem r⟩
  have hg : Continuous g :=
    Continuous.subtype_mk (((tube 0).continuous 0).comp (by fun_prop)) _
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) {0}ᶜ,
      g r ∈ (Subtype.val ⁻¹' (halfSphere \ {tube 0 0 (0, 2)}) : Set ↥(tube 0).exterior) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine ⟨apply_real_mem_halfSphere (by positivity) 0, fun heq => hr ?_⟩
    have heq' : tube 0 0 (0, ((1 + Real.exp r : ℝ) : ℂ)) = tube 0 0 (0, 2) := heq
    have h1 : ((1 + Real.exp r : ℝ) : ℂ) = 2 := ((tube 0).injective heq').2.1
    have h2 : 1 + Real.exp r = 2 := by exact_mod_cast h1
    have h3 : Real.exp r = Real.exp 0 := by
      rw [Real.exp_zero]
      linarith
    exact Real.exp_injective h3
  have hlim : Filter.Tendsto g (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds (g 0)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 := hcl.mem_of_tendsto hlim hev
  refine h0.2 ?_
  show tube 0 0 (0, ((1 + Real.exp 0 : ℝ) : ℂ)) = tube 0 0 (0, 2)
  norm_num

/-- The boundary of the spanning disc of the great circle is not empty, and the connected
component of each of its points is the image of a simple closed curve
`t ↦ tube 0 0 (a t, e^{i b t})` of period `2π` along which `a` increases by `2π` and `b` returns
to its value: the boundary is the parallel of the standard tube. -/
theorem spanningDisc_boundary_curve :
    (Subtype.val '' spanningDisc ∩ (tube 0).boundaryTorus 0).Nonempty ∧
      ∀ x ∈ Subtype.val '' spanningDisc ∩ (tube 0).boundaryTorus 0,
        IsCoprime (0 : ℤ) 1 ∧ ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧
          (∀ t, a (t + 2 * Real.pi) = a t + ((1 : ℤ) : ℝ) * (2 * Real.pi)) ∧
          (∀ t, b (t + 2 * Real.pi) = b t + ((0 : ℤ) : ℝ) * (2 * Real.pi)) ∧
          (∀ s t, tube 0 0 (a s, Complex.exp (b s * Complex.I)) =
            tube 0 0 (a t, Complex.exp (b t * Complex.I)) →
              ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
          connectedComponentIn (Subtype.val '' spanningDisc ∩ (tube 0).boundaryTorus 0) x =
            range fun t => tube 0 0 (a t, Complex.exp (b t * Complex.I)) := by
  refine (tube 0).boundary_curve_of_inter_eq_line 0 isCoprime_one_right 0 0 ?_
  rw [image_spanningDisc_inter_boundaryTorus]
  exact (tube 0).range_parallel_eq_line 0

/-- The great 2-sphere `x₀ = 0` of the 3-sphere, which crosses the great circle in two points. -/
def crossSphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {x | x.1 0 = 0}

/-- A point `tube 0 0 (s, w)` of the standard tube lies on the great 2-sphere `x₀ = 0` exactly
when `cos s = 0`. -/
theorem apply_mem_crossSphere_iff (s : ℝ) (w : ℂ) :
    tube 0 0 (s, w) ∈ crossSphere ↔ Real.cos s = 0 := by
  show tubeFun 0 (s, w) 0 = 0 ↔ _
  rw [tubeFun_apply_zero]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (inv_pos.2 (rho_pos _)).ne'
    · exact h
  · intro h
    show _ * Real.cos s = 0
    rw [h, mul_zero]

/-- The great 2-sphere `x₀ = 0` meets the boundary torus of the standard tube of the great circle
in the two meridians `θ ↦ tube 0 0 (π/2, e^{iθ})` and `θ ↦ tube 0 0 (-π/2, e^{iθ})`. -/
theorem crossSphere_inter_boundaryTorus :
    crossSphere ∩ (tube 0).boundaryTorus 0 =
      (range fun t : ℝ => tube 0 0 (((0 : ℤ) : ℝ) * t + Real.pi / 2,
        Complex.exp ((((1 : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I))) ∪
      range fun t : ℝ => tube 0 0 (((0 : ℤ) : ℝ) * t + -(Real.pi / 2),
        Complex.exp ((((1 : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)) := by
  ext y
  constructor
  · rintro ⟨hy, hb⟩
    obtain ⟨s, θ, rfl⟩ := (tube 0).exists_torus_apply_eq 0 hb
    rw [apply_mem_crossSphere_iff, Real.cos_eq_zero_iff] at hy
    obtain ⟨k, hk⟩ := hy
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left
      refine ⟨θ, ?_⟩
      show tube 0 0 (_, _) = tube 0 0 (_, _)
      rw [(tube 0).torus_apply_eq_iff 0]
      refine ⟨⟨-j, ?_⟩, ⟨0, ?_⟩⟩
      · rw [hk]; push_cast; ring
      · push_cast; ring
    · right
      refine ⟨θ, ?_⟩
      show tube 0 0 (_, _) = tube 0 0 (_, _)
      rw [(tube 0).torus_apply_eq_iff 0]
      refine ⟨⟨-(j + 1), ?_⟩, ⟨0, ?_⟩⟩
      · rw [hk]; push_cast; ring
      · push_cast; ring
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine ⟨?_, (tube 0).torus_apply_mem_boundaryTorus 0 _ _⟩
      rw [apply_mem_crossSphere_iff]
      simp
    · refine ⟨?_, (tube 0).torus_apply_mem_boundaryTorus 0 _ _⟩
      rw [apply_mem_crossSphere_iff]
      simp

/-- The two meridians `θ ↦ tube 0 0 (π/2, e^{iθ})` and `θ ↦ tube 0 0 (-π/2, e^{iθ})` of the
standard tube of the great circle are disjoint. -/
theorem disjoint_meridians :
    Disjoint (range fun t : ℝ => tube 0 0 (((0 : ℤ) : ℝ) * t + Real.pi / 2,
        Complex.exp ((((1 : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)))
      (range fun t : ℝ => tube 0 0 (((0 : ℤ) : ℝ) * t + -(Real.pi / 2),
        Complex.exp ((((1 : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I))) := by
  rw [Set.disjoint_left]
  rintro y ⟨s, rfl⟩ ⟨t, ht⟩
  have ht' : tube 0 0 (((0 : ℤ) : ℝ) * t + -(Real.pi / 2),
      Complex.exp ((((1 : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)) =
      tube 0 0 (((0 : ℤ) : ℝ) * s + Real.pi / 2,
        Complex.exp ((((1 : ℤ) : ℝ) * s + 0 : ℝ) * Complex.I)) := ht
  rw [(tube 0).torus_apply_eq_iff 0] at ht'
  obtain ⟨⟨k, hk⟩, -⟩ := ht'
  have hpi := Real.pi_pos
  have h1 : (-1 : ℝ) = 2 * k := by
    have : -Real.pi = (k : ℝ) * (2 * Real.pi) := by
      rw [← hk]; push_cast; ring
    have h2 : Real.pi * (-1) = Real.pi * (2 * k) := by linarith
    exact mul_left_cancel₀ hpi.ne' h2
  have h3 : (-1 : ℤ) = 2 * k := by exact_mod_cast h1
  omega

/-- The boundary of the part of the great 2-sphere `x₀ = 0` in the exterior of the standard tube
of the great circle is not empty, and the connected component of each of its points is the image
of a simple closed curve `t ↦ tube 0 0 (a t, e^{i b t})` of period `2π` along which `a` returns to
its value and `b` increases by `2π`: the boundary consists of meridians of the tube. -/
theorem crossSphere_boundary_curve :
    (Subtype.val '' (Subtype.val ⁻¹' crossSphere : Set ↥(tube 0).exterior) ∩
        (tube 0).boundaryTorus 0).Nonempty ∧
      ∀ x ∈ Subtype.val '' (Subtype.val ⁻¹' crossSphere : Set ↥(tube 0).exterior) ∩
          (tube 0).boundaryTorus 0,
        IsCoprime (1 : ℤ) 0 ∧ ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧
          (∀ t, a (t + 2 * Real.pi) = a t + ((0 : ℤ) : ℝ) * (2 * Real.pi)) ∧
          (∀ t, b (t + 2 * Real.pi) = b t + ((1 : ℤ) : ℝ) * (2 * Real.pi)) ∧
          (∀ s t, tube 0 0 (a s, Complex.exp (b s * Complex.I)) =
            tube 0 0 (a t, Complex.exp (b t * Complex.I)) →
              ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
          connectedComponentIn (Subtype.val '' (Subtype.val ⁻¹' crossSphere :
              Set ↥(tube 0).exterior) ∩ (tube 0).boundaryTorus 0) x =
            range fun t => tube 0 0 (a t, Complex.exp (b t * Complex.I)) := by
  refine (tube 0).boundary_curve_of_inter_eq_union 0 isCoprime_one_left (Real.pi / 2) 0
    (-(Real.pi / 2)) 0 ?_ disjoint_meridians
  rw [(tube 0).image_preimage_inter_boundaryTorus 0 crossSphere]
  exact crossSphere_inter_boundaryTorus

/-- The homeomorphism of the exterior of the standard tube of the great circle onto the solid
torus `D² × S¹`. -/
noncomputable def exteriorSolidTorus :
    (tube 0).exterior ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
  exteriorHomeomorph.trans Manifold3.UnknotExterior.homeomorph

/-- The homeomorphism of the exterior of the standard tube onto the solid torus carries the part
of the great 2-sphere `x₀ = 0` onto the annulus `re z = 0`. -/
theorem exteriorSolidTorus_image_crossSphere :
    exteriorSolidTorus '' (Subtype.val ⁻¹' crossSphere) =
      Manifold3.BoundaryArcs.diameterAnnulus := by
  refine Manifold3.UnknotExterior.image_eq_of_forall_mem_iff exteriorSolidTorus fun y => ?_
  show Real.sqrt 2 * y.1.1 0 = 0 ↔ y.1.1 0 = 0
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (Real.sqrt_pos.2 (by norm_num)).ne'
    · exact h
  · intro h
    rw [h, mul_zero]

/-- The part of the great 2-sphere `x₀ = 0` in the exterior of the standard tube of the great
circle, an annulus that crosses the circle, is a proper `2`-dimensional submanifold of the
exterior. -/
theorem isProperSubmanifold_preimage_crossSphere :
    TopManifold.IsProperSubmanifold 3 2
      (Subtype.val ⁻¹' crossSphere : Set ↥(tube 0).exterior) := by
  rw [← TopManifold.isProperSubmanifold_image_homeomorph exteriorSolidTorus,
    exteriorSolidTorus_image_crossSphere]
  exact Manifold3.BoundaryArcs.isProperSubmanifold_diameterAnnulus

/-- The part of the great 2-sphere `x₀ = 0` in the exterior of the standard tube of the great
circle is two-sided. -/
theorem isTwoSided_preimage_crossSphere :
    Manifold3.IsTwoSided (Subtype.val ⁻¹' crossSphere : Set ↥(tube 0).exterior) := by
  rw [← Manifold3.isTwoSided_image_homeomorph_iff exteriorSolidTorus,
    exteriorSolidTorus_image_crossSphere]
  exact Manifold3.BoundaryArcs.isTwoSided_diameterAnnulus

/-- The part of the great 2-sphere `x₀ = 0` in the exterior of the standard tube of the great
circle satisfies the loop condition: every loop on it that bounds a disc of the exterior bounds
a disc on it. -/
theorem isLoopIncompressible_preimage_crossSphere :
    Manifold3.IsLoopIncompressible
      (Subtype.val ⁻¹' crossSphere : Set ↥(tube 0).exterior) := by
  rw [← Manifold3.Transport.isLoopIncompressible_image_iff exteriorSolidTorus,
    exteriorSolidTorus_image_crossSphere]
  exact Manifold3.BoundaryArcs.isLoopIncompressible_diameterAnnulus

/-- The part of the great 2-sphere `x₀ = 0` in the exterior of the standard tube of the great
circle is not boundary-incompressible: an arc across the annulus can be pushed into the boundary
torus. -/
theorem not_isBoundaryIncompressible_preimage_crossSphere :
    ¬ Manifold3.IsBoundaryIncompressible
      (Subtype.val ⁻¹' crossSphere : Set ↥(tube 0).exterior) := by
  rw [← Manifold3.isBoundaryIncompressible_image_iff exteriorSolidTorus,
    exteriorSolidTorus_image_crossSphere]
  exact Manifold3.BoundaryArcs.not_isBoundaryIncompressible_diameterAnnulus

/-- The part of the great 2-sphere `x₀ = 0` in the exterior of the standard tube of the great
circle is not an essential surface, although it is properly embedded, two-sided and satisfies the
loop condition. -/
theorem not_isEssentialSurface_preimage_crossSphere :
    ¬ Manifold3.IsEssentialSurface
      (Subtype.val ⁻¹' crossSphere : Set ↥(tube 0).exterior) := fun h =>
  not_isBoundaryIncompressible_preimage_crossSphere (h.2.2.1 isTwoSided_preimage_crossSphere).2

end Knot.SphereTube
