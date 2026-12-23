/-
The collared meridian disc of the solid torus: an incompressible disc that meets the boundary off
its own boundary circle.
-/
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.DiscCone

/-!
# The collared meridian disc of the solid torus

In the solid torus `D² × S¹` the meridian disc `D² × {1}` together with the band
`∂D² × {w | 0 ≤ re w, 0 ≤ im w}` of the boundary torus, which runs from the boundary circle of
the meridian disc to the meridian `∂D² × {i}`, is a disc.  Its boundary circle is the meridian
`∂D² × {i}`, so the disc is a surface with boundary in the boundary torus, but the whole band
lies in the boundary torus.  The disc is not isotopic into the boundary, because its boundary
circle is not null-homotopic in the boundary torus; so it is incompressible.

## Main statements

* `Manifold3.CollaredDisc.homeomorph`: the collared disc is homeomorphic to the closed unit
  disc, by `(z, w) ↦ z (1 + im w) / 2`.
* `Manifold3.CollaredDisc.boundary_eq`: its boundary circle is the meridian `∂D² × {i}`.
* `Manifold3.CollaredDisc.exists_mem_boundary_notMem_boundary`: it meets the boundary torus in
  a point that is not one of its boundary points.
* `Manifold3.CollaredDisc.not_isIsotopicIntoBoundary`: it is not isotopic into the boundary.
* `Manifold3.CollaredDisc.isIncompressible`: it is incompressible.
-/

open Metric Set Topology

namespace Manifold3

namespace CollaredDisc

/-- The collared meridian disc of the solid torus `D² × S¹`: the meridian disc `D² × {1}`
together with the band `∂D² × {w | 0 ≤ re w, 0 ≤ im w}` of the boundary torus. -/
def disc : Set (closedBall (0 : ℂ) 1 × Circle) :=
  {p | p.2 = 1 ∨ (‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ (p.2 : ℂ).re ∧ 0 ≤ (p.2 : ℂ).im)}

/-- The real and imaginary parts of a point of the circle. -/
theorem re_sq_add_im_sq (w : Circle) : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (w : ℂ)
  rw [Complex.normSq_apply, Circle.norm_coe] at h
  nlinarith

/-- On the collared disc the circle coordinate lies in the closed first quadrant. -/
theorem re_nonneg {p : closedBall (0 : ℂ) 1 × Circle} (hp : p ∈ disc) : 0 ≤ (p.2 : ℂ).re := by
  rcases hp with hp | hp
  · rw [hp]
    simp
  · exact hp.2.1

/-- On the collared disc the circle coordinate lies in the closed first quadrant. -/
theorem im_nonneg {p : closedBall (0 : ℂ) 1 × Circle} (hp : p ∈ disc) : 0 ≤ (p.2 : ℂ).im := by
  rcases hp with hp | hp
  · rw [hp]
    simp
  · exact hp.2.2

/-- The imaginary part of the circle coordinate is at most `1`. -/
theorem im_le_one (w : Circle) : (w : ℂ).im ≤ 1 := by
  nlinarith [re_sq_add_im_sq w, sq_nonneg (w : ℂ).re, sq_nonneg ((w : ℂ).im - 1)]

/-- A point of the collared disc whose circle coordinate has positive imaginary part lies on the
boundary torus. -/
theorem norm_eq_one_of_im_pos {p : closedBall (0 : ℂ) 1 × Circle} (hp : p ∈ disc)
    (h : 0 < (p.2 : ℂ).im) : ‖(p.1 : ℂ)‖ = 1 := by
  rcases hp with hp | hp
  · rw [hp] at h
    simp at h
  · exact hp.1

/-- The collared disc is a closed subset of the solid torus. -/
theorem isClosed_disc : IsClosed disc := by
  have h1 : IsClosed {p : closedBall (0 : ℂ) 1 × Circle | p.2 = 1} :=
    isClosed_eq continuous_snd continuous_const
  have h2 : IsClosed {p : closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {p : closedBall (0 : ℂ) 1 × Circle | 0 ≤ (p.2 : ℂ).re} :=
    isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {p : closedBall (0 : ℂ) 1 × Circle | 0 ≤ (p.2 : ℂ).im} :=
    isClosed_le continuous_const (by fun_prop)
  exact h1.union (h2.inter (h3.inter h4))

/-- The flattening map `(z, w) ↦ z (1 + im w) / 2` of the solid torus to the plane. -/
noncomputable def flatten (p : closedBall (0 : ℂ) 1 × Circle) : ℂ :=
  (p.1 : ℂ) * (((1 + (p.2 : ℂ).im) / 2 : ℝ) : ℂ)

/-- The flattening map is continuous. -/
theorem continuous_flatten : Continuous flatten := by
  unfold flatten
  fun_prop

/-- The norm of a flattened point. -/
theorem norm_flatten {p : closedBall (0 : ℂ) 1 × Circle} (hp : p ∈ disc) :
    ‖flatten p‖ = ‖(p.1 : ℂ)‖ * ((1 + (p.2 : ℂ).im) / 2) := by
  unfold flatten
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [im_nonneg hp])]

/-- The flattening map takes the collared disc into the closed unit disc. -/
theorem flatten_mem {p : closedBall (0 : ℂ) 1 × Circle} (hp : p ∈ disc) :
    flatten p ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_flatten hp]
  have h1 : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
  have h2 := im_le_one p.2
  have h3 := im_nonneg hp
  nlinarith [norm_nonneg (p.1 : ℂ)]

/-- The flattening map is injective on the collared disc. -/
theorem injOn_flatten : InjOn flatten disc := by
  intro p hp q hq hpq
  have hn : ‖(p.1 : ℂ)‖ * ((1 + (p.2 : ℂ).im) / 2) = ‖(q.1 : ℂ)‖ * ((1 + (q.2 : ℂ).im) / 2) := by
    rw [← norm_flatten hp, ← norm_flatten hq, hpq]
  have hp0 := im_nonneg hp
  have hq0 := im_nonneg hq
  have hp1 : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
  have hq1 : ‖(q.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
  -- the two points lie at the same height of the band
  have him : (p.2 : ℂ).im = (q.2 : ℂ).im := by
    rcases hp0.eq_or_lt with h | h
    · rcases hq0.eq_or_lt with h' | h'
      · rw [← h, ← h']
      · have := norm_eq_one_of_im_pos hq h'
        rw [this, ← h] at hn
        nlinarith
    · have hp' := norm_eq_one_of_im_pos hp h
      rcases hq0.eq_or_lt with h' | h'
      · rw [hp', ← h'] at hn
        nlinarith
      · have hq' := norm_eq_one_of_im_pos hq h'
        rw [hp', hq'] at hn
        linarith
  have hre : (p.2 : ℂ).re = (q.2 : ℂ).re := by
    have h1 := re_sq_add_im_sq p.2
    have h2 := re_sq_add_im_sq q.2
    rw [him] at h1
    have h3 : (p.2 : ℂ).re ^ 2 = (q.2 : ℂ).re ^ 2 := by linarith
    exact (sq_eq_sq₀ (re_nonneg hp) (re_nonneg hq)).1 h3
  have hw : p.2 = q.2 := Subtype.ext (Complex.ext hre him)
  have hz : (p.1 : ℂ) = (q.1 : ℂ) := by
    unfold flatten at hpq
    rw [him] at hpq
    have hne : (((1 + (q.2 : ℂ).im) / 2 : ℝ) : ℂ) ≠ 0 := by
      have : (1 + (q.2 : ℂ).im) / 2 ≠ 0 := by positivity
      exact_mod_cast this
    exact mul_right_cancel₀ hne hpq
  exact Prod.ext (Subtype.ext hz) hw

/-- The flattening map takes the collared disc onto the closed unit disc. -/
theorem surjOn_flatten : SurjOn flatten disc (closedBall (0 : ℂ) 1) := by
  intro ζ hζ
  rw [mem_closedBall_zero_iff] at hζ
  rcases le_or_gt ‖ζ‖ (1 / 2) with h | h
  · refine ⟨(⟨2 * ζ, ?_⟩, 1), Or.inl rfl, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_two]
      linarith
    · simp only [flatten, Circle.coe_one, Complex.one_im, add_zero]
      push_cast
      ring
  · have hpos : 0 < ‖ζ‖ := by linarith
    have hv0 : 0 ≤ 2 * ‖ζ‖ - 1 := by linarith
    have hv1 : 2 * ‖ζ‖ - 1 ≤ 1 := by linarith
    have hs : 0 ≤ 1 - (2 * ‖ζ‖ - 1) ^ 2 := by nlinarith
    have hw : ‖((Real.sqrt (1 - (2 * ‖ζ‖ - 1) ^ 2) : ℝ) : ℂ) +
        ((2 * ‖ζ‖ - 1 : ℝ) : ℂ) * Complex.I‖ = 1 := by
      have h1 := Complex.sq_norm (((Real.sqrt (1 - (2 * ‖ζ‖ - 1) ^ 2) : ℝ) : ℂ) +
        ((2 * ‖ζ‖ - 1 : ℝ) : ℂ) * Complex.I)
      rw [Complex.normSq_apply] at h1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add] at h1
      have h2 := Real.sq_sqrt hs
      have h3 := norm_nonneg (((Real.sqrt (1 - (2 * ‖ζ‖ - 1) ^ 2) : ℝ) : ℂ) +
        ((2 * ‖ζ‖ - 1 : ℝ) : ℂ) * Complex.I)
      nlinarith
    have hz : ‖ζ / (‖ζ‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
    refine ⟨(⟨ζ / (‖ζ‖ : ℂ), mem_closedBall_zero_iff.2 hz.le⟩, Circle.ofNormOne _ hw),
      Or.inr ⟨hz, ?_, ?_⟩, ?_⟩
    · simp only [Circle.coe_ofNormOne, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact Real.sqrt_nonneg _
    · simp only [Circle.coe_ofNormOne, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact hv0
    · simp only [flatten, Circle.coe_ofNormOne, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
        add_zero, zero_add]
      have hne : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have e : ((1 + (2 * ‖ζ‖ - 1)) / 2 : ℝ) = ‖ζ‖ := by ring
      rw [e]
      field_simp

/-- The collared disc is homeomorphic to the closed unit disc, by the flattening map. -/
noncomputable def homeomorph : disc ≃ₜ closedBall (0 : ℂ) 1 :=
  have : CompactSpace disc := isCompact_iff_compactSpace.1 isClosed_disc.isCompact
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun p : disc => (⟨flatten p, flatten_mem p.2⟩ : closedBall (0 : ℂ) 1))
      ⟨fun p q hpq => Subtype.ext (injOn_flatten p.2 q.2 (congrArg Subtype.val hpq)),
        fun ζ => by
          obtain ⟨p, hp, hpζ⟩ := surjOn_flatten ζ.2
          exact ⟨⟨p, hp⟩, Subtype.ext hpζ⟩⟩)
    (Continuous.subtype_mk (continuous_flatten.comp continuous_subtype_val) _)

/-- The homeomorphism with the closed unit disc is the flattening map. -/
theorem coe_homeomorph (p : disc) : (homeomorph p : ℂ) = flatten p := rfl

/-- The boundary points of the collared disc are its points on the meridian `∂D² × {i}`: the
points that flatten to the unit circle. -/
theorem boundary_eq :
    TopManifold.boundary 2 disc = {p : disc | ‖flatten p‖ = 1} := by
  rw [← TopManifold.preimage_boundary homeomorph, TopManifold.boundary_complexClosedBall]
  rfl

/-- The boundary points of the collared disc are boundary points of the solid torus. -/
theorem mem_boundary_of_mem_boundary (p : disc) (hp : p ∈ TopManifold.boundary 2 disc) :
    (p : closedBall (0 : ℂ) 1 × Circle) ∈
      TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) := by
  rw [boundary_eq] at hp
  have h : ‖flatten p‖ = 1 := hp
  rw [norm_flatten p.2] at h
  rw [TopManifold.boundary_solidTorus]
  have h1 : ‖((p : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 (p : closedBall (0 : ℂ) 1 × Circle).1.2
  have h2 := im_le_one (p : closedBall (0 : ℂ) 1 × Circle).2
  have h3 := im_nonneg p.2
  have h4 := norm_nonneg ((p : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)
  change ‖((p : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1
  nlinarith

/-- The collared disc is a surface in the solid torus whose boundary lies in the boundary
torus. -/
theorem isSurfaceIn : IsSurfaceIn disc :=
  ⟨TopManifold.isTopologicalManifold_solidTorus,
    TopManifold.isTopologicalManifold_complexClosedBall.of_homeomorph homeomorph.symm,
    mem_boundary_of_mem_boundary, isClosed_disc⟩

/-- The point `(1, 1)` of the collared disc, on the boundary torus. -/
noncomputable def bandPoint : disc := ⟨(⟨1, by simp⟩, 1), Or.inl rfl⟩

/-- The collared disc meets the boundary torus off its own boundary circle: its point `(1, 1)`
lies on the boundary torus and is not a boundary point of the disc. -/
theorem exists_mem_boundary_notMem_boundary :
    ∃ x : disc, (x : closedBall (0 : ℂ) 1 × Circle) ∈
      TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) ∧
      x ∉ TopManifold.boundary 2 disc := by
  refine ⟨bandPoint, ?_, ?_⟩
  · rw [TopManifold.boundary_solidTorus]
    simp [bandPoint]
  · rw [boundary_eq]
    intro h
    have h' : ‖flatten bandPoint‖ = 1 := h
    rw [norm_flatten bandPoint.2] at h'
    simp [bandPoint] at h'

/-- The point `i` of the circle. -/
noncomputable def circleI : Circle := Circle.ofNormOne Complex.I Complex.norm_I

/-- The rim of the collared disc: the meridian `u ↦ (u, i)`. -/
noncomputable def rim : C(Circle, disc) where
  toFun u := ⟨(Circle.toClosedBall u, circleI), Or.inr ⟨Circle.norm_coe u, by
    simp [circleI, Circle.coe_ofNormOne], by simp [circleI, Circle.coe_ofNormOne]⟩⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The flattening map takes the rim to the unit circle. -/
theorem homeomorph_rim (u : Circle) : homeomorph (rim u) = Circle.toClosedBall u := by
  apply Subtype.ext
  rw [coe_homeomorph]
  simp only [flatten, rim, circleI, ContinuousMap.coe_mk, Circle.coe_ofNormOne, Complex.I_im]
  norm_num

/-- The rim as a loop in the boundary torus. -/
noncomputable def rimInBoundary : C(Circle, SolidTorus.boundary) where
  toFun u := ⟨(Circle.toClosedBall u, circleI), Circle.norm_coe u⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The rim of the collared disc is not null-homotopic in the boundary torus. -/
theorem not_nullhomotopic_rimInBoundary : ¬ rimInBoundary.Nullhomotopic :=
  Circle.not_nullhomotopic_of_comp_eq_id rimInBoundary SolidTorus.boundaryAngle fun _ => rfl

/-- The collared disc is not isotopic into the boundary of the solid torus: its boundary circle,
a meridian, would become null-homotopic in the boundary torus. -/
theorem not_isIsotopicIntoBoundary : ¬ IsIsotopicIntoBoundary disc := by
  intro h
  refine not_nullhomotopic_rimInBoundary
    (h.nullhomotopic (B := SolidTorus.boundary) TopManifold.boundary_solidTorus
      (homeomorph.symm : C(closedBall (0 : ℂ) 1, disc)) (fun u => ?_) rimInBoundary fun u => ?_)
  · rw [boundary_eq]
    change ‖(homeomorph (homeomorph.symm (Circle.toClosedBall u)) : ℂ)‖ = 1
    rw [Homeomorph.apply_symm_apply]
    exact Circle.norm_coe u
  · have e : homeomorph.symm (Circle.toClosedBall u) = rim u := by
      rw [Homeomorph.symm_apply_eq, homeomorph_rim]
    change _ = ((homeomorph.symm (Circle.toClosedBall u) : disc) :
      closedBall (0 : ℂ) 1 × Circle)
    rw [e]
    rfl

/-- The collared disc is contractible. -/
theorem contractibleSpace : ContractibleSpace disc :=
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  homeomorph.contractibleSpace

/-- The collared disc satisfies the loop condition of incompressibility: every simple closed
curve of a disc bounds a disc in it. -/
theorem isLoopIncompressible : IsLoopIncompressible disc :=
  have := contractibleSpace
  (isLoopContractible_of_contractibleSpace (S := disc)).isLoopIncompressible_of_disc ⟨homeomorph⟩

/-- The collared disc of the solid torus is incompressible: it is a disc, with its boundary in
the boundary torus, that is not isotopic into the boundary. -/
theorem isIncompressible : IsIncompressible disc :=
  isLoopIncompressible.isIncompressible_of_disc isSurfaceIn ⟨homeomorph⟩
    not_isIsotopicIntoBoundary

end CollaredDisc

end Manifold3
