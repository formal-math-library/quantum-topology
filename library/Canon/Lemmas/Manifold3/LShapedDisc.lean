/-
The L-shaped disc of the cylinder: a disc that meets the boundary off its own boundary circle.
-/
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.Incompressible
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The L-shaped disc of the cylinder

In the cylinder `D² × [0, 1]` the half `{im z ≥ 0}` of the bottom face and the vertical rectangle
`{im z = 0}` over its diameter form a disc whose boundary circle lies in the boundary of the
cylinder.  The disc can be pushed into the boundary, across one of the two balls it cuts off,
but it neither lies in the boundary nor leaves it along its boundary circle only.

## Main statements

* `Manifold3.LShapedDisc.nonempty_homeomorph_closedBall`: the L-shaped disc is a disc: unfolded
  into the plane it is a convex body, the half disc on top of a rectangle.
* `Manifold3.LShapedDisc.mem_boundary_of_mem_boundary`: its boundary points are boundary points
  of the cylinder.
* `Manifold3.LShapedDisc.exists_mem_boundary_notMem_boundary`: it meets the boundary of the
  cylinder in a point that is not one of its boundary points.
* `Manifold3.LShapedDisc.not_subset_boundary`: it does not lie in the boundary of the cylinder.
* `Manifold3.not_isBoundaryParallelRel_of_mem_nhdsWithin`,
  `Manifold3.LShapedDisc.not_isBoundaryParallel`: a subset that is a neighbourhood, within `B`,
  of one of its points is not parallel into `B`; so the L-shaped disc is not boundary-parallel
  in the sense of `Manifold3.IsBoundaryParallel`.
* `Manifold3.LShapedDisc.isIsotopicIntoBoundary`: the L-shaped disc is isotopic into the
  boundary of the cylinder: the isotopy `Manifold3.LShapedDisc.push` spreads its half of the
  bottom face over the whole face and lays its rectangle into the side.
-/

open Metric Set Topology unitInterval

namespace Manifold3

/-- A subset `S` that is a neighbourhood, within `B`, of one of its points is not parallel into
`B`: under a product region the track of that point stays in `B`, hence in `S` for a while,
where the region is the identity; so the region is not injective. -/
theorem not_isBoundaryParallelRel_of_mem_nhdsWithin {M : Type*} [TopologicalSpace M]
    {B S : Set M} {x : M} (hx : x ∈ S) (hxB : x ∈ B) (hS : S ∈ 𝓝[B] x) :
    ¬ IsBoundaryParallelRel B S := by
  rintro ⟨h, hemb, h0, -, hside⟩
  have hcont : Continuous fun s : ℝ => h (⟨x, hx⟩, projIcc 0 1 zero_le_one s) :=
    hemb.continuous.comp (by fun_prop)
  have htend : Filter.Tendsto (fun s : ℝ => h (⟨x, hx⟩, projIcc 0 1 zero_le_one s)) (𝓝 0)
      (𝓝[B] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun s =>
      hside ⟨x, hx⟩ hxB _⟩
    have h00 : h (⟨x, hx⟩, projIcc 0 1 zero_le_one (0 : ℝ)) = x := by
      rw [projIcc_left]
      exact h0 ⟨x, hx⟩
    have := hcont.tendsto 0
    rwa [h00] at this
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), h (⟨x, hx⟩, projIcc 0 1 zero_le_one s) ∈ S :=
    (htend.eventually hS).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hsS, hs0, hs1⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hproj : projIcc (0 : ℝ) 1 zero_le_one s = ⟨s, hs0.le, hs1.le⟩ :=
    projIcc_of_mem zero_le_one ⟨hs0.le, hs1.le⟩
  rw [hproj] at hsS
  have hinj := hemb.injective ((h0 ⟨_, hsS⟩).trans rfl :
    h (⟨h (⟨x, hx⟩, ⟨s, hs0.le, hs1.le⟩), hsS⟩, 0) = h (⟨x, hx⟩, ⟨s, hs0.le, hs1.le⟩))
  exact hs0.ne (congrArg (fun p : S × unitInterval => (p.2 : ℝ)) hinj)

namespace LShapedDisc

/-- The L-shaped disc of the cylinder `D² × [0, 1]`: the half `{im z ≥ 0}` of the bottom face
together with the vertical rectangle `{im z = 0}` over its diameter. -/
def lDisc : Set (closedBall (0 : ℂ) 1 × I) :=
  {p | (p.2 = 0 ∧ 0 ≤ (p.1 : ℂ).im) ∨ (p.1 : ℂ).im = 0}

/-- The L-shaped disc, unfolded into the plane: the upper half of the unit disc on top of the
rectangle `[-1, 1] × [-1, 0]`. -/
def body : Set ℂ := {w | -1 ≤ w.im ∧ w.re ^ 2 + (max w.im 0) ^ 2 ≤ 1}

/-- The unfolding map: the bottom face is kept, and the height of the rectangle is laid out
below the real axis. -/
def unfold (p : closedBall (0 : ℂ) 1 × I) : ℂ := (p.1 : ℂ) - ((p.2 : ℝ) : ℂ) * Complex.I

/-- The unfolding map is continuous. -/
theorem continuous_unfold : Continuous unfold := by
  unfold unfold
  fun_prop

/-- The unfolding map keeps the real part. -/
theorem unfold_re (p : closedBall (0 : ℂ) 1 × I) : (unfold p).re = (p.1 : ℂ).re := by
  simp [unfold]

/-- The unfolding map lowers the imaginary part by the height. -/
theorem unfold_im (p : closedBall (0 : ℂ) 1 × I) : (unfold p).im = (p.1 : ℂ).im - (p.2 : ℝ) := by
  simp [unfold]

/-- The unfolded disc is convex: the function `w ↦ ‖(re w, max (im w) 0)‖` is convex. -/
theorem convex_body : Convex ℝ body := by
  intro w₁ h₁ w₂ h₂ a b ha hb hab
  obtain ⟨h₁i, h₁n⟩ := h₁
  obtain ⟨h₂i, h₂n⟩ := h₂
  have hre : (a • w₁ + b • w₂).re = a * w₁.re + b * w₂.re := by simp
  have him : (a • w₁ + b • w₂).im = a * w₁.im + b * w₂.im := by simp
  refine ⟨?_, ?_⟩
  · rw [him]
    nlinarith
  · rw [hre, him]
    have hp : 0 ≤ max w₁.im 0 := le_max_right _ _
    have hq : 0 ≤ max w₂.im 0 := le_max_right _ _
    have hm0 : 0 ≤ max (a * w₁.im + b * w₂.im) 0 := le_max_right _ _
    have hm : max (a * w₁.im + b * w₂.im) 0 ≤ a * max w₁.im 0 + b * max w₂.im 0 := by
      refine max_le ?_ (by positivity)
      have := le_max_left w₁.im 0
      have := le_max_left w₂.im 0
      nlinarith
    have hsq : (max (a * w₁.im + b * w₂.im) 0) ^ 2 ≤ (a * max w₁.im 0 + b * max w₂.im 0) ^ 2 :=
      pow_le_pow_left₀ hm0 hm 2
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg ha hb, sq_nonneg (w₁.re - w₂.re),
      sq_nonneg (max w₁.im 0 - max w₂.im 0)]

/-- The unfolded disc is closed. -/
theorem isClosed_body : IsClosed body :=
  IsClosed.inter (isClosed_le continuous_const Complex.continuous_im)
    (isClosed_le (f := fun w : ℂ => w.re ^ 2 + (max w.im 0) ^ 2) (by fun_prop) continuous_const)

/-- The open unit disc lies in the unfolded disc. -/
theorem ball_subset_body : ball (0 : ℂ) 1 ⊆ body := by
  intro w hw
  have hn : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hsq : w.re ^ 2 + w.im ^ 2 < 1 := by
    have h := Complex.sq_norm w
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg w]
  refine ⟨by nlinarith [sq_nonneg w.re, sq_nonneg (w.im + 1)], ?_⟩
  rcases le_total w.im 0 with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg w.im]
  · rw [max_eq_left h]
    exact hsq.le

/-- The open rectangle `(-1, 1) × (-1, 0)` lies in the unfolded disc. -/
theorem rect_subset_body : {w : ℂ | |w.re| < 1 ∧ -1 < w.im ∧ w.im < 0} ⊆ body := by
  rintro w ⟨h1, h2, h3⟩
  refine ⟨h2.le, ?_⟩
  rw [max_eq_right h3.le]
  have := abs_lt.1 h1
  nlinarith

/-- The points of the open unit disc are interior points of the unfolded disc. -/
theorem ball_subset_interior_body : ball (0 : ℂ) 1 ⊆ interior body :=
  interior_maximal ball_subset_body isOpen_ball

/-- The points of the open rectangle `(-1, 1) × (-1, 0)` are interior points of the unfolded
disc. -/
theorem rect_subset_interior_body :
    {w : ℂ | |w.re| < 1 ∧ -1 < w.im ∧ w.im < 0} ⊆ interior body := by
  refine interior_maximal rect_subset_body ?_
  exact (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

/-- The unfolded disc is bounded. -/
theorem isBounded_body : Bornology.IsBounded body := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun w hw => ?_
  obtain ⟨h1, h2⟩ := hw
  rw [mem_closedBall_zero_iff]
  have h3 : 0 ≤ max w.im 0 := le_max_right _ _
  have h4 : w.im ≤ max w.im 0 := le_max_left _ _
  have hre : |w.re| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have him : |w.im| ≤ 1 := abs_le.2 ⟨h1, by nlinarith⟩
  calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ ≤ 2 := by linarith

/-- A point of the cylinder lies on the L-shaped disc exactly when its imaginary part is
nonnegative and vanishes unless the height does. -/
theorem mem_lDisc_iff {p : closedBall (0 : ℂ) 1 × I} :
    p ∈ lDisc ↔ 0 ≤ (p.1 : ℂ).im ∧ ((p.2 : ℝ) = 0 ∨ (p.1 : ℂ).im = 0) := by
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · exact ⟨h2, Or.inl (by rw [h1]; rfl)⟩
    · exact ⟨h.ge, Or.inr h⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨Subtype.ext h2, h1⟩
    · exact Or.inr h2

/-- The L-shaped disc is a closed subset of the cylinder. -/
theorem isClosed_lDisc : IsClosed lDisc := by
  have h : lDisc = {p : closedBall (0 : ℂ) 1 × I | 0 ≤ (p.1 : ℂ).im} ∩
      ({p | (p.2 : ℝ) = 0} ∪ {p | (p.1 : ℂ).im = 0}) := by
    ext p
    exact mem_lDisc_iff
  rw [h]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const))

/-- The unfolding map takes the L-shaped disc into the unfolded disc. -/
theorem unfold_mem_body {p : closedBall (0 : ℂ) 1 × I} (hp : p ∈ lDisc) : unfold p ∈ body := by
  obtain ⟨h1, h2⟩ := mem_lDisc_iff.1 hp
  have hn : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm (p.1 : ℂ)
    rw [Complex.normSq_apply] at h
    have hle : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
    nlinarith [norm_nonneg (p.1 : ℂ)]
  have ht0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
  have ht1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
  refine ⟨?_, ?_⟩
  · rw [unfold_im]
    linarith
  · rw [unfold_re, unfold_im]
    rcases h2 with h2 | h2
    · rw [h2, sub_zero, max_eq_left h1]
      exact hn
    · rw [h2, zero_sub, max_eq_right (by linarith)]
      nlinarith [sq_nonneg (p.1 : ℂ).im]

/-- The unfolding map is injective on the L-shaped disc. -/
theorem injOn_unfold : InjOn unfold lDisc := by
  intro p hp q hq hpq
  obtain ⟨hp1, hp2⟩ := mem_lDisc_iff.1 hp
  obtain ⟨hq1, hq2⟩ := mem_lDisc_iff.1 hq
  have hre : (p.1 : ℂ).re = (q.1 : ℂ).re := by
    have := congrArg Complex.re hpq
    rwa [unfold_re, unfold_re] at this
  have him : (p.1 : ℂ).im - (p.2 : ℝ) = (q.1 : ℂ).im - (q.2 : ℝ) := by
    have := congrArg Complex.im hpq
    rwa [unfold_im, unfold_im] at this
  have hpt : 0 ≤ (p.2 : ℝ) := p.2.2.1
  have hqt : 0 ≤ (q.2 : ℝ) := q.2.2.1
  have h : (p.1 : ℂ).im = (q.1 : ℂ).im ∧ (p.2 : ℝ) = (q.2 : ℝ) := by
    rcases hp2 with hp2 | hp2 <;> rcases hq2 with hq2 | hq2 <;>
      constructor <;> linarith
  exact Prod.ext (Subtype.ext (Complex.ext hre h.1)) (Subtype.ext h.2)

/-- The unfolding map takes the L-shaped disc onto the unfolded disc. -/
theorem surjOn_unfold : SurjOn unfold lDisc body := by
  rintro w ⟨h1, h2⟩
  rcases le_total 0 w.im with h | h
  · rw [max_eq_left h] at h2
    have hw : w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      have hs := Complex.sq_norm w
      rw [Complex.normSq_apply] at hs
      nlinarith [norm_nonneg w]
    exact ⟨(⟨w, hw⟩, 0), Or.inl ⟨rfl, h⟩, by simp [unfold]⟩
  · rw [max_eq_right h] at h2
    have hre : ((w.re : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    refine ⟨(⟨(w.re : ℝ), hre⟩, ⟨-w.im, by linarith, by linarith⟩), Or.inr (by simp), ?_⟩
    apply Complex.ext
    · rw [unfold_re]
      simp
    · rw [unfold_im]
      simp
/-- The L-shaped disc is a disc, by a homeomorphism that takes the points unfolded into the
interior of the plane figure to points off the unit circle. -/
theorem exists_homeomorph :
    ∃ h : lDisc ≃ₜ closedBall (0 : ℂ) 1,
      ∀ p : lDisc, unfold p ∈ interior body → ‖(h p : ℂ)‖ < 1 := by
  obtain ⟨e, he1, he2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_body ⟨0, ball_subset_interior_body (by simp)⟩ isBounded_body
  rw [isClosed_body.closure_eq] at he2
  have : CompactSpace lDisc := isCompact_iff_compactSpace.1 isClosed_lDisc.isCompact
  let f : lDisc ≃ body := Equiv.ofBijective (fun p => ⟨unfold p, unfold_mem_body p.2⟩)
    ⟨fun p q hpq => Subtype.ext (injOn_unfold p.2 q.2 (congrArg Subtype.val hpq)),
      fun w => by
        obtain ⟨p, hp, hpw⟩ := surjOn_unfold w.2
        exact ⟨⟨p, hp⟩, Subtype.ext hpw⟩⟩
  have hf : Continuous f :=
    Continuous.subtype_mk (continuous_unfold.comp continuous_subtype_val) _
  refine ⟨hf.homeoOfEquivCompactToT2.trans ((e.image body).trans (Homeomorph.setCongr he2)),
    fun p hp => ?_⟩
  have h : e (unfold p) ∈ ball (0 : ℂ) 1 := he1 ▸ mem_image_of_mem e hp
  exact mem_ball_zero_iff.1 h

/-- The L-shaped disc is homeomorphic to the closed unit disc. -/
theorem nonempty_homeomorph_closedBall : Nonempty (lDisc ≃ₜ closedBall (0 : ℂ) 1) :=
  let ⟨h, _⟩ := exists_homeomorph
  ⟨h⟩

/-- A point of the L-shaped disc that unfolds into the interior of the plane figure is not a
boundary point of the disc. -/
theorem notMem_boundary_of_unfold_mem_interior {p : lDisc}
    (hp : unfold p ∈ interior body) : p ∉ TopManifold.boundary 2 lDisc := by
  obtain ⟨h, hh⟩ := exists_homeomorph
  intro hb
  rw [← TopManifold.preimage_boundary h, TopManifold.boundary_complexClosedBall] at hb
  exact (hh p hp).ne hb

/-- The boundary points of the L-shaped disc are boundary points of the cylinder. -/
theorem mem_boundary_of_mem_boundary (p : lDisc) (hp : p ∈ TopManifold.boundary 2 lDisc) :
    (p : closedBall (0 : ℂ) 1 × I) ∈ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × I) := by
  by_contra hb
  rw [TopManifold.boundary_closedBall_prod_unitInterval] at hb
  have hz : ‖(p.1.1 : ℂ)‖ ≠ 1 := fun h => hb (Or.inl h)
  have ht0 : p.1.2 ≠ 0 := fun h => hb (Or.inr (Or.inl h))
  have ht1 : p.1.2 ≠ 1 := fun h => hb (Or.inr (Or.inr h))
  obtain ⟨-, h2⟩ := mem_lDisc_iff.1 p.2
  have him : (p.1.1 : ℂ).im = 0 := h2.resolve_left fun h => ht0 (Subtype.ext h)
  have hz' : ‖(p.1.1 : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.1.1.2) hz
  have ht0' : (0 : ℝ) < p.1.2 := lt_of_le_of_ne p.1.2.2.1 fun h => ht0 (Subtype.ext h.symm)
  have ht1' : (p.1.2 : ℝ) < 1 := lt_of_le_of_ne p.1.2.2.2 fun h => ht1 (Subtype.ext h)
  refine notMem_boundary_of_unfold_mem_interior (rect_subset_interior_body ⟨?_, ?_, ?_⟩) hp
  · rw [unfold_re]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hz'
  · rw [unfold_im, him]
    linarith
  · rw [unfold_im, him]
    linarith

/-- The norm of `i / 2`. -/
theorem norm_I_div_two : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
  rw [norm_div, Complex.norm_I, Complex.norm_two]

/-- The point `(i / 2, 0)` of the L-shaped disc, on the bottom face of the cylinder. -/
noncomputable def facePoint : lDisc :=
  ⟨(⟨Complex.I / 2, mem_closedBall_zero_iff.2 (norm_I_div_two.trans_le (by norm_num))⟩, 0),
    Or.inl ⟨rfl, by simp⟩⟩

/-- The point `(i / 2, 0)` unfolds to `i / 2`. -/
theorem unfold_facePoint : unfold facePoint = Complex.I / 2 := by
  simp [unfold, facePoint]

/-- The point `(i / 2, 0)` is a boundary point of the cylinder. -/
theorem facePoint_mem_boundary :
    (facePoint : closedBall (0 : ℂ) 1 × I) ∈
      TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × I) := by
  rw [TopManifold.boundary_closedBall_prod_unitInterval]
  exact Or.inr (Or.inl rfl)

/-- The L-shaped disc meets the boundary of the cylinder off its own boundary: the point
`(i / 2, 0)` of the bottom face is not a boundary point of the disc. -/
theorem exists_mem_boundary_notMem_boundary :
    ∃ x : lDisc, (x : closedBall (0 : ℂ) 1 × I) ∈
      TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × I) ∧ x ∉ TopManifold.boundary 2 lDisc := by
  refine ⟨facePoint, facePoint_mem_boundary,
    notMem_boundary_of_unfold_mem_interior (ball_subset_interior_body ?_)⟩
  rw [mem_ball_zero_iff, unfold_facePoint, norm_I_div_two]
  norm_num

/-- The L-shaped disc does not lie in the boundary of the cylinder: the point `(0, 1 / 2)` of
its rectangle is an interior point of the cylinder. -/
theorem not_subset_boundary :
    ¬ lDisc ⊆ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × I) := by
  intro h
  have h0 := h (show ((⟨0, by simp⟩, ⟨1 / 2, by norm_num, by norm_num⟩) :
    closedBall (0 : ℂ) 1 × I) ∈ lDisc from Or.inr (by simp))
  rw [TopManifold.boundary_closedBall_prod_unitInterval] at h0
  rcases h0 with h0 | h0 | h0
  · have h1 : ‖(0 : ℂ)‖ = 1 := h0
    simp at h1
  · have h1 := congrArg Subtype.val h0
    norm_num at h1
  · have h1 := congrArg Subtype.val h0
    norm_num at h1

/-- Within the boundary of the cylinder, the L-shaped disc is a neighbourhood of its point
`(i / 2, 0)`. -/
theorem mem_nhdsWithin_boundary_facePoint :
    lDisc ∈ 𝓝[TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × I)]
      (facePoint : closedBall (0 : ℂ) 1 × I) := by
  rw [TopManifold.boundary_closedBall_prod_unitInterval]
  refine mem_nhdsWithin.2 ⟨{p | 0 < (p.1 : ℂ).im ∧ ‖(p.1 : ℂ)‖ < 1 ∧ (p.2 : ℝ) < 1}, ?_, ?_, ?_⟩
  · have h1 : IsOpen {p : closedBall (0 : ℂ) 1 × I | 0 < (p.1 : ℂ).im} :=
      isOpen_lt continuous_const (by fun_prop)
    have h2 : IsOpen {p : closedBall (0 : ℂ) 1 × I | ‖(p.1 : ℂ)‖ < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {p : closedBall (0 : ℂ) 1 × I | (p.2 : ℝ) < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  · refine ⟨?_, ?_, ?_⟩
    · simp [facePoint]
    · exact (norm_I_div_two.trans_lt (by norm_num) : ‖(Complex.I / 2 : ℂ)‖ < 1)
    · simp [facePoint]
  · rintro p ⟨⟨hp1, hp2, hp3⟩, hp | hp | hp⟩
    · exact absurd hp hp2.ne
    · exact Or.inl ⟨hp, hp1.le⟩
    · exact absurd (congrArg Subtype.val hp) hp3.ne
/-- The L-shaped disc is not boundary-parallel in the sense of `Manifold3.IsBoundaryParallel`:
a product region would keep the points of its half of the bottom face in the boundary, where
the disc is a neighbourhood of them. -/
theorem not_isBoundaryParallel : ¬ IsBoundaryParallel lDisc :=
  not_isBoundaryParallelRel_of_mem_nhdsWithin facePoint.2
    facePoint_mem_boundary mem_nhdsWithin_boundary_facePoint

/-! ### Pushing the L-shaped disc into the boundary -/

/-- The imaginary part of a point of the closed unit disc is at most `√(1 - x²)`, for `x` its
real part. -/
theorem im_le_sqrt {z : ℂ} (hz : ‖z‖ ≤ 1) : z.im ≤ Real.sqrt (1 - z.re ^ 2) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  nlinarith [norm_nonneg z]

/-- The imaginary part of the point to which the isotopy `push` moves the point `(x + i y, t)`
at time `s`: the number `y (1 + s) - s √(1 - x²)`. -/
noncomputable def pushIm (p : lDisc × I) : ℝ :=
  ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).im * (1 + (p.2 : ℝ)) -
    (p.2 : ℝ) * Real.sqrt (1 - ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).re ^ 2)

/-- The moved point stays in the closed unit disc. -/
theorem re_sq_add_pushIm_sq_le (p : lDisc × I) :
    ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).re ^ 2 + pushIm p ^ 2 ≤ 1 := by
  have hz : ‖((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ)‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 (p.1 : closedBall (0 : ℂ) 1 × I).1.2
  have hy0 : 0 ≤ ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).im := (mem_lDisc_iff.1 p.1.2).1
  have hyr := im_le_sqrt hz
  have hx : 0 ≤ 1 - ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).re ^ 2 := by
    have h := Complex.sq_norm ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ)
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ), mul_self_nonneg
      ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).im]
  have hr0 := Real.sqrt_nonneg (1 - ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).re ^ 2)
  have hr2 := Real.sq_sqrt hx
  have hs0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
  have hs1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
  unfold pushIm
  set y := ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).im
  set r := Real.sqrt (1 - ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).re ^ 2)
  have hup : y * (1 + (p.2 : ℝ)) - (p.2 : ℝ) * r ≤ r := by nlinarith
  have hlo : -r ≤ y * (1 + (p.2 : ℝ)) - (p.2 : ℝ) * r := by nlinarith
  nlinarith

/-- The isotopy that pushes the L-shaped disc into the boundary of the cylinder: at time `s` the
point `(x + i y, t)` of the disc is at `(x + i (y (1 + s) - s √(1 - x²)), t)`.  The half of the
bottom face spreads over the whole face, and the rectangle over the diameter moves into the
side of the cylinder. -/
noncomputable def push (p : lDisc × I) : closedBall (0 : ℂ) 1 × I :=
  (⟨(((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).re : ℂ) + (pushIm p : ℂ) * Complex.I, by
    rw [mem_closedBall_zero_iff]
    have h := Complex.sq_norm
      ((((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).re : ℂ) + (pushIm p : ℂ) * Complex.I)
    rw [Complex.normSq_apply] at h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at h
    have h1 := re_sq_add_pushIm_sq_le p
    have h2 := norm_nonneg
      ((((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).re : ℂ) + (pushIm p : ℂ) * Complex.I)
    nlinarith⟩, (p.1 : closedBall (0 : ℂ) 1 × I).2)

/-- The real part is not moved. -/
theorem push_re (p : lDisc × I) :
    ((push p).1 : ℂ).re = ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).re := by
  simp [push]

/-- The imaginary part of the moved point. -/
theorem push_im (p : lDisc × I) : ((push p).1 : ℂ).im = pushIm p := by
  simp [push]

/-- The height is not moved. -/
theorem push_snd (p : lDisc × I) : (push p).2 = (p.1 : closedBall (0 : ℂ) 1 × I).2 := rfl

/-- The isotopy is continuous. -/
theorem continuous_push : Continuous push := by
  have hre : Continuous fun p : lDisc × I => ((p.1 : closedBall (0 : ℂ) 1 × I).1 : ℂ).re := by
    fun_prop
  have him : Continuous pushIm := by
    unfold pushIm
    refine Continuous.sub (by fun_prop) (Continuous.mul (by fun_prop) ?_)
    exact Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul continuous_const)

/-- At each time the isotopy is injective. -/
theorem injective_push (s : I) : Function.Injective fun p : lDisc => push (p, s) := by
  intro p q hpq
  have hre := congrArg (fun a : closedBall (0 : ℂ) 1 × I => (a.1 : ℂ).re) hpq
  have him := congrArg (fun a : closedBall (0 : ℂ) 1 × I => (a.1 : ℂ).im) hpq
  have hsnd := congrArg Prod.snd hpq
  simp only [push_re, push_im, push_snd] at hre him hsnd
  unfold pushIm at him
  simp only at him
  rw [hre] at him
  have hs : 0 < 1 + (s : ℝ) := by linarith [s.2.1]
  have hy : ((p : closedBall (0 : ℂ) 1 × I).1 : ℂ).im = ((q : closedBall (0 : ℂ) 1 × I).1 : ℂ).im :=
    mul_right_cancel₀ hs.ne' (by linarith)
  exact Subtype.ext (Prod.ext (Subtype.ext (Complex.ext hre hy)) hsnd)

/-- The L-shaped disc is isotopic into the boundary of the cylinder. -/
theorem isIsotopicIntoBoundary : IsIsotopicIntoBoundary lDisc := by
  have : CompactSpace lDisc := isCompact_iff_compactSpace.1 isClosed_lDisc.isCompact
  have hbd : ∀ (p : lDisc) (s : I),
      (p : closedBall (0 : ℂ) 1 × I) ∈ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × I) →
      push (p, s) ∈ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × I) := by
    intro p s hp
    rw [TopManifold.boundary_closedBall_prod_unitInterval] at hp ⊢
    rcases hp with hp | hp | hp
    · obtain ⟨hy0, h2⟩ := mem_lDisc_iff.1 p.2
      rcases h2 with h2 | h2
      · exact Or.inr (Or.inl (Subtype.ext h2))
      · left
        -- a point of the rectangle on the side of the cylinder is `(± 1, t)`, which stays put
        have hn := Complex.sq_norm ((p : closedBall (0 : ℂ) 1 × I).1 : ℂ)
        rw [Complex.normSq_apply, hp, h2] at hn
        have hx : 1 - ((p : closedBall (0 : ℂ) 1 × I).1 : ℂ).re ^ 2 = 0 := by nlinarith
        have hw : pushIm (p, s) = 0 := by
          unfold pushIm
          simp only
          rw [h2, hx, Real.sqrt_zero]
          ring
        have h := Complex.sq_norm ((push (p, s)).1 : ℂ)
        rw [Complex.normSq_apply, push_re, push_im, hw] at h
        have h3 := norm_nonneg ((push (p, s)).1 : ℂ)
        nlinarith
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  refine ⟨push, continuous_push, fun s =>
    ((continuous_push.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
      (injective_push s)).isEmbedding, fun p => ?_, fun p => ?_,
    fun p hp s => hbd p s (mem_boundary_of_mem_boundary p hp)⟩
  · refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) rfl
    · exact push_re (p, 0)
    · rw [push_im]
      unfold pushIm
      simp
  · rw [TopManifold.boundary_closedBall_prod_unitInterval]
    obtain ⟨hy0, h2⟩ := mem_lDisc_iff.1 p.2
    rcases h2 with h2 | h2
    · exact Or.inr (Or.inl (Subtype.ext h2))
    · left
      -- a point of the rectangle ends on the side of the cylinder
      have hz : ‖((p : closedBall (0 : ℂ) 1 × I).1 : ℂ)‖ ≤ 1 :=
        mem_closedBall_zero_iff.1 (p : closedBall (0 : ℂ) 1 × I).1.2
      have hn := Complex.sq_norm ((p : closedBall (0 : ℂ) 1 × I).1 : ℂ)
      rw [Complex.normSq_apply, h2] at hn
      have hx : 0 ≤ 1 - ((p : closedBall (0 : ℂ) 1 × I).1 : ℂ).re ^ 2 := by
        nlinarith [norm_nonneg ((p : closedBall (0 : ℂ) 1 × I).1 : ℂ)]
      have hw : pushIm (p, 1) ^ 2 = 1 - ((p : closedBall (0 : ℂ) 1 × I).1 : ℂ).re ^ 2 := by
        unfold pushIm
        simp only
        rw [h2]
        have := Real.sq_sqrt hx
        simp only [Set.Icc.coe_one]
        nlinarith
      have h := Complex.sq_norm ((push (p, 1)).1 : ℂ)
      rw [Complex.normSq_apply, push_re, push_im] at h
      have h3 := norm_nonneg ((push (p, 1)).1 : ℂ)
      nlinarith

end LShapedDisc

end Manifold3
