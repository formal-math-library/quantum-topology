/-
The product of the circle and a surface with boundary, as a 3-manifold over the half-space.
-/
import Canon.Manifold3.Models.SolidTorus
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Surface.CutExamples
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Surface.Torus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The product of the circle and a surface

For a surface `D` with boundary, charted over the half-plane, the product `S¹ × D` is a
3-manifold with boundary `S¹ × ∂D`.  Here it is charted over the half-space of dimension three,
as `Manifold3.CircleProd D`; the solid torus `Manifold3.SolidTorus` is the case of the closed
disc.  The fibres `{w} × D` are properly embedded copies of `D` with a bicollar, and for the
closed annulus `D` the product is the thickened torus `T² × [0, 1]`, whose boundary consists of
two tori.

## Main definitions and results

* `Manifold3.circleArc w`: the arc `t ↦ w · exp (2 i arctan t)`, an open embedding of the real
  line in the circle onto the complement of `-w`.
* `Manifold3.CircleProd D`, with `toProd`, `mk`, `angle`, `fibre`, `boundary_eq` and
  `orientation`.
* `Manifold3.CircleProd.slice w`: the fibre over `w`, a closed embedding of `D` which meets the
  boundary exactly in the boundary of `D`.
* `Manifold3.CircleProd.collar w`: the bicollar `(x, t) ↦ (circleArc w t, x)` of the fibre over
  `w`, an open embedding onto the complement of the fibre over `-w`.
* `Manifold3.CircleProd.isConnected_compl_range_slice`: one fibre does not separate the product
  when `D` is connected; `Manifold3.CircleProd.not_isPreconnected_compl_range_slice_union`: two
  opposite fibres do.
* `Manifold3.TorusIcc`: the thickened torus, with its `orientation`; the connected components
  of its boundary are the tori at the levels `0` and `1`
  (`Manifold3.TorusIcc.connectedComponentIn_boundary`,
  `Manifold3.TorusIcc.nonempty_homeomorph_connectedComponentIn_boundary`), and the boundary
  is not connected.
* `Manifold3.TorusIcc.midCollar`: the bicollar of the torus at the middle level `1/2`, which
  separates the thickened torus
  (`Manifold3.TorusIcc.not_isPreconnected_compl_range_torus_midLevel`).
-/

open Set Topology Manifold
open scoped Manifold

noncomputable section

namespace Manifold3

/-! ### An arc of the circle -/

/-- The arc `t ↦ w · exp (2 i arctan t)` of the circle: it is at `w` for `t = 0` and runs once
through the circle without the point `-w`. -/
def circleArc (w : Circle) (t : ℝ) : Circle := w * Circle.exp (2 * Real.arctan t)

theorem continuous_circleArc (w : Circle) : Continuous (circleArc w) := by
  unfold circleArc
  fun_prop

@[simp] theorem circleArc_zero (w : Circle) : circleArc w 0 = w := by
  simp [circleArc]

/-- The angles `2 arctan t` lie strictly between `-π` and `π`. -/
theorem two_mul_arctan_mem_Ioo (t : ℝ) : 2 * Real.arctan t ∈ Ioo (-Real.pi) Real.pi := by
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  constructor <;> linarith

/-- The exponential map of the circle is injective on the angles strictly between `-π` and
`π`. -/
theorem injOn_circleExp_Ioo : InjOn Circle.exp (Ioo (-Real.pi) Real.pi) := by
  intro a ha b hb h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi := Real.pi_pos
  have hm0 : m = 0 := by
    have h1 : (-1 : ℝ) < m := by
      by_contra hcon
      have : (m : ℝ) ≤ -1 := not_lt.1 hcon
      nlinarith [ha.1, ha.2, hb.1, hb.2]
    have h2 : (m : ℝ) < 1 := by
      by_contra hcon
      have : (1 : ℝ) ≤ m := not_lt.1 hcon
      nlinarith [ha.1, ha.2, hb.1, hb.2]
    have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hm, hm0]
  simp

theorem circleArc_injective (w : Circle) : Function.Injective (circleArc w) := by
  intro s t h
  have h' : Circle.exp (2 * Real.arctan s) = Circle.exp (2 * Real.arctan t) := mul_left_cancel h
  have := injOn_circleExp_Ioo (two_mul_arctan_mem_Ioo s) (two_mul_arctan_mem_Ioo t) h'
  exact Real.arctan_injective (by linarith)

/-- The arc is an open embedding of the real line in the circle. -/
theorem isOpenEmbedding_circleArc (w : Circle) : IsOpenEmbedding (circleArc w) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_circleArc w)
    (circleArc_injective w) ?_
  have h1 : IsOpenMap Real.arctan :=
    (Real.tanPartialHomeomorph.symm.isOpenEmbedding
      (by simp [Real.tanPartialHomeomorph])).isOpenMap
  have h2 : IsOpenMap fun x : ℝ => 2 * x := (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenMap
  have h3 : IsOpenMap Circle.exp := isLocalHomeomorph_circleExp.isOpenMap
  have h4 : IsOpenMap fun z : Circle => w * z := (Homeomorph.mulLeft w).isOpenMap
  exact h4.comp (h3.comp (h2.comp h1))

theorem circleExp_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  simp

theorem circleExp_ne_neg_one {a : ℝ} (ha : a ∈ Ioo (-Real.pi) Real.pi) : Circle.exp a ≠ -1 := by
  intro h
  rw [← circleExp_pi] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi := Real.pi_pos
  have h1 : (-1 : ℝ) < m := by
    by_contra hcon
    have : (m : ℝ) ≤ -1 := not_lt.1 hcon
    nlinarith [ha.1, ha.2]
  have h2 : (m : ℝ) < 0 := by
    by_contra hcon
    have : (0 : ℝ) ≤ m := not_lt.1 hcon
    nlinarith [ha.1, ha.2]
  have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
  have h2' : m < (0 : ℤ) := by exact_mod_cast h2
  omega

/-- The arc misses the point `-w`. -/
theorem circleArc_ne_neg (w : Circle) (t : ℝ) : circleArc w t ≠ -w := by
  intro h
  have h' : Circle.exp (2 * Real.arctan t) = -1 := by
    have : w * Circle.exp (2 * Real.arctan t) = w * (-1) := by rw [mul_neg_one]; exact h
    exact mul_left_cancel this
  exact circleExp_ne_neg_one (two_mul_arctan_mem_Ioo t) h'

/-- A point of the circle with vanishing imaginary part is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_im_eq_zero {u : Circle} (h : (u : ℂ).im = 0) : u = 1 ∨ u = -1 := by
  have hn : Complex.normSq (u : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [Complex.normSq_apply, h, mul_zero, add_zero] at hn
  have h0 : ((u : ℂ).re - 1) * ((u : ℂ).re + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h0 with h1 | h1
  · left
    apply Circle.ext
    apply Complex.ext
    · simp only [Circle.coe_one, Complex.one_re]
      linarith
    · simp only [Circle.coe_one, Complex.one_im]
      exact h
  · right
    apply Circle.ext
    apply Complex.ext
    · simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
      linarith
    · simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im, neg_zero]
      exact h

/-- The arc covers the circle without the point `-w`. -/
theorem range_circleArc (w : Circle) : range (circleArc w) = {z | z ≠ -w} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact circleArc_ne_neg w t
  · intro hz
    have hu : w⁻¹ * z ≠ -1 := by
      intro h
      apply hz
      rw [← mul_neg_one, ← h, mul_inv_cancel_left]
    have hθ : Complex.arg (w⁻¹ * z : Circle) ≠ Real.pi := by
      intro h
      have h2 := Complex.arg_eq_pi_iff.1 h
      rcases eq_one_or_eq_neg_one_of_im_eq_zero h2.2 with h3 | h3
      · rw [h3] at h2
        simp at h2
        linarith [h2]
      · exact hu h3
    have h1 := Complex.neg_pi_lt_arg (w⁻¹ * z : Circle)
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi (w⁻¹ * z : Circle)) hθ
    refine ⟨Real.tan (Complex.arg (w⁻¹ * z : Circle) / 2), ?_⟩
    rw [circleArc, Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero,
      Circle.exp_arg, mul_inv_cancel_left]

/-! ### The product of the circle and a surface -/

/-- The product `S¹ × D` of the circle and a surface `D` with boundary, charted over the
half-space of dimension three: the two coordinates of `D` come first, the circle coordinate
last. -/
abbrev CircleProd (D : Type*) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D] :
    Type _ :=
  EuclideanProdOverHalfSpace solidTorusCoord solidTorusCoord_inr_zero (Circle × D)

namespace CircleProd

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]

/-- The identity map from `S¹ × D` charted over the half-space to the product, a
homeomorphism. -/
def toProd : CircleProd D ≃ₜ Circle × D :=
  (ModelChange.homeomorph _ (Circle × D) _).symm

/-- The point with circle coordinate `w` and surface coordinate `x`. -/
def mk (w : Circle) (x : D) : CircleProd D := toProd.symm (w, x)

/-- The circle coordinate of a point. -/
def angle (p : CircleProd D) : Circle := (toProd p).1

/-- The surface coordinate of a point. -/
def fibre (p : CircleProd D) : D := (toProd p).2

@[simp] theorem angle_mk (w : Circle) (x : D) : angle (mk w x) = w := rfl

@[simp] theorem fibre_mk (w : Circle) (x : D) : fibre (mk w x) = x := rfl

@[simp] theorem mk_angle_fibre (p : CircleProd D) : mk (angle p) (fibre p) = p := rfl

theorem continuous_angle : Continuous (angle : CircleProd D → Circle) :=
  continuous_fst.comp toProd.continuous

theorem continuous_fibre : Continuous (fibre : CircleProd D → D) :=
  continuous_snd.comp toProd.continuous

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → Circle} {g : X → D}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => mk (f x) (g x) :=
  toProd.symm.continuous.comp (hf.prodMk hg)

/-- The boundary of `S¹ × D` consists of the points over the boundary of `D`. -/
theorem boundary_eq [IsManifold (𝓡∂ 2) 1 D] :
    (𝓡∂ 3).boundary (CircleProd D) = {p | fibre p ∈ (𝓡∂ 2).boundary D} := by
  have h := EuclideanProdOverHalfSpace.boundary_eq solidTorusCoord solidTorusCoord_inr_zero
    (Circle × D)
  rw [ModelWithCorners.boundary_of_boundaryless_left] at h
  rw [h]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq.2
  · intro hp
    exact ⟨(angle p, fibre p), ⟨mem_univ _, hp⟩, rfl⟩

/-- The orientation of `S¹ × D` given by an orientation of `D`: the counterclockwise
orientation of the circle first. -/
def orientation [IsManifold (𝓡∂ 2) 1 D] (o : Orientation (𝓡∂ 2) D) :
    Orientation (𝓡∂ 3) (CircleProd D) :=
  EuclideanProdOverHalfSpace.orientation solidTorusCoord solidTorusCoord_inr_zero
    (Surface.circleOrientation.prod o)

/-! ### Fibres and their bicollars -/

/-- The fibre over the point `w` of the circle, as a map from `D`. -/
def slice (w : Circle) : C(D, CircleProd D) :=
  ⟨fun x => mk w x, continuous_mk continuous_const continuous_id⟩

@[simp] theorem slice_apply (w : Circle) (x : D) : slice w x = mk w x := rfl

theorem range_slice (w : Circle) : range (slice (D := D) w) = {p | angle p = w} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hp
    exact ⟨fibre p, by rw [slice_apply, ← show angle p = w from hp, mk_angle_fibre]⟩

/-- The fibre is a closed embedding of `D`. -/
theorem isClosedEmbedding_slice (w : Circle) : IsClosedEmbedding (slice (D := D) w) := by
  have h1 : IsClosedEmbedding fun x : D => (w, x) := by
    refine ⟨isEmbedding_prodMkRight w, ?_⟩
    have hr : range (fun x : D => (w, x)) = Prod.fst ⁻¹' {w} := by
      ext p
      constructor
      · rintro ⟨x, rfl⟩
        rfl
      · intro hp
        exact ⟨p.2, Prod.ext (Eq.symm hp) rfl⟩
    rw [hr]
    exact isClosed_singleton.preimage continuous_fst
  exact toProd.symm.isClosedEmbedding.comp h1

/-- The fibre meets the boundary exactly in the boundary of `D`. -/
theorem preimage_boundary_slice [IsManifold (𝓡∂ 2) 1 D] (w : Circle) :
    slice w ⁻¹' (𝓡∂ 3).boundary (CircleProd D) = (𝓡∂ 2).boundary D := by
  rw [boundary_eq]
  rfl

/-- The bicollar `(x, t) ↦ (circleArc w t, x)` of the fibre over `w`. -/
def collar (w : Circle) : C(D × ℝ, CircleProd D) :=
  ⟨fun q => mk (circleArc w q.2) q.1,
    continuous_mk ((continuous_circleArc w).comp continuous_snd) continuous_fst⟩

@[simp] theorem collar_apply (w : Circle) (q : D × ℝ) :
    collar w q = mk (circleArc w q.2) q.1 := rfl

theorem collar_zero (w : Circle) (x : D) : collar w (x, 0) = slice w x := by
  simp

/-- The bicollar is an open embedding. -/
theorem isOpenEmbedding_collar (w : Circle) : IsOpenEmbedding (collar (D := D) w) := by
  have h1 : IsOpenEmbedding (Prod.map (circleArc w) (id : D → D)) :=
    (isOpenEmbedding_circleArc w).prodMap IsOpenEmbedding.id
  have h2 : IsOpenEmbedding (Prod.swap : D × ℝ → ℝ × D) :=
    (Homeomorph.prodComm D ℝ).isOpenEmbedding
  have h3 : IsOpenEmbedding
      ((toProd (D := D)).symm ∘ (Prod.map (circleArc w) (id : D → D) ∘ Prod.swap)) :=
    (toProd (D := D)).symm.isOpenEmbedding.comp (h1.comp h2)
  exact h3

/-- The bicollar meets the fibre over `w` only at the level `0`. -/
theorem eq_zero_of_collar_mem_range_slice {w : Circle} {q : D × ℝ}
    (h : collar w q ∈ range (slice (D := D) w)) : q.2 = 0 := by
  rw [range_slice] at h
  have h' : circleArc w q.2 = circleArc w 0 := by
    rw [circleArc_zero]
    exact h
  exact circleArc_injective w h'

/-- The bicollar of the fibre over `w` misses the fibre over `-w`. -/
theorem collar_notMem_range_slice_neg (w : Circle) (q : D × ℝ) :
    collar w q ∉ range (slice (D := D) (-w)) := by
  rw [range_slice]
  exact circleArc_ne_neg w q.2

/-- The bicollar of the fibre over `w` fills the complement of the fibre over `-w`. -/
theorem range_collar (w : Circle) : range (collar (D := D) w) = (range (slice (D := D) (-w)))ᶜ := by
  ext p
  rw [range_slice]
  constructor
  · rintro ⟨q, rfl⟩
    exact circleArc_ne_neg w q.2
  · intro hp
    have hp' : angle p ∈ range (circleArc w) := by
      rw [range_circleArc]
      exact hp
    obtain ⟨t, ht⟩ := hp'
    exact ⟨(fibre p, t), by rw [collar_apply, ht, mk_angle_fibre]⟩

/-- One fibre does not separate `S¹ × D` when `D` is connected. -/
theorem isConnected_compl_range_slice [ConnectedSpace D] (w : Circle) :
    IsConnected (range (slice (D := D) w))ᶜ := by
  have h := range_collar (D := D) (-w)
  rw [neg_neg] at h
  rw [← h]
  exact isConnected_range (collar (-w)).continuous

/-- Two opposite fibres separate `S¹ × D`: the imaginary part of `angle / w` has no zero off the
two fibres and takes both signs. -/
theorem not_isPreconnected_compl_range_slice_union [Nonempty D] (w : Circle) :
    ¬ IsPreconnected (range (slice (D := D) w) ∪ range (slice (D := D) (-w)))ᶜ := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty D›
  let g : CircleProd D → ℝ := fun p => ((w⁻¹ * angle p : Circle) : ℂ).im
  have hg : Continuous g :=
    Complex.continuous_im.comp (continuous_subtype_val.comp
      (continuous_const.mul continuous_angle))
  have hmem : ∀ p : CircleProd D, g p ≠ 0 →
      p ∈ (range (slice (D := D) w) ∪ range (slice (D := D) (-w)))ᶜ := by
    intro p hp hq
    rw [range_slice, range_slice] at hq
    apply hp
    rcases hq with hq | hq
    · have : angle p = w := hq
      change ((w⁻¹ * angle p : Circle) : ℂ).im = 0
      rw [this, inv_mul_cancel, Circle.coe_one, Complex.one_im]
    · have : angle p = -w := hq
      change ((w⁻¹ * angle p : Circle) : ℂ).im = 0
      rw [this, mul_neg, inv_mul_cancel, Circle.coe_neg, Circle.coe_one, Complex.neg_im,
        Complex.one_im, neg_zero]
  have h1 : g (mk (w * Circle.exp (Real.pi / 2)) x) = 1 := by
    change ((w⁻¹ * (w * Circle.exp (Real.pi / 2)) : Circle) : ℂ).im = 1
    rw [inv_mul_cancel_left, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  have h2 : g (mk (w * Circle.exp (-(Real.pi / 2))) x) = -1 := by
    change ((w⁻¹ * (w * Circle.exp (-(Real.pi / 2))) : Circle) : ℂ).im = -1
    rw [inv_mul_cancel_left, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      Real.sin_pi_div_two]
  have hsub := h.intermediate_value (hmem _ (by rw [h2]; norm_num)) (hmem _ (by rw [h1]; norm_num))
    hg.continuousOn
  rw [h1, h2] at hsub
  obtain ⟨p, hp, hp0⟩ := hsub (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
  apply hp
  rw [range_slice, range_slice]
  rcases eq_one_or_eq_neg_one_of_im_eq_zero hp0 with h3 | h3
  · left
    change angle p = w
    rw [← mul_one w, ← h3, mul_inv_cancel_left]
  · right
    change angle p = -w
    rw [← mul_neg_one w, ← h3, mul_inv_cancel_left]

end CircleProd

/-! ### The thickened torus -/

/-- The thickened torus `T² × [0, 1]`: the product of the circle and the closed annulus
`S¹ × [0, 1]`. -/
abbrev TorusIcc : Type := CircleProd Surface.CutExamples.Annulus

namespace TorusIcc

open Surface.CutExamples

/-- The coordinates of the thickened torus: a point of the torus and a level in `[0, 1]`. -/
def toProd : TorusIcc ≃ₜ (Circle × Circle) × Icc (0 : ℝ) 1 :=
  (CircleProd.toProd.trans ((Homeomorph.refl Circle).prodCongr
    (ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _).symm)).trans
      (Homeomorph.prodAssoc Circle Circle (Icc (0 : ℝ) 1)).symm

/-- The level of a point of the thickened torus. -/
def level (p : TorusIcc) : Icc (0 : ℝ) 1 := (toProd p).2

theorem continuous_level : Continuous level := continuous_snd.comp toProd.continuous

/-- The boundary of the thickened torus consists of the points at the levels `0` and `1`. -/
theorem boundary_eq : (𝓡∂ 3).boundary TorusIcc = {p | level p = ⊥ ∨ level p = ⊤} := by
  have h := EuclideanProdOverHalfSpace.boundary_eq annulusCoords annulusCoords_inr
    (Circle × Icc (0 : ℝ) 1)
  rw [boundary_product] at h
  rw [CircleProd.boundary_eq, h]
  ext p
  constructor
  · rintro ⟨q, hq, hqp⟩
    have h2 : q.2 = level p := congrArg (fun a => ((ModelChange.homeomorph _
      (Circle × Icc (0 : ℝ) 1) _).symm a).2) hqp
    have h3 : q.2 = ⊥ ∨ q.2 = ⊤ := hq.2
    rw [h2] at h3
    exact h3
  · intro hp
    exact ⟨(ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _).symm (CircleProd.fibre p),
      ⟨mem_univ _, hp⟩, rfl⟩

/-- The torus at the level `c`. -/
def torus (c : Icc (0 : ℝ) 1) : C(Circle × Circle, TorusIcc) :=
  ⟨fun q => toProd.symm (q, c), toProd.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

@[simp] theorem level_torus (c : Icc (0 : ℝ) 1) (q : Circle × Circle) : level (torus c q) = c := by
  simp [level, torus]

theorem range_torus (c : Icc (0 : ℝ) 1) : range (torus c) = {p | level p = c} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact level_torus c q
  · intro hp
    refine ⟨(toProd p).1, ?_⟩
    change toProd.symm ((toProd p).1, c) = p
    rw [← show level p = c from hp]
    exact toProd.symm_apply_apply p

/-- The torus at a level is a closed embedding of `S¹ × S¹`. -/
theorem isClosedEmbedding_torus (c : Icc (0 : ℝ) 1) : IsClosedEmbedding (torus c) := by
  refine (torus c).continuous.isClosedEmbedding fun q q' h => ?_
  have h' : (q, c) = (q', c) := toProd.symm.injective h
  exact congrArg Prod.fst h'

/-- The connected component of a boundary point in the boundary is the torus at its level. -/
theorem connectedComponentIn_boundary {p : TorusIcc} (hp : p ∈ (𝓡∂ 3).boundary TorusIcc) :
    connectedComponentIn ((𝓡∂ 3).boundary TorusIcc) p = range (torus (level p)) := by
  have hsub : range (torus (level p)) ⊆ (𝓡∂ 3).boundary TorusIcc := by
    rw [range_torus, boundary_eq]
    intro q hq
    rw [boundary_eq] at hp
    exact hp.imp (fun h => (show level q = level p from hq).trans h)
      fun h => (show level q = level p from hq).trans h
  have hmem : p ∈ range (torus (level p)) := by
    rw [range_torus]
    rfl
  refine Subset.antisymm ?_ ((isPreconnected_range
    (torus (level p)).continuous).subset_connectedComponentIn hmem hsub)
  intro q hq
  rw [range_torus]
  have hmaps : MapsTo level (connectedComponentIn ((𝓡∂ 3).boundary TorusIcc) p)
      ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) := by
    intro x hx
    have hx' := connectedComponentIn_subset _ _ hx
    rw [boundary_eq] at hx'
    exact hx'
  exact isPreconnected_connectedComponentIn.constant_of_mapsTo (Set.toFinite _).isDiscrete
    continuous_level.continuousOn hmaps hq (mem_connectedComponentIn hp)

/-- Each connected component of the boundary of the thickened torus is a torus. -/
theorem nonempty_homeomorph_connectedComponentIn_boundary {p : TorusIcc}
    (hp : p ∈ (𝓡∂ 3).boundary TorusIcc) :
    Nonempty (connectedComponentIn ((𝓡∂ 3).boundary TorusIcc) p ≃ₜ Circle × Circle) := by
  rw [connectedComponentIn_boundary hp]
  exact ⟨(isClosedEmbedding_torus (level p)).isEmbedding.toHomeomorph.symm⟩

/-- The boundary of the thickened torus is not connected: it has points at both levels. -/
theorem not_isPreconnected_boundary : ¬ IsPreconnected ((𝓡∂ 3).boundary TorusIcc) := by
  intro h
  have hmaps : MapsTo level ((𝓡∂ 3).boundary TorusIcc) ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) := by
    intro x hx
    rw [boundary_eq] at hx
    exact hx
  have h0 : torus ⊥ (1, 1) ∈ (𝓡∂ 3).boundary TorusIcc := by
    rw [boundary_eq]
    exact Or.inl (level_torus _ _)
  have h1 : torus ⊤ (1, 1) ∈ (𝓡∂ 3).boundary TorusIcc := by
    rw [boundary_eq]
    exact Or.inr (level_torus _ _)
  have h2 := h.constant_of_mapsTo (Set.toFinite _).isDiscrete continuous_level.continuousOn
    hmaps h0 h1
  rw [level_torus, level_torus] at h2
  have h3 : (0 : ℝ) = 1 := congrArg Subtype.val h2
  exact zero_ne_one h3

/-! ### The torus at the middle level -/

/-- The middle level `1/2` of the interval `[0, 1]`. -/
def midLevel : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The level `1/2 + arctan t / π`: it is the middle level for `t = 0` and runs once through the
open interval between `0` and `1`. -/
def arcLevel (t : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨1 / 2 + Real.arctan t / Real.pi, by
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have hpi := Real.pi_pos
    have h3 : -(1 / 2 : ℝ) ≤ Real.arctan t / Real.pi := by
      rw [le_div_iff₀ hpi]
      linarith
    have h4 : Real.arctan t / Real.pi ≤ 1 / 2 := by
      rw [div_le_iff₀ hpi]
      linarith
    constructor <;> linarith⟩

theorem continuous_arcLevel : Continuous arcLevel := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.add (Real.continuous_arctan.div_const _)

theorem arcLevel_zero : arcLevel 0 = midLevel := by
  apply Subtype.ext
  simp [arcLevel, midLevel]

theorem arcLevel_injective : Function.Injective arcLevel := by
  intro s t h
  have h' : 1 / 2 + Real.arctan s / Real.pi = 1 / 2 + Real.arctan t / Real.pi :=
    congrArg Subtype.val h
  have h2 : Real.arctan s / Real.pi = Real.arctan t / Real.pi := by linarith
  exact Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 h2)

/-- The levels `arcLevel t` form an open embedding of the real line in `[0, 1]`. -/
theorem isOpenEmbedding_arcLevel : IsOpenEmbedding arcLevel := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_arcLevel arcLevel_injective
    fun U hU => ?_
  have h1 : IsOpenMap Real.arctan :=
    (Real.tanPartialHomeomorph.symm.isOpenEmbedding
      (by simp [Real.tanPartialHomeomorph])).isOpenMap
  have h2 : IsOpenMap fun x : ℝ => x / Real.pi :=
    (Homeomorph.mulRight₀ (Real.pi⁻¹) (inv_ne_zero Real.pi_ne_zero)).isOpenMap
  have h3 : IsOpenMap fun x : ℝ => 1 / 2 + x := (Homeomorph.addLeft (1 / 2 : ℝ)).isOpenMap
  have h4 : IsOpen ((fun t : ℝ => 1 / 2 + Real.arctan t / Real.pi) '' U) :=
    (h3.comp (h2.comp h1)) U hU
  have h5 : arcLevel '' U =
      Subtype.val ⁻¹' ((fun t : ℝ => 1 / 2 + Real.arctan t / Real.pi) '' U) := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, Subtype.ext h⟩
  rw [h5]
  exact h4.preimage continuous_subtype_val

/-- The bicollar `(q, t) ↦ (q, arcLevel t)` of the torus at the middle level. -/
def midCollar : C((Circle × Circle) × ℝ, TorusIcc) :=
  ⟨fun q => toProd.symm (q.1, arcLevel q.2),
    toProd.symm.continuous.comp (continuous_fst.prodMk (continuous_arcLevel.comp continuous_snd))⟩

theorem level_midCollar (q : (Circle × Circle) × ℝ) : level (midCollar q) = arcLevel q.2 := by
  simp [level, midCollar]

theorem midCollar_zero (q : Circle × Circle) : midCollar (q, 0) = torus midLevel q := by
  change toProd.symm (q, arcLevel 0) = toProd.symm (q, midLevel)
  rw [arcLevel_zero]

/-- The bicollar of the torus at the middle level is an open embedding. -/
theorem isOpenEmbedding_midCollar : IsOpenEmbedding midCollar := by
  have h1 : IsOpenEmbedding (Prod.map (id : Circle × Circle → Circle × Circle) arcLevel) :=
    IsOpenEmbedding.id.prodMap isOpenEmbedding_arcLevel
  have h2 : IsOpenEmbedding (toProd.symm ∘ Prod.map (id : Circle × Circle → Circle × Circle)
      arcLevel) := toProd.symm.isOpenEmbedding.comp h1
  exact h2

/-- The bicollar meets the torus at the middle level only at `t = 0`. -/
theorem eq_zero_of_midCollar_mem_range_torus {q : (Circle × Circle) × ℝ}
    (h : midCollar q ∈ range (torus midLevel)) : q.2 = 0 := by
  rw [range_torus] at h
  have h' : arcLevel q.2 = arcLevel 0 := by
    rw [arcLevel_zero, ← level_midCollar]
    exact h
  exact arcLevel_injective h'

/-- The torus at the middle level misses the boundary. -/
theorem torus_midLevel_notMem_boundary (q : Circle × Circle) :
    torus midLevel q ∉ (𝓡∂ 3).boundary TorusIcc := by
  rw [boundary_eq]
  rintro (h | h)
  · rw [level_torus] at h
    have h' : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h
    norm_num at h'
  · rw [level_torus] at h
    have h' : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at h'

/-- The torus at the middle level separates the thickened torus: the level takes the values `0`
and `1` off it, and the value `1/2` only on it. -/
theorem not_isPreconnected_compl_range_torus_midLevel :
    ¬ IsPreconnected (range (torus midLevel))ᶜ := by
  intro h
  have hc : Continuous fun p : TorusIcc => (level p : ℝ) :=
    continuous_subtype_val.comp continuous_level
  have h0 : torus ⊥ (1, 1) ∈ (range (torus midLevel))ᶜ := by
    rw [range_torus]
    intro h'
    have h2 : level (torus ⊥ (1, 1)) = midLevel := h'
    rw [level_torus] at h2
    have h3 : (0 : ℝ) = 1 / 2 := congrArg Subtype.val h2
    norm_num at h3
  have h1 : torus ⊤ (1, 1) ∈ (range (torus midLevel))ᶜ := by
    rw [range_torus]
    intro h'
    have h2 : level (torus ⊤ (1, 1)) = midLevel := h'
    rw [level_torus] at h2
    have h3 : (1 : ℝ) = 1 / 2 := congrArg Subtype.val h2
    norm_num at h3
  have hsub := h.intermediate_value h0 h1 hc.continuousOn
  rw [level_torus, level_torus] at hsub
  obtain ⟨p, hp, hp2⟩ := hsub (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
  apply hp
  rw [range_torus]
  exact Subtype.ext hp2

/-- The orientation of the closed annulus: the counterclockwise orientation of the circle first,
then the increasing direction of the interval. -/
def annulusOrientation : Orientation (𝓡∂ 2) Annulus :=
  EuclideanProdOverHalfSpace.orientation annulusCoords annulusCoords_inr
    (Surface.circleOrientation.prod (Orientation.icc 0 1))

/-- The orientation of the thickened torus given by the counterclockwise orientations of the two
circles and the increasing direction of the interval. -/
def orientation : Orientation (𝓡∂ 3) TorusIcc :=
  CircleProd.orientation annulusOrientation

end TorusIcc

end Manifold3
