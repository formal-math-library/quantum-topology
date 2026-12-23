/-
The closed annulus without two points of one of its boundary circles, and the strip without a
point of its right edge as an open subset of it.
-/
import Canon.Lemmas.Skein.AnnulusCharts
import Canon.Lemmas.Skein.BigonTrianglePair
import Canon.Lemmas.Skein.StatedEmbedding

/-!
# The annulus without two points of a boundary circle

The closed annulus `[0, 1] × Circle` without the two points `(1, 1)` and `(1, -1)` of its boundary
circle `{1} × Circle` is a surface whose boundary has three connected components: the closed
circle `{0} × Circle` and the two open half circles of `{1} × Circle`.

The strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge
(`Skein.BigonTriangle.surface`) is embedded in it by the maps
`(x, y) ↦ (x, exp (i (c + 2 arctan (2 y - 1))))` for `c = 0` and `c = π`: the left edge of the
strip goes to the closed circle without the point of the angle `c + π`, and the two parts of its
right edge go to the two half circles.  The two embeddings differ by the half turn of the
annulus.

## Main definitions and statements

* `Skein.PuncturedAnnulus.surface`, `Skein.PuncturedAnnulus.orientation`: the surface and its
  orientation.
* `Skein.PuncturedAnnulus.mem_boundary_iff`: its boundary points.
* `Skein.PuncturedAnnulus.fst_eq_of_connectedComponentIn_eq`: two boundary points on one
  component of the boundary lie on the same circle and, on the circle `{1} × Circle`, on the same
  half circle; `Skein.PuncturedAnnulus.connectedComponentIn_eq_of_fst_eq_zero`: the circle
  `{0} × Circle` is a boundary component.
* `Skein.PuncturedAnnulus.embed`, `Skein.PuncturedAnnulus.isMarkedEmbedding_embed`: the
  embeddings of the strip without a point.
* `Skein.PuncturedAnnulus.mapEmbedding_pairTangle_zero_eq_pi`: the two embeddings carry two
  parallel arcs of the strip to the same two radial arcs, with the two arcs exchanged.
* `Skein.PuncturedAnnulus.radialPair`, `Skein.PuncturedAnnulus.mk_radialPair`: two radial arcs
  with the same state on the closed circle, and the relation `x = q⁻² x` for their class in the
  stated skein module.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace PuncturedAnnulus

/-- A point of the unit circle with vanishing imaginary part is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_im_eq_zero {w : Circle} (h : (w : ℂ).im = 0) :
    w = 1 ∨ w = -1 := by
  have hn : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
    have := Circle.normSq_coe w
    rwa [Complex.normSq_apply] at this
  rw [h, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with h1 | h1
  · left
    exact Circle.ext (Complex.ext (by simpa using h1) (by simpa using h))
  · right
    exact Circle.ext (Complex.ext (by simpa using h1) (by simpa using h))

/-- The imaginary part of a point of the unit circle vanishes exactly at the points `1` and
`-1`. -/
theorem im_eq_zero_iff (w : Circle) : (w : ℂ).im = 0 ↔ w = 1 ∨ w = -1 := by
  refine ⟨eq_one_or_eq_neg_one_of_im_eq_zero, ?_⟩
  rintro (rfl | rfl) <;> simp

/-- The closed annulus `[0, 1] × Circle` without the two points `(1, 1)` and `(1, -1)` of its
boundary circle `{1} × Circle`, as an open subset of the annulus. -/
def surface : TopologicalSpace.Opens (Icc (0 : ℝ) 1 × Circle) :=
  ⟨{z | (z.1 : ℝ) = 1 → (z.2 : ℂ).im ≠ 0}, by
    have e : {z : Icc (0 : ℝ) 1 × Circle | (z.1 : ℝ) = 1 → (z.2 : ℂ).im ≠ 0} =
        {z | (z.1 : ℝ) = 1 ∧ (z.2 : ℂ).im = 0}ᶜ := by
      ext z
      simp [not_and]
    rw [e]
    have h1 : Continuous fun z : Icc (0 : ℝ) 1 × Circle => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun z : Icc (0 : ℝ) 1 × Circle => (z.2 : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
    exact ((isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)).isOpen_compl⟩

/-- A point of the annulus lies in the surface when it is not one of the points `(1, 1)` and
`(1, -1)`. -/
theorem mem_surface_iff (z : Icc (0 : ℝ) 1 × Circle) :
    z ∈ surface ↔ ((z.1 : ℝ) = 1 → z.2 ≠ 1 ∧ z.2 ≠ -1) := by
  change ((z.1 : ℝ) = 1 → (z.2 : ℂ).im ≠ 0) ↔ _
  rw [Ne, im_eq_zero_iff, not_or]

/-- A point of the annulus lies in the surface when its first coordinate is not `1` or the
imaginary part of its second coordinate does not vanish. -/
theorem mem_surface_iff_im (z : Icc (0 : ℝ) 1 × Circle) :
    z ∈ surface ↔ ((z.1 : ℝ) = 1 → (z.2 : ℂ).im ≠ 0) :=
  Iff.rfl

/-- The orientation of the surface: the restriction of the product of the orientation of the
segment by increasing parameter and of the counterclockwise orientation of the circle. -/
def orientation : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) surface :=
  ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation).restrictOpens surface

/-- A point of the surface lies on its boundary exactly when its first coordinate is `0` or
`1`. -/
theorem mem_boundary_iff (y : surface) :
    y ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary surface ↔
      ((y : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = 0 ∨ ((y : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = 1 := by
  rw [← AnnulusArc.mem_boundary_iff]
  change ((𝓡∂ 1).prod (𝓡 1)).IsBoundaryPoint y ↔
    ((𝓡∂ 1).prod (𝓡 1)).IsBoundaryPoint (y : Icc (0 : ℝ) 1 × Circle)
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
  rfl

/-- **The boundary components.**  Two boundary points of the surface on the same connected
component of the boundary have the same first coordinate, and if they lie on the circle
`{1} × Circle` they lie on the same side of the removed points `(1, 1)` and `(1, -1)`: the
imaginary parts of their second coordinates have the same sign. -/
theorem fst_eq_of_connectedComponentIn_eq {x y : surface}
    (hx : x ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary surface)
    (hy : y ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary surface)
    (h : connectedComponentIn (((𝓡∂ 1).prod (𝓡 1)).boundary surface) x =
      connectedComponentIn (((𝓡∂ 1).prod (𝓡 1)).boundary surface) y) :
    ((x : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = ((y : Icc (0 : ℝ) 1 × Circle).1 : ℝ) ∧
      (((x : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = 1 →
        (0 < ((x : Icc (0 : ℝ) 1 × Circle).2 : ℂ).im ↔
          0 < ((y : Icc (0 : ℝ) 1 × Circle).2 : ℂ).im)) := by
  set B := ((𝓡∂ 1).prod (𝓡 1)).boundary surface with hB
  have hxm : x ∈ connectedComponentIn B x := mem_connectedComponentIn hx
  have hym : y ∈ connectedComponentIn B x := by
    rw [h]
    exact mem_connectedComponentIn hy
  have hf : Continuous fun z : surface => ((z : Icc (0 : ℝ) 1 × Circle).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hg : Continuous fun z : surface => ((z : Icc (0 : ℝ) 1 × Circle).2 : ℂ).im :=
    Complex.continuous_im.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have himf := (isPreconnected_connectedComponentIn (F := B) (x := x)).image _ hf.continuousOn
  have himg := (isPreconnected_connectedComponentIn (F := B) (x := x)).image _ hg.continuousOn
  -- the first coordinate is constant on the component
  have hconst : ∀ z ∈ connectedComponentIn B x,
      ((z : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = ((x : Icc (0 : ℝ) 1 × Circle).1 : ℝ) := by
    intro z hz
    by_contra hne
    have hz' := (mem_boundary_iff z).1 (connectedComponentIn_subset _ _ hz)
    have hx' := (mem_boundary_iff x).1 hx
    have hhalf : (1 / 2 : ℝ) ∈ (fun z : surface => ((z : Icc (0 : ℝ) 1 × Circle).1 : ℝ)) ''
        connectedComponentIn B x := by
      rcases hz' with a | a <;> rcases hx' with b | b
      · exact absurd (a.trans b.symm) hne
      · exact himf.Icc_subset ⟨z, hz, a⟩ ⟨x, hxm, b⟩ ⟨by norm_num, by norm_num⟩
      · exact himf.Icc_subset ⟨x, hxm, b⟩ ⟨z, hz, a⟩ ⟨by norm_num, by norm_num⟩
      · exact absurd (a.trans b.symm) hne
    obtain ⟨w, hw, e⟩ := hhalf
    have e' : ((w : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = 1 / 2 := e
    rcases (mem_boundary_iff w).1 (connectedComponentIn_subset _ _ hw) with a | a <;>
      rw [a] at e' <;> norm_num at e'
  refine ⟨(hconst y hym).symm, fun hx1 => ?_⟩
  have hno : ∀ a b : surface, a ∈ connectedComponentIn B x → b ∈ connectedComponentIn B x →
      0 < ((a : Icc (0 : ℝ) 1 × Circle).2 : ℂ).im →
        0 < ((b : Icc (0 : ℝ) 1 × Circle).2 : ℂ).im := by
    intro a b ha hb hpos
    by_contra hneg
    obtain ⟨w, hw, e⟩ := himg.Icc_subset ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      (⟨not_lt.1 hneg, hpos.le⟩ : (0 : ℝ) ∈ Icc _ _)
    exact w.2 ((hconst w hw).trans hx1) e
  exact ⟨hno x y hxm hym, hno y x hym hxm⟩

/-- **The closed boundary component.**  Two points of the surface on the circle `{0} × Circle`
lie on the same connected component of its boundary: the whole circle is a boundary
component. -/
theorem connectedComponentIn_eq_of_fst_eq_zero {x y : surface}
    (hx : ((x : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = 0)
    (hy : ((y : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = 0) :
    connectedComponentIn (((𝓡∂ 1).prod (𝓡 1)).boundary surface) x =
      connectedComponentIn (((𝓡∂ 1).prod (𝓡 1)).boundary surface) y := by
  let g : ℝ → surface := fun t =>
    ⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, Circle.exp t), fun h => absurd h zero_ne_one⟩
  have hg : Continuous g :=
    Continuous.subtype_mk (continuous_const.prodMk Circle.exp.continuous) _
  have hpre : IsPreconnected (range g) := isPreconnected_range hg
  have hmem : ∀ z : surface, ((z : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = 0 → z ∈ range g := by
    intro z hz
    refine ⟨Complex.arg ((z : Icc (0 : ℝ) 1 × Circle).2 : ℂ), Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact Subtype.ext hz.symm
    · exact Circle.exp_arg _
  have hsub : range g ⊆ ((𝓡∂ 1).prod (𝓡 1)).boundary surface := by
    rintro _ ⟨t, rfl⟩
    exact (mem_boundary_iff _).2 (Or.inl rfl)
  exact connectedComponentIn_eq (hpre.subset_connectedComponentIn (hmem x hx) hsub (hmem y hy))

/-! ### The strip in the annulus -/

/-- The angle `c + 2 arctan (2 y - 1)`: an increasing function of `y` with values in the open
interval of length `2 π` around `c`, with the value `c` at `y = 1 / 2`. -/
def angle (c y : ℝ) : ℝ :=
  c + 2 * Real.arctan (2 * y - 1)

/-- The angle at `y = 0` is `c - π / 2`. -/
theorem angle_zero (c : ℝ) : angle c 0 = c - Real.pi / 2 := by
  have h : (2 * (0 : ℝ) - 1) = -1 := by norm_num
  rw [angle, h, Real.arctan_neg, Real.arctan_one]
  ring

/-- The angle at `y = 1` is `c + π / 2`. -/
theorem angle_one (c : ℝ) : angle c 1 = c + Real.pi / 2 := by
  have h : (2 * (1 : ℝ) - 1) = 1 := by norm_num
  rw [angle, h, Real.arctan_one]
  ring

/-- The angles lie in the open interval of length `2 π` around `c`. -/
theorem angle_mem_Ioo (c y : ℝ) : angle c y ∈ Ioo (c - Real.pi) (c + Real.pi) := by
  have h1 := Real.neg_pi_div_two_lt_arctan (2 * y - 1)
  have h2 := Real.arctan_lt_pi_div_two (2 * y - 1)
  constructor <;> simp only [angle] <;> linarith

/-- The angle is an increasing function of `y`. -/
theorem strictMono_angle (c : ℝ) : StrictMono (angle c) := by
  intro y y' h
  have := Real.arctan_strictMono (by linarith : 2 * y - 1 < 2 * y' - 1)
  simp only [angle]
  linarith

/-- The angle is a smooth function of `y`. -/
theorem contDiff_angle (c : ℝ) : ContDiff ℝ ∞ (angle c) :=
  contDiff_const.add (contDiff_const.mul
    (Real.contDiff_arctan.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The derivative of the angle. -/
theorem hasDerivAt_angle (c y : ℝ) :
    HasDerivAt (angle c) (2 * (1 / (1 + (2 * y - 1) ^ 2) * 2)) y := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 y := by
    simpa using ((hasDerivAt_id y).const_mul 2).sub_const 1
  exact ((h1.arctan).const_mul 2).const_add c

/-- The sine of the angle, when `sin c = 0`. -/
theorem sin_angle {c : ℝ} (hc : Real.sin c = 0) (y : ℝ) :
    Real.sin (angle c y) = Real.cos c * (2 * (2 * y - 1) / (1 + (2 * y - 1) ^ 2)) := by
  have hpos : 0 < 1 + (2 * y - 1) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + (2 * y - 1) ^ 2) * Real.sqrt (1 + (2 * y - 1) ^ 2) =
      1 + (2 * y - 1) ^ 2 := Real.mul_self_sqrt hpos.le
  have hne : Real.sqrt (1 + (2 * y - 1) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have e : 2 * ((2 * y - 1) / Real.sqrt (1 + (2 * y - 1) ^ 2)) *
      (1 / Real.sqrt (1 + (2 * y - 1) ^ 2)) =
        2 * (2 * y - 1) / (Real.sqrt (1 + (2 * y - 1) ^ 2) * Real.sqrt (1 + (2 * y - 1) ^ 2)) := by
    field_simp
  rw [angle, Real.sin_add, hc, zero_mul, zero_add, Real.sin_two_mul, Real.sin_arctan,
    Real.cos_arctan, e, hsq]

/-- The cosine of a number whose sine vanishes is not zero. -/
theorem cos_ne_zero_of_sin_eq_zero {c : ℝ} (hc : Real.sin c = 0) : Real.cos c ≠ 0 := by
  intro h
  have := Real.sin_sq_add_cos_sq c
  rw [hc, h] at this
  norm_num at this

/-- The map `(x, y) ↦ (x, exp (i (c + 2 arctan (2 y - 1))))` from the strip `[0, 1] × ℝ` to the
annulus `[0, 1] × Circle`: it wraps the line once around the circle, leaving out the point of
the angle `c + π`, and sends the level `1 / 2` to the point of the angle `c`. -/
def turn (c : ℝ) : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × Circle :=
  Prod.map id fun y => Circle.exp (angle c y)

/-- The first coordinate of the image of a point of the strip. -/
theorem turn_fst (c : ℝ) (z : Icc (0 : ℝ) 1 × ℝ) : (turn c z).1 = z.1 :=
  rfl

/-- The second coordinate of the image of a point of the strip. -/
theorem turn_snd (c : ℝ) (z : Icc (0 : ℝ) 1 × ℝ) : (turn c z).2 = Circle.exp (angle c z.2) :=
  rfl

/-- The imaginary part of the second coordinate of the image of a point of the strip, when
`sin c = 0`. -/
theorem im_turn_snd {c : ℝ} (hc : Real.sin c = 0) (z : Icc (0 : ℝ) 1 × ℝ) :
    ((turn c z).2 : ℂ).im = Real.cos c * (2 * (2 * z.2 - 1) / (1 + (2 * z.2 - 1) ^ 2)) := by
  rw [turn_snd, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_angle hc]

/-- The map of the strip to the annulus is injective. -/
theorem injective_turn (c : ℝ) : Function.Injective (turn c) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h1 : x = x' := congrArg Prod.fst h
  have h2 : Circle.exp (angle c y) = Circle.exp (angle c y') := congrArg Prod.snd h
  have hy := angle_mem_Ioo c y
  have hy' := angle_mem_Ioo c y'
  have hinj := Circle.exp_injOn_Icc (a := min (angle c y) (angle c y'))
    (b := max (angle c y) (angle c y')) (by
      rcases le_total (angle c y) (angle c y') with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        linarith [hy.1, hy'.2]
      · rw [min_eq_right hle, max_eq_left hle]
        linarith [hy'.1, hy.2])
  have h3 : angle c y = angle c y' :=
    hinj ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ h2
  rw [h1, (strictMono_angle c).injective h3]

/-- The map of the strip to the annulus is smooth. -/
theorem contMDiff_turn (c : ℝ) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 1)) ∞ (turn c) :=
  contMDiff_id.prodMap (contMDiff_circleExp.comp (contDiff_angle c).contMDiff)

/-- The map of the strip to the annulus preserves orientation. -/
theorem preserves_turn (c : ℝ) :
    Bigon.orientation.Preserves
      ((Manifold.Orientation.icc 0 1).prod Surface.circleOrientation) (turn c) := by
  intro z
  have hexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  have hang : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (angle c) := (contDiff_angle c).contMDiff
  have hpos : (0 : ℝ) < 2 * (1 / (1 + (2 * z.2 - 1) ^ 2) * 2) := by positivity
  have h1 : Manifold3.realLine.PreservesAt Manifold3.realLine (angle c) z.2 :=
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hasDerivAt_angle c z.2) hpos _
  have h2 : Manifold3.realLine.PreservesAt Surface.circleOrientation
      (Circle.exp ∘ angle c) z.2 :=
    Manifold.Orientation.PreservesAt.comp (Surface.preserves_circleExp _) h1
      ((hexp.mdifferentiable (by simp)) _) ((hang.mdifferentiable (by simp)) _)
  exact Manifold.Orientation.PreservesAt.prodMap
    ((Manifold.Orientation.icc 0 1).preservesAt_id _) h2 mdifferentiableAt_id
    (((hexp.comp hang).mdifferentiable (by simp)) _)

/-- The image of a point of the strip other than `(1, 1/2)` lies in the surface, when
`sin c = 0`. -/
theorem turn_mem_surface {c : ℝ} (hc : Real.sin c = 0) {z : Icc (0 : ℝ) 1 × ℝ}
    (hz : z ∈ BigonTriangle.surface) : turn c z ∈ surface := by
  intro h1
  rw [im_turn_snd hc]
  have hz' : z.2 ≠ 1 / 2 := (BigonTriangle.mem_surface_iff z).1 hz h1
  have hpos : 0 < 1 + (2 * z.2 - 1) ^ 2 := by positivity
  have hne : 2 * z.2 - 1 ≠ 0 := fun h => hz' (by linarith)
  exact mul_ne_zero (cos_ne_zero_of_sin_eq_zero hc)
    (div_ne_zero (mul_ne_zero two_ne_zero hne) hpos.ne')

/-- The identity of the annulus as a map to the surface.  The two points `(1, 1)` and `(1, -1)`,
which have no image, are sent to the point `(0, 1)`. -/
def toSurface (z : Icc (0 : ℝ) 1 × Circle) : surface :=
  open Classical in
  if h : z ∈ surface then ⟨z, h⟩
  else ⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, 1), fun h => absurd h zero_ne_one⟩

/-- On the surface the map `toSurface` is the identity. -/
theorem coe_toSurface {z : Icc (0 : ℝ) 1 × Circle} (h : z ∈ surface) :
    (toSurface z : Icc (0 : ℝ) 1 × Circle) = z := by
  simp [toSurface, h]

/-- The map `(x, y) ↦ (x, exp (i (c + 2 arctan (2 y - 1))))` from the strip without the point
`(1, 1/2)` to the annulus without the points `(1, 1)` and `(1, -1)`; it is used for `sin c = 0`,
when the point of the angle `c` is one of the removed points. -/
def embed (c : ℝ) (z : BigonTriangle.surface) : surface :=
  toSurface (turn c z)

/-- The image of a point of the strip, as a point of the annulus. -/
theorem coe_embed {c : ℝ} (hc : Real.sin c = 0) (z : BigonTriangle.surface) :
    (embed c z : Icc (0 : ℝ) 1 × Circle) = turn c z :=
  coe_toSurface (turn_mem_surface hc z.2)

/-- **The strip in the annulus.**  For `sin c = 0` the map
`(x, y) ↦ (x, exp (i (c + 2 arctan (2 y - 1))))` is an embedding of marked surfaces of the strip
without the point `(1, 1/2)` into the annulus without the points `(1, 1)` and `(1, -1)`, each
with its whole boundary marked: the left edge of the strip goes into the closed circle
`{0} × Circle` and the two parts of its right edge go into the two half circles of
`{1} × Circle`. -/
theorem isMarkedEmbedding_embed {c : ℝ} (hc : Real.sin c = 0) :
    IsMarkedEmbedding BigonTriangle.orientation orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary BigonTriangle.surface)
      (((𝓡∂ 1).prod (𝓡 1)).boundary surface) (embed c) := by
  have hval : (fun z : BigonTriangle.surface => (embed c z : Icc (0 : ℝ) 1 × Circle)) =
      turn c ∘ (Subtype.val : BigonTriangle.surface → Icc (0 : ℝ) 1 × ℝ) :=
    funext fun z => coe_embed hc z
  have hsm : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 1)) ∞ (embed c) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    change ContMDiff _ _ _ fun z : BigonTriangle.surface => (embed c z : Icc (0 : ℝ) 1 × Circle)
    rw [hval]
    exact (contMDiff_turn c).comp contMDiff_subtype_val
  have hbd : ∀ x : BigonTriangle.surface,
      x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary BigonTriangle.surface →
        embed c x ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary surface := by
    intro x hx
    rw [mem_boundary_iff, coe_embed hc, turn_fst]
    exact (BigonTriangle.mem_boundary_iff x).1 hx
  refine ⟨hsm, ?_, ?_, hbd, hbd, ?_⟩
  · intro x y h
    have h' : turn c x = turn c y := by
      rw [← coe_embed hc x, ← coe_embed hc y, h]
    exact Subtype.ext (injective_turn c h')
  · intro x
    refine preservesAt_restrictOpens_of_comp (hsm.mdifferentiableAt (by simp)) ?_
    rw [hval]
    exact Manifold.Orientation.PreservesAt.comp (preserves_turn c _)
      (Manifold.Orientation.restrictOpens_preserves _ _ x)
      (((contMDiff_turn c).mdifferentiable (by simp)) _)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · intro x hx y hy h
    obtain ⟨h1, h2⟩ := fst_eq_of_connectedComponentIn_eq (hbd x hx) (hbd y hy) h
    rw [coe_embed hc, coe_embed hc, turn_fst, turn_fst] at h1
    rw [coe_embed hc, coe_embed hc, turn_fst, im_turn_snd hc, im_turn_snd hc] at h2
    refine (BigonTriangle.connectedComponentIn_eq_iff hx hy).2 ⟨h1, fun hx1 => ?_⟩
    have hxs := (BigonTriangle.mem_surface_iff _).1 x.2 hx1
    have hys := (BigonTriangle.mem_surface_iff _).1 y.2 (h1 ▸ hx1)
    have key : ∀ t : ℝ, (0 < Real.cos c * (2 * (2 * t - 1) / (1 + (2 * t - 1) ^ 2)) ↔
        0 < Real.cos c * (2 * t - 1)) := by
      intro t
      have hpos : 0 < 1 + (2 * t - 1) ^ 2 := by positivity
      have e : Real.cos c * (2 * (2 * t - 1) / (1 + (2 * t - 1) ^ 2)) =
          Real.cos c * (2 * t - 1) * (2 / (1 + (2 * t - 1) ^ 2)) := by
        field_simp
      rw [e]
      exact mul_pos_iff_of_pos_right (by positivity)
    have h3 := h2 hx1
    rw [key, key] at h3
    rcases lt_or_gt_of_ne (cos_ne_zero_of_sin_eq_zero hc) with hneg | hpos
    · -- `cos c < 0`
      have e : ∀ t : ℝ, t ≠ 1 / 2 → (0 < Real.cos c * (2 * t - 1) ↔ ¬ 1 / 2 < t) := by
        intro t ht
        constructor
        · intro h4 h5
          nlinarith
        · intro h4
          have : t < 1 / 2 := lt_of_le_of_ne (not_lt.1 h4) ht
          nlinarith
      rw [e _ hxs, e _ hys] at h3
      exact not_iff_not.1 h3
    · have e : ∀ t : ℝ, (0 < Real.cos c * (2 * t - 1) ↔ 1 / 2 < t) := by
        intro t
        constructor
        · intro h4
          by_contra h5
          nlinarith
        · intro h4
          nlinarith
      rwa [e, e] at h3

/-! ### Two radial arcs -/

section Images

variable {L : Type*} {c : ℝ}

/-- The points of the image of two parallel arcs of the strip: those over the two radial
segments of the angles `c - π / 2` and `c + π / 2` whose height differs by at most `1 / 4` from
the height of the arc, which goes linearly in the first coordinate from the height on the circle
`{0} × Circle` to the height on the circle `{1} × Circle`. -/
theorem mem_mapEmbedding_pairTangle_bands (hc : Real.sin c = 0) (σ : Fin 2 → Bool → L)
    {hl : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hr : Fin 2 → ℝ)
    (q : surface × ℝ) :
    q ∈ ((BigonTriangle.pairTangle hl hL hr σ).mapEmbedding (isMarkedEmbedding_embed hc)).1.1 ↔
      ∃ j, (q.1 : Icc (0 : ℝ) 1 × Circle).2 = Circle.exp (angle c ((![0, 1] : Fin 2 → ℝ) j)) ∧
        |q.2 - (hl j + (hr j - hl j) * ((q.1 : Icc (0 : ℝ) 1 × Circle).1 : ℝ))| ≤ 1 / 4 := by
  rw [StatedTangle.mapEmbedding_fst]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, h1, h2⟩ := (BigonTriangle.mem_pairTangle_bands σ hL hr p).1 hp
    refine ⟨j, ?_, ?_⟩
    · change (embed c p.1 : Icc (0 : ℝ) 1 × Circle).2 = _
      rw [coe_embed hc, turn_snd, h1]
    · change |p.2 - (hl j + (hr j - hl j) * ((embed c p.1 : Icc (0 : ℝ) 1 × Circle).1 : ℝ))| ≤ _
      rw [coe_embed hc, turn_fst]
      exact h2
  · rintro ⟨j, h1, h2⟩
    have hmem : ((q.1 : Icc (0 : ℝ) 1 × Circle).1, (![0, 1] : Fin 2 → ℝ) j) ∈
        BigonTriangle.surface := by
      rw [BigonTriangle.mem_surface_iff]
      intro _
      fin_cases j <;> norm_num
    refine ⟨(⟨_, hmem⟩, q.2), (BigonTriangle.mem_pairTangle_bands σ hL hr _).2 ⟨j, rfl, h2⟩, ?_⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    change (embed c ⟨_, hmem⟩ : Icc (0 : ℝ) 1 × Circle) = q.1
    rw [coe_embed hc]
    exact Prod.ext rfl h1.symm

/-- The points of the ends with the label `l` of the image of two parallel arcs of the strip:
the end of an arc on the circle `{0} × Circle` lies around its first height and has its first
label, the end on the circle `{1} × Circle` lies around its second height and has its second
label. -/
theorem mem_mapEmbedding_pairTangle_ends (hc : Real.sin c = 0) (σ : Fin 2 → Bool → L)
    {hl : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hr : Fin 2 → ℝ) (l : L)
    (q : surface × ℝ) :
    q ∈ ((BigonTriangle.pairTangle hl hL hr σ).mapEmbedding (isMarkedEmbedding_embed hc)).1.2 l ↔
      ∃ j, (σ j false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × Circle).2 = Circle.exp (angle c ((![0, 1] : Fin 2 → ℝ) j)) ∧
            |q.2 - hl j| ≤ 1 / 4) ∨
        (σ j true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × Circle).2 = Circle.exp (angle c ((![0, 1] : Fin 2 → ℝ) j)) ∧
            |q.2 - hr j| ≤ 1 / 4) := by
  rw [StatedTangle.mapEmbedding_snd]
  have hfst : ∀ p : BigonTriangle.surface × ℝ,
      ((embed c p.1 : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := by
    intro p
    rw [coe_embed hc, turn_fst]
  have hsnd : ∀ p : BigonTriangle.surface × ℝ, (embed c p.1 : Icc (0 : ℝ) 1 × Circle).2 =
      Circle.exp (angle c (p.1 : Icc (0 : ℝ) 1 × ℝ).2) := by
    intro p
    rw [coe_embed hc, turn_snd]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩⟩ :=
      (BigonTriangle.mem_pairTangle_ends σ hL hr l p).1 hp
    · exact ⟨j, Or.inl ⟨h0, (hfst p).trans h1, (hsnd p).trans (by rw [h2]), h3⟩⟩
    · exact ⟨j, Or.inr ⟨h0, (hfst p).trans h1, (hsnd p).trans (by rw [h2]), h3⟩⟩
  · rintro ⟨j, h⟩
    have hmem : ((q.1 : Icc (0 : ℝ) 1 × Circle).1, (![0, 1] : Fin 2 → ℝ) j) ∈
        BigonTriangle.surface := by
      rw [BigonTriangle.mem_surface_iff]
      intro _
      fin_cases j <;> norm_num
    have hq : ∀ e : (q.1 : Icc (0 : ℝ) 1 × Circle).2 =
        Circle.exp (angle c ((![0, 1] : Fin 2 → ℝ) j)),
        Prod.map (embed c) (id : ℝ → ℝ) ((⟨_, hmem⟩ : BigonTriangle.surface), q.2) = q := by
      intro e
      refine Prod.ext (Subtype.ext ?_) rfl
      change (embed c ⟨_, hmem⟩ : Icc (0 : ℝ) 1 × Circle) = q.1
      rw [coe_embed hc]
      exact Prod.ext rfl e.symm
    rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · exact ⟨(⟨_, hmem⟩, q.2), (BigonTriangle.mem_pairTangle_ends σ hL hr l _).2
        ⟨j, Or.inl ⟨h0, h1, rfl, h3⟩⟩, hq h2⟩
    · exact ⟨(⟨_, hmem⟩, q.2), (BigonTriangle.mem_pairTangle_ends σ hL hr l _).2
        ⟨j, Or.inr ⟨h0, h1, rfl, h3⟩⟩, hq h2⟩

/-- The half turn exchanges the two radial segments: the level `0` for `c = π` is the level `1`
for `c = 0`, and the level `1` for `c = π` is the level `0` for `c = 0`. -/
theorem exp_angle_pi_rev (j : Fin 2) :
    Circle.exp (angle Real.pi ((![0, 1] : Fin 2 → ℝ) (Fin.rev j))) =
      Circle.exp (angle 0 ((![0, 1] : Fin 2 → ℝ) j)) := by
  fin_cases j
  · have e : angle Real.pi ((![0, 1] : Fin 2 → ℝ) (Fin.rev (0 : Fin 2))) =
        angle 0 ((![0, 1] : Fin 2 → ℝ) 0) + 2 * Real.pi := by
      change angle Real.pi 1 = angle 0 0 + 2 * Real.pi
      rw [angle_one, angle_zero]
      ring
    change Circle.exp (angle Real.pi ((![0, 1] : Fin 2 → ℝ) (Fin.rev (0 : Fin 2)))) =
      Circle.exp (angle 0 ((![0, 1] : Fin 2 → ℝ) 0))
    rw [e, Circle.exp_add_two_pi]
  · have e : angle Real.pi ((![0, 1] : Fin 2 → ℝ) (Fin.rev (1 : Fin 2))) =
        angle 0 ((![0, 1] : Fin 2 → ℝ) 1) := by
      change angle Real.pi 0 = angle 0 1
      rw [angle_one, angle_zero]
      ring
    change Circle.exp (angle Real.pi ((![0, 1] : Fin 2 → ℝ) (Fin.rev (1 : Fin 2)))) =
      Circle.exp (angle 0 ((![0, 1] : Fin 2 → ℝ) 1))
    rw [e]

/-- **The two embeddings differ by the half turn.**  The image of two parallel arcs of the strip
under the embedding for `c = 0` is the image under the embedding for `c = π` of the two parallel
arcs with the two levels exchanged, each arc keeping its heights and its labels. -/
theorem mapEmbedding_pairTangle_zero_eq_pi {hl hl' : Fin 2 → ℝ}
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hL' : ∀ i j, i ≠ j → 1 ≤ |hl' i - hl' j|)
    (hr hr' : Fin 2 → ℝ) (σ σ' : Fin 2 → Bool → L) (e1 : ∀ j, hl' j = hl (Fin.rev j))
    (e2 : ∀ j, hr' j = hr (Fin.rev j)) (e3 : ∀ j, σ' j = σ (Fin.rev j)) :
    (BigonTriangle.pairTangle hl hL hr σ).mapEmbedding
        (isMarkedEmbedding_embed Real.sin_zero) =
      (BigonTriangle.pairTangle hl' hL' hr' σ').mapEmbedding
        (isMarkedEmbedding_embed Real.sin_pi) := by
  have e1' : ∀ j, hl j = hl' (Fin.rev j) := fun j => by rw [e1, Fin.rev_rev]
  have e2' : ∀ j, hr j = hr' (Fin.rev j) := fun j => by rw [e2, Fin.rev_rev]
  have e3' : ∀ j, σ j = σ' (Fin.rev j) := fun j => by rw [e3, Fin.rev_rev]
  have ex : ∀ j : Fin 2, Circle.exp (angle 0 ((![0, 1] : Fin 2 → ℝ) (Fin.rev j))) =
      Circle.exp (angle Real.pi ((![0, 1] : Fin 2 → ℝ) j)) := fun j => by
    rw [← exp_angle_pi_rev, Fin.rev_rev]
  refine Subtype.ext (Prod.ext (Set.ext fun q => ?_) (funext fun l => Set.ext fun q => ?_))
  · rw [mem_mapEmbedding_pairTangle_bands Real.sin_zero,
      mem_mapEmbedding_pairTangle_bands Real.sin_pi]
    constructor
    · rintro ⟨j, h1, h2⟩
      exact ⟨Fin.rev j, h1.trans (exp_angle_pi_rev j).symm, by rw [← e1', ← e2']; exact h2⟩
    · rintro ⟨j, h1, h2⟩
      exact ⟨Fin.rev j, h1.trans (ex j).symm, by rw [← e1, ← e2]; exact h2⟩
  · rw [mem_mapEmbedding_pairTangle_ends Real.sin_zero,
      mem_mapEmbedding_pairTangle_ends Real.sin_pi]
    constructor
    · rintro ⟨j, ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩⟩
      · exact ⟨Fin.rev j, Or.inl ⟨by rw [← e3']; exact h0, h1,
          h2.trans (exp_angle_pi_rev j).symm, by rw [← e1']; exact h3⟩⟩
      · exact ⟨Fin.rev j, Or.inr ⟨by rw [← e3']; exact h0, h1,
          h2.trans (exp_angle_pi_rev j).symm, by rw [← e2']; exact h3⟩⟩
    · rintro ⟨j, ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩⟩
      · exact ⟨Fin.rev j, Or.inl ⟨by rw [← e3]; exact h0, h1, h2.trans (ex j).symm,
          by rw [← e1]; exact h3⟩⟩
      · exact ⟨Fin.rev j, Or.inr ⟨by rw [← e3]; exact h0, h1, h2.trans (ex j).symm,
          by rw [← e2]; exact h3⟩⟩

end Images

/-- Two radial arcs of the annulus without the points `(1, 1)` and `(1, -1)`, with the same
state `s` on the closed circle `{0} × Circle`: the arc over the radial segment of the angle
`-π / 2` goes from the height `1` on the circle `{0} × Circle` to the height `a 0` on the circle
`{1} × Circle`, where it has the state `μ₀`; the arc over the radial segment of the angle
`π / 2` goes from the height `0` to the height `a 1`, where it has the state `μ₁`. -/
def radialPair (s μ₀ μ₁ : ℤˣ) (a : Fin 2 → ℝ) :
    StatedTangle ((𝓡∂ 1).prod (𝓡 1)) (((𝓡∂ 1).prod (𝓡 1)).boundary surface) ℤˣ :=
  (BigonTriangle.pairTangle ![1, 0] Bigon.separated_twist₂ a
    (Bigon.endLabels ![s, s] ![μ₀, μ₁])).mapEmbedding (isMarkedEmbedding_embed Real.sin_zero)

/-- The angles of the two radial segments for `c = 0` are `-π / 2` and `π / 2`. -/
theorem angle_zero_levels (j : Fin 2) :
    angle 0 ((![0, 1] : Fin 2 → ℝ) j) = (![-(Real.pi / 2), Real.pi / 2] : Fin 2 → ℝ) j := by
  fin_cases j
  · change angle 0 0 = -(Real.pi / 2)
    rw [angle_zero]
    ring
  · change angle 0 1 = Real.pi / 2
    rw [angle_one]
    ring

/-- The points of the two radial arcs: those over the radial segments of the angles `-π / 2` and
`π / 2` whose height differs by at most `1 / 4` from the height of the arc, which goes linearly
in the first coordinate from `1`, respectively `0`, to `a 0`, respectively `a 1`. -/
theorem mem_radialPair_bands (s μ₀ μ₁ : ℤˣ) (a : Fin 2 → ℝ) (q : surface × ℝ) :
    q ∈ (radialPair s μ₀ μ₁ a).1.1 ↔
      ∃ j, (q.1 : Icc (0 : ℝ) 1 × Circle).2 =
          Circle.exp ((![-(Real.pi / 2), Real.pi / 2] : Fin 2 → ℝ) j) ∧
        |q.2 - ((![1, 0] : Fin 2 → ℝ) j + (a j - (![1, 0] : Fin 2 → ℝ) j) *
          ((q.1 : Icc (0 : ℝ) 1 × Circle).1 : ℝ))| ≤ 1 / 4 := by
  rw [radialPair, mem_mapEmbedding_pairTangle_bands Real.sin_zero]
  simp only [angle_zero_levels]

/-- The points of the ends with the label `l` of the two radial arcs: the ends on the circle
`{0} × Circle`, around the heights `1` and `0`, have the label `s`, and the ends on the circle
`{1} × Circle`, around the heights `a 0` and `a 1`, have the labels `μ₀` and `μ₁`. -/
theorem mem_radialPair_ends (s μ₀ μ₁ : ℤˣ) (a : Fin 2 → ℝ) (l : ℤˣ) (q : surface × ℝ) :
    q ∈ (radialPair s μ₀ μ₁ a).1.2 l ↔
      ∃ j, (s = l ∧ ((q.1 : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × Circle).2 =
            Circle.exp ((![-(Real.pi / 2), Real.pi / 2] : Fin 2 → ℝ) j) ∧
          |q.2 - (![1, 0] : Fin 2 → ℝ) j| ≤ 1 / 4) ∨
        ((![μ₀, μ₁] : Fin 2 → ℤˣ) j = l ∧ ((q.1 : Icc (0 : ℝ) 1 × Circle).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × Circle).2 =
            Circle.exp ((![-(Real.pi / 2), Real.pi / 2] : Fin 2 → ℝ) j) ∧
          |q.2 - a j| ≤ 1 / 4) := by
  rw [radialPair, mem_mapEmbedding_pairTangle_ends Real.sin_zero]
  simp only [angle_zero_levels]
  refine exists_congr fun j => ?_
  have h1 : Bigon.endLabels ![s, s] ![μ₀, μ₁] j false = s := by
    fin_cases j <;> rfl
  have h2 : Bigon.endLabels ![s, s] ![μ₀, μ₁] j true = (![μ₀, μ₁] : Fin 2 → ℤˣ) j := rfl
  rw [h1, h2]

/-- **A closed boundary component.**  In the stated skein module of the annulus without two
points of the circle `{1} × Circle`, the class `x` of two radial arcs with the same state on the
closed circle `{0} × Circle` satisfies `x = q⁻² x`, `q = r²`: on the closed circle each of the
two ends comes after the other one, so the heights of the two ends can be exchanged on either
side, each time at the cost of the factor `q⁻¹`, and the two exchanges together give back the
two arcs. -/
theorem mk_radialPair (R : Type*) [CommRing R] (r : Rˣ) (s μ₀ μ₁ : ℤˣ) (a : Fin 2 → ℝ) :
    StatedSkein.mk orientation R r (radialPair s μ₀ μ₁ a) =
      (((r ^ 2)⁻¹ : Rˣ) : R) • (((r ^ 2)⁻¹ : Rˣ) : R) •
        StatedSkein.mk orientation R r (radialPair s μ₀ μ₁ a) := by
  obtain ⟨F0, hF0⟩ := StatedSkein.exists_linearMap_mapEmbedding R r
    (isMarkedEmbedding_embed Real.sin_zero)
  obtain ⟨Fπ, hFπ⟩ := StatedSkein.exists_linearMap_mapEmbedding R r
    (isMarkedEmbedding_embed Real.sin_pi)
  have hlab : ∀ ν₀ ν₁ : ℤˣ, ∀ j, Bigon.endLabels ![s, s] ![ν₁, ν₀] j =
      Bigon.endLabels ![s, s] ![ν₀, ν₁] (Fin.rev j) := by
    intro ν₀ ν₁ j
    funext b
    fin_cases j <;> cases b <;> rfl
  have hrev : ∀ j : Fin 2, (![0, 1] : Fin 2 → ℝ) j = (![1, 0] : Fin 2 → ℝ) (Fin.rev j) := by
    intro j
    fin_cases j <;> rfl
  have hrev' : ∀ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j = (![0, 1] : Fin 2 → ℝ) (Fin.rev j) := by
    intro j
    fin_cases j <;> rfl
  -- the two arcs, seen through the embedding for `c = π`
  have h1 : radialPair s μ₀ μ₁ a =
      (BigonTriangle.pairTangle ![0, 1] Bigon.separated_flat₂ (a ∘ Fin.rev)
        (Bigon.endLabels ![s, s] ![μ₁, μ₀])).mapEmbedding (isMarkedEmbedding_embed Real.sin_pi) :=
    mapEmbedding_pairTangle_zero_eq_pi _ _ _ _ _ _ hrev (fun _ => rfl) (hlab μ₀ μ₁)
  -- the two arcs with the heights exchanged on the closed circle
  have h2 : (BigonTriangle.pairTangle ![0, 1] Bigon.separated_flat₂ (a ∘ Fin.rev)
        (Bigon.endLabels ![s, s] ![μ₀, μ₁])).mapEmbedding (isMarkedEmbedding_embed Real.sin_zero) =
      (BigonTriangle.pairTangle ![1, 0] Bigon.separated_twist₂ a
        (Bigon.endLabels ![s, s] ![μ₁, μ₀])).mapEmbedding (isMarkedEmbedding_embed Real.sin_pi) :=
    mapEmbedding_pairTangle_zero_eq_pi _ _ _ _ _ _ hrev'
      (fun j => by rw [Function.comp_apply, Fin.rev_rev]) (hlab μ₀ μ₁)
  have e1 : StatedSkein.mk orientation R r (radialPair s μ₀ μ₁ a) =
      (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r
        ((BigonTriangle.pairTangle ![1, 0] Bigon.separated_twist₂ a
          (Bigon.endLabels ![s, s] ![μ₁, μ₀])).mapEmbedding
            (isMarkedEmbedding_embed Real.sin_pi)) := by
    rw [h1, ← hFπ, BigonTriangle.mk_pairTangle_flat_same R r s μ₁ μ₀ (a ∘ Fin.rev) a, map_smul,
      hFπ]
  have e2 : StatedSkein.mk orientation R r
        ((BigonTriangle.pairTangle ![1, 0] Bigon.separated_twist₂ a
          (Bigon.endLabels ![s, s] ![μ₁, μ₀])).mapEmbedding
            (isMarkedEmbedding_embed Real.sin_pi)) =
      (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r (radialPair s μ₀ μ₁ a) := by
    rw [← h2, ← hF0, BigonTriangle.mk_pairTangle_flat_same R r s μ₀ μ₁ (a ∘ Fin.rev) a, map_smul,
      hF0]
    rfl
  rw [← e2, ← e1]

end PuncturedAnnulus

end Skein
