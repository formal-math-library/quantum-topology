/-
The fibre surface of the trefoil is essential: 0 is a boundary slope of the trefoil.
-/
import Canon.Lemmas.Knot.TameSurface
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Knot.MilnorFibreType
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TrefoilAngleMap
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Manifold3.AnnulusCollar
import Canon.Lemmas.Manifold3.CircleMapBoundary
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Lemmas.Surface.TorusSubspaceCurve
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Lemmas.Topology.CircleBundleFibre

/-!
# The fibre surface of the trefoil is essential

In the exterior of the zero-framed tube of the trefoil `T(2, 3)` let `S` be the level `-i` of the
angle map (`Knot.TrefoilAngle.angleMap`).  Near the boundary torus it is the set of the points
`(t, r)` with `r ≥ 1` real, so it meets the torus in the parallel, and away from the torus it is
carried by the weighted rotations onto a part of a Milnor fibre, so it is a surface.  It is a
fibre of the exterior over the circle: hence it is two-sided and injective on fundamental groups.
It embeds in a torus, so its contractible curves bound discs and it is incompressible, and it is
boundary-incompressible (`Manifold3.isBoundaryIncompressibleRel_of_circle_map`).

## Main results

* `Knot.TrefoilAngle.isEssentialSurface_fibre`: the surface is essential.
* `Knot.TrefoilAngle.isBoundarySlope_zero_one`: `0` is a boundary slope of the trefoil.
-/

open scoped Manifold ContDiff
open Set Metric Topology Real Knot.TorusKnotTube

noncomputable section

namespace Knot.TrefoilAngle

open Knot.Milnor

variable (h : Int.gcd 2 3 = 1)

/-- The value `-i` of the circle. -/
def base : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩

/-- The exterior of the tube lies in the complement of the zero set. -/
theorem exterior_subset_compl_zeroSet : (trefoilTube h).exterior ⊆ (zeroSet 2 3)ᶜ := by
  rw [← carrier_eq_zeroSet h]
  exact fun x hx => (trefoilTube h).exterior_subset_coe_complement hx

/-- The shift is continuous on the complement. -/
theorem continuous_shift_compl : Continuous fun y : ↥((zeroSet 2 3)ᶜ) => shift h y.1 :=
  continuous_iff_continuousAt.2 fun y => ContinuousAt.comp (g := shift h)
    (f := fun y : ↥((zeroSet 2 3)ᶜ) => y.1) (continuousAt_shift h y.2)
    continuous_subtype_val.continuousAt

/-- The inclusion of the exterior into the complement of the knot. -/
def incl : C(↥(trefoilTube h).exterior, ↥((zeroSet 2 3)ᶜ)) :=
  ⟨fun x => ⟨x.1, exterior_subset_compl_zeroSet h x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The angle map on the exterior. -/
def proj : C(↥(trefoilTube h).exterior, Circle) :=
  ⟨fun x => angleMap h (incl h x), (continuous_angleMap h).comp (incl h).continuous⟩

/-- The surface: the level `-i` of the angle map in the exterior. -/
def fibre : Set ↥(trefoilTube h).exterior := proj h ⁻¹' {base}

/-- The flow moves the point `(t, w)` of the tube to `(t + s, e^{6is} w)`. -/
theorem flow_tube {s t : ℝ} {w : ℂ} {x : ↥((zeroSet 2 3)ᶜ)}
    (hx : trefoilTube h 0 (t, w) = x.1) :
    trefoilTube h 0 (t + s, (Circle.exp (6 * s) : ℂ) * w) = (Milnor.flow 2 3 s x).1 := by
  apply Subtype.ext
  rw [← rotate_tube, hx]
  rfl

/-- A point moved by the flow lies in the image of the discs of radius less than `R` exactly
when the point does. -/
theorem flow_mem_image_iff {R : Set ℂ} (hR : ∀ (z : Circle) (w : ℂ), w ∈ R → (z : ℂ) * w ∈ R)
    (s : ℝ) (x : ↥((zeroSet 2 3)ᶜ)) :
    (Milnor.flow 2 3 s x).1 ∈ trefoilTube h 0 '' (univ ×ˢ R) ↔
      x.1 ∈ trefoilTube h 0 '' (univ ×ˢ R) := by
  have key : ∀ (u : ℝ) (y : ↥((zeroSet 2 3)ᶜ)), y.1 ∈ trefoilTube h 0 '' (univ ×ˢ R) →
      (Milnor.flow 2 3 u y).1 ∈ trefoilTube h 0 '' (univ ×ˢ R) := by
    rintro u y ⟨⟨t, w⟩, ⟨-, hw⟩, hy⟩
    exact ⟨(t + u, (Circle.exp (6 * u) : ℂ) * w), ⟨mem_univ _, hR _ _ hw⟩, flow_tube h hy⟩
  refine ⟨fun hx => ?_, key s x⟩
  have h1 := key (-s) _ hx
  rwa [← Milnor.flow_add, neg_add_cancel, Milnor.flow_zero] at h1

/-- The flow preserves the open tube. -/
theorem flow_mem_exterior {s : ℝ} {x : ↥((zeroSet 2 3)ᶜ)} (hx : x.1 ∈ (trefoilTube h).exterior) :
    (Milnor.flow 2 3 s x).1 ∈ (trefoilTube h).exterior := by
  simp only [Tube.exterior, Tube.openTube, mem_compl_iff, mem_iUnion, Fin.exists_fin_one]
    at hx ⊢
  rwa [flow_mem_image_iff h fun z w hw => by
    rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, ← mem_ball_zero_iff]]

/-- The flow on the exterior. -/
def flowExterior (s : ℝ) (x : ↥(trefoilTube h).exterior) : ↥(trefoilTube h).exterior :=
  ⟨(Milnor.flow 2 3 s (incl h x)).1, flow_mem_exterior h x.2⟩

/-- The flow on the exterior is the flow of the complement. -/
theorem incl_flowExterior (s : ℝ) (x : ↥(trefoilTube h).exterior) :
    incl h (flowExterior h s x) = Milnor.flow 2 3 s (incl h x) := rfl

/-- The angle map of the exterior is equivariant. -/
theorem proj_flowExterior (s : ℝ) (x : ↥(trefoilTube h).exterior) :
    proj h (flowExterior h s x) = Circle.exp (6 * s) * proj h x := by
  change angleMap h (incl h (flowExterior h s x)) = _
  rw [incl_flowExterior, angleMap_flow]
  rfl

/-- The angle map of the exterior is locally trivial. -/
theorem exists_trivialization_proj (θ : Circle) :
    ∃ e : Bundle.Trivialization (proj h ⁻¹' {θ}) (proj h), θ ∈ e.baseSet := by
  refine exists_trivialization_of_equivariant (flowExterior h) ?_ (fun x => Subtype.ext ?_)
    (fun s t x => Subtype.ext ?_) (proj h).continuous (k := 6) (by norm_num)
    (proj_flowExterior h) θ
  · exact (continuous_subtype_val.comp ((continuous_flow 2 3).comp
      (continuous_fst.prodMk ((incl h).continuous.comp continuous_snd)))).subtype_mk _
  · exact (congrArg Subtype.val (Milnor.flow_zero 2 3 (incl h x)) :)
  · exact (congrArg Subtype.val (Milnor.flow_add 2 3 s t (incl h x)) :)

/-- A point of the exterior lies on the surface when the angle map takes the value `-i` there. -/
theorem mem_fibre_iff {x : ↥(trefoilTube h).exterior} :
    x ∈ fibre h ↔ angleMap h (incl h x) = base := Iff.rfl

/-- The inclusion of the exterior into the complement is an embedding. -/
theorem isEmbedding_incl : IsEmbedding (incl h) :=
  IsEmbedding.inclusion (exterior_subset_compl_zeroSet h)

/-- The flow by a continuous function of the point is continuous. -/
theorem continuous_flow_self {f : ↥((zeroSet 2 3)ᶜ) → ℝ} (hf : Continuous f) :
    Continuous fun y => Milnor.flow 2 3 (f y) y :=
  (continuous_flow 2 3).comp (hf.prodMk continuous_id)

/-- The rotation that undoes the shift: it carries the levels of the angle map to those of the
Milnor map. -/
def straighten : ↥((zeroSet 2 3)ᶜ) ≃ₜ ↥((zeroSet 2 3)ᶜ) where
  toFun y := Milnor.flow 2 3 (-shift h y.1 / 6) y
  invFun y := Milnor.flow 2 3 (shift h y.1 / 6) y
  left_inv y := by
    simp only [shift_flow, ← Milnor.flow_add]
    rw [show shift h y.1 / 6 + -shift h y.1 / 6 = 0 by ring, Milnor.flow_zero]
  right_inv y := by
    simp only [shift_flow, ← Milnor.flow_add]
    rw [show -shift h y.1 / 6 + shift h y.1 / 6 = 0 by ring, Milnor.flow_zero]
  continuous_toFun := continuous_flow_self ((continuous_shift_compl h).neg.div_const 6)
  continuous_invFun := continuous_flow_self ((continuous_shift_compl h).div_const 6)

/-- Undoing the shift carries a point where the angle map is `-i` to the Milnor fibre over
`-i`. -/
theorem flow_mem_closedFibre {y : ↥((zeroSet 2 3)ᶜ)} (hy : angleMap h y = base) :
    (Milnor.flow 2 3 (-shift h y.1 / 6) y).1 ∈ closedFibre 2 3 base \ zeroSet 2 3 := by
  rw [closedFibre_diff_zeroSet]
  refine mem_image_of_mem _ ?_
  rw [mem_preimage, mem_singleton_iff, ← angleMap_eq_milnorMap_flow]
  exact hy

/-- The values of the angle map of the exterior near the boundary torus. -/
theorem coe_proj_tube {x : ↥(trefoilTube h).exterior} {t : ℝ} {w : ℂ}
    (hx : trefoilTube h 0 (t, w) = x.1) (hw : ‖w‖ ≤ 3 / 2) :
    (proj h x : ℂ) = -Complex.I * w / ‖w‖ :=
  coe_angleMap_tube h (x := incl h x) hx hw

/-- Near the boundary torus the surface consists of the points with positive real disc
coordinate. -/
theorem mem_fibre_tube_iff {x : ↥(trefoilTube h).exterior} {t : ℝ} {w : ℂ}
    (hx : trefoilTube h 0 (t, w) = x.1) (hw : ‖w‖ ≤ 3 / 2) :
    x ∈ fibre h ↔ w = (‖w‖ : ℂ) := by
  have h1 : 1 ≤ ‖w‖ := (trefoilTube h).apply_mem_exterior_iff.1 (hx ▸ x.2)
  have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ‖w‖ ≠ 0)
  change proj h x = base ↔ _
  rw [← Circle.coe_inj, coe_proj_tube h hx hw, base, div_eq_iff hn]
  exact mul_right_inj' (neg_ne_zero.2 Complex.I_ne_zero)

/-- The boundary circle of the surface: its points on the boundary torus. -/
theorem fibre_inter_boundaryTorus :
    Subtype.val '' fibre h ∩ (trefoilTube h).boundaryTorus 0 =
      range ((trefoilTube h).parallel 0 0) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨⟨t, w⟩, ⟨-, hw⟩, htw⟩⟩
    have hw' : ‖w‖ = 1 := by simpa using hw
    have h1 := (mem_fibre_tube_iff h htw (by rw [hw']; norm_num)).1 hx
    rw [hw', Complex.ofReal_one] at h1
    subst h1
    exact ⟨t, htw⟩
  · rintro ⟨t, rfl⟩
    have hT : trefoilTube h 0 (t, 1) ∈ (trefoilTube h).boundaryTorus 0 :=
      ⟨(t, 1), ⟨mem_univ _, by simp⟩, rfl⟩
    exact ⟨⟨⟨_, (trefoilTube h).boundaryTorus_subset_exterior 0 hT⟩,
      (mem_fibre_tube_iff h rfl (by norm_num)).2 (by simp), rfl⟩, hT⟩

/-- A chart of the surface at a point of the parallel, from the coordinates of the tube. -/
theorem exists_chart_fibre_of_mem_closedTube (x : fibre h)
    (hx : (x.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ (trefoilTube h).closedTube) :
    ∃ Φ : OpenPartialHomeomorph (fibre h) (EuclideanHalfSpace 2), x ∈ Φ.source := by
  have hb : (x.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      (trefoilTube h).boundaryTorus 0 := by
    have := (trefoilTube h).exterior_inter_closedTube.subset ⟨x.1.2, hx⟩
    simpa [mem_iUnion, Fin.exists_fin_one] using this
  obtain ⟨t₀, ht₀⟩ := (fibre_inter_boundaryTorus h).subset ⟨⟨x.1, x.2, rfl⟩, hb⟩
  -- the strip of the parameters
  let V : Set (EuclideanHalfSpace 2) := {y | y.1 0 < 1 / 4 ∧ |y.1 1| < π}
  have hV : IsOpen V := by
    have h0 : Continuous fun y : EuclideanHalfSpace 2 => y.1 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h1 : Continuous fun y : EuclideanHalfSpace 2 => y.1 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
    exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1.abs continuous_const)
  have hn : ∀ y : EuclideanHalfSpace 2, ‖((1 + y.1 0 : ℝ) : ℂ)‖ = 1 + y.1 0 := fun y => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [y.2])]
  let g : V → fibre h := fun y =>
    ⟨⟨trefoilTube h 0 (t₀ + y.1.1 1, ((1 + y.1.1 0 : ℝ) : ℂ)),
      (trefoilTube h).apply_mem_exterior_iff.2 (by rw [hn]; linarith [y.1.2])⟩,
      (mem_fibre_tube_iff h rfl (by rw [hn]; linarith [y.2.1])).2 (by rw [hn])⟩
  have hgc : Continuous g := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine ((trefoilTube h).continuous 0).comp ?_
    have h0 : Continuous fun y : V => y.1.1 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have h1 : Continuous fun y : V => y.1.1 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (continuous_const.add h1).prodMk
      (Complex.continuous_ofReal.comp (continuous_const.add h0))
  have hext : ∀ u v : EuclideanHalfSpace 2, u.1 0 = v.1 0 → u.1 1 = v.1 1 → u = v := by
    intro u v e0 e1
    apply Subtype.ext
    ext i
    fin_cases i <;> assumption
  have hgi : Function.Injective g := by
    intro u v huv
    have huv' : trefoilTube h 0 (t₀ + u.1.1 1, ((1 + u.1.1 0 : ℝ) : ℂ)) =
        trefoilTube h 0 (t₀ + v.1.1 1, ((1 + v.1.1 0 : ℝ) : ℂ)) :=
      congrArg (fun z : fibre h => (z.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) huv
    obtain ⟨-, hw, k, hk⟩ := (trefoilTube h).injective huv'
    have hk0 : k = 0 := by
      have h1 := abs_lt.1 u.2.2
      have h2 := abs_lt.1 v.2.2
      have h3 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [Real.pi_pos]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    subst hk0
    refine Subtype.ext (hext _ _ ?_ ?_)
    · have := Complex.ofReal_inj.1 hw
      linarith
    · simp only [Int.cast_zero, zero_mul] at hk
      linarith
  have hgo : IsOpenMap g := by
    intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    -- the coordinates of a point of the strip, read in `ℝ × ℂ`
    let κ : ℝ × ℂ → EuclideanHalfSpace 2 := fun p =>
      ⟨!₂[max (‖p.2‖ - 1) 0, p.1 - t₀], by simp⟩
    have hκ : Continuous κ := by
      refine Continuous.subtype_mk ?_ _
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    let W : Set (ℝ × ℂ) := κ ⁻¹' (O' ∩ V) ∩ {p | ‖p.2‖ < 3 / 2 ∧ 0 < p.2.re}
    have hW : IsOpen W := ((hO'.inter hV).preimage hκ).inter
      ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)))
    convert (((trefoilTube h).isOpenMap 0 W hW).preimage
      (continuous_subtype_val.comp continuous_subtype_val) :
        IsOpen ((fun z : fibre h => (z.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⁻¹'
          (trefoilTube h 0 '' W))) using 1
    have hκg : ∀ y : V, κ (t₀ + y.1.1 1, ((1 + y.1.1 0 : ℝ) : ℂ)) = y.1 := fun y => by
      refine hext _ _ ?_ ?_
      · change max (‖((1 + y.1.1 0 : ℝ) : ℂ)‖ - 1) 0 = _
        rw [hn, add_sub_cancel_left, max_eq_left y.1.2]
      · simp [κ]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(t₀ + y.1.1 1, ((1 + y.1.1 0 : ℝ) : ℂ)), ⟨?_, ?_, ?_⟩, rfl⟩
      · rw [mem_preimage, hκg]
        exact ⟨hy, y.2⟩
      · rw [hn]; linarith [y.2.1]
      · rw [Complex.ofReal_re]; linarith [y.1.2]
    · rintro ⟨⟨t, w⟩, ⟨⟨hO1, hV1⟩, hw, -⟩, hz⟩
      have h1 : 1 ≤ ‖w‖ := (trefoilTube h).apply_mem_exterior_iff.1 (by
        rw [show trefoilTube h 0 (t, w) =
          (z.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) from hz]
        exact z.1.2)
      have hwr := (mem_fibre_tube_iff h hz hw.le).1 z.2
      refine ⟨⟨κ (t, w), hV1⟩, hO1, Subtype.ext (Subtype.ext ?_)⟩
      refine Eq.trans ?_ hz
      change trefoilTube h 0 _ = trefoilTube h 0 _
      congr 1
      refine Prod.ext (by simp [κ]) ?_
      conv_rhs => rw [hwr]
      simp [κ, max_eq_left (sub_nonneg.2 h1)]
  have hge : IsOpenEmbedding g := .of_continuous_injective_isOpenMap hgc hgi hgo
  have hVi : IsOpenEmbedding (Subtype.val : V → EuclideanHalfSpace 2) :=
    hV.isOpenEmbedding_subtypeVal
  let y₀ : V := ⟨⟨0, le_refl (0 : ℝ)⟩, by simp [V, Real.pi_pos]⟩
  have : Nonempty V := ⟨y₀⟩
  refine ⟨(hge.toOpenPartialHomeomorph g).symm.trans (hVi.toOpenPartialHomeomorph _), ?_⟩
  have hx' : g y₀ = x := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [← ht₀]
    simp [g, y₀]
    rfl
  simp [← hx']

/-- A chart of the surface at an interior point, carried from the Milnor fibre. -/
theorem exists_chart_fibre_of_notMem_closedTube (x : fibre h)
    (hx : (x.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ (trefoilTube h).closedTube) :
    ∃ Φ : OpenPartialHomeomorph (fibre h) (EuclideanHalfSpace 2), x ∈ Φ.source := by
  set y := Milnor.flow 2 3 (-shift h (incl h x.1).1 / 6) (incl h x.1) with hy
  have hyF : y.1 ∈ closedFibre 2 3 base \ zeroSet 2 3 :=
    flow_mem_closedFibre h (y := incl h x.1) ((mem_fibre_iff h).1 x.2)
  obtain ⟨ψ, hψ⟩ := (isSurfaceAt_closedFibre (by norm_num) (by norm_num) base hyF).hasFlatChartAt
    |>.exists_chart_subtype (by norm_num) hyF.1
  -- the part of the fibre off the closed tube, and its map into the surface
  let U : Set ↥(closedFibre 2 3 base) :=
    {z | z.1 ∉ (trefoilTube h).closedTube ∧ z.1 ∉ zeroSet 2 3}
  have hU : IsOpen U :=
    ((trefoilTube h).isCompact_closedTube.isClosed.isOpen_compl.inter
      (isClosed_zeroSet 2 3).isOpen_compl).preimage continuous_subtype_val
  let W : Set (fibre h) := {z | (z.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
    (trefoilTube h).closedTube}
  have hW : IsOpen W := (trefoilTube h).isCompact_closedTube.isClosed.isOpen_compl.preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  have hcl : ∀ (s : ℝ) (z : ↥((zeroSet 2 3)ᶜ)), (Milnor.flow 2 3 s z).1 ∈
      (trefoilTube h).closedTube ↔ z.1 ∈ (trefoilTube h).closedTube := by
    intro s z
    simp only [Tube.closedTube, mem_iUnion, Fin.exists_fin_one]
    exact flow_mem_image_iff h
      (fun u w hw => by
        rwa [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul,
          ← mem_closedBall_zero_iff]) s z
  have hext : ∀ z : U, z.1.1 ∈ (trefoilTube h).exterior := fun z hz => z.2.1 (by
    rw [(trefoilTube h).closedTube_eq]
    exact Or.inl hz)
  let b : U → ↥(trefoilTube h).exterior := fun z => ⟨z.1.1, hext z⟩
  have hmilnor : ∀ z : U, milnorMap 2 3 (incl h (b z)) = base := fun z => by
    obtain ⟨p, hp, hpz⟩ := (closedFibre_diff_zeroSet 2 3 base).subset ⟨z.1.2, z.2.2⟩
    have : incl h (b z) = p := Subtype.ext hpz.symm
    rw [this]
    exact hp
  let back : U → W := fun z => ⟨⟨flowExterior h (shift h z.1.1 / 6) (b z), by
      refine (mem_fibre_iff h).2 ?_
      rw [incl_flowExterior, angleMap_eq_milnorMap_flow, ← Milnor.flow_add, shift_flow,
        show -shift h (incl h (b z)).1 / 6 + shift h z.1.1 / 6 = 0 by
          change -shift h z.1.1 / 6 + shift h z.1.1 / 6 = 0
          ring, Milnor.flow_zero]
      exact hmilnor z⟩,
    fun hz => z.2.1 ((hcl _ (incl h (b z))).1 hz)⟩
  have forth_mem : ∀ z : W, (Milnor.flow 2 3 (-shift h (incl h z.1.1).1 / 6) (incl h z.1.1)).1 ∈
      closedFibre 2 3 base \ zeroSet 2 3 := fun z =>
    flow_mem_closedFibre h (y := incl h z.1.1) ((mem_fibre_iff h).1 z.1.2)
  let forth : W → U := fun z => ⟨⟨_, (forth_mem z).1⟩,
    fun hz => z.2 ((hcl _ (incl h z.1.1)).1 hz), (forth_mem z).2⟩
  have hb : Continuous b :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hzW : Continuous fun z : W => incl h z.1.1 :=
    (incl h).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  let e : U ≃ₜ W :=
    { toFun := back
      invFun := forth
      left_inv := fun z => Subtype.ext (Subtype.ext ((congrArg Subtype.val (show
          Milnor.flow 2 3 (-shift h (flowExterior h (shift h z.1.1 / 6) (b z)).1 / 6)
            (incl h (flowExterior h (shift h z.1.1 / 6) (b z))) = incl h (b z) by
        rw [incl_flowExterior, ← Milnor.flow_add]
        have : shift h (flowExterior h (shift h z.1.1 / 6) (b z)).1 = shift h z.1.1 :=
          shift_flow h _ (incl h (b z))
        rw [this, show -shift h z.1.1 / 6 + shift h z.1.1 / 6 = 0 by ring, Milnor.flow_zero]) :)))
      right_inv := fun z => Subtype.ext (Subtype.ext (Subtype.ext ((congrArg Subtype.val (show
          Milnor.flow 2 3 (shift h (forth z).1.1 / 6) (incl h (b (forth z))) = incl h z.1.1 by
        have h1 : incl h (b (forth z)) =
            Milnor.flow 2 3 (-shift h z.1.1.1 / 6) (incl h z.1.1) := rfl
        have h2 : shift h (forth z).1.1 = shift h z.1.1.1 := shift_flow h _ (incl h z.1.1)
        rw [h1, h2, ← Milnor.flow_add,
          show shift h z.1.1.1 / 6 + -shift h z.1.1.1 / 6 = 0 by ring, Milnor.flow_zero]) :))))
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.comp ((continuous_flow 2 3).comp
          ((((continuous_shift_compl h).comp ((incl h).continuous.comp hb)).div_const 6).prodMk
            ((incl h).continuous.comp hb)))) _) _) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.comp ((continuous_flow 2 3).comp
          ((((continuous_shift_compl h).comp hzW).neg.div_const 6).prodMk hzW))) _) _ }
  have hj : IsOpenEmbedding fun z : U => (e z).1 :=
    hW.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have : Nonempty U := ⟨forth ⟨x, hx⟩⟩
  refine ⟨((hj.toOpenPartialHomeomorph _).symm.trans
    (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)).trans
      (ψ.trans (EuclideanHalfSpace.expChart 2)), ?_⟩
  have hx' : (e (forth ⟨x, hx⟩)).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  refine mem_of_eq_of_mem hx'.symm ?_
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, mem_inter_iff, mem_preimage,
    OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  exact ⟨⟨by simp, mem_univ _⟩, hψ, mem_univ _⟩

/-- **The charts of the surface.** -/
theorem exists_chart_fibre (x : fibre h) :
    ∃ Φ : OpenPartialHomeomorph (fibre h) (EuclideanHalfSpace 2), x ∈ Φ.source :=
  (em _).elim (exists_chart_fibre_of_mem_closedTube h x)
    (exists_chart_fibre_of_notMem_closedTube h x)

/-- The surface is a topological surface with boundary. -/
theorem isTopologicalManifold_fibre : TopManifold.IsTopologicalManifold 2 (fibre h) :=
  TopManifold.isTopologicalManifold_of_forall_exists_chart (exists_chart_fibre h)

/-- A point off the zero set lies in the complement of the knot. -/
theorem mem_complement_of_notMem_zeroSet (x : ↥((zeroSet 2 3)ᶜ)) :
    x.1 ∈ (torusKnot 2 3 h).complement := by
  change x.1 ∉ (torusKnot 2 3 h).carrier
  rw [carrier_eq_zeroSet h]
  exact x.2

/-- The retraction of the complement onto the exterior. -/
def retract : C(↥((zeroSet 2 3)ᶜ), ↥(trefoilTube h).exterior) :=
  ⟨fun x => ⟨(trefoilTube h).shrink 1 x.1,
    (trefoilTube h).shrink_one_mem_exterior (mem_complement_of_notMem_zeroSet h x)⟩, by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    have h1 := (trefoilTube h).continuousAt_shrink (1 : unitInterval) (x := x.1)
      (mem_complement_of_notMem_zeroSet h x)
    exact ContinuousAt.comp (g := fun q : unitInterval × _ => (trefoilTube h).shrink q.1 q.2)
      (f := fun y : ↥((zeroSet 2 3)ᶜ) => ((1 : unitInterval), y.1)) h1
      (continuous_const.prodMk continuous_subtype_val).continuousAt⟩

/-- The retraction keeps the angle map. -/
theorem proj_retract (x : ↥((zeroSet 2 3)ᶜ)) : proj h (retract h x) = angleMap h x := by
  have hfix : x.1 ∈ (trefoilTube h).exterior → proj h (retract h x) = angleMap h x := fun hx =>
    congrArg (angleMap h) (Subtype.ext ((trefoilTube h).shrink_of_mem_exterior le_rfl hx))
  by_cases hex : ∃ p, trefoilTube h 0 p = x.1
  · obtain ⟨⟨t, w⟩, hp⟩ := hex
    rcases le_or_gt 1 ‖w‖ with hw | hw
    · exact hfix (hp ▸ (trefoilTube h).apply_mem_exterior_iff.2 hw)
    · have hw0 : w ≠ 0 := fun h0 => x.2 (hp ▸ (tube_mem_zeroSet_iff h).2 h0)
      have hn := norm_pos_iff.2 hw0
      have hr : trefoilTube h 0 (t, (‖w‖⁻¹ : ℝ) • w) = (retract h x).1 := by
        change _ = (trefoilTube h).shrink 1 x.1
        rw [← hp, Tube.shrink_apply, Tube.radial, max_eq_right hw.le, one_div]
      have hn1 : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      apply Subtype.ext
      rw [coe_proj_tube h hr (by rw [hn1]; norm_num), coe_angleMap_tube h hp (by linarith), hn1,
        Complex.real_smul]
      push_cast
      ring
  · refine hfix fun hx => hex ?_
    simp only [Tube.openTube, mem_iUnion, Fin.exists_fin_one] at hx
    obtain ⟨p, -, hp⟩ := hx
    exact ⟨p, hp⟩

/-- The retraction fixes the exterior. -/
theorem retract_incl (x : ↥(trefoilTube h).exterior) : retract h (incl h x) = x :=
  Subtype.ext ((trefoilTube h).shrink_of_mem_exterior le_rfl x.2)

/-- The surface is injective on fundamental groups. -/
theorem isPi1Injective_fibre : Manifold3.IsPi1Injective (fibre h) := by
  intro x
  rw [injective_iff_map_eq_one]
  intro α hα
  induction α using Quotient.inductionOn with
  | _ γ =>
    have h1 : (γ.map continuous_subtype_val).Homotopic (Path.refl x.1) := Quotient.exact hα
    -- in the fibre of the complement
    let iS : C(fibre h, ↥(angleMap h ⁻¹' {base})) :=
      ⟨fun z => ⟨incl h z.1, z.2⟩, ((incl h).continuous.comp continuous_subtype_val).subtype_mk _⟩
    let rS : C(↥(angleMap h ⁻¹' {base}), fibre h) :=
      ⟨fun z => ⟨retract h z.1, (proj_retract h z.1).trans z.2⟩,
        ((retract h).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hp : ∀ z : Circle, ∃ e : Bundle.Trivialization (angleMap h ⁻¹' {z}) (angleMap h),
        z ∈ e.baseSet := fun z =>
      exists_trivialization_of_equivariant (Milnor.flow 2 3) (continuous_flow 2 3)
        (Milnor.flow_zero 2 3) (Milnor.flow_add 2 3) (continuous_angleMap h) (k := 6)
        (by norm_num) (angleMap_flow h) z
    have h2 : ((γ.map iS.continuous).map continuous_subtype_val).Homotopic
        (Path.refl (iS x).1) := Path.Homotopic.map h1 (incl h)
    have h3 := Path.Homotopic.map
      (Bundle.homotopic_refl_of_map_val_homotopic_refl hp (γ.map iS.continuous) h2) rS
    have hrx : rS (iS x) = x := Subtype.ext (retract_incl h x.1)
    have e1 : ((γ.map iS.continuous).map rS.continuous).cast hrx.symm hrx.symm = γ := by
      ext1
      funext t
      exact Subtype.ext (retract_incl h (γ t).1)
    have e2 : ((Path.refl (iS x)).map rS.continuous).cast hrx.symm hrx.symm = Path.refl x := by
      ext1
      funext t
      exact hrx
    refine Quotient.sound ?_
    change γ.Homotopic (Path.refl x)
    rw [← e1, ← e2]
    exact h3.pathCast hrx.symm hrx.symm

/-- A level of a map to the circle has a product neighbourhood when the map is trivial near
the value. -/
theorem exists_isOpenEmbedding_collar_of_trivialization {E : Type} [TopologicalSpace E]
    {p : E → Circle} {base : Circle} (e : Bundle.Trivialization (p ⁻¹' {base}) p)
    (he : base ∈ e.baseSet) : ∃ c : (p ⁻¹' {base}) × ℝ → E,
      IsOpenEmbedding c ∧ range (fun z => c (z, 0)) = p ⁻¹' {base} := by
  -- the product neighbourhood
  let a : ℝ → Circle := fun u => base * Circle.arcMap u
  have ha : IsOpenEmbedding a :=
    (Homeomorph.mulLeft base).isOpenEmbedding.comp Circle.isOpenEmbedding_arcMap
  have hsub : IsOpen (a ⁻¹' e.baseSet) := e.open_baseSet.preimage ha.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hsub 0 (by simp [a, Circle.arcMap_zero, he])
  let sq : ℝ → ℝ := fun u => δ * (Homeomorph.unitBall u : ℝ)
  have hsq : IsOpenEmbedding sq :=
    (Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp
        (Homeomorph.unitBall (E := ℝ)).isOpenEmbedding)
  have hmem : ∀ u, a (sq u) ∈ e.baseSet := fun u => hball (by
    have := (Homeomorph.unitBall u).2
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at this
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ this)
  let pr : (p ⁻¹' {base}) × ℝ → Circle × (p ⁻¹' {base}) := fun q => (a (sq q.2), q.1)
  have hswap : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : ℝ → X},
      IsOpenEmbedding f → IsOpenEmbedding fun q : Y × ℝ => (f q.2, q.1) := fun hf =>
    (hf.prodMap IsOpenEmbedding.id).comp (Homeomorph.prodComm _ ℝ).isOpenEmbedding
  have hpr : IsOpenEmbedding pr := hswap (f := fun u => a (sq u)) (ha.comp hsq)
  let c : (p ⁻¹' {base}) × ℝ → E := fun q =>
    e.toOpenPartialHomeomorph.symm (pr q)
  have htar : ∀ q, pr q ∈ e.target := fun q => e.mem_target.2 (hmem q.2)
  have hc : IsOpenEmbedding c := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous hpr.continuous htar)
      (fun q q' hq => hpr.injective (e.toOpenPartialHomeomorph.symm.injOn (htar q) (htar q') hq))
      (fun O hO => ?_)
    have h1 := hpr.isOpenMap O hO
    rw [show c '' O = e.toOpenPartialHomeomorph.symm '' (pr '' O) from (image_image _ _ _).symm]
    exact e.toOpenPartialHomeomorph.symm.isOpen_image_of_subset_source h1
      (by rintro _ ⟨q, -, rfl⟩; exact htar q)
  have hzero : range (fun z => c (z, 0)) = (p ⁻¹' {base}) := by
    have ha0 : a (sq 0) = base := by
      simp [a, sq, Homeomorph.coe_unitBall_apply_zero, Circle.arcMap_zero]
    have hpc : ∀ z : (p ⁻¹' {base}), p (c (z, 0)) = base := fun z => by
      have := e.proj_symm_apply (htar (z, 0))
      exact this.trans ha0
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact hpc z
    · intro hy
      have hys : y ∈ e.source := e.mem_source.2 (by rw [show p y = base from hy]; exact he)
      refine ⟨(e y).2, ?_⟩
      change e.toOpenPartialHomeomorph.symm (a (sq 0), (e y).2) = y
      have h1 : (a (sq 0), (e y).2) = e y :=
        Prod.ext (ha0.trans ((e.coe_fst hys).trans hy).symm) rfl
      rw [h1]
      exact e.toOpenPartialHomeomorph.left_inv hys
  exact ⟨c, hc, hzero⟩

/-- The surface has a product neighbourhood in the exterior. -/
theorem exists_isOpenEmbedding_collar : ∃ c : fibre h × ℝ → ↥(trefoilTube h).exterior,
    IsOpenEmbedding c ∧ range (fun z => c (z, 0)) = fibre h := by
  obtain ⟨e, he⟩ := exists_trivialization_proj h base
  exact exists_isOpenEmbedding_collar_of_trivialization e he

/-- The surface is properly embedded. -/
theorem isProperSubmanifold_fibre : TopManifold.IsProperSubmanifold 3 2 (fibre h) := by
  have hM := isTopologicalManifold_fibre h
  obtain ⟨c, hc, hzero⟩ := exists_isOpenEmbedding_collar h
  have hcl : IsClosed (fibre h) := isClosed_singleton.preimage (proj h).continuous
  have h0 : TopManifold.IsProperSubmanifold 3 2 (univ ×ˢ {(0 : ℝ)} : Set (fibre h × ℝ)) :=
    TopManifold.isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 1)
      hM.exists_halfSpace_chart
      ⟨TopManifold.realEuclidean.toOpenPartialHomeomorph, mem_univ _⟩
  refine ⟨by norm_num, hcl, fun y hy => ?_⟩
  obtain ⟨z, rfl⟩ := hzero.symm.subset hy
  have hpre : c ⁻¹' fibre h = univ ×ˢ {(0 : ℝ)} :=
    (congrArg (c ⁻¹' ·) hzero.symm).trans (Manifold3.preimage_range_annulus hc.injective)
  rcases h0.2.2 (z, 0) (by simp) with h' | h'
  · exact Or.inl (TopManifold.HasFlatChartAt.of_isOpenEmbedding hc (hpre ▸ h'))
  · exact Or.inr (TopManifold.HasBoundaryChartAt.of_isOpenEmbedding hc (hpre ▸ h'))

/-- The surface is two-sided. -/
theorem isTwoSided_fibre : Manifold3.IsTwoSided (fibre h) := by
  obtain ⟨c, hc, hzero⟩ := exists_isOpenEmbedding_collar h
  exact hzero ▸ Manifold3.isTwoSided_range_of_isOpenEmbedding_real hc

/-- The surface embeds in the torus, through the closed Milnor fibre, a torus with one hole. -/
theorem exists_isEmbedding_torus : ∃ j : fibre h → Circle × Circle, IsEmbedding j := by
  have hv : IsEmbedding (Subtype.val ∘ straighten h ∘ incl h ∘ Subtype.val :
      fibre h → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    IsEmbedding.subtypeVal.comp ((straighten h).isEmbedding.comp
      ((isEmbedding_incl h).comp IsEmbedding.subtypeVal))
  have hmem : ∀ z : fibre h, (straighten h (incl h z.1)).1 ∈ closedFibre 2 3 base := fun z =>
    (flow_mem_closedFibre h (y := incl h z.1) ((mem_fibre_iff h).1 z.2)).1
  have htype : Surface.IsOfType ↥(closedFibre 2 3 base) 1 1 0 :=
    isOfType_closedFibre_of_coprime (p := 2) (q := 3) (by norm_num) (by norm_num) h base
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := htype
  exact ⟨_, Surface.torusHomeomorphStandard.symm.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (hv.codRestrict _ hmem)))⟩

/-- The surface is incompressible. -/
theorem isLoopIncompressible_fibre : Manifold3.IsLoopIncompressible (fibre h) := by
  obtain ⟨j, hj⟩ := exists_isEmbedding_torus h
  exact (isPi1Injective_fibre h).isLoopContractible.isLoopIncompressible fun C hC =>
    hC.boundsDisk_of_isEmbedding_torus hj

/-- The surface is boundary-incompressible. -/
theorem isBoundaryIncompressibleRel_fibre : Manifold3.IsBoundaryIncompressibleRel
    (TopManifold.boundary 3 ↥(trefoilTube h).exterior) (fibre h) := by
  have hval : ∀ p : Circle × Circle,
      (proj h ((trefoilTube h).boundaryTorusHomeomorph p).1 : ℂ) = -Complex.I * p.2 := fun p => by
    rw [coe_proj_tube h ((trefoilTube h).coe_boundaryTorusHomeomorph p).symm
      (by rw [Circle.norm_coe]; norm_num), Circle.norm_coe, Complex.ofReal_one, div_one]
  refine Manifold3.isBoundaryIncompressibleRel_of_circle_map
    ((ContinuousMap.mk (fun z : Circle => base⁻¹ * z) (by fun_prop)).comp (proj h)) 1
    (fun y hy => ?_) (isPi1Injective_fibre h) (trefoilTube h).boundaryTorusHomeomorph
    (fun p => ?_) (fun u => ?_)
  · change base⁻¹ * proj h y = 1
    rw [show proj h y = base from hy, inv_mul_cancel]
  · change base⁻¹ * proj h _ = p.2
    rw [inv_mul_eq_iff_eq_mul]
    exact Subtype.ext ((hval p).trans (Circle.coe_mul base p.2).symm)
  · exact Subtype.ext ((hval (u, 1)).trans (by simp [base]))

/-- **The fibre surface of the trefoil is essential.** -/
theorem isEssentialSurface_fibre : Manifold3.IsEssentialSurface (fibre h) := by
  refine ⟨isProperSubmanifold_fibre h, ?_,
    fun _ => ⟨isLoopIncompressible_fibre h,
      (isBoundaryIncompressibleRel_fibre h).isBoundaryIncompressible_of_isProperSubmanifold
        (isProperSubmanifold_fibre h) rfl⟩,
    fun hn => absurd (isTwoSided_fibre h) hn, (trefoilTube h).isTopologicalManifold_exterior⟩
  obtain ⟨⟨y, hy, -⟩, -⟩ := (fibre_inter_boundaryTorus h).symm.subset
    (mem_range_self (0 : ℝ))
  exact ⟨y, hy⟩

/-- **`0` is a boundary slope of the trefoil**: the slope of its fibre surface, which meets the
boundary torus in the parallel of the zero framing. -/
theorem isBoundarySlope_zero_one :
    IsBoundarySlope (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 0 1 := by
  have hC := (trefoilTube h).isSlopeCurve_parallel 0
  exact (Tube.isSlopeSurface_iff.2 ⟨isZeroFramed_tube 2 3 h, preservesOrientation_tube 2 3 h _,
    isEssentialSurface_fibre h,
    Tube.hasSlopeCurves_of_inter_eq (fibre_inter_boundaryTorus h) hC⟩).isBoundarySlope

end Knot.TrefoilAngle
