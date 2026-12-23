/-
The figure in space of the graph of a coupon in the ball.
-/
import Canon.Lemmas.Published5.CouponBall.Graph

/-!
# The figure of a coupon in the ball

The graph of one coupon with legs to the marked points of a standard sphere, seen in space: its legs
are straight, on the rays to the marked points, and framed by the vector `(0, -1, 0)`.

## Main definitions and results

* `Published5.CouponModel.leg x V ε`: the ribbon on the ray to the point `x` of the sphere.
* `Published5.CouponModel.planarRibbon_out`, `Published5.CouponModel.planarRibbon_in`: such a ribbon
  as a planar ribbon.
* `Published5.CouponModel.eq_spaceFigure`, `Published5.CouponModel.image_figure_graph`: the figure
  of the graph.
-/

open scoped Manifold ContDiff Topology
open BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory MonoidalCategory Set CGP
  CGP.DecoratedSurface CGP.UnitBall Filter

noncomputable section

namespace Published5.CouponModel

variable {r : ℕ}

/-- The ribbon on the ray to the point `x` of the sphere, between the distances `1 / 2` and `1`
from the centre, with the colour `V`, directed to the sphere for the sign `+` and to the centre for
the sign `-`. -/
def leg (x : (ClosedOrientedManifold.sphere 2).carrier) (V : WeightModuleB r) (ε : Bool) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) :=
  {z | ∃ ρ ∈ Ico (1 / 2 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (spherePoint 0 ρ x, (a * outward ε) • spherePoint 0 1 x,
      b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • spherePoint 0 1 x, V)}

/-- The velocity of a curve on a ray. -/
theorem hasDerivAt_ray (x : (ClosedOrientedManifold.sphere 2).carrier) {α : ℝ → ℝ} {α' s : ℝ}
    (h : HasDerivAt α α' s) :
    HasDerivAt (fun t => spherePoint 0 (α t) x) (α' • spherePoint 0 1 x) s := by
  refine (((h.mul_const (x.1 0)).const_add 0).prodMk
    ((h.mul_const (x.1 1)).prodMk (h.mul_const (x.1 2)))).congr_deriv ?_
  simp [spherePoint]

/-- The planar ribbon run outwards along a ray. -/
theorem planarRibbon_out (x : (ClosedOrientedManifold.sphere 2).carrier) (V : WeightModuleB r) :
    planarRibbon (Ico 0 1) (fun s => spherePoint 0 ((1 + s) / 2) x) V = leg x V true := by
  have hd : ∀ s : ℝ, deriv (fun s => spherePoint 0 ((1 + s) / 2) x) s =
      (1 / 2 : ℝ) • spherePoint 0 1 x := fun s =>
    (hasDerivAt_ray x (((hasDerivAt_id s).const_add 1).div_const 2)).deriv
  ext z
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨(1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, a / 2, by positivity, b, hb,
      c / 2, ?_⟩
    rw [hd, smul_smul, smul_smul]
    simp [outward, div_eq_mul_inv]
  · rintro ⟨ρ, hρ, a, ha, b, hb, c, rfl⟩
    refine ⟨2 * ρ - 1, ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, 2 * a, by positivity, b, hb,
      2 * c, ?_⟩
    rw [hd, smul_smul, smul_smul]
    simp [outward]
    ring_nf
    simp

/-- The planar ribbon run inwards along a ray. -/
theorem planarRibbon_in (x : (ClosedOrientedManifold.sphere 2).carrier) (V : WeightModuleB r) :
    planarRibbon (Ioc 0 1) (fun s => spherePoint 0 (1 - s / 2) x) V = leg x V false := by
  have hd : ∀ s : ℝ, deriv (fun s => spherePoint 0 (1 - s / 2) x) s =
      (-(1 / 2) : ℝ) • spherePoint 0 1 x := fun s =>
    (hasDerivAt_ray x (((hasDerivAt_id s).div_const 2).const_sub 1)).deriv
  ext z
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨1 - s / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, a / 2, by positivity, b, hb,
      -(c / 2), ?_⟩
    rw [hd, smul_smul, smul_smul]
    simp [outward, div_eq_mul_inv]
  · rintro ⟨ρ, hρ, a, ha, b, hb, c, rfl⟩
    refine ⟨2 * (1 - ρ), ⟨by linarith [hρ.2], by linarith [hρ.1]⟩, 2 * a, by positivity, b, hb,
      -(2 * c), ?_⟩
    rw [hd, smul_smul, smul_smul]
    simp [outward]
    ring_nf
    simp

variable (B : UnitBall.Model) (n : ℕ)

/-- In space the figure carried into the ball by the embedding of the cube is the figure carried
by the map of the cube. -/
theorem image_ofChart {F : Figure (WeightModuleB r)} (h1 : ∀ z ∈ F.1, z.1 ∈ nhd)
    (h2 : ∀ w ∈ F.2, ∀ q, w.1 q ∈ nhd) :
    (ManifoldFigure.ofChart (chart n B) F).image B.ι = F.map (cone n) := by
  refine Prod.ext ?_ ?_
  · refine (image_image _ _ _).trans (image_congr fun z hz => ?_)
    have hp := h1 z hz
    have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (chart n B) z.1 :=
      ((B.contMDiffOn_σ.comp (contDiff_cone n).contMDiff.contMDiffOn fun _ hp =>
        cone_mem_ball _ hp).contMDiffAt (isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp)
    have hι : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (chart n B z.1) :=
      (B.isSpaceModel.1 _).mdifferentiableAt (by simp)
    have hev : B.ι ∘ chart n B =ᶠ[𝓝 z.1] cone n := by
      filter_upwards [isOpen_nhd.mem_nhds hp] with q hq
      exact ι_chart n B hq
    have h := mfderiv_comp z.1 hι hσ
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at h
    simp only [ι_chart n B hp, h]
    rfl
  · refine (image_image _ _ _).trans (image_congr fun w hw => ?_)
    exact Prod.ext (funext fun q => ι_chart n B (h2 w hw q)) rfl

/-- The map of the cube carries vertical vectors to radial ones. -/
theorem fderiv_cone_vertical (p : ℝ × ℝ × ℝ) (c : ℝ) :
    fderiv ℝ (cone n) p (0, 0, c) = c • spherePoint 0 1 (direction n (p.1, p.2.1)) := by
  have hl : HasDerivAt (fun t : ℝ => p + t • ((0 : ℝ), (0 : ℝ), c)) (0, 0, c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (0 : ℝ), c)).const_add p
  refine (((contDiff_cone n).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)).unique ?_
  refine (hasDerivAt_ray (direction n (p.1, p.2.1)) (α := fun t => p.2.2 + t * c) (s := 0)
    ((((hasDerivAt_id (0 : ℝ)).mul_const c).const_add p.2.2).congr_deriv (one_mul c))
      ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [cone]

/-- The map of the cube carries the framing vectors of the legs to multiples of `(0, -1, 0)`. -/
theorem fderiv_cone_framing (k : ℕ) (t : ℝ) :
    fderiv ℝ (cone n) (1 / 2, place n k, t) (weight n k, 0, 0) =
      t • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
  have hs := IsStandardSphere.scale_pos n
  have hD : 1 + (IsStandardSphere.scale n * k - 1) ^ 2 ≠ 0 := by positivity
  rw [fderiv_cone]
  simp only [coordA_place, coordB, weight]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
    field_simp
  · simp

variable [NeZero r] (U : List (WeightModuleB r × Bool))

/-- The figure in space of a coupon coloured by `f` with straight legs: a leg on the ray to each
marked point, and the coupon, with its top base outside. -/
def spaceFigure (f : Arrow (WeightModuleB r)) : Figure (WeightModuleB r) :=
  (⋃ k : Fin U.length, leg (IsStandardSphere.point U.length k) U[k].1 U[k].2,
    {(unitSquare.domRestrict fun q => spherePoint 0 ((1 + q.2) / 4)
      (direction U.length (1 / 2, ((U.length + 1) * q.1 + 1) / (U.length + 3))), f)})

omit [NeZero r] in
/-- The figure in terms of planar ribbons and of the points `p t` of the sphere given by the real
numbers `t`. -/
theorem eq_spaceFigure {p : ℝ → (ClosedOrientedManifold.sphere 2).carrier}
    (hp : ∀ t : ℝ, (p t).1 = IsStandardSphere.planeVector (IsStandardSphere.scale U.length) t)
    (f : Arrow (WeightModuleB r)) :
    ((⋃ k : Fin U.length, if U[k].2 then
        planarRibbon (Ico 0 1)
          (fun s => spherePoint 0 ((1 + s) / 2) (IsStandardSphere.point U.length k)) U[k].1
      else
        planarRibbon (Ioc 0 1)
          (fun s => spherePoint 0 (1 - s / 2) (IsStandardSphere.point U.length k)) U[k].1,
      {(unitSquare.domRestrict fun q =>
        spherePoint 0 ((1 + q.2) / 4) (p ((U.length + 1) * q.1)), f)}) :
          Figure (WeightModuleB r)) = spaceFigure U f := by
  have key : ∀ t : ℝ, p t = direction U.length (1 / 2, (t + 1) / (U.length + 3)) := fun t => by
    refine Subtype.ext ((hp t).trans ((IsStandardSphere.planeVector_eq _ _).trans ?_))
    have h : ((U.length : ℝ) + 3) * ((t + 1) / (U.length + 3)) = t + 1 := by field_simp
    simp only [direction, coordA, coordB, h, Complex.ofReal_re, Complex.ofReal_im]
    ring_nf
  refine Prod.ext (iUnion_congr fun k => ?_) ?_
  · cases hk : U[k].2
    · exact (if_neg (by simp)).trans (planarRibbon_in _ _)
    · exact (if_pos rfl).trans (planarRibbon_out _ _)
  · exact congrArg singleton (Prod.ext (funext fun q => congrArg (spherePoint 0 _) (key _)) rfl)

variable (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
  (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0)

/-- **The figure of the graph in space.** -/
theorem image_figure_graph
    (f : 𝟙_ (WeightModuleB r) ⟶ tensorList (U.map fun u => if u.2 then u.1 else u.1ᘁ)) :
    (graph B U d hd h0 f).figure.image B.ι = spaceFigure U (Arrow.mk f) := by
  have hfig : (graph B U d hd h0 f).figure = ManifoldFigure.ofChart (chart U.length B)
      ({z ∈ (diagram (weight U.length) (weight_pos U.length) U f).figure.1 | z.1 ∈ openCube},
        (diagram (weight U.length) (weight_pos U.length) U f).figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart ((graph B U d hd h0 f).chart h')
      ({z ∈ (diagram (weight U.length) (weight_pos U.length) U f).figure.1 | z.1 ∈ openCube},
        (diagram (weight U.length) (weight_pos U.length) U f).figure.2)) nonempty_nhd
  rw [hfig, image_ofChart]
  rotate_left
  · exact fun z hz => hz.2.2
  · rintro _ ⟨c, rfl⟩ q
    exact ((diagram (weight U.length) (weight_pos U.length) U f).plaque_mem_openCube c q q.2).2
  -- a decorated point of a leg
  have hpt : ∀ (k : Fin U.length) {s : ℝ}, 1 / 2 + (1 - 1 / 2) * s ∈ Ico (1 / 2 : ℝ) 1 →
      ∀ a b c : ℝ,
      (cone U.length (vsegment (1 / 2, place U.length k) (1 / 2) 1 s),
        fderiv ℝ (cone U.length) (vsegment (1 / 2, place U.length k) (1 / 2) 1 s)
          ((a * outward U[k].2) • deriv (vsegment (1 / 2, place U.length k) (1 / 2) 1) s),
        fderiv ℝ (cone U.length) (vsegment (1 / 2, place U.length k) (1 / 2) 1 s)
          (b • (weight U.length k, 0, 0) +
            c • deriv (vsegment (1 / 2, place U.length k) (1 / 2) 1) s), U[k].1) =
      (spherePoint 0 (1 / 2 + (1 - 1 / 2) * s) (IsStandardSphere.point U.length k),
        (a / 2 * outward U[k].2) • spherePoint 0 1 (IsStandardSphere.point U.length k),
        (b * (1 / 2 + (1 - 1 / 2) * s)) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          (c / 2) • spherePoint 0 1 (IsStandardSphere.point U.length k), U[k].1) := by
    intro k s _ a b c
    rw [deriv_vsegment, map_smul, map_add, map_smul, map_smul, fderiv_cone_vertical]
    simp only [vsegment]
    rw [fderiv_cone_framing, direction_place, smul_smul, smul_smul, smul_smul]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [cone, direction_place]
    · simp only
      ring_nf
    · simp only
      ring_nf
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · rw [spaceFigure, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨⟨k, s, hs, a, ha, b, hb, c, rfl⟩, hc⟩, rfl⟩
      have hρ : 1 / 2 + (1 - 1 / 2) * s ∈ Ico (1 / 2 : ℝ) 1 := ⟨by linarith [hs.1], hc.2.2⟩
      refine ⟨k, _, hρ, a / 2, by positivity, b * (1 / 2 + (1 - 1 / 2) * s),
        mul_pos hb (by linarith [hρ.1]), c / 2, ?_⟩
      exact hpt k hρ a b c
    · rintro ⟨k, ρ, hρ, a, ha, b, hb, c, rfl⟩
      have hρ0 : 0 < ρ := by linarith [hρ.1]
      have hs : 1 / 2 + (1 - 1 / 2) * (2 * ρ - 1) = ρ := by ring
      refine ⟨_, ⟨⟨k, 2 * ρ - 1, ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, 2 * a, by positivity,
        b / ρ, by positivity, 2 * c, rfl⟩, ?_⟩, ?_⟩
      · refine (diagram (weight U.length) (weight_pos U.length) U f).strand_mem_openCube k _
          ⟨by linarith [hρ.1], by linarith [hρ.2]⟩ fun e he => ?_
        obtain rfl : e = true := (crownGraph_isFree_iff _ _).1 he
        simp only [level, if_true]
        linarith [hρ.2]
      · refine (hpt k (s := 2 * ρ - 1) (by rwa [hs]) (2 * a) (b / ρ) (2 * c)).trans ?_
        rw [hs, div_mul_cancel₀ b hρ0.ne', mul_div_cancel_left₀ a two_ne_zero,
          mul_div_cancel_left₀ c two_ne_zero]
  · have hf : ∀ {X Y : WeightModuleB r} (g : 𝟙_ (WeightModuleB r) ⟶ X) (h : X = Y),
        Arrow.mk (g ≫ eqToHom h) = Arrow.mk g := by
      rintro X _ g rfl
      simp
    have hq : ∀ q : unitSquare, cone U.length (flatPlaque (1 / 2, 1 / (U.length + 3), 1 / 4)
        ((U.length + 1) / (U.length + 3)) (1 / 4) q) = spherePoint 0 ((1 + q.1.2) / 4)
          (direction U.length (1 / 2, ((U.length + 1) * q.1.1 + 1) / (U.length + 3))) := fun q => by
      simp only [cone, flatPlaque]
      congr 3 <;> ring
    refine (range_comp _ _).symm.trans (Eq.trans ?_ (range_const (ι := Fin 1)))
    exact congrArg range (funext fun c => Prod.ext (funext hq) (hf f _))

end Published5.CouponModel
