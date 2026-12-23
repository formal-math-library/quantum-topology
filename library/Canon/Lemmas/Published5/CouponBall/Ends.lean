/-
The ends of the legs of a coupon in the ball, in any map of the ball to space.
-/
import Canon.Lemmas.Published5.CouponBall.Figure
import Canon.Lemmas.Published5.CouponBall.Side

/-!
# The ends of the legs of a coupon in the ball

Whatever map to space shows the graph of a coupon in the ball, its legs start on the coupon, and
near the sphere they run to the marked points if the map is radial there.

## Main results

* `Published5.CouponModel.exists_start`: the start of a leg.
* `Published5.CouponModel.exists_near_end`: the points of a leg near the sphere.
-/

open scoped Manifold ContDiff Topology
open BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory MonoidalCategory Set CGP
  CGP.DecoratedSurface CGP.UnitBall Filter

noncomputable section

namespace Published5.CouponModel

variable {r : ℕ} [NeZero r] (B : UnitBall.Model) (U : List (WeightModuleB r × Bool))
  (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
  (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0)
  (f : 𝟙_ (WeightModuleB r) ⟶ tensorList (U.map fun u => if u.2 then u.1 else u.1ᘁ))
  (ι : B.W.carrier → ℝ × ℝ × ℝ)

/-- The figure of the graph in the ball. -/
theorem figure_graph : (graph B U d hd h0 f).figure = ManifoldFigure.ofChart (chart U.length B)
    ({z ∈ (diagram (weight U.length) (weight_pos U.length) U f).figure.1 | z.1 ∈ openCube},
      (diagram (weight U.length) (weight_pos U.length) U f).figure.2) :=
  iSup_pos (f := fun h' => ManifoldFigure.ofChart ((graph B U d hd h0 f).chart h')
    ({z ∈ (diagram (weight U.length) (weight_pos U.length) U f).figure.1 | z.1 ∈ openCube},
      (diagram (weight U.length) (weight_pos U.length) U f).figure.2)) nonempty_nhd

/-- The place of a leg on the top base of the coupon. -/
def basePlace (n : ℕ) (k : Fin n) : unitSquare :=
  ⟨((k + 1) / (n + 1), 1), by
    have h : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
    exact ⟨⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩, by norm_num⟩⟩

/-- **The start of a leg** lies at its place on the top base of every coupon of the figure. -/
theorem exists_start (k : Fin U.length) : ∃ p,
    (∃ τ ν, (p, τ, ν, U[k].1) ∈ ((graph B U d hd h0 f).figure.image ι).1) ∧
      ∀ w ∈ ((graph B U d hd h0 f).figure.image ι).2, w.1 (basePlace U.length k) = p := by
  rw [figure_graph]
  refine ⟨ι (chart U.length B (vsegment (1 / 2, place U.length k) (1 / 2) 1 0)), ?_, ?_⟩
  · have hz : ((vsegment (1 / 2, place U.length k) (1 / 2) 1 0,
        ((1 : ℝ) * outward U[k].2) • deriv (vsegment (1 / 2, place U.length k) (1 / 2) 1) 0,
        (1 : ℝ) • ((weight U.length k : ℝ), (0 : ℝ), (0 : ℝ)) +
          (0 : ℝ) • deriv (vsegment (1 / 2, place U.length k) (1 / 2) 1) 0, U[k].1) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) ∈
        {z ∈ (diagram (weight U.length) (weight_pos U.length) U f).figure.1 | z.1 ∈ openCube} := by
      refine ⟨⟨k, 0, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩
      refine (diagram (weight U.length) (weight_pos U.length) U f).strand_mem_openCube k 0
        (by norm_num) fun e he => ?_
      obtain rfl : e = true := (crownGraph_isFree_iff _ _).1 he
      simp [level]
    exact ⟨_, _, mem_image_of_mem _ (mem_image_of_mem _ hz)⟩
  · rintro _ ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩
    refine congrArg (fun q => ι (chart U.length B q)) ?_
    change flatPlaque _ _ _ _ = vsegment _ _ _ _
    simp only [flatPlaque, vsegment, place, basePlace]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      field_simp
      ring
    · norm_num

/-- **The end of a leg** near the sphere, in a map to space that is radial there. -/
theorem exists_near_end {ε : ℝ} (hε : 0 < ε) (hcol : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (B.W.outCollar (u, x)) = spherePoint 0 (1 - u.1 0) x) (k : Fin U.length)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ < 1) : ∃ ρ ∈ Ioo ρ₀ 1, ∃ a > (0 : ℝ), ∃ ν,
      (spherePoint 0 ρ (IsStandardSphere.point U.length k),
        (a * outward U[k].2) • spherePoint 0 1 (IsStandardSphere.point U.length k), ν, U[k].1) ∈
          ((graph B U d hd h0 f).figure.image ι).1 := by
  obtain ⟨u, hu0, hu⟩ := exists_between (lt_min hε (lt_min (show (0 : ℝ) < 1 / 8 by norm_num)
    (sub_pos.2 hρ₀)))
  obtain ⟨hu1, hu2, hu3⟩ : u < ε ∧ u < 1 / 8 ∧ u < 1 - ρ₀ := by simpa [lt_min_iff] using hu
  have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu0.le
  have hB : ∀ v : EuclideanHalfSpace 1, v.1 0 < 1 / 8 →
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        B.ι (B.W.outCollar (v, x)) = spherePoint 0 (1 - v.1 0) x := fun v hv x =>
    (B.ι_outCollar v hv x).trans (by simp [spherePoint])
  have hmem : (spherePoint 0 (1 - u) (IsStandardSphere.point U.length k),
      ((1 : ℝ) * outward U[k].2) • spherePoint 0 1 (IsStandardSphere.point U.length k),
      (1 : ℝ) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
        (0 : ℝ) • spherePoint 0 1 (IsStandardSphere.point U.length k), U[k].1) ∈
      ((graph B U d hd h0 f).figure.image B.ι).1 := by
    rw [image_figure_graph]
    exact mem_iUnion.2 ⟨k, 1 - u, ⟨by linarith, by linarith⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨z, hz, hzeq⟩ := hmem
  have hw : z.1 = B.W.outCollar (Manifold.halfLineMk u, IsStandardSphere.point U.length k) :=
    B.isSpaceModel.2.1 ((congrArg Prod.fst hzeq).trans (by rw [hB _ (by rwa [hcoord]), hcoord]))
  have hev : ι =ᶠ[𝓝 z.1] B.ι := by
    have hopen : IsOpen (B.W.outCollar '' {p | p.1.1 0 < ε ∧ p.1.1 0 < 1 / 8}) := by
      refine B.W.isLocalDiffeomorph_outCollar.isOpenMap _ ?_
      have hc : Continuous fun p : EuclideanHalfSpace 1 ×
          (ClosedOrientedManifold.sphere 2).carrier => p.1.1 0 :=
        (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst)
      exact (isOpen_lt hc continuous_const).inter (isOpen_lt hc continuous_const)
    filter_upwards [hopen.mem_nhds ⟨_, ⟨by rwa [hcoord], by rwa [hcoord]⟩, hw.symm⟩]
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    rw [hcol p.1 hp1, hB p.1 hp2]
  refine ⟨1 - u, ⟨by linarith, by linarith⟩, 1, one_pos,
    (1 : ℝ) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
      (0 : ℝ) • spherePoint 0 1 (IsStandardSphere.point U.length k), z, hz, ?_⟩
  refine Eq.trans ?_ hzeq
  have h : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 =
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 := hev.mfderiv_eq
  exact Prod.ext hev.eq_of_nhds (Prod.ext (DFunLike.congr_fun h _)
    (Prod.ext (DFunLike.congr_fun h _) rfl))

omit [NeZero r] in
/-- An outward vector on a ray is not a velocity of a curve that runs inwards. -/
theorem smul_ne_smul_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : (ClosedOrientedManifold.sphere 2).carrier) (s : ℝ) :
    (a * outward true) • spherePoint 0 1 x ≠
      b • deriv (fun t => spherePoint 0 (1 - t / 2) x) s := by
  have hd : deriv (fun t => spherePoint 0 (1 - t / 2) x) s = (-(1 / 2) : ℝ) • spherePoint 0 1 x :=
    (hasDerivAt_ray x (((hasDerivAt_id s).div_const 2).const_sub 1)).deriv
  rw [hd, smul_smul]
  intro h
  have h1 : spherePoint 0 1 x ≠ 0 := fun h1 => by
    have h2 := radius_spherePoint zero_le_one x
    rw [h1] at h2
    simp [radius] at h2
  have h2 := smul_left_injective ℝ h1 h
  simp only [outward, if_true, mul_one] at h2
  linarith

end Published5.CouponModel
