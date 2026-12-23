import Canon.Lemmas.Riemannian.Geometrisation.CoreSurgeryAtlas
import Canon.Lemmas.Riemannian.Geometrisation.ParamMetric
import Canon.Published3.Riemannian.CuspFilling

/-!
# Replacing a piece by a tube is filling in a solid torus

The data of the replacement of a piece of a three-manifold by a tube give the new manifold a
Riemannian metric. In it the part that is kept is isometric to the part of the old manifold, and
the rest is an official solid torus with a warped metric (`Published3.Riemannian.IsWarpedTube`).

## Main results

* `Published3.Links.CoreSurgery.isFilling`: the new manifold is a filling, for the metric that the
  data determine.
* `Published3.Links.CoreSurgery.exists_isFilling`: this metric exists.

Conversely every filling whose solid torus is hyperbolic near its core comes from such data, see
`Published3.Links.CoreSurgery.exists_coreSurgery`.
-/

open Bundle Set Hyperbolic
open scoped Manifold ContDiff Topology
open _root_.Riemannian (E3 CoreSurgery coord)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

namespace Published3.Links.CoreSurgery

/-- The linear map that multiplies the second coordinate by `a` and the third one by `b`. -/
def stretch (a b : ℝ) : E3 →L[ℝ] E3 :=
  (coord 0).smulRight (EuclideanSpace.single 0 1) +
    (a • coord 1).smulRight (EuclideanSpace.single 1 1) +
      (b • coord 2).smulRight (EuclideanSpace.single 2 1)

/-- The coordinates of a stretched vector. -/
theorem stretch_apply (a b : ℝ) (u : E3) : stretch a b u = !₂[u 0, a * u 1, b * u 2] := by
  ext i
  fin_cases i <;> simp [stretch]

variable {N : Type*} [TopologicalSpace N] (G : TubeGluing N)

/-- The cylindrical coordinates of the tube, in which the boundary torus is at `r = 0` and the
meridian and the core have the period one. -/
def cylinder (y : E3) : E3 :=
  stretch (2 * Real.pi / G.c) G.height y + EuclideanSpace.single 0 G.R

/-- The components of the cylindrical coordinates. -/
theorem cylinder_apply (y : E3) :
    cylinder G y = !₂[y 0 + G.R, 2 * Real.pi / G.c * y 1, G.height * y 2] := by
  ext i
  fin_cases i <;> simp [cylinder, stretch_apply]

/-- The distance from the core, in cylindrical coordinates. -/
theorem cylinder_zero (y : E3) : cylinder G y 0 = y 0 + G.R := by
  rw [cylinder_apply]
  rfl

/-- Polar coordinates on the solid torus are continuous. -/
theorem continuous_polar (R c τ h : ℝ) : Continuous (Tube.polar R c τ h) := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
  exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
    (continuous_projIcc.comp (by fun_prop)))).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))

/-- Two points of the closed solid torus agree exactly when their coordinates differ by a period,
where the angle of the meridian does not count on the core. -/
theorem param_eq_iff {z z' : E3} (hz : z 0 ∈ Icc 0 G.R) (hz' : z' 0 ∈ Icc 0 G.R) :
    G.param z = G.param z' ↔ z' 0 = z 0 ∧ ∃ m n : ℤ,
      (z 0 = 0 ∨ z' 1 = z 1 + m * (2 * Real.pi / G.c) + n * G.shear) ∧
        z' 2 = z 2 + n * G.height := by
  have hh := G.height_ne
  constructor
  · intro h
    have h' := h
    rw [G.param_of_le hz.2, G.param_of_le hz'.2] at h'
    replace h' := G.injective_inside h'
    have hn := congrArg (fun q : Metric.closedBall (0 : ℂ) 1 × Circle => ‖(q.1 : ℂ)‖) h'
    simp only [Tube.norm_polar_fst G.R_pos hz, Tube.norm_polar_fst G.R_pos hz'] at hn
    rw [div_left_inj' G.R_pos.ne'] at hn
    refine ⟨hn.symm, ?_⟩
    rcases hz.1.eq_or_lt with h0 | h0
    · obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h')
      refine ⟨0, -q, Or.inl h0.symm, ?_⟩
      field_simp at hq
      push_cast
      linarith
    · obtain ⟨-, m, n, h1, h2⟩ := G.eq_of_param_eq ⟨h0, hz.2.trans_lt G.lt_reach⟩
        ⟨hn ▸ h0, hz'.2.trans_lt G.lt_reach⟩ h
      exact ⟨m, n, Or.inr h1, h2⟩
  · rintro ⟨h0, m, n, h1 | h1, h2⟩
    · rw [G.param_of_le hz.2, G.param_of_le hz'.2]
      refine congrArg G.inside (Prod.ext (Subtype.ext ?_) ?_)
      · simp [Tube.polar, Tube.coe_discPoint, h0, h1]
      · refine (Circle.exp_eq_exp.2 ⟨n, ?_⟩).symm
        rw [h2]
        field_simp
    · rw [← G.param_add m n (hz.2.trans_lt G.lt_reach)]
      congr 1
      ext i
      fin_cases i <;> simp [h0, h1, h2, add_assoc]

/-- Every point of the solid torus has cylindrical coordinates. -/
theorem exists_param_eq (q : Metric.closedBall (0 : ℂ) 1 × Circle) :
    ∃ z : E3, z 0 ∈ Icc 0 G.R ∧ G.param z = G.inside q := by
  by_cases hq : (q.1 : ℂ) = 0
  · obtain ⟨a, ha⟩ := Circle.exp_surjective q.2
    refine ⟨!₂[0, 0, G.height * a / (2 * Real.pi)], ⟨le_rfl, G.R_pos.le⟩, ?_⟩
    rw [G.param_of_le (by simpa using G.R_pos.le)]
    refine congrArg G.inside (Prod.ext (Subtype.ext ?_) ?_)
    · simp [Tube.polar, Tube.coe_discPoint, hq]
    · have hh := G.height_ne
      have hpi := Real.pi_ne_zero
      rw [← ha]
      refine congrArg Circle.exp ?_
      simp
      field_simp
  · obtain ⟨z, h0, h1, h⟩ := G.exists_param_eq_inside hq
    exact ⟨z, ⟨h0.le, h1⟩, h⟩

/-- The cylindrical coordinates take every value. -/
theorem surjective_cylinder : Function.Surjective (cylinder G) := by
  intro z
  have hh := G.height_ne
  have hc := G.c_pos.ne'
  have hpi := Real.pi_ne_zero
  refine ⟨!₂[z 0 - G.R, G.c / (2 * Real.pi) * z 1, z 2 / G.height], ?_⟩
  rw [cylinder_apply]
  ext i
  fin_cases i
  · simp
  · simp
    field_simp
  · simp
    field_simp

/-- The points of the closed tube are those of the solid torus. -/
theorem image_param_cylinder :
    (fun y => G.param (cylinder G y)) '' {y | y 0 ∈ Icc (-G.R) 0} = range G.inside := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (G.param_of_le (by rw [cylinder_zero]; linarith [hy.2])).symm⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨z, hz, h⟩ := exists_param_eq G q
    obtain ⟨y, rfl⟩ := surjective_cylinder G z
    rw [cylinder_zero] at hz
    exact ⟨y, ⟨by linarith [hz.1], by linarith [hz.2]⟩, h⟩

variable [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- **The tube is a solid torus with a warped metric**, if its coordinates pull the metric of the
manifold back to a warped one. -/
theorem isWarpedTube (G' : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x))
    (f h : ℝ → ℝ) (hG : ContMDiffOn (𝓡 3) (𝓡 3) ∞ G.param G.dom)
    (hi : ∀ z ∈ G.dom, ∀ u v : E3, G'.inner (G.param z) (mfderiv (𝓡 3) (𝓡 3) G.param z u)
      (mfderiv (𝓡 3) (𝓡 3) G.param z v) =
        _root_.Riemannian.warpedMetric (fun r => G.c * f r) (fun r => G.c * h r) z u v) :
    Riemannian.IsWarpedTube G' (fun r => 2 * Real.pi * f (r + G.R))
      (fun r => G.c * |G.height| * h (r + G.R)) (-G.R) (G.c * G.shear / (2 * Real.pi))
      (fun y => G.param (cylinder G y)) (range G.inside) := by
  have hh := G.height_ne
  have hc := G.c_pos.ne'
  have hpi := Real.pi_ne_zero
  have hmem : ∀ y : E3, y 0 ∈ Icc (-G.R) 0 → cylinder G y 0 ∈ Icc 0 G.R := fun y hy => by
    rw [cylinder_zero]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdom : MapsTo (cylinder G) {y | y 0 ∈ Ioo (-G.R) (G.reach - G.R)} G.dom := fun y hy =>
    ⟨by rw [cylinder_zero]; linarith [hy.1], by rw [cylinder_zero]; linarith [hy.2]⟩
  have hcyl : ContDiff ℝ ∞ (cylinder G) := (stretch _ _).contDiff.add contDiff_const
  refine ⟨neg_lt_zero.2 G.R_pos, ?_, image_param_cylinder G, fun y y' hy hy' => ?_,
    G.reach - G.R, sub_pos.2 G.lt_reach, ?_, fun y hy u v => ?_⟩
  · exact ((G.continuous_inside.comp (continuous_polar _ _ _ _)).comp
      hcyl.continuous).continuousOn.congr fun y hy => G.param_of_le (hmem y hy).2
  · rw [param_eq_iff G (hmem y hy) (hmem y' hy'), cylinder_apply, cylinder_apply]
    refine and_congr (by simp) (exists_congr fun m => exists_congr fun n => and_congr
      (or_congr ?_ ?_) ?_)
    · simp [eq_neg_iff_add_eq_zero]
    · simp
      field_simp
    · simp
      field_simp
  · exact hG.comp hcyl.contMDiff.contMDiffOn hdom
  · have hd : mfderiv (𝓡 3) (𝓡 3) (fun y => G.param (cylinder G y)) y =
        (mfderiv (𝓡 3) (𝓡 3) G.param (cylinder G y) : E3 →L[ℝ] _).comp
          (stretch (2 * Real.pi / G.c) G.height) := by
      have h1 : fderiv ℝ (cylinder G) y = stretch (2 * Real.pi / G.c) G.height :=
        ((stretch _ _).hasFDerivAt.add_const _).fderiv
      rw [← h1, ← mfderiv_eq_fderiv]
      exact mfderiv_comp y ((hG.contMDiffAt (G.isOpen_dom.mem_nhds (hdom hy))).mdifferentiableAt
        (by simp)) ((hcyl.differentiable (by simp) y).mdifferentiableAt)
    rw [hd]
    refine (hi _ (hdom hy) (stretch _ _ u) (stretch _ _ v)).trans ?_
    rw [_root_.Riemannian.warpedMetric_apply, stretch_apply, stretch_apply, cylinder_zero]
    simp [Riemannian.warpedMetric]
    field_simp
    rw [sq_abs]
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}

/-- The metric `G'` is the one that the data of a replacement determine on the new manifold: the
parametrisations of the manifold are smooth and pull `G'` back to their metrics. -/
structure IsMetricOf (P : CoreSurgery g N)
    (G' : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x)) : Prop where
  /-- The charts of the part that is kept. -/
  piece : ∀ a, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (P.pieceParam a) (P.pieceDom a) ∧
    ∀ y ∈ P.pieceDom a, ∀ u v, G'.inner (P.pieceParam a y)
      (mfderiv (𝓡 3) (𝓡 3) (P.pieceParam a) y u) (mfderiv (𝓡 3) (𝓡 3) (P.pieceParam a) y v) =
        chartMetric g.inner (P.chart a) y u v
  /-- The polar coordinates of the tube. -/
  tube : ContMDiffOn (𝓡 3) (𝓡 3) ∞ P.tube.param P.tube.dom ∧
    ∀ z ∈ P.tube.dom, ∀ u v, G'.inner (P.tube.param z)
      (mfderiv (𝓡 3) (𝓡 3) P.tube.param z u) (mfderiv (𝓡 3) (𝓡 3) P.tube.param z v) =
        P.tubeMetric z u v

/-- The manifold `N` with the metric `G'` is made of the open part `s` of `M`, which `ι` puts into
`N` isometrically, and of a solid torus with a warped metric. -/
def IsFilling (g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x))
    (s : Set M) (G' : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x))
    (ι : M → N) (f h : ℝ → ℝ) (r₀ θ : ℝ) (T : E3 → N) : Prop :=
  IsOpen s ∧ InjOn ι s ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι s ∧
  (∀ x ∈ s, ∀ u v : TangentSpace (𝓡 3) x,
    G'.inner (ι x) (mfderiv (𝓡 3) (𝓡 3) ι x u) (mfderiv (𝓡 3) (𝓡 3) ι x v) = g.inner x u v) ∧
  Riemannian.IsWarpedTube G' f h r₀ θ T (ι '' s)ᶜ

/-- **The data of a replacement are a filling**, for the metric that they determine. -/
theorem isFilling {P : CoreSurgery g N}
    {G' : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x)}
    (h : IsMetricOf P G') :
    IsFilling g P.part G' P.incl (fun r => 2 * Real.pi * P.f (r + P.tube.R))
      (fun r => P.tube.c * |P.tube.height| * P.h (r + P.tube.R)) (-P.tube.R)
      (P.tube.c * P.tube.shear / (2 * Real.pi)) (fun y => P.tube.param (cylinder P.tube y)) := by
  obtain ⟨hpiece, htube⟩ := h
  have key : ∀ x ∈ P.part, ContMDiffAt (𝓡 3) (𝓡 3) ∞ P.incl x ∧ ∀ u v : TangentSpace (𝓡 3) x,
      G'.inner (P.incl x) (mfderiv (𝓡 3) (𝓡 3) P.incl x u) (mfderiv (𝓡 3) (𝓡 3) P.incl x v) =
        g.inner x u v := fun x hx => by
    obtain ⟨a, ha⟩ := P.exists_mem_source x hx
    have hl : P.incl =ᶠ[𝓝 x] P.pieceParam a ∘ P.chart a :=
      Filter.eventually_of_mem ((P.chart a).open_source.mem_nhds ha) fun z hz =>
        (congrArg P.incl ((P.chart a).left_inv hz)).symm
    have hy : P.chart a x ∈ P.pieceDom a := by
      refine ⟨(P.chart a).map_source ha, ?_⟩
      rwa [mem_preimage, (P.chart a).left_inv ha]
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (P.chart a) x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (P.mem_atlas a)) ha
    have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (P.pieceParam a) (P.chart a x) :=
      (hpiece a).1.contMDiffAt ((P.isOpen_pieceDom a).mem_nhds hy)
    refine ⟨(h2.comp x h1).congr_of_eventuallyEq hl, fun u v => ?_⟩
    have hp : ∀ p q : N, p = q → ∀ u v : E3, G'.inner p u v = G'.inner q u v := by
      rintro p _ rfl u v
      rfl
    rw [hl.mfderiv_eq, mfderiv_comp x (h2.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))]
    refine (hp _ _ hl.self_of_nhds _ _).trans (((hpiece a).2 _ hy _ _).trans ?_)
    exact _root_.Riemannian.chartMetric_form_mfderiv g.inner (P.mem_atlas a) ha u v
  refine ⟨P.isOpen_part, P.injOn_incl, fun x hx => (key x hx).1.contMDiffWithinAt,
    fun x hx => (key x hx).2, ?_⟩
  have hV : (P.incl '' P.part)ᶜ = range P.tube.inside := by
    refine Subset.antisymm (fun p hp => (P.cover p).resolve_left hp) ?_
    rintro _ hp ⟨x, hx, rfl⟩
    exact P.incl_notMem x hx hp
  rw [hV]
  exact isWarpedTube P.tube G' P.f P.h htube.1 htube.2

omit [IsManifold (𝓡 3) ∞ N] in
/-- **Replacing a piece by a tube is filling in a solid torus.** The data of a replacement give the
new manifold a smooth structure and a metric in which it is obtained from the part that is kept by
filling in a solid torus with a warped metric. -/
theorem exists_isFilling (P : CoreSurgery g N) :
    ∃ (_ : ChartedSpace E3 N) (_ : IsManifold (𝓡 3) ∞ N)
      (G' : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x)),
      IsMetricOf P G' ∧ IsFilling g P.part G' P.incl
        (fun r => 2 * Real.pi * P.f (r + P.tube.R))
        (fun r => P.tube.c * |P.tube.height| * P.h (r + P.tube.R)) (-P.tube.R)
        (P.tube.c * P.tube.shear / (2 * Real.pi)) (fun y => P.tube.param (cylinder P.tube y)) := by
  obtain ⟨cs, m, G', hG⟩ := P.atlas.exists_metric
  have h : IsMetricOf P G' := ⟨fun a => ⟨(hG (.inl a)).1, (hG (.inl a)).2.1⟩,
    ⟨(hG (.inr (.inl ()))).1, (hG (.inr (.inl ()))).2.1⟩⟩
  exact ⟨cs, m, G', h, isFilling h⟩

end Published3.Links.CoreSurgery
