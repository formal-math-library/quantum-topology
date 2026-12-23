/-
Regularity of holomorphic rectangles depends on no choice.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Potentials
import Canon.Lemmas.Published5.RegularRectangle.HeightCutoff

/-!
# Regular rectangles in every frame and with every cut-off

When the equation with free height, linearised at a holomorphic rectangle, is onto in one frame and
with one cut-off of the height, then it is so in every frame and with every cut-off.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5

variable {d : ℕ} {h : ℝ}

/-- The admitted right-hand sides form a vector space. -/
theorem combination_mem_rectangleTargets (hh : 0 < h) {f g : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ rectangleTargets d h) (hg : g ∈ rectangleTargets d h) (a b : ℝ) :
    a • f + b • g ∈ rectangleTargets d h := by
  obtain ⟨f0, fs, fl, fu, fy, fv⟩ := hf
  obtain ⟨g0, gs, gl, gu, gy, gv⟩ := hg
  obtain ⟨N, -, hN⟩ := exists_vertexPoint_mem hh
  have hc : ContDiffOn ℝ ∞ cornerPoint (Orientation.endRegion (-1) N) :=
    contDiffOn_cornerPoint.mono fun q hq => (hN q hq).1
  have key : ∀ {f g : ℝ × ℝ → Fin d → ℂ} {σ : ℤˣ} {R : ℝ},
      ContDiffOn ℝ ∞ f (Orientation.endRegion σ R) → ContDiffOn ℝ ∞ g (Orientation.endRegion σ R) →
      ConvergesAtEnd f (fun _ => 0) σ → ConvergesAtEnd g (fun _ => 0) σ →
      ConvergesAtEnd (a • f + b • g) (fun _ => 0) σ := fun hf hg hf' hg' => by
    have h := convergesAtEnd_combination_of_tail hf hg hf' hg' a b
    simp only [smul_zero, add_zero] at h
    exact h
  have hend := fun σ => endRegion_subset_rectangleStrip (h := h) σ
  have h0 : MapsTo (vertexPoint 0) (Orientation.endRegion (-1) N) (rectangleStrip h) :=
    fun q hq => (hN q hq).2.1
  have h1 : MapsTo (vertexPoint h) (Orientation.endRegion (-1) N) (rectangleStrip h) :=
    fun q hq => (hN q hq).2.2
  exact ⟨fun p hp => by simp [f0 p hp, g0 p hp], (fs.const_smul a).add (gs.const_smul b),
    key (fs.mono (hend _)) (gs.mono (hend _)) fl gl,
    key (fs.mono (hend _)) (gs.mono (hend _)) fu gu,
    key (fs.comp (hc.add contDiffOn_const) h0) (gs.comp (hc.add contDiffOn_const) h0) fy gy,
    key (fs.comp (hc.add contDiffOn_const) h1) (gs.comp (hc.add contDiffOn_const) h1) fv gv⟩

/-- The admitted unknowns form a vector space. -/
theorem combination_mem_rectangleSections (hh : 0 < h) {ξ η : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ rectangleSections d h) (hη : η ∈ rectangleSections d h) (a b : ℝ) :
    a • ξ + b • η ∈ rectangleSections d h :=
  ⟨combination_mem_rectangleTargets hh hξ.1 hη.1 a b, fun t =>
    ⟨fun k => by simp [(hξ.2 t).1 k, (hη.2 t).1 k], fun k => by simp [(hξ.2 t).2 k, (hη.2 t).2 k]⟩⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {r r' : StripRep d X}

/-- The operator is linear on smooth functions. -/
theorem rectangleOperator_combination {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {ξ η : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ (rectangleStrip h))
    (hη : ContDiffOn ℝ ∞ η (rectangleStrip h)) (a b : ℝ) :
    rectangleOperator r K h (a • ξ + b • η) =
      a • rectangleOperator r K h ξ + b • rectangleOperator r K h η := by
  funext p
  by_cases hp : p ∈ rectangleStrip h
  · have hd : ∀ {f : ℝ × ℝ → Fin d → ℂ}, ContDiffOn ℝ ∞ f (rectangleStrip h) →
        DifferentiableWithinAt ℝ f strip p := fun hf =>
      (hf.differentiableOn (by simp) p hp).mono_of_mem_nhdsWithin (rectangleStrip_mem_nhdsWithin hp)
    have hu := Orientation.uniqueDiffOn_strip p hp.1
    have e : fderivWithin ℝ (a • ξ + b • η) strip p =
        a • fderivWithin ℝ ξ strip p + b • fderivWithin ℝ η strip p := by
      rw [fderivWithin_add hu ((hd hξ).const_smul a) ((hd hη).const_smul b),
        fderivWithin_const_smul hu (hd hξ), fderivWithin_const_smul hu (hd hη)]
    simp only [Pi.add_apply, Pi.smul_apply, rectangleOperator_of_mem hp, e, add_apply, smul_apply,
      map_add, map_smul]
    module
  · simp [rectangleOperator_of_notMem hp]

/-- The equation with free height, linearised at a rectangle, is onto in the frame `r` and with the
cut-off `χ`. -/
def IsOntoWithHeight (r : StripRep d X) (J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (h : ℝ)
    (χ : ℝ → ℝ) : Prop :=
  ∀ f ∈ rectangleTargets d h, ∃ c : ℝ, ∃ ξ ∈ rectangleSections d h,
    rectangleOperator r (J h) h ξ + c • heightDerivative r J h χ = f

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {H : Set ℝ}
  {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ Tγ Tδ : Set X} {x y v w : X}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)} {χ χ' : ℝ → ℝ}

/-- **The frame does not matter.** -/
theorem IsOntoWithHeight.reframe (hh : 0 < h) (hJ : IsSmoothOverRectangles H J) (hH : h ∈ H)
    (hr : IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u)
    (hr' : IsRectangleFrame r' (J h) h Tα Tβ Tγ Tδ x y v w u) (hs : IsOntoWithHeight r J h χ) :
    IsOntoWithHeight r' J h χ := fun f hf => by
  obtain ⟨c, ξ, hξ, e⟩ := hs _ (reframe_mem_rectangleTargets hh hr' hr hf)
  refine ⟨c, r.reframe r' 0 ξ, reframe_mem_rectangleSections hh hr hr' hξ, ?_⟩
  rw [rectangleOperator_reframe hh hJ hH hr hr' hξ.1,
    heightDerivative_reframe hr.isFramedOn fun p hp => hr.map_eq_map hr' hp,
    ← reframe_reframe_rectangle hr' hr hf.1, ← e]
  funext p
  simp [StripRep.reframe]

/-- **The cut-off does not matter.** -/
theorem IsOntoWithHeight.congr_cutoff {φ : RectangleClass Tα Tβ Tγ Tδ x y v w}
    (hJ : IsSmoothOverRectangles H J) (hH : H ∈ 𝓝 h)
    (hr : IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u)
    (hu : (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) J φ)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J h z q (J h z q w) = -w) (hχ : IsVertexCutoff h χ) (hχ' : IsVertexCutoff h χ')
    (hs : IsOntoWithHeight r J h χ) : IsOntoWithHeight r J h χ' := fun f hf => by
  obtain ⟨c, ξ, hξ, e⟩ := hs f hf
  obtain ⟨η, hη, e'⟩ := exists_rectangleOperator_eq_sub hJ hH hr hu hsq hχ hχ'
  have hh : 0 < h := hu.1.1
  refine ⟨c, (1 : ℝ) • ξ + c • η, combination_mem_rectangleSections hh hξ hη 1 c, ?_⟩
  rw [rectangleOperator_combination hξ.1.2.1 hη.1.2.1, e', ← e]
  module

/-- There are cut-offs for every height. -/
theorem exists_isVertexCutoff (hh : 0 < h) : ∃ χ, IsVertexCutoff h χ := by
  let β : ContDiffBump h := ⟨h / 4, h / 2, by positivity, by linarith⟩
  refine ⟨β, β.contDiff, β.hasCompactSupport, ?_, β.eventuallyEq_one⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hh)] with t ht
  refine β.zero_of_le_dist ?_
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
  show h / 2 ≤ dist t h
  rw [Real.dist_eq, abs_sub_comm]
  linarith [le_abs_self (h - t), le_abs_self t]

/-- **Regularity of a holomorphic rectangle depends on no choice**: the linearised equation with
free height is then onto in every frame and with every cut-off. -/
theorem isRegularRectangle_iff_forall {φ : RectangleClass Tα Tβ Tγ Tδ x y v w}
    (hJ : IsSmoothOverRectangles H J) (hH : H ∈ 𝓝 h)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J h z q (J h z q w) = -w) :
    IsRegularRectangle J φ h u ↔ (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) J φ ∧
      (∃ r, IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u) ∧
      ∀ r χ, IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u → IsVertexCutoff h χ →
        ∀ f ∈ rectangleTargets d h, ∃ c : ℝ, ∃ ξ ∈ rectangleSections d h,
          rectangleOperator r (J h) h ξ + c • heightDerivative r J h χ = f := by
  refine ⟨fun ⟨hu, r, χ, hr, hχ, hs⟩ => ⟨hu, ⟨r, hr⟩, fun r' χ' hr' hχ' => ?_⟩,
    fun ⟨hu, ⟨r, hr⟩, hs⟩ => ?_⟩
  · exact (IsOntoWithHeight.reframe hu.1.1 hJ (mem_of_mem_nhds hH) hr hr' hs).congr_cutoff
      hJ hH hr' hu hsq hχ hχ'
  · obtain ⟨χ, hχ⟩ := exists_isVertexCutoff hu.1.1
    exact ⟨hu, r, χ, hr, hχ, hs r χ hr hχ⟩

end Published5

end
