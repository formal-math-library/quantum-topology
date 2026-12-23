/-
Complex structures carried along a smooth family of diffeomorphisms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Image
import Canon.Lemmas.Manifold.FamilyInverse

/-!
# Complex structures along a family of diffeomorphisms

A smooth family `φ` of diffeomorphisms carries a complex structure to a family of complex
structures.  Read through the stages, the charts are coordinates of any path of pointed curves
with these structures, and their speed along the velocity of the family vanishes, so off the
points the velocity is a motion of the path.  Marked points and rays play no part.

## Main results

* `Manifold.contMDiff_symm_of_family`: the inverses are jointly smooth.
* `FarTopology.ConformalBlocks.flowSpeed_family`: no speed along the velocity.
* `FarTopology.ConformalBlocks.isCoordinateFamilyAt_family`: the coordinates.
* `FarTopology.ConformalBlocks.exists_coordinateFamily_speed_family`: the motion off the points.
-/

open Set Filter Topology BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

/-- The inverses of the stages of a smooth family of diffeomorphisms are jointly smooth. -/
theorem Manifold.contMDiff_symm_of_family {X Y : BordismB.ClosedOrientedManifold 2}
    {φ : ℝ → X.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.carrier}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × X.carrier => φ q.1 q.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × Y.carrier => (φ q.1).symm q.2 := by
  let θ : ℝ → X.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X.carrier := fun τ => (φ τ).trans (φ 0).symm
  have hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × X.carrier => θ q.1 q.2 :=
    (φ 0).symm.contMDiff.comp hφ
  rintro ⟨t, y⟩
  have h := Manifold.contMDiffAt_symm_family hθ (t := t) (y := (φ 0).symm y)
    BoundarylessManifold.isInteriorPoint
  refine (h.comp (t, y) (f := fun q : ℝ × Y.carrier => (q.1, (φ 0).symm q.2))
    ((contMDiff_fst.prodMk ((φ 0).symm.contMDiff.comp contMDiff_snd)) (t, y))
      ).congr_of_eventuallyEq (.of_forall fun q => ?_)
  show _ = (φ q.1).symm ((φ 0) ((φ 0).symm q.2))
  rw [(φ 0).apply_symm_apply]

namespace FarTopology.ConformalBlocks

variable {S T : MarkedSurface} {m : ℕ}
  {φ : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun q : ℝ × S.surface.carrier => φ q.1 q.2)

include hφ in
/-- **A function read through the stages has no speed along the velocity** of the family. -/
theorem flowSpeed_family {f : S.surface.carrier → ℂ} {t : ℝ} {y : T.surface.carrier}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f ((φ t).symm y)) :
    PointedCurve.flowSpeed (fun τ y' => f ((φ τ).symm y')) t
      (fun w => mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun τ => φ τ ((φ t).symm w)) t (1 : ℝ)) y = 0 := by
  set x := (φ t).symm y with hx
  have hG := Manifold.contMDiff_symm_of_family hφ
  have hy : φ t x = y := (φ t).apply_symm_apply y
  have hH : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ)
      (fun q : ℝ × T.surface.carrier => f ((φ q.1).symm q.2)) (t, y) :=
    MDifferentiableAt.comp (t, y) hf (hG.mdifferentiableAt (by simp))
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun τ => φ τ x) t :=
    (hφ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      ((fun q : ℝ × T.surface.carrier => f ((φ q.1).symm q.2)) ∘ fun τ => (τ, φ τ x))
      t (1 : ℝ) = 0 := by
    rw [show ((fun q : ℝ × T.surface.carrier => f ((φ q.1).symm q.2)) ∘
      fun τ => (τ, φ τ x)) = fun _ => f x from
        funext fun τ => congrArg f ((φ τ).symm_apply_apply x), mfderiv_const]
    rfl
  have hpr : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun τ => (τ, φ τ x)) t :=
    mdifferentiableAt_id.prodMk hγ
  have h1 := (mfderiv_comp_apply (x := t) (f := fun τ => (τ, φ τ x))
    (show MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ)
      (fun q : ℝ × T.surface.carrier => f ((φ q.1).symm q.2)) (t, φ t x) from hy.symm ▸ hH)
    hpr (1 : ℝ)).symm.trans h0
  rw [show mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun τ => (τ, φ τ x)) t =
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id t).prod (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun τ => φ τ x) t) from
      mdifferentiableAt_id.mfderiv_prod hγ, hy, mfderiv_prod_eq_add_apply hH] at h1
  refine Eq.trans ?_ h1
  simp only [PointedCurve.flowSpeed, mfderiv_eq_fderiv, mfderiv_id]
  rfl

variable {C : ComplexStructure S.surface}
  {hor : ∀ τ, S.surface.orientation.Preserves T.surface.orientation (φ τ)}
  {d : ℝ → PointedCurve T m} (hd : ∀ τ, (d τ).complexStructure = C.image (φ τ) (hor τ))

include hφ hd in
/-- **A chart read through the stages is a coordinate** of a path with the carried structures. -/
theorem isCoordinateFamilyAt_family (t : ℝ) (y : T.surface.carrier) :
    PointedCurve.IsCoordinateFamilyAt d
      (fun τ y' => (chartAt ℂ (M := C.Curve) ((φ t).symm y) : S.surface.carrier → ℂ)
        ((φ τ).symm y')) t y := by
  set χ := chartAt ℂ (M := C.Curve) ((φ t).symm y)
  have hG := Manifold.contMDiff_symm_of_family hφ
  have hmem : (φ t).symm y ∈ χ.source := mem_chart_source ℂ (M := C.Curve) _
  have hχ := C.contMDiffOn_chart χ (chart_mem_atlas ℂ (M := C.Curve) _)
  refine ⟨(fun q : ℝ × T.surface.carrier => (φ q.1).symm q.2) ⁻¹' χ.source,
    hG.continuous.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hmem),
    hχ.comp hG.contMDiffOn subset_rfl, fun τ w hw => ?_, ?_⟩
  · rw [hd τ]
    exact MDifferentiableAt.comp (M := (C.image (φ τ) (hor τ)).Curve) (M' := C.Curve) w
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ (M := C.Curve) _) hw)
      ((C.imageEquiv (φ τ) (hor τ)).symm.mdifferentiable (by simp) w)
  · obtain ⟨A, hA, -⟩ := C.preservesAt_chart χ (chart_mem_atlas ℂ (M := C.Curve) _) _ hmem
    have hdχ : MDifferentiableAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ)
        (χ : S.surface.carrier → ℂ) ((φ t).symm y) :=
      (hχ.contMDiffAt (χ.open_source.mem_nhds hmem)).mdifferentiableAt (by simp)
    show Function.Bijective
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ((χ : S.surface.carrier → ℂ) ∘ (φ t).symm) y)
    have e := mfderiv_comp y (g := (χ : S.surface.carrier → ℂ)) (f := (φ t).symm) hdχ
      ((φ t).symm.mdifferentiable Morphism.infty_ne_zero y)
    refine Eq.mpr (congrArg (fun L => Function.Bijective (DFunLike.coe L)) e) ?_
    have hA' : Function.Bijective
        (mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) χ ((φ t).symm y)) := by
      rw [show (mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) χ ((φ t).symm y) : _ → _) = A from
        funext fun v => (hA v).symm]
      exact A.bijective
    exact hA'.comp
      ((φ t).symm.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero y).bijective

include hφ hd in
/-- **Off the points the velocity of the family is a motion** of a path with the carried
structures: the charts read through the stages have no speed along it. -/
theorem exists_coordinateFamily_speed_family (t : ℝ) (y : T.surface.carrier) :
    ∃ z, PointedCurve.IsCoordinateFamilyAt d z t y ∧
      ∃ W ∈ 𝓝 y, (d t).complexStructure.IsHolomorphicOn (PointedCurve.flowSpeed z t
        fun w => mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun τ => φ τ ((φ t).symm w)) t (1 : ℝ)) W := by
  set χ := chartAt ℂ (M := C.Curve) ((φ t).symm y)
  refine ⟨_, isCoordinateFamilyAt_family hφ hd t y, (φ t).symm ⁻¹' χ.source,
    (φ t).symm.continuous.continuousAt.preimage_mem_nhds
      (χ.open_source.mem_nhds (mem_chart_source ℂ (M := C.Curve) _)), fun w hw => ?_⟩
  refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [((φ t).symm.continuous.tendsto w).eventually (χ.open_source.mem_nhds hw)]
    with w' hw'
  exact flowSpeed_family hφ ((C.contMDiffOn_chart χ
    (chart_mem_atlas ℂ (M := C.Curve) _)).contMDiffAt (χ.open_source.mem_nhds hw')
      |>.mdifferentiableAt (by simp))

end FarTopology.ConformalBlocks

end
