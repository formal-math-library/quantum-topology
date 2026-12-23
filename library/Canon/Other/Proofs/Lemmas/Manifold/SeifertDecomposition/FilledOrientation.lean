import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ExteriorOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed

/-!
# The orientation of a surgered sphere seen on a decomposed manifold

A homeomorphism of a surgered sphere with a decomposed manifold which near one point carries the
chart of the exterior of the circle to the product over a positive disc of the punctured base
preserves orientations.

## Main results

* `Canon.SeifertDecomposition.isTopologicallyOrientationPreserving_of_exteriorChart`.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.SeifertDecomposition

variable {M N : ClosedOrientedManifold 3} (D : SeifertDecomposition M) {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → N.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}

/-- A homeomorphism which near a point of the exterior carries the chart of the exterior of the
circle to the product over a positive disc preserves orientations. -/
theorem isTopologicallyOrientationPreserving_of_exteriorChart
    (g : L.IsSurgeryGluing N.orientation τ ψ σ) (Φ : N.carrier ≃ₜ M.carrier)
    {c : ℂ → (StandardCollar.surface D.genus).carrier} (hc : IsPositiveDiscChart _ c)
    (hc0 : ∀ i, D.chart i 0 ∉ range c) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ chartCoordDomain)
    (hoff : exteriorChart (solidTorusCoord v) ∉ L.image)
    (hΦ : ∀ᶠ w in 𝓝 v, Φ (ψ (toSphereThree (exteriorChart (solidTorusCoord w)))) =
      D.trivialisation (c (solidTorusCoord w).2, (solidTorusCoord w).1)) :
    IsTopologicallyOrientationPreserving N.orientation M.orientation Φ := by
  have := g.connectedSpace
  set x := exteriorChart (solidTorusCoord v)
  have hoff' : toSphereThree x ∉ L.sphereImage := fun ⟨y, hy, e⟩ =>
    hoff (toSphereThree_injective e ▸ hy)
  set a := (ψ ∘ toSphereThree) ∘ (exteriorChart ∘ solidTorusCoord) with ha
  set b := (fun p : Circle × ℂ => D.trivialisation (c p.2, p.1)) ∘ solidTorusCoord with hb
  have hda : MDifferentiableAt (𝓡 3) (𝓡 3) a v :=
    (((g.exterior_localDiffeomorph _ hoff').mdifferentiableAt (by simp)).comp x
      ((contMDiff_toSphereThree x).mdifferentiableAt (by simp))).comp v
      ((isLocalDiffeomorphAt_exteriorChart_coord hv).mdifferentiableAt (by simp))
  have hoa : PreservesOrientationAt (standardOrientation 3) N.orientation a v :=
    (preservesOrientationAt_of_isPositiveFrame_single (g.exterior_oriented x hoff)).comp
      (f := exteriorChart ∘ solidTorusCoord) (preservesOrientationAt_exteriorChart_coord hv)
      (((g.exterior_localDiffeomorph _ hoff').mdifferentiableAt (by simp)).comp x
        ((contMDiff_toSphereThree x).mdifferentiableAt (by simp)))
      ((isLocalDiffeomorphAt_exteriorChart_coord hv).mdifferentiableAt (by simp))
  have ht := D.isOrientedTube_trivialisation c hc hc0
  -- a neighbourhood on which both maps are continuous and injective
  obtain ⟨U, hU, hvU, hac, hai, hbi, hab⟩ : ∃ U, IsOpen U ∧ v ∈ U ∧ ContinuousOn a U ∧
      InjOn a U ∧ InjOn b U ∧ ∀ w ∈ U, Φ (a w) = b w := by
    have hKo : IsOpen (toSphereThree ⁻¹' L.sphereImageᶜ) :=
      L.isClosed_sphereImage.isOpen_compl.preimage continuous_toSphereThree
    have hcd : ContinuousOn (exteriorChart ∘ solidTorusCoord) chartCoordDomain := fun w hw =>
      (isLocalDiffeomorphAt_exteriorChart_coord hw).contMDiffAt.continuousAt.continuousWithinAt
    obtain ⟨V, hVab, hV, hvV⟩ := _root_.eventually_nhds_iff.1 hΦ
    set W := Metric.ball v 1 ∩ V ∩
      (chartCoordDomain ∩ (exteriorChart ∘ solidTorusCoord) ⁻¹' (toSphereThree ⁻¹' L.sphereImageᶜ))
    have hWinj : InjOn solidTorusCoord W := fun w hw w' hw' e => by
      have e' := congrArg Prod.fst e
      have e'' := congrArg Prod.snd e
      simp only [solidTorusCoord, Complex.ext_iff] at e' e''
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e'
      have hw0 := (PiLp.norm_apply_le (w - v) (0 : Fin 3)).trans_lt (mem_ball_iff_norm.1 hw.1.1)
      have hw0' := (PiLp.norm_apply_le (w' - v) (0 : Fin 3)).trans_lt (mem_ball_iff_norm.1 hw'.1.1)
      simp only [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hw0 hw0'
      obtain rfl : k = 0 := by
        by_contra hk0
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have hb : |(k : ℝ)| * (2 * Real.pi) < 2 := by
          rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_lt]
          constructor <;> linarith
        nlinarith [Real.two_le_pi]
      ext i
      fin_cases i
      exacts [by simpa using hk, e''.1, e''.2]
    refine ⟨W, (isOpen_ball.inter hV).inter (hcd.isOpen_inter_preimage isOpen_chartCoordDomain hKo),
      ⟨⟨mem_ball_self one_pos, hvV⟩, hv, hoff'⟩, fun w hw => ?_,
      fun w hw w' hw' e => hWinj hw hw' (injOn_exteriorChart hw.2.1 hw'.2.1
        (toSphereThree_injective (g.exterior_injective hw.2.2 hw'.2.2 e))),
      fun w hw w' hw' e => hWinj hw hw' (ht.isOpenEmbedding.injective e),
      fun w hw => hVab w hw.1.2⟩
    exact (((g.exterior_localDiffeomorph _ hw.2.2).contMDiffAt.continuousAt.comp
      continuous_toSphereThree.continuousAt).comp
      (hcd.continuousAt (isOpen_chartCoordDomain.mem_nhds hw.2.1))).continuousWithinAt
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun w =>
    (ht.mdifferentiableAt_coord w).continuousAt
  have hA : IsTopologicallyOrientationPreservingAt (standardOrientation 3) N.orientation a v :=
    isTopologicallyOrientationPreservingAt_of_preservesOrientation hU hvU hac hai hda hoa
  have hB : IsTopologicallyOrientationPreservingAt (standardOrientation 3) M.orientation (Φ ∘ a) v :=
    (isTopologicallyOrientationPreservingAt_of_preservesOrientation hU hvU hbc.continuousOn hbi
      (ht.mdifferentiableAt_coord v) (ht.preservesOrientationAt_coord v)).congr
      ((hU.eventually_mem hvU).mono fun w hw => (hab w hw).symm)
  exact isTopologicallyOrientationPreserving_of_at Φ.continuous Φ.injective
    ((isTopologicallyOrientationPreservingAt_comp_iff hU hvU hac hai isOpen_univ (mem_univ _)
      Φ.continuous.continuousOn Φ.injective.injOn hA).1 hB)

end Canon.SeifertDecomposition

end
