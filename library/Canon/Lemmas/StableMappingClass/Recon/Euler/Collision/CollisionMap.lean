/-
The collision map into a curve with two near points in a disc.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Assemble
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Body
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Coordinates

/-!
# The collision map

For a map `H` of curves with discs and a small `t` the collision map is `H` on the curve and
`w ↦ t w` into the disc on the sphere.  Outside the discs at the pair of the mark and infinity it
is injective, `C¹` and almost conformal.

## Main definitions

* `StableMappingClass.Recon.DiscCurve.collisionMap`.

## Main results

* `DiscCurve.exists_isOpen_collisionMap`.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace DiscCurve

variable {g m : ℕ} {i : Fin (m + 1)} {D D' : DiscCurve g (m + 1) i}

/-- The coordinates of the disc are injective. -/
theorem point_injOn (D : DiscCurve g (m + 1) i) : InjOn D.point (closedBall 0 2) :=
  D.chart.symm.injOn.mono D.closedBall_subset

/-- The inclusion of the disc is continuous. -/
theorem continuousOn_point (D : DiscCurve g (m + 1) i) : ContinuousOn D.point (closedBall 0 2) :=
  D.chart.continuousOn_symm.mono D.closedBall_subset

/-- The map from the curve with a sphere at the mark to the curve with a further point. -/
def collisionMap (H : D.curve.carrier ≃ₜ D'.curve.carrier) (t : ℂ) :
    D.curve.carrier ⊕ OnePoint ℂ → D'.curve.carrier :=
  Sum.elim H fun y => D'.point (t * chartZero y)

/-- The collision map at the finite points of the sphere. -/
theorem collisionMap_coe (H : D.curve.carrier ≃ₜ D'.curve.carrier) (t w : ℂ) :
    collisionMap H t (Sum.inr (w : OnePoint ℂ)) = D'.point (t * w) :=
  congrArg (fun v => D'.point (t * v)) (chartZero_coe w)

/-- The collision map is almost conformal and injective near the core. -/
theorem exists_isOpen_collisionMap {H : D.curve.carrier ≃ₜ D'.curve.carrier} {ε : ℝ}
    (hH : IsDiscMap ε H) (hε : 0 ≤ ε) {t : ℂ} (ht0 : t ≠ 0) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : 8 * ‖t‖ < r ^ 2) {ζ : Fin (m + 1) → OpenPartialHomeomorph D.curve.carrier ℂ} :
    ∃ U, IsOpen U ∧ core (D.bubbleCoord ζ ∘ Sum.inl) r ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (collisionMap H t) U ∧ InjOn (collisionMap H t) U ∧
      HasDilatationLE (collisionMap H t) (core (D.bubbleCoord ζ ∘ Sum.inl) r) ε := by
  obtain ⟨hH1, hH2, -, hHd⟩ := hH
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have : Nonempty D.curve.carrier := ⟨D.curve.mark i⟩
  have hl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : D.curve.carrier → _ ⊕ OnePoint ℂ) :=
    (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero
  have hrr : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inr : OnePoint ℂ → D.curve.carrier ⊕ _) :=
    (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero
  set K := D.point '' closedBall 0 (r / 2)
  set V := {w : ℂ | ‖t * w‖ < r / 2}
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (D.continuousOn_point.mono (closedBall_subset_closedBall (by linarith)))).isClosed
  have hVo : IsOpen V := isOpen_lt (continuous_const.mul continuous_id).norm continuous_const
  set h := collisionMap H t
  set U : Set (D.curve.carrier ⊕ OnePoint ℂ) :=
    Sum.inl '' Kᶜ ∪ Sum.inr '' (((↑) : ℂ → OnePoint ℂ) '' V)
  have hUo : IsOpen U := (IsOpenEmbedding.inl.isOpenMap _ hKc.isOpen_compl).union
    (IsOpenEmbedding.inr.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo))
  have hcore : core (D.bubbleCoord ζ ∘ Sum.inl) r ⊆ U := by
    rintro p hp
    rcases (mem_core_inl_iff hr).1 hp with ⟨x, rfl, hx⟩ | ⟨w, rfl, hw⟩
    · exact Or.inl ⟨x, fun hK => hx (image_mono (closedBall_subset_ball (by linarith)) hK), rfl⟩
    · refine Or.inr ⟨_, ⟨w, ?_, rfl⟩, rfl⟩
      show ‖t * w‖ < r / 2
      rw [norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left hw htn.le]
  have hloc : ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h p ∧ HasDilatationLE h {p} ε := by
    rintro _ (⟨x, -, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
    · exact contMDiffAt_and_hasDilatationLE_of_comp_embedding hl IsOpenEmbedding.inl
        hH1.contMDiffAt (hH2.mono (subset_univ _) le_rfl)
    · set η := chartZero.lift_openEmbedding (IsOpenEmbedding.inr (X := D.curve.carrier))
      have hη : η ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (D.curve.carrier ⊕ OnePoint ℂ) :=
        lift_openEmbedding_mem_maximalAtlas hrr _
          (IsManifold.subset_maximalAtlas chartZero_mem_atlas)
      have hs : Sum.inr (w : OnePoint ℂ) ∈ η.source :=
        mem_image_of_mem _ (by simp [chartZero_source])
      have hval : ∀ v : ℂ, η (Sum.inr (v : OnePoint ℂ)) = v := fun v => by
        rw [OpenPartialHomeomorph.lift_openEmbedding_apply, chartZero_coe]
      have htw : ‖t * w‖ ≤ 2 := (show ‖t * w‖ < r / 2 from hw).le.trans (by linarith)
      have hτd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun v : ℂ => t * v :=
        mdifferentiable_iff_differentiable.2 (differentiable_id.const_mul t)
      have hc : ContinuousAt h (Sum.inr (w : OnePoint ℂ)) := by
        have h1 : ContinuousAt (fun q => D'.point (t * η q)) (Sum.inr (w : OnePoint ℂ)) := by
          refine ContinuousAt.comp (g := D'.point) ?_
            (continuousAt_const.mul (η.continuousAt hs))
          rw [hval]
          exact D'.chart.continuousAt_symm (D'.closedBall_subset (mem_closedBall_zero_iff.2 htw))
        refine h1.congr ?_
        filter_upwards [η.open_source.mem_nhds hs]
        rintro _ ⟨y, hy, rfl⟩
        rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
        rfl
      refine contMDiffAt_and_hasDilatationLE_of_comp_eq (φ := η) (F := D'.chart)
        (τ := fun v => t * v) (isLocalDiffeomorphAt_of_mem_maximalAtlas hη hs)
        (isLocalDiffeomorphAt_of_mem_maximalAtlas D'.chart_mem ?_) (contDiff_const.mul contDiff_id)
        (hasDilatationLE_of_isOpenEmbedding hτd
          (Homeomorph.mulLeft₀ t ht0).isOpenEmbedding univ hε) hc ?_
      · simp only [h, collisionMap_coe]
        exact (D'.chart_point htw).1
      · have hev : ∀ᶠ q in 𝓝 (Sum.inr (w : OnePoint ℂ)), q ∈ η.source ∧ ‖t * η q‖ < 2 := by
          refine (eventually_of_mem (η.open_source.mem_nhds hs) fun q hq => hq).and ?_
          have hlt : ‖t * η (Sum.inr (w : OnePoint ℂ))‖ < 2 := by
            rw [hval]
            exact (show ‖t * w‖ < r / 2 from hw).trans_le (by linarith)
          exact (continuousAt_const.mul (η.continuousAt hs)).norm.eventually
            (gt_mem_nhds hlt)
        filter_upwards [hev]
        rintro _ ⟨⟨y, hy, rfl⟩, hn⟩
        obtain ⟨v, rfl⟩ := chartZero_source ▸ hy
        rw [hval] at hn ⊢
        simp only [h, collisionMap_coe]
        exact (D'.chart_point hn.le).2
  refine ⟨U, hUo, hcore, fun p hp => (hloc p hp).1.contMDiffWithinAt, ?_,
    fun p hp => (hloc p (hcore hp)).2 p rfl⟩
  have hmix : ∀ x ∈ Kᶜ, ∀ w ∈ V, h (Sum.inl x) ≠ h (Sum.inr (w : OnePoint ℂ)) := by
    intro x hx w hw he
    have hw' : ‖t * w‖ < r / 2 := hw
    simp only [h, collisionMap_coe] at he
    rw [← hHd _ (by linarith)] at he
    exact hx ⟨t * w, mem_closedBall_zero_iff.2 hw'.le, (H.injective he).symm⟩
  rintro _ (⟨x, hx, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩) _
    (⟨x', hx', rfl⟩ | ⟨_, ⟨w', hw', rfl⟩, rfl⟩) he
  · exact congrArg Sum.inl (H.injective he)
  · exact absurd he (hmix x hx w' hw')
  · exact absurd he.symm (hmix x' hx' w hw)
  · simp only [h, collisionMap_coe] at he
    have hm : ∀ v ∈ V, t * v ∈ closedBall (0 : ℂ) 2 := fun v hv =>
      mem_closedBall_zero_iff.2 ((show ‖t * v‖ < r / 2 from hv).le.trans (by linarith))
    rw [mul_left_cancel₀ ht0 (D'.point_injOn (hm w hw) (hm w' hw') he)]

end DiscCurve

end StableMappingClass.Recon
