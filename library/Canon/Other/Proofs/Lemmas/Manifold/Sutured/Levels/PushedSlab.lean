import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.FilledLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.PushedSphere
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Axis

/-!
# Slabs of the pushed piece

The height of a piece in a window, pulled back by the push of the star and taken negative on the
knot, vanishes exactly on the pushed edge. In a slab that the window allows it is monotone with
the sign of the piece: where the push moves nothing as the piece is, and elsewhere along the axes
of the window.

## Main definitions

* `Canon.Sutured.IsWindowPush.pullHeight`

## Main results

* `Canon.Sutured.IsWindowPush.eventually_isMonotoneSlab_pullHeight`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured.IsWindowPush

open ThinPosition
open scoped Classical

variable {K : Knot} {W : Window K} {P : Piece SphereThree} {U : Set SphereThree}
  {points : Finset ℂ} {m ρ e : ℝ} {Φ : ℂ → ℂ}

/-- The height of the piece at the pulled back point, and `-1` on the knot. -/
def pullHeight (W : Window K) (P : Piece SphereThree) (Φ : ℂ → ℂ) : SphereThree → ℝ :=
  K.1.sphereImage.piecewise (fun _ => -1) fun x => P.height (pullMap W Φ x)

theorem pullHeight_of_notMem {x : SphereThree} (hx : x ∉ K.1.sphereImage) :
    pullHeight W P Φ x = P.height (pullMap W Φ x) :=
  piecewise_eq_of_notMem _ _ _ hx

theorem pullHeight_of_mem {x : SphereThree} (hx : x ∈ K.1.sphereImage) :
    pullHeight W P Φ x = -1 :=
  piecewise_eq_of_mem _ _ _ hx

/-- It vanishes exactly on the pushed edge. -/
theorem setOf_pullHeight_eq_zero :
    {x | pullHeight W P Φ x = 0} = (coreCircle W.tube)ᶜ ∩ pullMap W Φ ⁻¹' P.edge := by
  ext x
  show _ ↔ x ∉ coreCircle W.tube ∧ P.height (pullMap W Φ x) = 0
  rw [show coreCircle W.tube = K.1.sphereImage from W.seifert.1.range_core]
  by_cases hx : x ∈ K.1.sphereImage
  · simp [pullHeight_of_mem hx, hx]
  · simp [pullHeight_of_notMem hx, hx]

/-- A point of the tube is on the knot only on the core. -/
theorem tube_mem_knot_iff {θ : Circle} {w : ℂ} : W.tube (θ, w) ∈ K.1.sphereImage ↔ w = 0 := by
  rw [← W.seifert.1.range_core]
  constructor
  · rintro ⟨z, hz⟩
    exact ((Prod.ext_iff.1 (W.seifert.1.isOpenEmbedding.injective hz)).2).symm
  · rintro rfl
    exact ⟨θ, rfl⟩

/-- In the tube the pulled height is that of the piece at the pushed point. -/
theorem pullHeight_tube {θ : Circle} {w : ℂ} (hw : w ≠ 0) :
    pullHeight W P Φ (W.tube (θ, w)) = P.height (W.tube (θ, Φ w)) := by
  rw [pullHeight_of_notMem (tube_mem_knot_iff.not.2 hw), pullMap,
    tubePush_apply W.seifert.1.isOpenEmbedding.injective]

variable (h : IsWindowPush W P U points m ρ e Φ)
include h

theorem contMDiffOn_pullHeight :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (pullHeight W P Φ) K.1.sphereImageᶜ := fun x hx =>
  (((P.isCompactSide.contMDiff _).comp x (h.isLocalDiffeomorphAt_pullMap
    (show x ∉ coreCircle W.tube by
      rw [show coreCircle W.tube = K.1.sphereImage from W.seifert.1.range_core]
      exact hx)).contMDiffAt).congr_of_eventuallyEq
      (eventually_of_mem ((Link.isClosed_sphereImage K.1).isOpen_compl.mem_nhds hx) fun _ hy =>
        pullHeight_of_notMem hy)).contMDiffWithinAt

omit h in
/-- Where the pulled height is the height of the piece, a slab of the piece gives its vectors. -/
private theorem exists_vector_of_eventuallyEq {σ a b : ℝ}
    (hslab : IsMonotoneSlab levelHeight P.height σ a b) {x : SphereThree}
    (he : pullHeight W P Φ =ᶠ[𝓝 x] P.height) (h0 : pullHeight W P Φ x = 0)
    (hx : levelHeight x ∈ Icc a b) :
    ∃ v : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) levelHeight x v = 1 ∧
      0 < σ * mvfderiv (𝓡 3) (pullHeight W P Φ) x v := by
  obtain ⟨v, hv, hv'⟩ := hslab x (he.eq_of_nhds ▸ h0) hx
  refine ⟨v, hv, ?_⟩
  have e : mvfderiv (𝓡 3) (pullHeight W P Φ) x v = mvfderiv (𝓡 3) P.height x v :=
    DFunLike.congr_fun (he.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) v
  rwa [e]

/-- **The pushed piece is monotone in the slabs of the piece**, widened a little. -/
theorem eventually_isMonotoneSlab_pullHeight {σ a b : ℝ} (hσ : W.Allows σ a b) (hab : a ≤ b)
    (hslab : IsMonotoneSlab levelHeight P.height σ a b) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsMonotoneSlab levelHeight (pullHeight W P Φ) σ (a - δ) (b + δ) := by
  obtain ⟨δ₀, hδ₀, hax⟩ := h.exists_axis
  have hσ0 : σ ≠ 0 := fun h0 => by simpa [h0] using hσ.1
  have hreg : ∀ x : SphereThree, levelHeight x ∈ Icc a b →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) levelHeight x ≠ 0 := fun x hx =>
    PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero fun hx' => by
      have h1 := hσ.2.1 hx
      nlinarith [h1.1, h1.2, W.neg_one_lt_low, W.high_lt_one]
  obtain ⟨δ₁, hδ₁, hwide⟩ := hslab.exists_widen PropertyR.SurgerySphere.contMDiff_sphereHeight
    P.isCompactSide.contMDiff hreg hab
  filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hδ₀),
    nhdsWithin_le_nhds (eventually_le_nhds hδ₁)] with δ hδδ₀ hδδ₁ x h0 hx
  have hwide' := hwide.mono (Icc_subset_Icc (show a - δ₁ ≤ a - δ by linarith)
    (show b + δ ≤ b + δ₁ by linarith))
  have hxK : x ∉ K.1.sphereImage := fun hxK => by simp [pullHeight_of_mem hxK] at h0
  have hKc := (Link.isClosed_sphereImage K.1).isOpen_compl.mem_nhds hxK
  have hemb := W.seifert.1.isOpenEmbedding
  by_cases hr : x ∈ range W.tube
  swap
  · refine exists_vector_of_eventuallyEq hwide' ?_ h0 hx
    have hK' : IsClosed (W.tube '' (univ ×ˢ closedBall 0 1)) :=
      ((isCompact_univ.prod (isCompact_closedBall 0 1)).image hemb.continuous).isClosed
    filter_upwards [hKc, hK'.isOpen_compl.mem_nhds fun h' => hr (image_subset_range _ _ h')]
      with y hy hy'
    rw [pullHeight_of_notMem hy, pullMap, tubePush_eq_self hemb.injective h.eq_self
      fun h' => hy' (image_mono (prod_mono subset_rfl ball_subset_closedBall) h')]
  obtain ⟨⟨θ, w⟩, rfl⟩ := hr
  obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
  have hw : w ≠ 0 := fun e => hxK (tube_mem_knot_iff.2 e)
  rcases hax w hw with hid | ⟨p, -, haxis, hk⟩
  · refine exists_vector_of_eventuallyEq hwide' ?_ h0 hx
    rw [EventuallyEq, ← hemb.map_nhds_eq, eventually_map, nhds_prod_eq]
    filter_upwards [(hid.and (eventually_ne_nhds hw)).prod_inr _] with q ⟨hq, hq0⟩
    rw [pullHeight_tube hq0, hq, id_eq]
  rw [pullHeight_tube hw] at h0
  obtain ⟨k, hk0, hke⟩ := hk _ h0
  obtain ⟨v, hv1, hv2, -⟩ := W.exists_radial (u := s) (w := w) hk0 hσ0 fun hu =>
    haxis.pos hσ hab hδδ₀ hx hu
  obtain ⟨V, hV⟩ := exists_vector_tube W.seifert.1.isLocalDiffeomorph (s, w) v
  refine ⟨V, (hV levelHeight
    ((PropertyR.SurgerySphere.contMDiff_sphereHeight _).mdifferentiableAt (by simp))).trans hv1, ?_⟩
  rw [hV _ ((h.contMDiffOn_pullHeight.contMDiffAt hKc).mdifferentiableAt (by simp))]
  have hev : (fun q : ℝ × ℂ => pullHeight W P Φ (W.tube (Circle.exp q.1, q.2))) =ᶠ[𝓝 (s, w)]
      k ∘ Prod.snd := by
    rw [EventuallyEq, nhds_prod_eq]
    filter_upwards [(hke.and (eventually_ne_nhds hw)).prod_inr _] with q ⟨hq, hq0⟩
    rw [pullHeight_tube hq0]
    exact hq _
  have hkd : DifferentiableAt ℝ k w := by
    by_contra h'
    simp [fderiv_zero_of_not_differentiableAt h'] at hk0
  rw [hev.fderiv_eq, fderiv_comp _ hkd differentiableAt_snd, fderiv_snd]
  exact hv2

end Canon.Sutured.IsWindowPush

end
