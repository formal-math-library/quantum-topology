/-
Wide strips along disjoint arcs.
-/
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Ends
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Squeeze
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.ThinStrip
import Canon.Lemmas.StatementNotions.OpenModuli.Strips
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.LongStrips

/-!
# Widening

The half-plane without the origin is embedded in a thin half-annulus around the half-circle of
radius `3`, whose points stay where they are.

## Main definitions

* `StatementNotions.OpenModuli.mirror`: the reflection of the half-plane.

## Main results

* `StatementNotions.OpenModuli.exists_widening`.
-/

open Set Filter Topology Function Manifold OpenClosedTFT
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The reflection of the plane that keeps the half-plane. -/
def mirrorPlane : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, -v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }

theorem mirrorPlane_mirrorPlane (v : Plane) : mirrorPlane (mirrorPlane v) = v := by
  ext i
  fin_cases i <;> simp [mirrorPlane]

/-- The reflection of the half-plane. -/
def mirror : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 where
  toFun z := ⟨mirrorPlane z.1, z.2⟩
  invFun z := ⟨mirrorPlane z.1, z.2⟩
  left_inv z := Subtype.ext (mirrorPlane_mirrorPlane z.1)
  right_inv z := Subtype.ext (mirrorPlane_mirrorPlane z.1)
  contMDiff_toFun := FurtherNotions.RelativeHandlebody.isSmoothDomain_halfSpace.contMDiff_of_comp
    (mirrorPlane.contDiff.contMDiff.comp (𝓡∂ 2).contMDiff)
  contMDiff_invFun := FurtherNotions.RelativeHandlebody.isSmoothDomain_halfSpace.contMDiff_of_comp
    (mirrorPlane.contDiff.contMDiff.comp (𝓡∂ 2).contMDiff)

theorem coe_mirror (z : EuclideanHalfSpace 2) : (mirror z).1 = mirrorPlane z.1 := rfl

theorem norm_mirror (z : EuclideanHalfSpace 2) : ‖(mirror z).1‖ = ‖z.1‖ := by
  rw [coe_mirror]
  simp [EuclideanSpace.norm_eq, mirrorPlane]

/-- The reflection reverses orientation. -/
theorem preservesAt_mirror (z : EuclideanHalfSpace 2) :
    planeOrientation.PreservesAt (-planeOrientation) mirror z := by
  have h1 := HalfSpace.hasMFDerivWithinAt_symm_comp
    ((mirrorPlane.hasMFDerivAt.comp z (𝓡∂ 2).hasMFDerivAt).hasMFDerivWithinAt (s := univ))
    (show 0 ≤ mirrorPlane z.1 0 from z.2) fun y _ => show 0 ≤ mirrorPlane y.1 0 from y.2
  have h2 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) mirror z mirrorPlane :=
    (h1.hasMFDerivAt univ_mem).congr_of_eventuallyEq (.of_forall fun y => ((𝓡∂ 2).left_inv _).symm)
  have h3 : 0 < complexSign planeI := by simp [complexSign, planeI]
  have h4 : IsComplexOrientation (-planeOrientation) fun _ => -planeI := fun _ =>
    (if_neg (by simp [complexSign, planeI])).symm
  have h5 : ∀ v, (-planeI) ((-planeI) v) = -v := fun v => by
    rw [neg_apply, neg_apply, map_neg, planeI_planeI,
      neg_neg]
  refine (isComplexOrientation_planeOrientation h3).preservesAt h4 (fun _ => planeI_planeI)
    (fun _ => h5) ?_ fun v => ⟨0, 1, one_pos, ?_⟩
  · rw [h2.mfderiv]
    exact LeftInverse.injective mirrorPlane_mirrorPlane
  · rw [h2.mfderiv, zero_smul, one_smul, zero_add]
    show mirrorPlane (planeI v) = -planeI (mirrorPlane v)
    ext i
    fin_cases i <;> simp [mirrorPlane, planeI]

/-- **The half-plane without the origin** is embedded in a thin half-annulus around the half-circle
of radius `3`, whose points do not move. -/
theorem exists_widening {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∃ W : EuclideanHalfSpace 2 → EuclideanHalfSpace 2,
      (∀ z, z.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ W z) ∧
      (∀ z, z.1 ≠ 0 → planeOrientation.PreservesAt planeOrientation W z) ∧
      (∀ z w, z.1 ≠ 0 → w.1 ≠ 0 → W z = W w → z = w) ∧
      (∀ z, z.1 ≠ 0 → ‖(W z).1‖ ∈ Ioo (3 - δ) (3 + δ)) ∧ ∀ z, ‖z.1‖ = 3 → W z = z := by
  obtain ⟨q, hq, hqi, hqo, hqr, hqid, hqbig⟩ :=
    exists_halfPlaneSqueeze (c := 3 + δ / 2) (b := 3 + δ) (by linarith) (by linarith)
  obtain ⟨p, hp, hpi, hpo, hpr, hpid, -⟩ :=
    exists_halfPlaneSqueeze (c := 8 / (3 - δ / 2)) (b := 8 / (3 - δ)) (div_pos (by norm_num)
      (by linarith)) (div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith))
  have hp0 : ∀ z : EuclideanHalfSpace 2, z.1 ≠ 0 → (p z).1 ≠ 0 := fun z hz h => by
    have h2 : p (p z) = p z := hpid _ (by rw [h, norm_zero]; exact (div_pos (by norm_num)
      (by linarith)).le)
    exact hz ((hpi h2) ▸ h)
  have ht0 : ∀ z : EuclideanHalfSpace 2, z.1 ≠ 0 → (halfTurn z).1 ≠ 0 := fun z hz => by
    rw [← norm_ne_zero_iff, norm_halfTurn]
    exact div_ne_zero (by norm_num) (norm_ne_zero_iff.2 hz)
  have hl : ∀ z : EuclideanHalfSpace 2, z.1 ≠ 0 →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (p ∘ halfTurn) z := fun z hz =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_halfTurn hz) (hp _)
  have hl' : ∀ z : EuclideanHalfSpace 2, z.1 ≠ 0 →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (halfTurn ∘ p ∘ halfTurn) z := fun z hz =>
    IsLocalDiffeomorphAt.comp _ _ (hl z hz) (isLocalDiffeomorphAt_halfTurn (hp0 _ (ht0 z hz)))
  have hd : ∀ {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {z},
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f z → MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f z :=
    fun h => h.mdifferentiableAt (by simp)
  have hn : ∀ z : EuclideanHalfSpace 2, z.1 ≠ 0 → 3 - δ < ‖(halfTurn (p (halfTurn z))).1‖ :=
    fun z hz => by
      have h2 : ‖(p (halfTurn z)).1‖ < 8 / (3 - δ) := hpr.le (mem_range_self _)
      rw [norm_halfTurn, lt_div_iff₀ (norm_pos_iff.2 (hp0 _ (ht0 z hz)))]
      rwa [lt_div_iff₀' (by linarith)] at h2
  refine ⟨q ∘ halfTurn ∘ p ∘ halfTurn, fun z hz => IsLocalDiffeomorphAt.comp _ _ (hl' z hz) (hq _),
    fun z hz => ?_, fun z w hz hw h => ?_, fun z hz => ⟨?_, ?_⟩, fun z hz => ?_⟩
  · have h2 : planeOrientation.PreservesAt planeOrientation (p ∘ halfTurn) z :=
      (hpo _).comp (preservesAt_halfTurn hz) (hd (hp _)) (hd (isLocalDiffeomorphAt_halfTurn hz))
    have h3 : planeOrientation.PreservesAt planeOrientation (halfTurn ∘ p ∘ halfTurn) z :=
      .comp (f := p ∘ halfTurn) (preservesAt_halfTurn (hp0 _ (ht0 z hz))) h2
        (hd (isLocalDiffeomorphAt_halfTurn (hp0 _ (ht0 z hz)))) (hd (hl z hz))
    exact (hqo _).comp h3 (hd (hq _)) (hd (hl' z hz))
  · have h2 := congrArg halfTurn (hqi h)
    simp only [comp_apply, halfTurn_halfTurn (hp0 _ (ht0 z hz)),
      halfTurn_halfTurn (hp0 _ (ht0 w hw))] at h2
    have h3 := congrArg halfTurn (hpi h2)
    rwa [halfTurn_halfTurn hz, halfTurn_halfTurn hw] at h3
  · show 3 - δ < ‖(q (halfTurn (p (halfTurn z)))).1‖
    rcases le_or_gt ‖(halfTurn (p (halfTurn z))).1‖ (3 + δ / 2) with h2 | h2
    · rw [hqid _ h2]
      exact hn z hz
    · linarith [hqbig _ h2]
  · exact hqr.le (mem_range_self _)
  · have h2 : p (halfTurn z) = halfTurn z := hpid _ (by
      rw [norm_halfTurn, hz]
      exact (div_le_div_iff_of_pos_left (by norm_num) (by norm_num) (by linarith)).2 (by linarith))
    rw [comp_apply, comp_apply, comp_apply, h2, halfTurn_halfTurn (by
      rintro h
      rw [h, norm_zero] at hz
      norm_num at hz)]
    exact hqid _ (by linarith)

end StatementNotions.OpenModuli
