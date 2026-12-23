import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.SheetDisc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Switch

/-!
# The level discs of a blown-up trace

The discs that thicken the low discs and the high ones of a blown-up domain, at all levels, form
one family of discs in the trace: a high one meets a low one at a lower level only on the knot, as
the two discs of the domain are disjoint.

## Main results

* `Canon.PropertyR.SurgerySphere.Blowup.exists_levelDiscs`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere.Blowup

open ThinPosition

variable {K : Knot} {S : SurgerySphere K}

/-- No disc is both high and low. -/
private theorem not_isLow_of_isHigh {r : ℝ} {D : LevelDisc K r} (hD : D.IsHigh) : ¬ D.IsLow :=
  fun h => (hD Complex.I ⟨by simp, by simp⟩ (by simp)).not_gt
    (h Complex.I ⟨by simp, by simp⟩ (by simp))

/-- **The level discs of a blown-up trace**: one family with a disc at each regular level at which
the domain has a low disc or a high one. -/
theorem exists_levelDiscs (B : S.Blowup) :
    ∃ 𝒟 : LevelDiscs K S.planar, ∀ r, (∀ t, height K t = r → deriv (height K) t ≠ 0) →
      (∀ z ∈ interior B.domain, (B.toSphere z).1 3 = r →
        fderiv ℝ (fun w => (B.toSphere w).1 3) z ≠ 0) →
      ∀ P, IsLowDisc B.domain (fun z => (B.toSphere z).1 3 - r) P ∨
        IsLowDisc B.domain (fun z => r - (B.toSphere z).1 3) P → ∃ D, D ∈ 𝒟.discs r := by
  let height' : ℂ → ℝ := fun z => (B.toSphere z).1 3
  refine ⟨{ discs := fun r => {D | ∃ Q, (D.IsLow ∧ IsLowDisc B.domain (fun z => height' z - r) Q ∨
              D.IsHigh ∧ IsLowDisc B.domain (fun z => r - height' z) Q) ∧
              D.disc ⊆ B.toSphere '' (Q '' closedBall 0 1)}
            disc_subset := ?_, isHigh_or_isLow := ?_, inter_subset := ?_ },
    fun r hK hreg P hP => ?_⟩
  · rintro r D ⟨Q, hQ, hD⟩
    exact hD.trans (B.image_subset_planar_union (hQ.elim (·.2.toIsSideDisc) (·.2.toIsSideDisc)))
  · rintro r D ⟨Q, hQ, -⟩
    exact (hQ.imp And.left And.left).symm
  · rintro r r' hrr D ⟨Q, hQ, hD⟩ D' ⟨Q', hQ', hD'⟩ hhigh hlow x ⟨hx, hx'⟩
    have hQh := (hQ.resolve_left fun h => not_isLow_of_isHigh hhigh h.1).2
    have hQl := (hQ'.resolve_right fun h => not_isLow_of_isHigh h.1 hlow).2
    obtain ⟨a, ha, rfl⟩ := hD hx
    obtain ⟨b, hb, hab⟩ := hD' hx'
    have hne : b ≠ a := disjoint_iff_forall_ne.1 (hQl.disjoint_image hQh hrr) hb ha
    -- off the frontier the map is injective
    rcases hQh.image_subset ha with hai | haf
    · rcases hQl.image_subset hb with hbi | hbf
      · exact absurd (congrArg Subtype.val (B.isEmbedding_interior.injective
          (a₁ := ⟨b, hbi⟩) (a₂ := ⟨a, hai⟩) hab)) hne
      · exact hab ▸ B.mapsTo_frontier hbf
    · exact B.mapsTo_frontier haf
  · rcases hP with hP | hP
    · obtain ⟨D, hD, hsub⟩ := B.exists_levelDisc_subset_image hK hreg one_ne_zero (P := P)
        (by simpa using hP)
      exact ⟨D, P, .inl ⟨fun z hz him => by simpa using hD z hz him, hP⟩, hsub⟩
    · obtain ⟨D, hD, hsub⟩ := B.exists_levelDisc_subset_image hK hreg (σ := -1) (by norm_num)
        (P := P) (by simpa using hP)
      exact ⟨D, P, .inr ⟨fun z hz him => by simpa using hD z hz him, hP⟩, hsub⟩

end Canon.PropertyR.SurgerySphere.Blowup

end
