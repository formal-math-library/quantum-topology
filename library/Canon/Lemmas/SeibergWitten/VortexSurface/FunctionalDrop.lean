/-
The functional at the monopoles of a contact form.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.SeibergWitten.VortexSurface.EnergyLevels
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The functional between monopoles

For a large perturbation `r` the values of the monopoles of a contact form are nearly `-π r` times
the actions of the generators. So between two of them, or gauge transforms of them, whose flow is
not negative, the functional drops by at most a multiple of `r`.

## Main result

* `SeibergWitten.VortexSurface.IsFlatPath.exists_functional_lt`
-/

open EmbeddedContact EmbeddedContact.Flat Filter Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Manifold Topology

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type}
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}

/-- **The drop of the functional** between monopoles whose flow is not negative. -/
theorem IsFlatPath.exists_functional_lt (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hP : IsFlatPath P o α α' v L₁ T)
    (hx : IsVortexFamily P α' v c T g x k) :
    ∃ D : ℝ, ∀ᶠ r in atTop, ∀ m m' : GeneratorBelow α Γ L, ∀ g ∈ gaugeGroup Y,
      0 ≤ (P.datum r).flow (x r m)
          (gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g (x r m')) →
        (P.datum r).functional (x r m) < (P.datum r).functional
          (gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g (x r m')) + D * r := by
  have : Finite (GeneratorBelow α Γ L) :=
    have := (finite_setOf_action_le hα hn L).to_subtype
    .of_injective (fun m => (⟨m.1.1, m.1.2.1.1, m.2.le⟩ : {q | Manifold3.IsOrbitSet α q ∧
      EmbeddedContact.action α q ≤ L})) fun m m' h => Subtype.ext (Subtype.ext (congrArg (·.1) h))
  have h1 := eventually_all.2 hx.eventually_isMonopole
  have h2 : ∀ᶠ r in atTop, ∀ m, |reebEnergy P α' c (x r m)| ≤ |L| + 1 := by
    refine eventually_all.2 fun m => ?_
    have h3 : |EmbeddedContact.action α m.1.1| < |L| + 1 := by
      rw [abs_of_nonneg action_nonneg]
      exact lt_add_of_lt_of_nonneg (m.2.trans_le (le_abs_self L)) zero_le_one
    exact ((hx.tendsto_reebEnergy m).abs.eventually_lt_const h3).mono fun r => le_of_lt
  refine ⟨2 * (Real.pi * (|L| + |c| + 2)) + 1, ?_⟩
  filter_upwards [h1, h2, eventually_gt_atTop 0, hP.toIsReebPath.exists_abs_sub_reebEnergy_le c
    (finite_singleton 0) (|L| + 1) one_pos] with r h1 h2 hr ⟨δ, hδ, h3⟩ m m' g hg hf
  -- the values
  have h4 (m : GeneratorBelow α Γ L) :
      |(P.datum r).value (x r m) (k m)| ≤ Real.pi * (|L| + |c| + 2) * r := by
    have h5 := h3 _ (P.datum r).isTame (SliceDatum.isSmallChange_perturbation hδ) (x r m) (k m)
      (h1 m).1 (h1 m).2.2 0 rfl (.inr (le_of_abs_le (h2 m)))
    rw [add_zero] at h5
    have h6 : |(Real.pi * r)⁻¹ * -(P.datum r).value (x r m) (k m)| ≤ |L| + |c| + 2 := by
      have h7 := abs_le.1 h5
      have h8 := abs_le.1 (h2 m)
      refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le c, le_abs_self c, abs_nonneg L]
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 (mul_pos Real.pi_pos hr)),
      inv_mul_le_iff₀ (mul_pos Real.pi_pos hr)] at h6
    linarith
  obtain ⟨l, hl, h5⟩ := (h1 m').2.2.gaugeField (h1 m').1.smooth hg
  have h6 := (h1 m).2.2.sub_eq_flow hl (h1 m).1.smooth (isSmoothField_gaugeField
    (SeibergWitten.contMDiff_direction (P.datum r).isLocalFrameOn (P.datum r).field
      (P.datum r).contMDiff_field (P.datum r).field_ne_zero) hg (h1 m').1.smooth)
  have h7 : 0 ≤ (k m : ℝ) - l := by exact_mod_cast hf.trans_eq h6.symm
  have h8 := abs_le.1 (h4 m)
  have h9 := abs_le.1 (h4 m')
  rw [← h5] at h9
  simp only [SliceDatum.value] at h8 h9
  have h11 : 0 ≤ 2 * Real.pi ^ 2 * k m - 2 * Real.pi ^ 2 * l := by
    rw [← mul_sub]
    exact mul_nonneg (by positivity) h7
  linarith

end SeibergWitten.VortexSurface
