/-
The peripheral structure of every fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.MeridianTurn
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelCrossMeridian

/-!
# The peripheral structure from a model

A block model with irrational parameters has no cusps, and in it the meridians have infinite order
and turn once about their edges.  So its axes give a peripheral structure, a fact about the
covering alone.

## Main result

* `FundamentalShadowLink.exists_periphery`.
-/

noncomputable section

open Set Topology Filter Metric Hyperbolic Hyperbolic.Branched
open UniformSpace (Completion)

namespace FundamentalShadowLink

universe u

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- **Every fundamental shadow link has a peripheral structure.** -/
theorem exists_periphery {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E]
    {p : E → D.Complement} (hp : IsCoveringMap p) (hsurj : Function.Surjective p) :
    ∃ ι : Type u, Nonempty (D.Periphery hp ι) := by
  obtain ⟨a, hirr, -, ⟨B⟩⟩ := D.exists_irrational_blockModel one_pos
  have := B.compactSpace_of_ne_zero fun c => (hirr c).ne_zero
  have hsm := hasSmoothChart_smoothInclusion B.toSpace B.isConeManifold_space
  have := hp.locallyPathConnectedSpace
  have h := isLiftCover B.toSpace hsm hp hsurj
  have hrange := range_smoothInclusion_comp B.toSpace hsurj
  have hle : deckTransformations p ≤ deckTransformations (smoothInclusion B.toSpace ∘ p) :=
    fun φ hφ => congrArg (smoothInclusion B.toSpace ∘ ·) hφ
  obtain ⟨dev, hdev⟩ := exists_dev h
  refine exists_periphery_of_coneManifold B.toSpace hp (fun c => (hirr c).ne_zero) h hrange
    (fun y hy => exists_meridianFree_chart B.toSpace B.isConeManifold_space hp h hrange
      (B.not_isOfFinOrder_meridian hp hirr h) hy) hle
    (B.exists_isTurn_meridian hp hirr h hrange hle)
    (B.exists_meridian_fixes hp hirr h hrange hle) (fun L k l m hkl hkm hlm => ?_)
    fun L i m him => BlockModel.meridian_cross_ne hp hdev L him
  obtain ⟨φ, hφ⟩ := BlockModel.exists_develop (Y := B) hp hdev L
  have hhol : ∀ ψ : deckTransformations p, ∃ G : Hyperbolic.UpperHalfSpace ≃ᵢ
      Hyperbolic.UpperHalfSpace, ∀ x, dev (ψ.1 x) = G (dev x) := fun ψ =>
    (exists_isometry_dev_eq h hdev (dev' := fun x => dev (ψ.1 x)) fun x => by
      obtain ⟨U, hU, hd⟩ := hdev (ψ.1 x)
      exact ⟨ψ.1 ⁻¹' U, ψ.1.continuous.continuousAt.preimage_mem_nhds hU,
        fun q hq q' hq' => (hd _ hq _ hq').trans
          (congrArg₂ dist (congrFun (hle ψ.2) q) (congrFun (hle ψ.2) q'))⟩)
  obtain ⟨G, hG⟩ := hhol (PieceLift.meridian hp L k l)
  obtain ⟨G', hG'⟩ := hhol (PieceLift.meridian hp L k m)
  exact ⟨fun heq => one_ne_zero (BlockModel.eq_zero_of_meridian_zpow_eq hp hdev hφ hirr hkl hkm
      hlm hG hG' (n := 1) (r := 1) (by rw [zpow_one, zpow_one, heq])).1,
    fun heq => one_ne_zero (BlockModel.eq_zero_of_meridian_zpow_eq hp hdev hφ hirr hkl hkm hlm
      hG hG' (n := 1) (r := -1) (by rw [zpow_one, zpow_neg_one, heq])).1⟩

end FundamentalShadowLink
