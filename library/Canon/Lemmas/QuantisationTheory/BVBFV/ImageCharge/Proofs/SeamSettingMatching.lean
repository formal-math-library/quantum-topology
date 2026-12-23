/-
Gauge fixings adapted to a seam with prescribed values on the boundary.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.Proofs.SeamMatching
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamSetting

/-!
# Adapted gauge fixings with given values on the boundary

For the geometry of a seam, every pair of gauge fixings of the pieces has an adapted one whose
representatives and propagators restrict to the boundary as theirs do.

## Main definitions

* `QuantisationTheory.BVBFV.HasBoundaryValuesOf`: the values of a gauge fixing on the boundary.

## Main results

* `QuantisationTheory.BVBFV.IsSeamGeometry.exists_hasSeamGerms_matching`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- **The gauge fixing `g` has the values of `h` on the boundary**: the representatives restrict to
it as those of `h`, and the propagators agree between the `B`- and the `A`-part. -/
structure HasBoundaryValuesOf {n : ℕ} {Q : PolarisedManifold n} (g h : GaugeFixing Q) : Prop where
  /-- The `A`-representatives. -/
  repA : ∀ q x z, pullback (𝓡 n) (𝓡∂ (n + 1)) Q.incl (g.repA q x).1.1 z =
    pullback (𝓡 n) (𝓡∂ (n + 1)) Q.incl (h.repA q x).1.1 z
  /-- The `B`-representatives. -/
  repB : ∀ q x z, pullback (𝓡 n) (𝓡∂ (n + 1)) Q.incl (g.repB q x).1.1 z =
    pullback (𝓡 n) (𝓡∂ (n + 1)) Q.incl (h.repB q x).1.1 z
  /-- The propagators between the parts. -/
  propagator : ∀ z ∈ Q.bPart, ∀ w ∈ Q.aPart,
    pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map Q.incl Q.incl)
        g.propagator (z, w) =
      pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map Q.incl Q.incl)
        h.propagator (z, w)

variable {m N : ℕ} {P₁ P₂ P : PolarisedManifold (m + 1)} {G : BoundaryGluing P₁ P₂ P}
  {A : AngularForm.Data (𝓡∂ (m + 1 + 1)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)}
  {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {r : P.M → P.M} {W : Set P.M} {p : P.M → G.S}
  (hS : IsSeamGeometry G A es t ν r W p)

include hS

/-- The seam lies in the frame, at height zero and fixed by the reflection. -/
theorem IsSeamGeometry.seam_mem (s : G.S) :
    G.seam s ∈ W ∧ t (G.seam s) = 0 ∧ r (G.seam s) = G.seam s :=
  have h := hS.range_subset (mem_range_self s)
  have h0 := (hS.height_eq_zero _ h).1.2 ⟨s, rfl⟩
  ⟨h, h0, (hS.height_eq_zero _ h).2 h0⟩

/-- The gauge fixing of the first piece: germ, representatives at the seam and values on the
boundary. -/
theorem IsSeamGeometry.exists_germ_matching_fst (h : GaugeFixing P₁) :
    ∃ g : GaugeFixing P₁,
      (IsSymmetricUpToSmooth g.propagator ∧
        (∃ γ : P₁.PairForm (m + 1),
          IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
          ∀ s, ∀ᶠ q in 𝓝 (seamPointFst G s, seamPointFst G s), g.propagator q =
            pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
              ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
              (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl))
              (meanPullback A A.e A.e - pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
                ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map id r)
                (meanPullback A A.e A.e)) q - γ q) ∧
        ∀ c : ResidualBases g,
          (∀ j s, ∀ᶠ y in 𝓝 (seamPointFst G s), c.gaugeData.chi j y =
            pullback (𝓡∂ (m + 1 + 1)) (𝓡 (m + 1)) (p ∘ (G.fold ∘ Sum.inl))
              (pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) (seamPointFst G) (c.gaugeData.chi j)) y) ∧
          ∀ j s, ∀ᶠ y in 𝓝 (seamPointFst G s), c.gaugeData.chiDual j y = 0) ∧
      HasBoundaryValuesOf g h := by
  obtain ⟨-, -, -, -, -, ⟨hπ, -, -, -⟩, ⟨hjp, hjm, -, -⟩, -⟩ := G.isCutAlong
  have ho := ((Manifold.Orientation.preserves_sum_iff _ _ _ _).1 G.preserves_fold).1
  have hp : ∀ s, G.seam₁ s ∈ P₁.bPart := fun s => G.seam₁_spec.2.2.2.2 (mem_range_self s)
  obtain ⟨g, γ, ⟨hsym, hγ, -⟩, hA, hB, -, hg, hm⟩ :=
    exists_seamCollarGaugeFixing_matching hS.frame hS.immersion_eq hS.contMDiffOn_reflection
      hS.reflection hS.shift hS.radial hS.contMDiffOn_retraction hS.retraction_seam hS.seam_mem h
      hS.orientation (hπ.comp ContMDiff.inl)
      (fun x => bijective_foldTangentFst G x) ho G.seam₁_spec.1 G.seam₁_spec.2.2.2.1
      (fun s => congrFun hjp s)
  exact ⟨g, ⟨hsym, ⟨γ, hγ, fun s => hg s (hp s)⟩,
    fun c => ⟨fun j s => (hA s _ _).2 (hp s), fun j s => (hB s _ _).1 (hp s)⟩⟩,
    ⟨hm.1, hm.2.1, hm.2.2⟩⟩

/-- The gauge fixing of the second piece: germ, representatives at the seam and values on the
boundary. -/
theorem IsSeamGeometry.exists_germ_matching_snd (h : GaugeFixing P₂) :
    ∃ g : GaugeFixing P₂,
      (IsSymmetricUpToSmooth g.propagator ∧
        (∃ γ : P₂.PairForm (m + 1),
          IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
          ∀ s, ∀ᶠ q in 𝓝 (seamPointSnd G s, seamPointSnd G s), g.propagator q =
            pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
              ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
              (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr))
              (meanPullback A A.e A.e - pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
                ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map r id)
                (meanPullback A A.e A.e)) q - γ q) ∧
        ∀ c : ResidualBases g,
          (∀ j s, ∀ᶠ y in 𝓝 (seamPointSnd G s), c.gaugeData.chi j y = 0) ∧
          ∀ j s, ∀ᶠ y in 𝓝 (seamPointSnd G s), c.gaugeData.chiDual j y =
            pullback (𝓡∂ (m + 1 + 1)) (𝓡 (m + 1)) (p ∘ (G.fold ∘ Sum.inr))
              (pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) (seamPointSnd G) (c.gaugeData.chiDual j)) y) ∧
      HasBoundaryValuesOf g h := by
  obtain ⟨-, -, -, -, -, ⟨hπ, -, -, -⟩, ⟨hjp, hjm, -, -⟩, -⟩ := G.isCutAlong
  have ho := ((Manifold.Orientation.preserves_sum_iff _ _ _ _).1 G.preserves_fold).2
  have hp : ∀ s, G.seam₂ s ∈ P₂.aPart := fun s => G.seam₂_spec.2.2.2.2 (mem_range_self s)
  obtain ⟨g, γ, ⟨hsym, hγ, -⟩, hA, hB, hg, -, hm⟩ :=
    exists_seamCollarGaugeFixing_matching hS.frame hS.immersion_eq hS.contMDiffOn_reflection
      hS.reflection hS.shift hS.radial hS.contMDiffOn_retraction hS.retraction_seam hS.seam_mem h
      hS.orientation (hπ.comp ContMDiff.inr)
      (fun x => bijective_foldTangentSnd G x) ho G.seam₂_spec.1 G.seam₂_spec.2.2.2.1
      (fun s => congrFun hjm s)
  exact ⟨g, ⟨hsym, ⟨γ, hγ, fun s => hg s (hp s)⟩,
    fun c => ⟨fun j s => (hA s _ _).1 (hp s), fun j s => (hB s _ _).2 (hp s)⟩⟩,
    ⟨hm.1, hm.2.1, hm.2.2⟩⟩

/-- **The pieces have adapted gauge fixings with the values of given ones on the boundary.** -/
theorem IsSeamGeometry.exists_hasSeamGerms_matching (h₁ : GaugeFixing P₁) (h₂ : GaugeFixing P₂) :
    ∃ (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂), HasSeamGerms G A r p g₁ g₂ ∧
      HasBoundaryValuesOf g₁ h₁ ∧ HasBoundaryValuesOf g₂ h₂ := by
  obtain ⟨g₁, ⟨hsym₁, hγ₁, hr₁⟩, hm₁⟩ := hS.exists_germ_matching_fst h₁
  obtain ⟨g₂, ⟨hsym₂, hγ₂, hr₂⟩, hm₂⟩ := hS.exists_germ_matching_snd h₂
  exact ⟨g₁, g₂, ⟨hsym₁, hsym₂, hγ₁, hγ₂, fun c₁ c₂ => ⟨(hr₁ c₁).1, (hr₁ c₁).2, (hr₂ c₂).1,
    (hr₂ c₂).2⟩⟩, hm₁, hm₂⟩

end QuantisationTheory.BVBFV

end
