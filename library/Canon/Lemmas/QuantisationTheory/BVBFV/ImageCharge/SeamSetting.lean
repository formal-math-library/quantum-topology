/-
The geometry of a seam with gauge fixings of the pieces adapted to it.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.FluxJoined
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SquashedFamilies

/-!
# Seams with adapted gauge fixings

A seam has a frame with a reflection and a retraction, and for it the pieces have gauge fixings
with image charges as germs at the seam and representatives which are near it zero or pulled back
from it.  These give a collar in which the joined representatives, with their values on the seam,
are regular along it.

## Main definitions

* `QuantisationTheory.BVBFV.IsSeamGeometry`: the frame, the reflection and the retraction.
* `QuantisationTheory.BVBFV.HasSeamGerms`: gauge fixings adapted to them.

## Main results

* `QuantisationTheory.BVBFV.exists_isSeamGeometry`: existence.
* `QuantisationTheory.BVBFV.IsSeamGeometry.exists_joinedLeaves`: the collar and the leaves.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open Manifold _root_.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N) (es : P.M → EuclideanSpace ℝ (Fin N)) (t : P.M → ℝ)
  (ν : EuclideanSpace ℝ (Fin N)) (r : P.M → P.M) (W : Set P.M)

/-- **The geometry of a seam**: an angular form with an immersion having a height `t` as normal
coordinate, a reflection `r` and a retraction `p` on a neighbourhood `W`. -/
structure IsSeamGeometry (p : P.M → G.S) : Prop where
  /-- The orientation is that of the manifold. -/
  orientation : A.orientation = P.orientation
  /-- There is no shift. -/
  shift : ∀ x, A.s x = 0
  /-- The bump is radial. -/
  radial : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b
  /-- The frame. -/
  frame : IsSeamFrame A es t ν W
  /-- The seam lies in it. -/
  range_subset : range G.seam ⊆ W
  /-- The immersion there. -/
  immersion_eq : ∀ x ∈ W, A.e x = es x + t x • ν
  /-- The reflection is smooth. -/
  contMDiffOn_reflection : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r W
  /-- It reverses the height. -/
  reflection : ∀ x ∈ W, r x ∈ W ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x
  /-- The height vanishes on the seam alone, which is fixed. -/
  height_eq_zero : ∀ x ∈ W, (t x = 0 ↔ x ∈ range G.seam) ∧ (t x = 0 → r x = x)
  /-- The retraction is smooth. -/
  contMDiffOn_retraction : ContMDiffOn (𝓡∂ (n + 1)) (𝓡 n) ∞ p W
  /-- It fixes the seam. -/
  retraction_seam : ∀ s, p (G.seam s) = s
  /-- It keeps the horizontal coordinate. -/
  horizontal_eq : ∀ x ∈ W, es x = es (G.seam (p x))
  /-- The height grows into the first piece. -/
  height_fst : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
    (EuclideanSpace.single 0 1)
  /-- And falls into the second. -/
  height_snd : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
    (EuclideanSpace.single 0 1) < 0

/-- **Gauge fixings adapted to a seam**: symmetric up to smooth forms, with image charges as germs
at the seam, and with representatives there zero or pulled back by the retraction. -/
structure HasSeamGerms (p : P.M → G.S) (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂) : Prop where
  /-- The first is symmetric up to a smooth form. -/
  symmetric_fst : IsSymmetricUpToSmooth g₁.propagator
  /-- So is the second. -/
  symmetric_snd : IsSymmetricUpToSmooth g₂.propagator
  /-- The germ on the first piece. -/
  germ_fst : ∃ γ : P₁.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
    ∀ s, ∀ᶠ q in 𝓝 (seamPointFst G s, seamPointFst G s), g₁.propagator q =
      pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl))
        (meanPullback A A.e A.e - pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id r) (meanPullback A A.e A.e)) q - γ q
  /-- The germ on the second piece. -/
  germ_snd : ∃ γ : P₂.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
    ∀ s, ∀ᶠ q in 𝓝 (seamPointSnd G s, seamPointSnd G s), g₂.propagator q =
      pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr))
        (meanPullback A A.e A.e - pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map r id) (meanPullback A A.e A.e)) q - γ q
  /-- The representatives near the seam, in all bases. -/
  representatives : ∀ (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂),
    HasSeamRepresentatives G c₁ c₂ p

/-- **A seam has a geometry.** -/
theorem exists_isSeamGeometry [Nonempty G.S] :
    ∃ (N : ℕ) (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N) (es : P.M → EuclideanSpace ℝ (Fin N))
      (t : P.M → ℝ) (ν : EuclideanSpace ℝ (Fin N)) (r : P.M → P.M) (W : Set P.M) (p : P.M → G.S),
      IsSeamGeometry G A es t ν r W p := by
  obtain ⟨N, A, es, t, ν, r, W, hAo, hs, hgr, hW, hsW, heW, ⟨hr, hrW⟩, ht0, hp, h₁, h₂⟩ :=
    exists_seamImmersion G
  obtain ⟨p, hps, hpseam, hes⟩ := hp inferInstance
  exact ⟨N, A, es, t, ν, r, W, p,
    ⟨hAo, hs, hgr, hW, hsW, heW, hr, hrW, ht0, hps, hpseam, hes, h₁, h₂⟩⟩

variable {G A es t ν r W} {p : P.M → G.S} (hS : IsSeamGeometry G A es t ν r W p)
include hS

/-- **The collar and the leaves of adapted gauge fixings**: joined forms with the values on the
seam, regular along it in a collar inside the frame, and unit flux through it. -/
theorem IsSeamGeometry.exists_joinedLeaves [Nonempty G.S] {g₁ : GaugeFixing P₁}
    {g₂ : GaugeFixing P₂} (hg : HasSeamGerms G A r p g₁ g₂) (c₁ : ResidualBases g₁)
    (c₂ : ResidualBases g₂) :
    ∃ (V : Set P.M) (B : G.S × ℝ → P.M) (δ : ℝ) (chi : _) (chiDual : _) (eta : _),
      V ⊆ W ∧ IsSeamCollar (k := n) G.seam V B p t δ ∧ HasUnitFlux G B g₁ g₂ ∧
      IsJoinedForms G c₁ c₂ chi chiDual eta ∧ IsSeamValued G c₁ c₂ p chi chiDual ∧
      (∀ R, IsLeafRegular G.seam V p t δ (chi R) fun y =>
        ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
          chiDifferential G c₁ c₂ R K • castForm h (chi K) y else 0) ∧
      ∀ R, IsLeafRegular G.seam V p t δ (chiDual R) fun y =>
        ∑ K, if h : n + 1 - joinedDegree c₁ c₂ K = n + 1 - joinedDegree c₁ c₂ R + 1 then
          chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) y else 0 := by
  have : Nonempty P.M := ‹Nonempty G.S›.map G.seam
  obtain ⟨V, B, δ, hVW, hC⟩ := exists_collar_of_seamFrame G hS.frame hS.immersion_eq
    hS.range_subset hS.height_eq_zero hS.contMDiffOn_retraction hS.retraction_seam hS.horizontal_eq
  obtain ⟨γ₁, hγ₁, hg₁⟩ := hg.germ_fst
  obtain ⟨γ₂, hγ₂, hg₂⟩ := hg.germ_snd
  -- the second germ in the reflection of the first point
  have hflux : HasUnitFlux G B g₁ g₂ := hasUnitFlux_of_germs G hS.frame hS.immersion_eq
    hS.range_subset hS.height_eq_zero hS.orientation hS.shift hS.radial hS.contMDiffOn_reflection
    hS.reflection hC (fun x hx => hS.horizontal_eq x (hVW hx)) hS.height_fst hS.height_snd g₁ g₂
    hγ₁ hγ₂ hg₁ hg₂
  obtain ⟨chi, chiDual, eta, hJ, hval⟩ := exists_isSeamValued G c₁ c₂ p
  obtain ⟨δ₁, -, -, hC₁, hA, hB⟩ :=
    exists_isLeafRegular_joined hC hS.height_fst hS.height_snd hflux hJ hval
  exact ⟨_, B, δ₁, chi, chiDual, eta, inter_subset_left.trans hVW, hC₁, hflux, hJ, hval, hA, hB⟩

end QuantisationTheory.BVBFV

end
