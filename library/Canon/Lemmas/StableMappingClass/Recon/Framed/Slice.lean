/-
Rigid slices: universal local families of smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Family

/-!
# Rigid slices at a smooth curve

A rigid slice at a smooth curve is a ball family with the curve at its centre whose classes fill
neighbourhoods of that of the curve, in which two parameters near the centre with an isomorphism
near the identity are equal, in which every automorphism of the centre is the limit of isomorphisms
between nearby fibres, and into which every family through the curve lifts holomorphically.  These
are the properties of the orbifold charts used for framed curves.

## Main definitions

* `StableMappingClass.Recon.IsRigidSlice B C`.
* `StableMappingClass.Recon.HasRigidSlices g n`: every smooth curve has one, of one dimension.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- A rigid slice at `C`. -/
structure IsRigidSlice (B : BallFamilyData g n d) (C : StableNodalCurve g n) : Prop where
  centre : Isomorphic (B.curve (ballCentre d)) C
  /-- The classes near the centre fill neighbourhoods of that of `C`. -/
  nhds : ∀ V ∈ 𝓝 (ballCentre d), (fun b => StableNodalCurve.Moduli.mk (B.curve b)) '' V ∈
    𝓝 (StableNodalCurve.Moduli.mk C)
  /-- Isomorphisms near the identity of the centre are identities. -/
  rigid : ∀ (b b' : ℕ → BallBase d)
      (e : ∀ k, RiemannSurface.Biholomorph (B.curve (b k)).carrier (B.curve (b' k)).carrier),
    Tendsto b atTop (𝓝 (ballCentre d)) → Tendsto b' atTop (𝓝 (ballCentre d)) →
    (∀ k, IsNodalIso (B.curve (b k)) (B.curve (b' k)) (e k)) →
    TendsToMap B B atTop (b₀ := ballCentre d) (b₀' := ballCentre d)
      (fun k => ⇑(e k).toEquiv) id →
    ∀ᶠ k in atTop, b k = b' k ∧ ∀ x, HEq ((e k).toEquiv x) x
  /-- Every automorphism of the centre is a limit of isomorphisms between nearby fibres. -/
  extend : ∀ γ : RiemannSurface.Biholomorph (B.curve (ballCentre d)).carrier
      (B.curve (ballCentre d)).carrier,
    IsNodalIso (B.curve (ballCentre d)) (B.curve (ballCentre d)) γ →
    ∀ b : ℕ → BallBase d, Tendsto b atTop (𝓝 (ballCentre d)) →
      ∃ (φ : ℕ → ℕ) (b' : ℕ → BallBase d) (e : ∀ k, RiemannSurface.Biholomorph
          (B.curve (b (φ k))).carrier (B.curve (b' k)).carrier),
        StrictMono φ ∧ Tendsto b' atTop (𝓝 (ballCentre d)) ∧
        (∀ k, IsNodalIso (B.curve (b (φ k))) (B.curve (b' k)) (e k)) ∧
        TendsToMap B B atTop (b₀ := ballCentre d) (b₀' := ballCentre d)
          (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv
  /-- Families through `C` lift holomorphically. -/
  lift : ∀ (d' : ℕ) (B' : BallFamilyData g n d'), Isomorphic (B'.curve (ballCentre d')) C →
    ∃ ρ ∈ Ioc (0 : ℝ) 1, ∃ ψ : (Fin d' → ℂ) → Fin d → ℂ, DifferentiableOn ℂ ψ (ball 0 ρ) ∧
      ψ 0 = 0 ∧ ∀ (b : BallBase d') (hb : ψ b ∈ ball (0 : Fin d → ℂ) 1),
        (b : Fin d' → ℂ) ∈ ball 0 ρ →
          StableNodalCurve.Moduli.mk (B.curve ⟨ψ b, hb⟩) =
            StableNodalCurve.Moduli.mk (B'.curve b)

/-- Every smooth curve has a rigid slice of dimension `d`. -/
def HasRigidSlices (g n d : ℕ) : Prop :=
  ∀ C : StableNodalCurve g n, C.nodes = 0 → ∃ B : BallFamilyData g n d, IsRigidSlice B C

end StableMappingClass.Recon
