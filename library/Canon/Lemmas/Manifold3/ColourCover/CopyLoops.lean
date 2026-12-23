/-
The loops of a copy of the manifold in the colour cover.
-/
import Canon.Lemmas.Manifold3.ColourCover.Chambers.Root
import Canon.Lemmas.Manifold3.ColourCover.Copy
import Canon.Lemmas.Manifold3.ColourCover.DeckHom

/-!
# The loops of a copy

A loop of the colour cover whose element is conjugate by a chamber into the deck group comes from
the copy under that chamber.

## Main results

* `Manifold3.ColourPattern.mem_range_map_copy`.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Set Topology TopManifold CoxeterExtension
open FundamentalGroup (map fromPath)

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] {P : ColourPattern N} {p : W → N}

/-- **Loops of a copy.** A loop at the point under a chamber whose element stabilises the chamber
comes from the copy under it. -/
theorem mem_range_map_copy [SimplyConnectedSpace W] (hp : IsCoveringMap p)
    [SimplyConnectedSpace (P.Chambers p)]
    (hq : IsQuotientCoveringMap (P.toCover p) (P.Even p))
    (d : (P.faceGraph p).coxeterMatrix.Group) (w : W)
    (γ : FundamentalGroup P.Cover (P.toCover p (P.chamber p d w)))
    (δ : Port.deckTransformations p)
    (h : (hq.deckHom (P.chamber p d w) γ : P.Symmetry p) =
      SemidirectProduct.inl d * incl (P.isInvariant_faceGraph p) δ *
        (SemidirectProduct.inl d)⁻¹) :
    γ ∈ (map (P.copy (P.parity p d)) (p w)).range := by
  set k := hq.deckHom (P.chamber p d w) γ
  let Γw : Path w (δ⁻¹ • w) := PathConnectedSpace.somePath _ _
  let l : Path (p w) (p w) := (Γw.map hp.continuous).cast rfl ((δ⁻¹).2 w).symm
  refine ⟨fromPath (Path.Homotopic.Quotient.mk l), hq.deckHom_injective (P.chamber p d w) ?_⟩
  have hend : P.chamber p d (δ⁻¹ • w) = k⁻¹ • P.chamber p d w := by
    show _ = ((k⁻¹ : P.Even p) : P.Symmetry p) • P.chamber p d w
    rw [Subgroup.coe_inv, h, smul_chamber, incl]
    simp
  let Γ : Path (P.chamber p d w) (k⁻¹ • P.chamber p d w) :=
    ⟨⟨fun t => P.chamber p d (Γw t),
      (MirrorSpace.continuous_cell d).comp Γw.continuous⟩, by simp, by simp [hend]⟩
  refine (hq.deckHom_mk Γ (l.map (P.copy (P.parity p d)).continuous) fun t => ?_).trans (inv_inv k)
  rfl

end Manifold3.ColourPattern

end
