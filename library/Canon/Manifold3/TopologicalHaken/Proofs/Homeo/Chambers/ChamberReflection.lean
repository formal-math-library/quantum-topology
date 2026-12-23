/-
The reflections of a chamber at the points of its regions.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberStabiliser

/-!
# Reflections of a chamber

The mirror group of a chamber sends a mirror, conjugated by the class of a path that ends in its
region, to the crossing at the start of the seam part of the path, times the flip.

## Main results

* `LowDimensionalTopology.Chambers.chamberMap_conj_mirror`: the value of a conjugated mirror.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology
open Canon (Piece TwoSidedCut)
open NormalSurfaces.TorusUniqueness (cutSet)
open FundamentalGroup (peripheralSubgroupB)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {D : Doubling X M} {a₀ : D.seam}
  {C : TwoSidedCut X} {x : X} (hx : x ∈ cutSet C.collar) (γ : Path (a₀ : X) x) {ι : Type*}
  (a : ι → (Subtype.val ⁻¹' D.seam : Set ↥(piece C x)))
  (δ : ∀ j, Path (a j : ↥(piece C x)) (pieceBase hx))

/-- The class of a path to a point of a region, along the region and back. -/
def regionLoop {z : ↥(piece C x)} (q : Path (pieceBase hx) z) {j : ι}
    (d : Path z (a j : ↥(piece C x))) : FundamentalGroup ↥(piece C x) (pieceBase hx) :=
  FundamentalGroup.fromPath (qmk ((q.trans d).trans (δ j)))

/-- **A conjugated mirror goes to the crossing at the start of its seam path.** -/
theorem chamberMap_conj_mirror {z : ↥(piece C x)} (hz : (z : X) ∈ D.seam)
    (q : Path (pieceBase hx) z) {j : ι} (d : Path z (a j : ↥(piece C x)))
    (hd : ∀ t, (d t : X) ∈ D.seam) :
    chamberMap hx γ a δ (MirrorGroup.incl _ (regionLoop hx a δ q d)⁻¹ * MirrorGroup.mirror _ j *
        MirrorGroup.incl _ (regionLoop hx a δ q d)) =
      SemidirectProduct.inl (D.crossing a₀ (a := ⟨z, hz⟩)
        (((qmk γ).trans (qmk (q.map continuous_subtype_val))).map (D.copy false))) *
          D.flipElem a₀ := by
  let dS : Path (seamPoint a j) ⟨z, hz⟩ :=
    ⟨⟨fun t => ⟨d.symm t, hd _⟩, by fun_prop⟩, Subtype.ext (by simp),
      Subtype.ext (by simp)⟩
  set k := (pieceHom hx γ (regionLoop hx a δ q d)).toPath
  have h := Doubling.inl_crossing_mul_flipElem (seamPoint a) (seamPath hx γ a δ) k j
    (e := ⟨z, hz⟩) dS
  have hk : (qmk γ).trans (qmk (q.map continuous_subtype_val)) =
      k.trans ((qmk (seamPath hx γ a δ j)).symm.trans (qmk (dS.map continuous_subtype_val))) := by
    have e1 : dS.map continuous_subtype_val = (d.map continuous_subtype_val).symm :=
      Path.ext (funext fun t => by simp [dS])
    rw [show k = (qmk γ).trans ((qmk (((q.trans d).trans (δ j)).map continuous_subtype_val)).trans
      (qmk γ).symm) from rfl, qmk_seamPath_symm, e1]
    have c1 : ∀ {a b c : X} (p : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient a c),
        p.trans (p.symm.trans r) = r := fun p r => by simp [← Path.Homotopic.Quotient.trans_assoc]
    have c2 : ∀ {a b c : X} (p : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b c),
        p.symm.trans (p.trans r) = r := fun p r => by simp [← Path.Homotopic.Quotient.trans_assoc]
    simp [-Path.map_symm, Path.Homotopic.Quotient.trans_assoc, c1, c2]
  rw [hk]
  refine Eq.trans ?_ h.symm
  simp only [chamberMap, map_mul, map_inv, MonoidHom.comp_apply, MirrorGroup.lift_incl,
    MirrorGroup.lift_mirror]
  rfl

end LowDimensionalTopology.Chambers

end
