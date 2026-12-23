/-
Families of sections of the line bundle of a basepoint with generic members for all perturbations.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.BlownUp.TrajectoryCharts
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LinearFamily

/-!
# Families of sections

Next to a section of the line bundle of a basepoint there are sections which are generic for any
other regular perturbation, and they belong to one family, which does not depend on the
perturbation.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isSectionFamily`: the family.
-/

open scoped Manifold ContDiff Topology
open Set Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- **A section lies in a family** with small members which are generic for any regular
perturbation. -/
theorem exists_isSectionFamily {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
    (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ) :
    ∃ S : lp (fun _ : ℕ => ℝ) 1 → BlownUp D.Slice → ℂ,
      IsSectionFamily D.isLocalFrameOn D.field p S ∧ S 0 = σ ∧
      ∀ q, IsTame D.isLocalFrameOn D.field q → IsAdmissiblePerturbation D.isLocalFrameOn D.field q →
        ∃ᶠ κ in 𝓝 0, IsGenericSection D.isLocalFrameOn D.field q p (S κ) := by
  obtain ⟨L, hL, hL', -⟩ := exists_surjective_sections D p
  have hS (κ) := hσ.1.add (hL κ)
  have h0 (c) : σ c + L c 0 = σ c := by rw [map_zero, add_zero]
  refine ⟨fun κ c => σ c + L c κ, ⟨hS, fun l κ c hκ hc => (hσ.1.2 l c hc).add ?_⟩, funext h0,
    fun q hq ha => ?_⟩
  · have h := contDiffOn_apply_prod (F := fun x => L (c x)) isOpen_univ fun κ =>
      ((hL κ).2 l c hc).contDiffOn
    rw [univ_prod_univ, contDiffOn_univ] at h
    exact h.comp (hκ.prodMk contDiff_id)
  · obtain ⟨T, hT, hTF, hTγ⟩ := exists_pointFamilies D.contMDiff_field D.field_ne_zero hq ha
    obtain ⟨G, -, hG, h⟩ := exists_isGδ_isGenericSection D.contMDiff_field D.field_ne_zero hq hS
      (fun c hc => ⟨L c, hL' c hc, fun κ => by rw [h0]⟩) hT hTF hTγ
    exact (mem_closure_iff_frequently.1 (hG 0)).mono h

end FurtherProofs.MonopoleKnot.SliceDatum
