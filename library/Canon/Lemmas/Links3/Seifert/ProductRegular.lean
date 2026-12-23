/-
The regular points of a product Seifert fibration.
-/
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Published3.Seifert.Base

/-!
# Regular points of a product fibration

All points of the base `F` of the product Seifert fibration of `F × S¹` are regular.

## Main results

* `Published3.Seifert.mem_regularPoints_prodCircle`: every fibre of `F × S¹` is regular.
-/

namespace Published3.Seifert

open Manifold3 Set Topology Metric

variable {F : Type*} [TopologicalSpace F]

/-- Every fibre of a product fibration is regular. -/
theorem mem_regularPoints_prodCircle (hF : HasDiscNhds F) (hM : IsOrientableManifold (F × Circle))
    (b : Quotient (SeifertFibration.prodCircle hF hM).fibres) :
    b ∈ regularPoints (SeifertFibration.prodCircle hF hM) := by
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  obtain ⟨g, hg, hgy⟩ := hF y.1
  refine ⟨Prod.fst ⁻¹' range g, preimageFstHomeomorph hg.toHomeomorph.symm, ?_, ?_, ?_⟩
  · rw [mem_nhdsSet_iff_forall]
    intro x hx
    have hx' : x.1 = y.1 := Quotient.exact hx
    exact continuous_fst.continuousAt.preimage_mem_nhds (hx' ▸ hgy)
  · intro x x' hxx hx
    have h : x.1 = x'.1 := hxx
    exact mem_preimage.2 (h ▸ hx)
  · refine Setoid.ext fun x x' => ⟨fun hxx => ⟨x'.1.2 / x.1.2, ?_, ?_⟩, ?_⟩
    · have h : x.1.1 = x'.1.1 := hxx
      have : (⟨x'.1.1, x'.2⟩ : range g) = ⟨x.1.1, x.2⟩ := Subtype.ext h.symm
      simp [preimageFstHomeomorph, this]
    · simp [preimageFstHomeomorph]
    · rintro ⟨θ, h1, -⟩
      have h2 : hg.toHomeomorph.symm ⟨x'.1.1, x'.2⟩ = hg.toHomeomorph.symm ⟨x.1.1, x.2⟩ := by
        refine Subtype.ext (h1.trans ?_)
        rw [zpow_zero, Circle.coe_one, one_mul]
        rfl
      exact (congrArg Subtype.val (hg.toHomeomorph.symm.injective h2)).symm

end Published3.Seifert
