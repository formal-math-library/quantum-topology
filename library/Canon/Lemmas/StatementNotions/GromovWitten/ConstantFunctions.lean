import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Functions are constant on connected proper parts

## Main results

* `StatementNotions.GromovWitten.exists_forall_notMem_basicOpen`: a function near a connected closed
  subset of a proper complex scheme has one value on it.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (baseToSections)

namespace StatementNotions.GromovWitten

/-- The pull back of a constant function. -/
theorem app_baseToSections {A : CommRingCat} {X Y : Scheme} (i : Y ⟶ X) (s : X ⟶ Spec A)
    (W : X.Opens) (c : A) :
    i.app W (baseToSections s W c) = baseToSections (i ≫ s) (i ⁻¹ᵁ W) c := by
  have h : baseToSections s W ≫ i.app W = baseToSections (i ≫ s) (i ⁻¹ᵁ W) := by
    simp only [baseToSections, Category.assoc, Scheme.Hom.comp_appTop]
    rw [Scheme.Hom.naturality]
    rfl
  exact ConcreteCategory.congr_hom h c

/-- A function near a connected closed subset of a proper complex scheme has one value on it. -/
theorem exists_forall_notMem_basicOpen {C : Scheme.{0}} (s : C ⟶ Spec (CommRingCat.of ℂ))
    [IsProper s] {Z : Set C} (hZ : IsClosed Z) (hconn : _root_.IsConnected Z) {W : C.Opens}
    (hZW : Z ⊆ W) (b : Γ(C, W)) :
    ∃ c : ℂ, ∀ z ∈ Z, z ∉ C.basicOpen (b - baseToSections s W c) := by
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩
  let i := I.subschemeι
  have hrange : Set.range i = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IsReduced I.subscheme := Scheme.isReduced_subscheme_vanishingIdeal _
  have : ConnectedSpace I.subscheme := by
    have h := i.isEmbedding.toHomeomorph.symm
    have : ConnectedSpace (Set.range i) := isConnected_iff_connectedSpace.1 (hrange ▸ hconn)
    exact h.surjective.connectedSpace h.continuous
  have hW : ⊤ ≤ i ⁻¹ᵁ W := fun y _ ↦ hZW (hrange.le ⟨y, rfl⟩)
  obtain ⟨c, hc⟩ := Scheme.Modules.exists_baseToSections_eq (i ≫ s)
    (I.subscheme.presheaf.map (homOfLE hW).op (i.app W b))
  refine ⟨c, ?_⟩
  rw [← hrange]
  rintro _ ⟨y, rfl⟩ hy
  have hy' : y ∈ i ⁻¹ᵁ C.basicOpen (b - baseToSections s W c) := hy
  rw [Scheme.preimage_basicOpen, map_sub, app_baseToSections] at hy'
  have h0 : I.subscheme.presheaf.map (homOfLE hW).op
      (i.app W b - baseToSections (i ≫ s) (i ⁻¹ᵁ W) c) = 0 := by
    rw [map_sub, ← hc, Scheme.Modules.baseToSections_res, sub_self]
  have h1 : y ∈ I.subscheme.basicOpen (I.subscheme.presheaf.map (homOfLE hW).op
      (i.app W b - baseToSections (i ≫ s) (i ⁻¹ᵁ W) c)) := by
    rw [Scheme.basicOpen_res]
    exact ⟨trivial, hy'⟩
  rw [h0, Scheme.basicOpen_zero] at h1
  exact h1

end StatementNotions.GromovWitten

end
