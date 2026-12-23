/-
The algebra of an open-closed theory as the image of the generators.
-/
import Canon.Lemmas.OpenClosedTFT.Free
import Canon.Lemmas.OpenClosedTFT.GeneratedData
import Canon.Lemmas.OpenClosedTFT.Reconstruction
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators

/-!
# The image of the generators

The circle and the interval, with the generators of `2Cob^ext` as structure maps, the two
comultiplications among them, form a knowledgeable Frobenius object, and an open-closed theory
carries it to one of vector spaces.  The associated algebra of the theory is that of this image.

## Main results

* `OpenClosedTQFT.hasAssociatedAlgebra_iff_nonempty_iso`
-/

open CategoryTheory

universe u

namespace OpenClosedTQFT

open OpenClosedWord

/-- **A knowledgeable Frobenius object `Q` has the associated algebra of the theory `Z` exactly when
it is isomorphic to the image under `Z` of that of the generators**, by maps that respect the
comultiplications too. -/
theorem hasAssociatedAlgebra_iff_nonempty_iso {k : Type u} [Field k]
    (Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k))
    (Q : KnowledgeableFrobenius (ModuleCat.{u} k)) :
    HasAssociatedAlgebra Z (ModuleCat.knowledgeableAlgebra Q) ↔
      Nonempty (planarGenerators.knowledgeable.imageObj (ofFiniteDimensional Z).toFunctor ≅ Q) := by
  have hP : IsGeneratedBy planarGenerators.knowledgeable rfl rfl :=
    planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj hP (ofFiniteDimensional Z)
  constructor
  · rintro ⟨φ', ψ', c₁, c₂, c₃, c₄, c₅, c₆, c₇, -⟩
    obtain ⟨e⟩ := h.nonempty_iso (φ' := φ') (ψ' := ψ') ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩
    exact ModuleCat.nonempty_iso_of_knowledgeableAlgebra _ _ e
  · rintro ⟨i⟩
    obtain ⟨e⟩ := ModuleCat.nonempty_knowledgeableAlgebra_iso i
    have h' := h.trans e
    exact ⟨_, _, h'.1, h'.2, h'.3, h'.4, h'.5, h'.6, h'.7, h'.cozipper
      (hP.cozipper_adjoint ((Category.id_comp _).trans (Category.comp_id _)) _)⟩

end OpenClosedTQFT
