import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.TrivialFibrationInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathStart
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# Composite algebras along levelwise equivalences of quasicategories

A map of diagrams of quasicategories with relative lifts up to invertible homotopy at every object
factors through the diagram of invertible paths, as a section of a levelwise trivial fibration
followed by a levelwise trivial fibration. So it preserves and reflects families of composite
algebras, and the map of spaces of composite algebras it induces is a weak equivalence.
-/

open CategoryTheory Opposite Simplicial
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {n : ℕ} {G G' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- Constant paths end at the image. -/
theorem pathDiagramConst_end (φ : G ⟶ G') :
    SSet.pathDiagramConst φ ≫ SSet.pathDiagramEnd φ = φ :=
  NatTrans.ext (funext fun c ↦ SSet.constPath_pathEnd (φ.app c))

/-- Pushing a section twice is pushing it along the composite. -/
theorem NerveSection.push_comp {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I}
    {F F' F'' : I ⥤ SSet.{u}} (s : NerveSection p F) (φ : F ⟶ F') (ψ : F' ⟶ F'') :
    s.push (φ ≫ ψ) = (s.push φ).push ψ := rfl

variable (φ : G ⟶ G')
  (hG : ∀ c, SSet.Quasicategory (G'.obj c)) (hφ : ∀ c, SSet.HasHomotopyLifts (φ.app c))

include hG hφ

/-- Families of composite algebras are preserved and reflected by levelwise equivalences of
quasicategories. -/
theorem isMoritaFamily_push_iff_of_hasHomotopyLifts {v : MultiSimplex (n + 1)}
    {q : SimplexCategory} (s : NerveSection (moritaProjection v q) G) :
    IsMoritaFamily ((Functor.const (Discrete PUnit.{1})).obj G') (j := ⟨⟨⟩⟩) (s.push φ) ↔
      IsMoritaFamily ((Functor.const (Discrete PUnit.{1})).obj G) (j := ⟨⟨⟩⟩) s := by
  let c := s.push (SSet.pathDiagramConst φ)
  have h₁ := isMoritaFamily_push_iff (j := ⟨⟨⟩⟩)
    (β := (Functor.const (Discrete PUnit.{1})).map (SSet.pathDiagramEnd φ))
    (fun _ c ↦ SSet.rlp_pathEnd (hφ c)) c
  have h₂ := isMoritaFamily_push_iff (j := ⟨⟨⟩⟩)
    (β := (Functor.const (Discrete PUnit.{1})).map (SSet.pathDiagramStart φ))
    (fun _ c ↦ have := hG c; SSet.rlp_pathStart (φ.app c)) c
  have e₁ : c.push (SSet.pathDiagramEnd φ) = s.push φ := by
    rw [← NerveSection.push_comp, pathDiagramConst_end]
  exact (e₁ ▸ h₁).trans h₂.symm

/-- A levelwise equivalence of quasicategories gives weak equivalences of spaces of composite
algebras. -/
theorem isWeakEquivalence_moritaSpaceMap_of_hasHomotopyLifts
    (v : Discrete PUnit.{1} × (MultiSimplex (n + 1))ᵒᵖ) :
    IsWeakEquivalence ((moritaSpaceMap ((Functor.const (Discrete PUnit.{1})).map φ)
      fun _ _ _ t ht ↦
        (isMoritaFamily_push_iff_of_hasHomotopyLifts φ hG hφ t).2 ht).app v) := by
  let K := (Functor.const (Discrete PUnit.{1})).map (SSet.pathDiagramStart φ)
  let L := (Functor.const (Discrete PUnit.{1})).map (SSet.pathDiagramEnd φ)
  let c := (Functor.const (Discrete PUnit.{1})).map (SSet.pathDiagramConst φ)
  have hK : ∀ j c, (MorphismProperty.monomorphisms SSet.{u}).rlp ((K.app j).app c) :=
    fun _ c ↦ have := hG c; SSet.rlp_pathStart (φ.app c)
  have hL : ∀ j c, (MorphismProperty.monomorphisms SSet.{u}).rlp ((L.app j).app c) :=
    fun _ c ↦ SSet.rlp_pathEnd (hφ c)
  let mK := (moritaSpaceMap K fun _ _ _ s hs ↦ (isMoritaFamily_push_iff hK s).2 hs).app v
  let mL := (moritaSpaceMap L fun _ _ _ s hs ↦ (isMoritaFamily_push_iff hL s).2 hs).app v
  let mc := (moritaSpaceMap c fun _ _ _ t ht ↦ (isMoritaFamily_push_iff hK _).1 ht).app v
  have hcK : mc ≫ mK = 𝟙 _ :=
    NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦ rfl)
  have hwK : IsWeakEquivalence mK := IsWeakEquivalence.of_rlp (rlp_moritaSpaceMap hK v)
  have hwc : IsWeakEquivalence mc :=
    (IsWeakEquivalence.comp_iff_left hwK).1 (hcK ▸ IsWeakEquivalence.id _)
  have e : (moritaSpaceMap ((Functor.const (Discrete PUnit.{1})).map φ) fun _ _ _ t ht ↦
      (isMoritaFamily_push_iff_of_hasHomotopyLifts φ hG hφ t).2 ht).app v = mc ≫ mL := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext ?_)
    show t.1.push φ = (t.1.push (SSet.pathDiagramConst φ)).push (SSet.pathDiagramEnd φ)
    rw [← NerveSection.push_comp, pathDiagramConst_end]
  rw [e]
  exact hwc.comp (IsWeakEquivalence.of_rlp (rlp_moritaSpaceMap hL v))

end Canon
