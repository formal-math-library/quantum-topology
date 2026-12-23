import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.SegalLevels
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.TrivialFibrationInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyKan
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.CutFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PathFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathStart

/-!
# Composite algebras along invertible families

For a diagram of quasicategories an invertible family over an interval is a section of the diagram
of invertible paths, whose starts and ends are levelwise trivial fibrations. So being stably
composite is invariant along such families, and the spaces of composite algebras are Kan
complexes.

## Main results

* `Canon.isStablyCompositeLevel_invariant`
* `Canon.kanComplex_moritaUple`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- The identity of a quasicategory has relative lifts up to invertible homotopy. -/
theorem hasHomotopyLifts_id (X : SSet.{u}) [Quasicategory X] : HasHomotopyLifts (𝟙 X) := by
  intro A B i _ a b H hH
  obtain ⟨G, L, hL, hG, hLH⟩ := exists_homotopy_extension i b H hH
  let K : Homotopy (G ≫ 𝟙 X) b :=
    { h := L.h
      rel := by ext _ ⟨⟨_, e⟩, _⟩; exact e.elim
      h₀ := L.h₀.trans (Category.comp_id G).symm
      h₁ := L.h₁ }
  refine ⟨G, K, ?_, hG.trans (Category.comp_id a), hLH⟩
  exact fun x ↦ isEquivalenceEdge_of_edge_eq (e := L.track x) rfl (hL x)

end SSet

namespace Canon

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- Stably composite algebras are preserved and reflected by levelwise trivial fibrations. -/
theorem NerveSection.isStablyComposite_push_iff {G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {α : G ⟶ F}
    (hα : ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp (α.app c)) {k : MultiSimplex n}
    (s : NerveSection (nerveMap (Over.forget k).op) G) :
    (s.push α).IsStablyComposite ↔ s.IsStablyComposite :=
  and_congr (NerveSection.isAlgebra_push_iff s hα _) (forall_congr' fun _ ↦ forall_congr' fun h ↦
    isCompositeAlgebra_push_iff (s.pullback (nerveMap (Over.map h).op)) hα)

/-- A property preserved and reflected by levelwise trivial fibrations has the same value at the
two ends of a section of the diagram of invertible paths of a diagram of quasicategories. -/
theorem NerveSection.iff_of_pathDiagram {I : Type} [SmallCategory I] {X : SSet.{0}}
    {p : X ⟶ nerve I} {G : I ⥤ SSet.{u}} (hG : ∀ c, SSet.Quasicategory (G.obj c))
    (R : ∀ {H : I ⥤ SSet.{u}}, NerveSection p H → Prop)
    (hR : ∀ {H : I ⥤ SSet.{u}} {α : H ⟶ G} (s : NerveSection p H),
      (∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp (α.app c)) → (R (s.push α) ↔ R s))
    (s : NerveSection p (SSet.pathDiagram (𝟙 G))) :
    R (s.push (SSet.pathDiagramStart (𝟙 G))) ↔ R (s.push (SSet.pathDiagramEnd (𝟙 G))) :=
  (hR s fun c ↦ have := hG c; SSet.rlp_pathStart _).trans
    (hR s fun c ↦ have := hG c; SSet.rlp_pathEnd (SSet.hasHomotopyLifts_id _)).symm

/-- Being stably composite at every vertex is invariant along invertible families. -/
theorem isStablyCompositeLevel_invariant (hF : ∀ c, SSet.Quasicategory (F.obj c))
    {k : MultiSimplex n} {b : SimplexCategory}
    (t : NerveSection (fst _ (Δ[1] : SSet.{0}) ≫ levelProjection k b) F)
    (ht : ∀ e : ((nerve (Over k)ᵒᵖ ⊗ SSet.stdSimplex.obj b) ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = (nerve (Over k)ᵒᵖ ⊗ SSet.stdSimplex.obj b).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)))
    (r r' : (Δ[1] : SSet.{0}) _⦋0⦌) (hr : IsStablyCompositeLevel (t.atParam r)) :
    IsStablyCompositeLevel (t.atParam r') :=
  NerveSection.atVertices_invariant (R := NerveSection.IsStablyComposite)
    (NerveSection.iff_of_pathDiagram hF (fun s ↦ s.IsStablyComposite)
      fun s hα ↦ NerveSection.isStablyComposite_push_iff hα s) t ht r r' hr

/-- The spaces of families of levels are Kan complexes. -/
theorem kanComplex_levelFamilySpace (hF : ∀ c, SSet.Quasicategory (F.obj c)) (k : MultiSimplex n)
    (b : SimplexCategory) :
    SSet.KanComplex (NerveSection.familySpace (levelProjection k b) F IsStablyCompositeLevel) :=
  NerveSection.kanComplex_familySpace hF (isStablyCompositeLevel_invariant hF)

/-- The spaces of composite algebras are Kan complexes. -/
theorem kanComplex_moritaUple (C : EnMonoidalQuasicategory.{u} n) (v : MultiSimplex (n + 1)) :
    SSet.KanComplex (C.moritaUple.obj (op v)) :=
  have := kanComplex_levelFamilySpace C.isQuasicategory ((MultiSimplex.firstIndices n).obj v)
    (v (Fin.last n))
  isFibrant_of_fibration (moritaLevelIso C v).hom

end Canon
