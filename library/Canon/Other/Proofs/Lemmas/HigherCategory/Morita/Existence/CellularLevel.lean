import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.SegalLast
import Canon.Other.Proofs.HigherCategory.Morita.RelativeTensor

/-!
# Levels of algebras over cellular maps

The families of algebras over the cellular maps into `k` times a simplex, to which the stably
composite levels restrict, contravariantly functorial in inert maps of `k`.

## Main results

* `Canon.cellularLevels`, `Canon.levelToCellular`
* `Canon.kanComplex_cellularLevels`
* `Canon.fibration_cellularRestrict`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open Canon.MultiSimplex (IsInert IsCellular CellularOver cellularOver)

universe u

namespace Canon

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- Composition with an inert map carries cellular maps to cellular maps. -/
def MultiSimplex.cellularPostcomp {k k' : MultiSimplex n} (h : k' ⟶ k) (hh : IsInert h) :
    CellularOver k' ⥤ CellularOver k :=
  (cellularOver k).lift ((cellularOver k').ι ⋙ Over.map h) fun ψ ↦
    IsCellular.comp ψ.property fun i j ↦ (hh i j).le

/-- An algebra over the cellular maps into `k`. -/
abbrev NerveSection.IsCellularAlgebra {k : MultiSimplex n}
    (s : NerveSection (nerveMap ((cellularOver k).ι ⋙ Over.forget k).op) F) : Prop :=
  s.PreservesCocartesian (MultiSimplex.inert n)

variable (F) in
/-- The simplicial space of levels of algebras over the cellular maps into `k`. -/
abbrev cellularLevels (k : MultiSimplex n) : SimplicialSpace.{u} :=
  NerveSection.levelSpaces (nerveMap ((cellularOver k).ι ⋙ Over.forget k).op) F
    NerveSection.IsCellularAlgebra

/-- The projection of the cellular maps into `k` times a simplex. -/
abbrev cellularProjection (k : MultiSimplex n) (b : SimplexCategory) :
    nerve (CellularOver k)ᵒᵖ ⊗ SSet.stdSimplex.obj b ⟶ nerve (MultiSimplex n)ᵒᵖ :=
  fst _ _ ≫ nerveMap ((cellularOver k).ι ⋙ Over.forget k).op

/-- An algebra over the maps into `k` restricts to one over the cellular maps. -/
theorem NerveSection.IsStablyComposite.cellular {k : MultiSimplex n}
    {s : NerveSection (nerveMap (Over.forget k).op) F} (hs : s.IsStablyComposite) :
    NerveSection.IsCellularAlgebra (k := k) (s.pullback (nerveMap (cellularOver k).ι.op)) :=
  fun e _ he ↦ hs.1 (e ⋙ (cellularOver k).ι.op) (isStronglyCocartesian_forget_op _ _) he

/-- Restriction to cellular maps of a level. -/
theorem IsStablyCompositeLevel.cellular {k : MultiSimplex n} {b : SimplexCategory}
    {s : NerveSection (levelProjection k b) F} (hs : IsStablyCompositeLevel s) :
    NerveSection.AtVertices NerveSection.IsCellularAlgebra b
      (p := nerveMap ((cellularOver k).ι ⋙ Over.forget k).op)
      (s.pullback (nerveMap (cellularOver k).ι.op ▷ SSet.stdSimplex.obj b)) :=
  fun i ↦ (hs i).cellular

variable (F) in
/-- Restriction of the stably composite levels to the cellular maps. -/
noncomputable def levelToCellular (k : MultiSimplex n) :
    stablyCompositeLevels F k ⟶ cellularLevels F k where
  app b := NerveSection.familyMap (F := F) (p := levelProjection k b.unop)
    (nerveMap (cellularOver k).ι.op ▷ SSet.stdSimplex.obj b.unop) (P := IsStablyCompositeLevel)
    (P' := NerveSection.AtVertices NerveSection.IsCellularAlgebra b.unop
      (p := nerveMap ((cellularOver k).ι ⋙ Over.forget k).op))
    fun _ hs ↦ hs.cellular
  naturality _ _ _ := rfl

/-- Restriction along a map into `k` from cellular maps keeps algebras. -/
theorem NerveSection.IsCellularAlgebra.pullback {k k' : MultiSimplex n}
    {s : NerveSection (nerveMap ((cellularOver k).ι ⋙ Over.forget k).op) F}
    (hs : IsCellularAlgebra s) (h : k' ⟶ k) (hh : IsInert h) :
    IsCellularAlgebra (k := k')
      (s.pullback (nerveMap (MultiSimplex.cellularPostcomp h hh).op)) :=
  fun e _ he ↦ hs (e ⋙ (MultiSimplex.cellularPostcomp h hh).op)
    (isStronglyCocartesian_ι_forget_op _ _ _) he

variable (F) in
/-- Restriction of cellular levels along an inert map and a map of the simplex. -/
noncomputable def cellularRestrict {k k' : MultiSimplex n} {b b' : SimplexCategory} (h : k' ⟶ k)
    (hh : IsInert h) (η : b' ⟶ b) :
    (cellularLevels F k).obj (op b) ⟶ (cellularLevels F k').obj (op b') :=
  NerveSection.familyMap (F := F) (p := cellularProjection k b)
    (nerveMap (MultiSimplex.cellularPostcomp h hh).op ⊗ₘ SSet.stdSimplex.map η)
    (P := NerveSection.AtVertices NerveSection.IsCellularAlgebra b
      (p := nerveMap ((cellularOver k).ι ⋙ Over.forget k).op))
    (P' := NerveSection.AtVertices NerveSection.IsCellularAlgebra b'
      (p := nerveMap ((cellularOver k').ι ⋙ Over.forget k').op))
    fun s hs i ↦ by
      have e : (s.atParam ((SSet.stdSimplex.map η).app _ i)).pullback
            (nerveMap (MultiSimplex.cellularPostcomp h hh).op) =
          NerveSection.atParam (p := nerveMap ((cellularOver k').ι ⋙ Over.forget k').op)
            (s.pullback (nerveMap (MultiSimplex.cellularPostcomp h hh).op ⊗ₘ
              SSet.stdSimplex.map η)) i := by
        refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq s
          (Prod.ext rfl ?_)))
        exact (NatTrans.naturality_apply (SSet.stdSimplex.map η)
          (SimplexCategory.const m.unop ⦋0⦌ 0).op i).symm
      exact e ▸ (hs _).pullback h hh

/-- Restriction to cellular maps commutes with restriction along inert maps. -/
theorem levelRestrict_levelToCellular {k k' : MultiSimplex n} {b b' : SimplexCategory}
    (h : k' ⟶ k) (hh : IsInert h) (η : b' ⟶ b) :
    levelRestrict F h η ≫ (levelToCellular F k').app (op b') =
      (levelToCellular F k).app (op b) ≫ cellularRestrict F h hh η :=
  rfl

/-- Being an algebra over the cellular maps at every vertex is invariant along invertible
families. -/
theorem cellularLevel_invariant (hF : ∀ c, SSet.Quasicategory (F.obj c))
    {k : MultiSimplex n} {b : SimplexCategory}
    (t : NerveSection (fst _ (Δ[1] : SSet.{0}) ≫ cellularProjection k b) F)
    (ht : ∀ e : ((nerve (CellularOver k)ᵒᵖ ⊗ SSet.stdSimplex.obj b) ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = (nerve (CellularOver k)ᵒᵖ ⊗ SSet.stdSimplex.obj b).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)))
    (r r' : (Δ[1] : SSet.{0}) _⦋0⦌)
    (hr : NerveSection.AtVertices NerveSection.IsCellularAlgebra b (t.atParam r)
      (p := nerveMap ((cellularOver k).ι ⋙ Over.forget k).op)) :
    NerveSection.AtVertices NerveSection.IsCellularAlgebra b (t.atParam r')
      (p := nerveMap ((cellularOver k).ι ⋙ Over.forget k).op) :=
  NerveSection.atVertices_invariant (R := NerveSection.IsCellularAlgebra)
    (NerveSection.iff_of_pathDiagram hF (fun s ↦ s.PreservesCocartesian (MultiSimplex.inert n))
      fun s hα ↦ NerveSection.isAlgebra_push_iff s hα _) t ht r r' hr

/-- The cellular levels are Kan complexes. -/
theorem kanComplex_cellularLevels (hF : ∀ c, SSet.Quasicategory (F.obj c)) (k : MultiSimplex n)
    (b : SimplexCategoryᵒᵖ) : SSet.KanComplex ((cellularLevels F k).obj b) :=
  NerveSection.kanComplex_familySpace hF (cellularLevel_invariant hF)

/-- Restriction of cellular levels along a monomorphism of their bases is a Kan fibration. -/
theorem fibration_cellularRestrict (hF : ∀ c, SSet.Quasicategory (F.obj c))
    {k k' : MultiSimplex n} {b b' : SimplexCategory} (h : k' ⟶ k) (hh : IsInert h) (η : b' ⟶ b)
    [Mono (nerveMap (MultiSimplex.cellularPostcomp h hh).op ⊗ₘ SSet.stdSimplex.{0}.map η)] :
    Fibration (cellularRestrict F h hh η) :=
  NerveSection.fibration_familyMap hF _ fun t ht _ ↦ cellularLevel_invariant hF t ht

end Canon
