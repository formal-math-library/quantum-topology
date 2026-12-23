import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DiscreteMapping
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Classification of a simplicial set relative to a space of objects

For a subcomplex `T` of a simplicial set `S`, the simplicial space with, at `[b]`, the maps out of
`Δ^b` whose vertices stay in `T`. When `T` is a Kan complex and `S` a quasicategory this is a
Segal space with `T` as space of objects. The vertices of the levels of a simplicial space form
the simplicial set to which this is applied.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

variable {S S' P Q A : SSet.{u}}

/-- The maps out of `P` whose vertices stay in a subcomplex of the target. -/
noncomputable def pinnedMaps (T : S.Subcomplex) (P : SSet.{u}) : ((ihom P).obj S).Subcomplex :=
  ⨅ p : P _⦋0⦌, T.preimage (evalVertex p S)

theorem mem_pinnedMaps_iff (T : S.Subcomplex) (P : SSet.{u}) {n : SimplexCategoryᵒᵖ}
    (s : ((ihom P).obj S).obj n) :
    s ∈ (pinnedMaps T P).obj n ↔ ∀ p, (evalVertex p S).app n s ∈ T.obj n := by
  simp [pinnedMaps]

/-- A family of maps is pinned exactly when each of its restrictions to a vertex lands in the
subcomplex. -/
theorem range_le_pinnedMaps_iff (T : S.Subcomplex) (u : A ⟶ (ihom P).obj S) :
    SSet.Subcomplex.range u ≤ pinnedMaps T P ↔
      ∀ p, SSet.Subcomplex.range (lift (SSet.const p) (𝟙 A) ≫ uncurry u) ≤ T := by
  have e : ∀ p, lift (SSet.const p) (𝟙 A) ≫ uncurry u = u ≫ evalVertex p S := fun p ↦ by
    rw [evalVertex, uncurry_eq, CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp,
      CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, Category.comp_id]
  constructor
  · rintro h p m _ ⟨a, rfl⟩
    rw [e]
    exact (mem_pinnedMaps_iff T P _).1 (h _ ⟨a, rfl⟩) p
  · rintro h m _ ⟨a, rfl⟩
    refine (mem_pinnedMaps_iff T P _).2 fun p ↦ h p _ ⟨a, ?_⟩
    rw [e]
    rfl

/-- The classification of a simplicial set relative to a subcomplex of objects: at `[b]` the maps
out of `Δ^b` with vertices in it. -/
noncomputable def pinnedDiagram (T : S.Subcomplex) : SimplicialSpace.{u} where
  obj b := pinnedMaps T (SSet.stdSimplex.obj b.unop)
  map {b c} g := SSet.Subcomplex.lift
    ((pinnedMaps T _).ι ≫ (MonoidalClosed.pre (SSet.stdSimplex.map g.unop)).app S) (by
      rintro m _ ⟨⟨s, hs⟩, rfl⟩
      refine (mem_pinnedMaps_iff T _ _).2 fun p ↦ ?_
      show ((MonoidalClosed.pre (SSet.stdSimplex.map g.unop)).app S ≫ evalVertex p S).app m s ∈ _
      rw [pre_evalVertex]
      exact (mem_pinnedMaps_iff T _ s).1 hs _)
  map_id b := by
    ext m s : 4
    refine Subtype.ext ?_
    show ((MonoidalClosed.pre (SSet.stdSimplex.map (𝟙 b.unop))).app S).app m s.1 = s.1
    erw [SSet.stdSimplex.map_id, MonoidalClosed.pre_id]
    rfl
  map_comp {b c d} f g := by
    ext m s : 4
    refine Subtype.ext ?_
    show ((MonoidalClosed.pre (SSet.stdSimplex.map (g.unop ≫ f.unop))).app S).app m s.1 =
      ((MonoidalClosed.pre (SSet.stdSimplex.map g.unop)).app S).app m
        (((MonoidalClosed.pre (SSet.stdSimplex.map f.unop)).app S).app m s.1)
    erw [SSet.stdSimplex.map_comp, MonoidalClosed.pre_map]
    rfl

/-- The map of classifications given by a map respecting the objects. -/
noncomputable def pinnedDiagramMap {T : S.Subcomplex} {T' : S'.Subcomplex} (F : S ⟶ S')
    (h : T ≤ T'.preimage F) : pinnedDiagram T ⟶ pinnedDiagram T' where
  app b := SSet.Subcomplex.lift ((pinnedMaps T _).ι ≫ (ihom _).map F) (by
    rintro m _ ⟨⟨s, hs⟩, rfl⟩
    refine (mem_pinnedMaps_iff T' _ _).2 fun p ↦ ?_
    show ((ihom _).map F ≫ evalVertex p S').app m s ∈ _
    rw [ihom_map_evalVertex]
    exact h _ ((mem_pinnedMaps_iff T _ s).1 hs p))
  naturality b c g := by
    ext m s : 4
    refine Subtype.ext ?_
    have e := ((MonoidalClosed.pre (SSet.stdSimplex.map g.unop)).naturality F).symm
    show ((MonoidalClosed.pre (SSet.stdSimplex.map g.unop)).app S ≫ (ihom _).map F).app m s.1 =
      ((ihom _).map F ≫ (MonoidalClosed.pre (SSet.stdSimplex.map g.unop)).app S').app m s.1
    rw [e]

namespace SimplicialSpace

/-- The simplicial set of vertices of the levels of a simplicial space. -/
abbrev levelVertices (X : SimplicialSpace.{u}) : SSet.{u} :=
  X ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)

/-- The vertices of a map of simplicial spaces. -/
abbrev levelVerticesMap {X Y : SimplicialSpace.{u}} (F : X ⟶ Y) : levelVertices X
    ⟶ levelVertices Y :=
  Functor.whiskerRight F _

end SimplicialSpace

end Canon
