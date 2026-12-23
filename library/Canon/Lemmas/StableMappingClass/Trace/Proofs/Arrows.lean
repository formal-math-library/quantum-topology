import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.StageMaps
import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.PrecompositionPrism
import Canon.Lemmas.StableMappingClass.TimeBounded.Proofs.Category

/-!
# Chains of bounded families in low degrees

A chain of length one in the category of bounded families is given by its two ends and its graph.
The first and the last vertex of a chain of length two bound the union of its two graphs; in
particular prolonging along a tower adds the graph of the edge of the tower.

## Main definitions

* `StableMappingClass.Trace.BoundedChain`: chains of bounded families.
* `StableMappingClass.Trace.chainGraph`: the graph of a chain of length one.
* `StableMappingClass.Trace.boundedObj`, `StableMappingClass.Trace.edgeOfFamily`.

## Main results

* `StableMappingClass.Trace.chain_ext`, `StableMappingClass.Trace.chainGraph_long`.
-/

open Bundle CategoryTheory Simplicial Opposite HigherBord CobordismProgram
open CobordismProgram.Bisimplicial CobordismProgram.LongManifold
open StableMappingClass.TimeBounded StableMappingClass.GroupCompletion

noncomputable section

namespace StableMappingClass.Trace

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l m p : ℕ}

/-- The chains of length `p` of bounded families over the extended `l`-simplex. -/
abbrev BoundedChain (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] (d p l : ℕ) : Type :=
  ComposableArrows (BoundedObj F E d l) p

/-- The family of objects at a vertex of a chain. -/
abbrev chainObj (x : BoundedChain F E d p l) (i : Fin (p + 1)) : CobObj F E d l :=
  (x.obj i).obj.obj

/-- The graph of a chain of length one, if it is not an identity. -/
def chainGraph (x : BoundedChain F E d 1 l) : Option (Set (GraphInf F E 1 l)) :=
  CobHom.graph? x.hom.hom.hom

/-- A bounded family of objects. -/
def boundedObj (A : CobObj F E d l) (h : ∃ C : ℝ, ∀ s, |A.time s| ≤ C) : BoundedObj F E d l :=
  ⟨⟨A⟩, h⟩

/-- A bounded family is determined by its family of objects. -/
theorem boundedObj_ext {A B : BoundedObj F E d l} (h : A.obj.obj = B.obj.obj) : A = B :=
  ObjectProperty.FullSubcategory.ext (WideSubcategory.ext h)

/-- A morphism of bounded families is determined by its graph. -/
theorem boundedHom_ext {A A' B B' : BoundedObj F E d l} (hA : A = A') (hB : B = B') (f : A ⟶ B)
    (g : A' ⟶ B') (h : CobHom.graph? f.hom.hom = CobHom.graph? g.hom.hom) :
    f = eqToHom hA ≫ g ≫ eqToHom hB.symm := by
  subst hA hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
    boundedι.map_injective (X := A) (Y := B) (WideSubcategory.hom_ext _ (CobHom.ext_graph h))

/-- A chain of length one is determined by its ends and its graph. -/
theorem chain_ext {x y : BoundedChain F E d 1 l} (h₀ : chainObj x 0 = chainObj y 0)
    (h₁ : chainObj x 1 = chainObj y 1) (hg : chainGraph x = chainGraph y) : x = y :=
  ComposableArrows.ext₁ (boundedObj_ext h₀) (boundedObj_ext h₁)
    (boundedHom_ext (boundedObj_ext h₀) (boundedObj_ext h₁) x.hom y.hom hg)

/-- The graph of a chain pulled back to a simplex. -/
theorem chainGraph_map (g : ⦋m⦌ ⟶ ⦋l⦌) (x : BoundedChain F E d 1 l) :
    chainGraph (((boundedNerve F E d).obj (op ⦋1⦌)).map g.op x : BoundedChain F E d 1 m) =
      (chainGraph x).map (GraphInf.map g.toOrderHom ⁻¹' ·) :=
  CobHom.graph?_pullback _ _

/-- From the first vertex of a chain of length two to the last the graphs add up. -/
theorem chainGraph_long (x : BoundedChain F E d 2 l) {g₁ g₂ g₃ : ⦋1⦌ ⟶ ⦋2⦌}
    (h₁ : g₁ = SimplexCategory.δ 2) (h₂ : g₂ = SimplexCategory.δ 0)
    (h₃ : g₃ = SimplexCategory.δ 1) :
    chainGraph (act (boundedNerve F E d) g₃ (l := op ⦋l⦌) x : BoundedChain F E d 1 l) =
      Option.merge (· ∪ ·)
        (chainGraph (act (boundedNerve F E d) g₁ (l := op ⦋l⦌) x : BoundedChain F E d 1 l))
        (chainGraph (act (boundedNerve F E d) g₂ (l := op ⦋l⦌) x : BoundedChain F E d 1 l)) := by
  subst h₁ h₂ h₃
  change CobHom.graph? (x.map' 0 2).hom.hom = Option.merge _
    (CobHom.graph? (x.map' 0 1).hom.hom) (CobHom.graph? (x.map' 1 2).hom.hom)
  rw [ComposableArrows.map'_comp x 0 1 2]
  exact CobHom.graph?_comp _ _

section Edge

variable {K : SSet.{0}} (a b : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌))

/-- The family of objects of a base at a simplex. -/
abbrev objAt {L : SimplexCategoryᵒᵖ} (κ : K.obj L) : CobObj F E d L.unop.len :=
  chainObj (a.app L κ : BoundedChain F E d 0 L.unop.len) 0

/-- A natural family of bordisms with positive boundary, as a family of edges. -/
def edgeOfFamily (W : ∀ L (κ : K.obj L), Bordism (objAt a κ) (objAt b κ))
    (hW : ∀ L κ, PositiveBoundary.IsPositiveBordism (W L κ))
    (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (κ : K.obj L),
      (W L' (K.map f κ)).graph = GraphInf.map f.unop.toOrderHom ⁻¹' (W L κ).graph) :
    K ⟶ (boundedNerve F E d).obj (op ⦋1⦌) where
  app L := ↾fun κ => (ComposableArrows.mk₁ (⟨⟨CobHom.bordism (W L κ), hW L κ⟩⟩ :
    (a.app L κ : BoundedChain F E d 0 L.unop.len).obj 0 ⟶
      (b.app L κ : BoundedChain F E d 0 L.unop.len).obj 0) : BoundedChain F E d 1 L.unop.len)
  naturality L L' f := by
    refine ConcreteCategory.hom_ext _ _ fun κ => ?_
    refine chain_ext (F := F) (E := E) (d := d) (l := L'.unop.len) ?_ ?_ ?_
    · exact congrArg (fun x : BoundedChain F E d 0 L'.unop.len => chainObj x 0)
        (NatTrans.naturality_apply a f κ)
    · exact congrArg (fun x : BoundedChain F E d 0 L'.unop.len => chainObj x 0)
        (NatTrans.naturality_apply b f κ)
    · exact (congrArg some (hnat f κ)).trans (chainGraph_map (F := F) (E := E) (d := d) f.unop
        (ComposableArrows.mk₁ (⟨⟨CobHom.bordism (W L κ), hW L κ⟩⟩ :
          (a.app L κ : BoundedChain F E d 0 L.unop.len).obj 0 ⟶
            (b.app L κ : BoundedChain F E d 0 L.unop.len).obj 0))).symm

end Edge

end StableMappingClass.Trace
