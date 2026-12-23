/-
Splittings of families of singular manifolds into summands.
-/
import Canon.Lemmas.InfinityCat.CoherentTransformation
import Canon.Lemmas.Topology.Conical.FamilyLift
import Canon.Lemmas.Topology.Conical.FamilyMember

/-!
# Splittings of families of singular manifolds

Let `α` be a map of pointed index sets from `⟨n⟩` to `⟨l⟩`.  A splitting over `α` is a morphism
over `α` of families of singular manifolds whose members sent to an index cover the member of
that index, so that this member is their disjoint union.  Splittings form a simplicial category,
a simplex of morphisms being a pair of simplices of morphisms over the identities of the index
sets that commute with the two splittings.  Its two projections to families are joined by the
splittings themselves, a natural transformation that gives a homotopy of maps of coherent nerves.

## Main definitions

* `Topology.SnglrFam.Splitting α`, with the projections `srcFunctor`, `tgtFunctor` and
  `memberFunctor`.
* `Topology.SnglrFam.Splitting.cylinder α`: the homotopy from the sources to the targets.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set MonoidalCategory

noncomputable section

namespace Topology.SnglrFam

/-- The parameter of a vertex. -/
abbrev vertexParam : Fin (op ⦋0⦌).unop.len → ℝ := 0

/-- The identity simplex of a family has the identity as map of indices. -/
@[simp] theorem index_sId (x : SnglrFam) (d : SimplexCategoryᵒᵖ) :
    HomSimplex.index (CoherentNerve.sId x d) = some :=
  rfl

/-- The map of indices of a composite. -/
theorem index_sComp {x y z : SnglrFam} {d : SimplexCategoryᵒᵖ} (f : (sHom x y).obj d)
    (g : (sHom y z).obj d) (i : Fin x.card) :
    HomSimplex.index (CoherentNerve.sComp f g) i =
      (HomSimplex.index f i).bind (HomSimplex.index g) :=
  rfl

/-- A splitting over a map `α` of pointed index sets: a morphism of families over `α` whose
members sent to an index cover the member of that index. -/
structure Splitting {n l : ℕ} (α : Fin n → Option (Fin l)) : Type 1 where
  /-- The members of the source. -/
  src : Fin n → SnglrInfty
  /-- The members of the target. -/
  tgt : Fin l → SnglrInfty
  /-- The morphism. -/
  hom : ofFn src ⟶ ofFn tgt
  /-- It lies over `α`. -/
  index_hom : hom.index = α
  /-- Every point of the target is in the image of a member. -/
  exists_eq : ∀ (j : Fin l) (y : (tgt j).space.carrier),
    ∃ (i : Fin n) (h : hom.index i = some j) (x : (src i).space.carrier),
      (hom.map i j h).1 (vertexParam, x) = y

namespace Splitting

variable {n l : ℕ} {α : Fin n → Option (Fin l)}

/-- The source family. -/
abbrev srcFam (s : Splitting α) : SnglrFam :=
  ofFn s.src

/-- The target family. -/
abbrev tgtFam (s : Splitting α) : SnglrFam :=
  ofFn s.tgt

/-- A pair of simplices of morphisms over the identities of the index sets commutes with two
splittings. -/
def IsSquare (s s' : Splitting α) {d : SimplexCategoryᵒᵖ}
    (p : (sHom s.srcFam s'.srcFam).obj d × (sHom s.tgtFam s'.tgtFam).obj d) : Prop :=
  HomSimplex.index p.1 = some ∧ HomSimplex.index p.2 = some ∧
    CoherentNerve.sComp (CoherentNerve.constSimplex s.hom d) p.2 =
      CoherentNerve.sComp p.1 (CoherentNerve.constSimplex s'.hom d)

/-- The simplices of morphisms of splittings. -/
def Square (s s' : Splitting α) (d : SimplexCategoryᵒᵖ) : Type :=
  {p : (sHom s.srcFam s'.srcFam).obj d × (sHom s.tgtFam s'.tgtFam).obj d // IsSquare s s' p}

/-- Squares restrict along simplicial operators. -/
theorem IsSquare.map {s s' : Splitting α} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    {p : (sHom s.srcFam s'.srcFam).obj d × (sHom s.tgtFam s'.tgtFam).obj d}
    (h : IsSquare s s' p) :
    IsSquare s s' ((sHom s.srcFam s'.srcFam).map θ p.1, (sHom s.tgtFam s'.tgtFam).map θ p.2) := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [← CoherentNerve.map_constSimplex s.hom θ, ← CoherentNerve.map_constSimplex s'.hom θ,
    ← CoherentNerve.sComp_map, ← CoherentNerve.sComp_map, h.2.2]

/-- The simplicial set of morphisms of splittings. -/
def homSpace (s s' : Splitting α) : SSet.{0} where
  obj d := Square s s' d
  map θ := ↾fun p => ⟨((sHom s.srcFam s'.srcFam).map θ p.1.1,
    (sHom s.tgtFam s'.tgtFam).map θ p.1.2), p.2.map θ⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom ((sHom s.srcFam s'.srcFam).map_id d) p.1.1
    · exact ConcreteCategory.congr_hom ((sHom s.tgtFam s'.tgtFam).map_id d) p.1.2
  map_comp θ η := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom ((sHom s.srcFam s'.srcFam).map_comp θ η) p.1.1
    · exact ConcreteCategory.congr_hom ((sHom s.tgtFam s'.tgtFam).map_comp θ η) p.1.2

/-- The identity pair is a square. -/
theorem isSquare_id (s : Splitting α) (d : SimplexCategoryᵒᵖ) :
    IsSquare s s (CoherentNerve.sId s.srcFam d, CoherentNerve.sId s.tgtFam d) :=
  ⟨rfl, rfl, (CoherentNerve.sComp_id _).trans (CoherentNerve.sId_comp _).symm⟩

/-- Squares compose. -/
theorem IsSquare.comp {s t u : Splitting α} {d : SimplexCategoryᵒᵖ}
    {p : (sHom s.srcFam t.srcFam).obj d × (sHom s.tgtFam t.tgtFam).obj d}
    {q : (sHom t.srcFam u.srcFam).obj d × (sHom t.tgtFam u.tgtFam).obj d}
    (hp : IsSquare s t p) (hq : IsSquare t u q) :
    IsSquare s u (CoherentNerve.sComp p.1 q.1, CoherentNerve.sComp p.2 q.2) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    rw [index_sComp, hp.1, hq.1, Option.bind_some]
  · funext i
    rw [index_sComp, hp.2.1, hq.2.1, Option.bind_some]
  · rw [← CoherentNerve.sComp_assoc, hp.2.2, CoherentNerve.sComp_assoc, hq.2.2,
      ← CoherentNerve.sComp_assoc]

/-- The composite of squares. -/
def Square.comp {s t u : Splitting α} {d : SimplexCategoryᵒᵖ} (p : Square s t d)
    (q : Square t u d) : Square s u d :=
  ⟨(CoherentNerve.sComp p.1.1 q.1.1, CoherentNerve.sComp p.1.2 q.1.2), p.2.comp q.2⟩

/-- The identity square. -/
def Square.id (s : Splitting α) (d : SimplexCategoryᵒᵖ) : Square s s d :=
  ⟨(CoherentNerve.sId s.srcFam d, CoherentNerve.sId s.tgtFam d), isSquare_id s d⟩

theorem Square.id_comp {s t : Splitting α} {d : SimplexCategoryᵒᵖ} (p : Square s t d) :
    (Square.id s d).comp p = p :=
  Subtype.ext (Prod.ext (CoherentNerve.sId_comp _) (CoherentNerve.sId_comp _))

theorem Square.comp_id {s t : Splitting α} {d : SimplexCategoryᵒᵖ} (p : Square s t d) :
    p.comp (Square.id t d) = p :=
  Subtype.ext (Prod.ext (CoherentNerve.sComp_id _) (CoherentNerve.sComp_id _))

theorem Square.assoc {r s t u : Splitting α} {d : SimplexCategoryᵒᵖ} (p : Square r s d)
    (q : Square s t d) (w : Square t u d) : (p.comp q).comp w = p.comp (q.comp w) :=
  Subtype.ext (Prod.ext (CoherentNerve.sComp_assoc _ _ _) (CoherentNerve.sComp_assoc _ _ _))

instance : EnrichedCategory SSet.{0} (Splitting α) where
  Hom := homSpace
  id s :=
    { app := fun d => ↾fun _ => Square.id s d
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext ?_ ?_)
        · exact NatTrans.naturality_apply (eId SSet s.srcFam) θ PUnit.unit
        · exact NatTrans.naturality_apply (eId SSet s.tgtFam) θ PUnit.unit }
  comp s t u :=
    { app := fun d => ↾fun p => Square.comp p.1 p.2
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
        · exact (CoherentNerve.sComp_map θ p.1.1.1 p.2.1.1).symm
        · exact (CoherentNerve.sComp_map θ p.1.1.2 p.2.1.2).symm }
  id_comp s t := by
    ext d p : 4
    exact Square.id_comp p
  comp_id s t := by
    ext d p : 4
    exact Square.comp_id p
  assoc r s t u := by
    ext d p : 4
    exact Square.assoc p.1 p.2.1 p.2.2

instance : Category (Splitting α) where
  Hom s t := (homSpace s t) _⦋0⦌
  id s := Square.id s _
  comp p q := Square.comp p q
  id_comp := Square.id_comp
  comp_id := Square.comp_id
  assoc := Square.assoc

instance : SimplicialCategory (Splitting α) where
  toEnrichedCategory := inferInstance
  homEquiv := (SSet.unitHomEquiv _).symm
  homEquiv_id _ := (SSet.unitHomEquiv _).symm_apply_eq.2 rfl
  homEquiv_comp f g := (SSet.unitHomEquiv _).symm_apply_eq.2
    (congrArg₂ (fun a b => Square.comp a b)
      ((SSet.unitHomEquiv _).apply_symm_apply f).symm
      ((SSet.unitHomEquiv _).apply_symm_apply g).symm)

variable (α)

/-- The sources, as a simplicial functor. -/
def srcFunctor : EnrichedFunctor SSet.{0} (Splitting α) SnglrFam where
  obj s := s.srcFam
  map _ _ := { app := fun _ => ↾fun p => p.1.1, naturality := fun _ _ _ => rfl }
  map_id _ := by
    ext d p : 4
    rfl
  map_comp _ _ _ := by
    ext d p : 4
    rfl

/-- The targets, as a simplicial functor. -/
def tgtFunctor : EnrichedFunctor SSet.{0} (Splitting α) SnglrFam where
  obj s := s.tgtFam
  map _ _ := { app := fun _ => ↾fun p => p.1.2, naturality := fun _ _ _ => rfl }
  map_id _ := by
    ext d p : 4
    rfl
  map_comp _ _ _ := by
    ext d p : 4
    rfl

/-- A member of the sources, as a simplicial functor to singular manifolds. -/
def memberFunctor (i : Fin n) : EnrichedFunctor SSet.{0} (Splitting α) SnglrInfty where
  obj s := s.src i
  map s t :=
    { app := fun d => ↾fun p => HomSimplex.map p.1.1 i i (congrFun p.2.1 i)
      naturality := fun _ _ _ => rfl }
  map_id _ := by
    ext d p : 4
    rfl
  map_comp s t u := by
    ext d p : 4
    exact SnglrFam.compMap_eq p.1.1.1 p.2.1.1 (congrFun (p.1.2.comp p.2.2).1 i)
      (congrFun p.1.2.1 i) (congrFun p.2.2.1 i)

/-- The splittings form a natural transformation from the sources to the targets. -/
theorem isNatural_hom :
    CoherentNerve.IsNatural (F₀ := srcFunctor α) (F₁ := tgtFunctor α)
      fun s : Splitting α => s.hom :=
  fun _ _ _ p => p.2.2.2

/-- The homotopy from the sources to the targets given by the splittings. -/
def cylinder : SimplicialNerve (Splitting α) ⊗ Δ[1] ⟶ snglrTensorNerve :=
  CoherentNerve.transformation _ (isNatural_hom α)

/-- The homotopy starts at the sources. -/
theorem ι₀_comp_cylinder :
    SSet.ι₀ ≫ cylinder α = CoherentNerve.mapOfEnriched (srcFunctor α) :=
  CoherentNerve.ι₀_comp_transformation _ _

/-- The homotopy ends at the targets. -/
theorem ι₁_comp_cylinder :
    SSet.ι₁ ≫ cylinder α = CoherentNerve.mapOfEnriched (tgtFunctor α) :=
  CoherentNerve.ι₁_comp_transformation _ _

end Splitting

end Topology.SnglrFam
