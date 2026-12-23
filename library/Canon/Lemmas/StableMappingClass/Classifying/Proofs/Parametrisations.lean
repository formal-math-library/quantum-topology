/-
Parametrised members of a space of morphisms of the cobordism category.
-/
import Canon.CobordismProgram.CobordismCategory
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Reparametrisation
import Canon.Lemmas.StableMappingClass.PositiveBoundary.Category

/-!
# Parametrised members of a space of morphisms

The morphisms from a vertex `A` to a vertex `B` of the cobordism category form a simplicial set.
A marking fixes a member and a parametrisation of it by a surface `S`.  The members parametrised
by `S`, agreeing with the fixed parametrisation near the boundary, form a simplicial set on which
the families of diffeomorphisms of `S` fixed near the boundary act freely, and its quotient is the
subcomplex of the members that have such a parametrisation.

## Main definitions

* `StableMappingClass.Classifying.homSSet A B`: the space of morphisms.
* `StableMappingClass.Classifying.Marking A B S`: a parametrised member.
* `StableMappingClass.Classifying.Marking.paramSSet`: the parametrised members.
* `StableMappingClass.Classifying.Marking.paramComponent`: the members with a parametrisation.
* `StableMappingClass.Classifying.Marking.component`: the members whose vertices have one.
* `StableMappingClass.Classifying.Marking.simplicialAction`: the action.

## Main results

* `StableMappingClass.Classifying.Marking.trivialFibrations_kernel`: its kernel is
  trivially fibrant.
-/

open CategoryTheory Bundle Set Filter Topology Function HigherBord CobordismProgram Opposite
open CartesianMonoidalCategory (toUnit)
open StableMappingClass.PositiveBoundary (slice slice_preimage_map)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Classifying

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l m : ℕ}

/-- The constant family at a vertex. -/
def constObj (A : CobObj F E d 0) (l : ℕ) : CobObj F E d l :=
  A.pullback fun _ => 0

/-- Constant families pull back to constant families. -/
theorem constObj_pullback (A : CobObj F E d 0) (f : Fin (m + 1) → Fin (l + 1)) :
    (constObj A l).pullback f = constObj A m := by
  refine CobObj.ext (funext fun s => congrArg A.time (Subsingleton.elim _ _)) ?_
  have e : ∀ z : GraphInf F E 1 m,
      GraphInf.map (fun _ => (0 : Fin 1)) (GraphInf.map f z) = GraphInf.map (fun _ => 0) z :=
    fun z => Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) rfl) rfl
  exact Set.ext fun z => Iff.of_eq (congrArg (· ∈ A.cylinder) (e z))

/-- The time of a constant family. -/
theorem constObj_time (A : CobObj F E d 0) (s : ExtSimplex l) :
    (constObj A l).time s = A.time (ExtSimplex.vertex 0) :=
  congrArg A.time (Subsingleton.elim _ _)

/-- A bordism between equal families. -/
theorem exists_bordism_graph_eq {A A' B B' : CobObj F E d l} (hA : A = A') (hB : B = B')
    (W : Bordism A B) : ∃ W' : Bordism A' B', W'.graph = W.graph := by
  subst hA hB
  exact ⟨W, rfl⟩

/-- The graphs of the families of bordisms between two constant families. -/
def IsHomGraph (A B : CobObj F E d 0) (l : ℕ) (G : Set (GraphInf F E 1 l)) : Prop :=
  ∃ W : Bordism (constObj A l) (constObj B l), W.graph = G

/-- Pullback keeps graphs of bordisms between constant families. -/
theorem IsHomGraph.pullback {A B : CobObj F E d 0} {G : Set (GraphInf F E 1 l)}
    (h : IsHomGraph A B l G) (f : Fin (m + 1) → Fin (l + 1)) :
    IsHomGraph A B m (GraphInf.map f ⁻¹' G) := by
  obtain ⟨W, rfl⟩ := h
  exact exists_bordism_graph_eq (constObj_pullback A f) (constObj_pullback B f) (W.pullback f)

/-- The simplicial set of morphisms between two vertices. -/
def homSSet (A B : CobObj F E d 0) : SSet.{0} where
  obj D := {G : Set (GraphInf F E 1 D.unop.len) // IsHomGraph A B D.unop.len G}
  map θ := ↾fun G => ⟨GraphInf.map θ.unop.toOrderHom ⁻¹' G.1, G.2.pullback _⟩
  map_id D := by
    refine ConcreteCategory.hom_ext _ _ fun G => ?_
    exact Subtype.ext (Set.ext fun z => Iff.of_eq (congrArg (· ∈ G.1) (GraphInf.map_id z)))
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun G => ?_
    exact Subtype.ext (Set.ext fun z => Iff.of_eq (congrArg (· ∈ G.1)
      (GraphInf.map_comp (⇑θ'.unop.toOrderHom) (⇑θ.unop.toOrderHom) z)))

variable (A B : CobObj F E 2 0) (S : Type) [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A member of the morphisms from `A` to `B` with a parametrisation by `S`, the boundary going to
the two ends. -/
structure Marking where
  /-- The member. -/
  base : Bordism A B
  /-- The parametrisation. -/
  emb : ReferenceEmbedding S
  /-- The lower level is the time of the incoming end. -/
  lower_eq : emb.lower = A.time (ExtSimplex.vertex 0)
  /-- The upper level is the time of the outgoing end. -/
  upper_eq : emb.upper = B.time (ExtSimplex.vertex 0)
  /-- The boundary is at the two ends. -/
  boundary_time : ∀ b ∈ (𝓡∂ 2).boundary S,
    (emb.toFun b).2 = emb.lower ∨ (emb.toFun b).2 = emb.upper
  /-- The member is the image. -/
  slice_base : ∀ s, slice base.graph s = range fun p => toInfinity (emb.toFun p)

namespace Marking

variable {A B S} (K : Marking A B S)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The boundary is not between the ends. -/
theorem notMem_Ioo : ∀ b ∈ (𝓡∂ 2).boundary S,
    (K.emb.toFun b).2 ∉ Ioo K.emb.lower K.emb.upper := fun b hb h => by
  rcases K.boundary_time b hb with h' | h' <;> simp [h'] at h

/-- A family of embeddings with a family of bordisms having its images. -/
def IsParametrised (l : ℕ) (x : (S → ExtSimplex l → (ℕ → ℝ) × ℝ) × Set (GraphInf F E 1 l)) :
    Prop :=
  K.emb.IsEmbeddingFamily l x.1 ∧ IsHomGraph A B l x.2 ∧
    ∀ s, slice x.2 s = range fun p => x.1 p s

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Pullback keeps parametrised families. -/
theorem IsParametrised.pullback {x : (S → ExtSimplex l → (ℕ → ℝ) × ℝ) × Set (GraphInf F E 1 l)}
    (h : K.IsParametrised l x) (f : Fin (m + 1) → Fin (l + 1)) :
    K.IsParametrised m (fun p s => x.1 p (ExtSimplex.map f s), GraphInf.map f ⁻¹' x.2) :=
  ⟨h.1.comp_map f, h.2.1.pullback f, fun s => by rw [slice_preimage_map, h.2.2]⟩

/-- The simplicial set of parametrised members. -/
def paramSSet : SSet.{0} where
  obj D := {x // K.IsParametrised D.unop.len x}
  map θ := ↾fun x => ⟨(fun p s => x.1.1 p (ExtSimplex.map θ.unop.toOrderHom s),
    GraphInf.map θ.unop.toOrderHom ⁻¹' x.1.2), x.2.pullback K _⟩
  map_id D := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Subtype.ext (Prod.ext (funext fun p => funext fun s => congrArg (x.1.1 p)
      (ExtSimplex.map_id s))
      (Set.ext fun z => Iff.of_eq (congrArg (· ∈ x.1.2) (GraphInf.map_id z))))
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Subtype.ext (Prod.ext (funext fun p => funext fun s => congrArg (x.1.1 p)
      (ExtSimplex.map_comp (⇑θ'.unop.toOrderHom) (⇑θ.unop.toOrderHom) s))
      (Set.ext fun z => Iff.of_eq (congrArg (· ∈ x.1.2)
        (GraphInf.map_comp (⇑θ'.unop.toOrderHom) (⇑θ.unop.toOrderHom) z))))

/-- The member under a parametrised one. -/
def paramForget : K.paramSSet ⟶ homSSet A B where
  app _ := ↾fun x => ⟨x.1.2, x.2.2.1⟩
  naturality _ _ _ := rfl

/-- The members that have a parametrisation: those in one euclidean space over all parameters. -/
def paramComponent : (homSSet A B).Subcomplex :=
  SSet.Subcomplex.range K.paramForget

/-- The component: the members whose vertices have parametrisations. -/
def component : (homSSet A B).Subcomplex where
  obj D := {G | ∀ v : Fin (D.unop.len + 1),
    (homSSet A B).map (SimplexCategory.const ⦋0⦌ D.unop v).op G ∈ K.paramComponent.obj (op ⦋0⦌)}
  map θ G hG := fun v => by
    rw [← Functor.map_comp_apply, show θ ≫ (SimplexCategory.const ⦋0⦌ _ v).op =
      (SimplexCategory.const ⦋0⦌ _ (θ.unop.toOrderHom v)).op from Quiver.Hom.unop_inj (by
        ext; rfl)]
    exact hG _

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The parametrised members lie in the component. -/
theorem paramComponent_le_component : K.paramComponent ≤ K.component :=
  fun _ _ hG _ => K.paramComponent.map _ hG

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Membership in the parametrised members. -/
theorem mem_paramComponent_iff {D : SimplexCategoryᵒᵖ} (G : (homSSet A B).obj D) :
    G ∈ K.paramComponent.obj D ↔ ∃ φ, K.IsParametrised D.unop.len (φ, G.1) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1.1, x.2⟩
  · rintro ⟨φ, h⟩
    exact ⟨⟨(φ, G.1), h⟩, rfl⟩

variable [T2Space S] [CompactSpace S] [PreconnectedSpace S]
  (o : Manifold.Orientation (𝓡∂ 2) S) (hb : ((𝓡∂ 2).boundary S).Nonempty)

omit [PreconnectedSpace S] in
/-- Reparametrisation keeps parametrised families. -/
theorem IsParametrised.comp_diffeoFamily
    {x : (S → ExtSimplex l → (ℕ → ℝ) × ℝ) × Set (GraphInf F E 1 l)}
    (h : K.IsParametrised l x) (f : diffeoFamilies o l) :
    K.IsParametrised l (fun p s => x.1 ((f.1 s : S ≃ₜ S) p) s, x.2) :=
  ⟨h.1.comp_diffeoFamily f.2, h.2.1, fun s => by
    rw [h.2.2 s]
    exact ((f.1 s : S ≃ₜ S).surjective.range_comp (fun p => x.1 p s)).symm⟩

/-- The free action of families of diffeomorphisms on parametrised members, whose quotient is the
component. -/
def simplicialAction :
    SimplicialAction K.paramSSet (K.paramComponent : SSet.{0}) (Surface.Mod o (∅ : Set S)) where
  sym := diffeoSimplicial o
  proj := SSet.Subcomplex.toRange K.paramForget
  act D f x :=
    let g : diffeoFamilies o D.unop.len := f
    ⟨(fun p s => x.1.1 (((g⁻¹).1 s : S ≃ₜ S) p) s, x.1.2), x.2.comp_diffeoFamily K o g⁻¹⟩
  act_one D x := Subtype.ext (Prod.ext rfl rfl)
  act_mul D f g x := Subtype.ext (Prod.ext rfl rfl)
  act_map θ f x := rfl
  free D f x h := by
    let g : diffeoFamilies o D.unop.len := f
    have h' : ∀ p s, x.1.1 (((g⁻¹).1 s : S ≃ₜ S) p) s = x.1.1 p s := fun p s =>
      congrFun (congrFun (congrArg (fun y : K.paramSSet.obj D => y.1.1) h) p) s
    have e : g⁻¹ = 1 := Subtype.ext (funext fun s => Subtype.ext (Homeomorph.ext fun p =>
      x.2.1.injective s (h' p s)))
    exact inv_eq_one.1 e
  surjective D y := by
    obtain ⟨_, x, rfl⟩ := y
    exact ⟨x, rfl⟩
  orbit D x y := by
    constructor
    · intro h
      have hG : x.1.2 = y.1.2 := congrArg (fun z => z.1.1) h
      obtain ⟨f, hf⟩ := x.2.1.exists_diffeoFamily o y.2.1 K.notMem_Ioo hb fun s => by
        rw [← y.2.2.2 s, ← x.2.2.2 s, hG]
      refine ⟨f⁻¹, Subtype.ext (Prod.ext (funext fun p => funext fun s => ?_) hG)⟩
      exact hf p s
    · rintro ⟨f, rfl⟩
      rfl
  component D := familyClassHom o D.unop.len
  component_map θ f := familyClassHom_pullbackFamily _ f
  component_surjective := familyClassHom_surjective

end Marking

variable {S} [T2Space S] [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The class of families of diffeomorphisms in the class of the identity. -/
def trivialFamilyClass (o : Manifold.Orientation (𝓡∂ 2) S) : FamilyClass Unit (nearFixing o) where
  good _ g := IsDiffeoFamily o (g ()) ∧ ∀ s, classHom o (g () s) = 1
  good_map f _ h := ⟨(pullbackFamily f ⟨_, h.1⟩).2, fun _ => h.2 _⟩

/-- **The kernel of an action of the families of diffeomorphisms is trivially fibrant when
families of diffeomorphisms fill.** -/
theorem trivialFibrations_kernel_of_fills (h : FillsDiffeoFamilies o) {E Q : SSet.{0}}
    (M : SimplicialAction E Q (Surface.Mod o (∅ : Set S))) (hs : M.sym = diffeoSimplicial o)
    (hc : HEq M.component fun D : SimplexCategoryᵒᵖ => familyClassHom o D.unop.len) :
    SSet.trivialFibrations (toUnit M.kernel) := by
  obtain ⟨sym, proj, act, a₁, a₂, a₃, a₄, a₅, a₆, comp, c₁, c₂⟩ := M
  subst hs
  cases hc
  have hK : SSet.trivialFibrations (toUnit (trivialFamilyClass o).toSSet) := by
    refine FamilyClass.trivialFibrations_toUnit _ ⟨fun _ _ => 1,
      (1 : diffeoFamilies o 0).2, fun _ => map_one _⟩ fun l g hg => ?_
    obtain ⟨f, hf1, hf2⟩ := h l (g ()) fun j => hg j
    exact ⟨fun _ => f.1, ⟨f.2, hf1⟩, fun j _ s hs => hf2 j s hs⟩
  set M : SimplicialAction E Q (Surface.Mod o (∅ : Set S)) := ⟨diffeoSimplicial o, proj, act, a₁,
    a₂, a₃, a₄, a₅, a₆, fun D => familyClassHom o D.unop.len, c₁, c₂⟩
  rw [SSet.trivialFibrations_toUnit_iff_boundary] at hK ⊢
  intro n φ
  let fwd : M.kernel ⟶ (trivialFamilyClass o).toSSet :=
    { app := fun D => ↾fun a =>
        let g : diffeoFamilies o D.unop.len := a.1
        ⟨fun _ => g.1, g.2, fun s => (classHom_eq g s (ExtSimplex.vertex 0)).trans a.2⟩
      naturality := fun _ _ _ => rfl }
  let back : (trivialFamilyClass o).toSSet ⟶ M.kernel :=
    { app := fun D => ↾fun g =>
        ⟨(⟨g.1 (), g.2.1⟩ : diffeoFamilies o D.unop.len), g.2.2 (ExtSimplex.vertex 0)⟩
      naturality := fun _ _ _ => rfl }
  obtain ⟨y, hy⟩ := hK n (φ ≫ fwd)
  refine ⟨y ≫ back, ?_⟩
  rw [← Category.assoc, hy, Category.assoc]
  exact Category.comp_id φ

/-- **The kernel of the action on parametrised members is trivially fibrant when families of
diffeomorphisms fill.** -/
theorem Marking.trivialFibrations_kernel [PreconnectedSpace S] {A B : CobObj F E 2 0}
    (K : Marking A B S) (hb : ((𝓡∂ 2).boundary S).Nonempty) (h : FillsDiffeoFamilies o) :
    SSet.trivialFibrations (toUnit (K.simplicialAction o hb).kernel) :=
  trivialFibrations_kernel_of_fills h _ rfl HEq.rfl

end StableMappingClass.Classifying
