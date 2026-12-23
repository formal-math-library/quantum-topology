/-
The Segal condition for diagrams of categories, as diagrams of bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.CobordismLurie.SegalDiagram
import Canon.Lemmas.StatementNotions.Tricategory.SimplicialCocycle

/-!
# The Segal condition for diagrams of categories, as diagrams of bicategories

* `StatementNotions.equivalent_locallyDiscrete_iff`: in a category, as a bicategory, the equivalent
  objects are the isomorphic ones.
* `StatementNotions.segal_locallyDiscrete`: for a diagram of categories with the Segal condition, as a
  diagram of bicategories, the strings of arrows are the families of arrows up to equivalence.
* `StatementNotions.isSegalDiagram_simplices`: a simplicial set satisfies the Segal condition if its
  simplices are the families of its 1-simplices.
-/

universe v u t uO

open CategoryTheory Bicategory Opposite CobordismLurie Simplicial

namespace StatementNotions

/-- Objects of a category are equivalent in it as a bicategory if they are isomorphic. -/
theorem equivalent_locallyDiscrete_iff {C : Type u} [Category.{v} C] {x y : LocallyDiscrete C} :
    Bicategory.Equivalent (LocallyDiscrete C) x y ↔ Nonempty (x.as ≅ y.as) := by
  constructor
  · rintro ⟨f, g, ⟨u⟩, ⟨c⟩⟩
    exact ⟨⟨f.as, g.as, (congrArg Discrete.as (LocallyDiscrete.eq_of_hom u.hom)).symm,
      congrArg Discrete.as (LocallyDiscrete.eq_of_hom c.hom)⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨e.hom⟩, ⟨e.inv⟩, ⟨eqToIso (congrArg Discrete.mk e.hom_inv_id.symm)⟩,
      ⟨eqToIso (congrArg Discrete.mk e.inv_hom_id)⟩⟩

theorem isEquivalence_pi'_mapFunctor_toPseudofunctor {ι : Type} {C : Type u} [Category.{v} C]
    {D : ι → Type u} [∀ i, Category.{v} (D i)] (F : ∀ i, C ⥤ D i)
    [(Functor.pi' F).IsEquivalence] (a b : LocallyDiscrete C) :
    (Functor.pi' fun i => (F i).toPseudofunctor.mapFunctor a b).IsEquivalence := by
  have h := (Functor.FullyFaithful.ofFullyFaithful (Functor.pi' F)).map_bijective a.as b.as
  have e {f g : ∀ i, (F i).toPseudofunctor.obj a ⟶ (F i).toPseudofunctor.obj b} (η : f ⟶ g) :
      (fun i => (f i).as) = fun i => (g i).as :=
    funext fun i => congrArg Discrete.as (LocallyDiscrete.eq_of_hom (η i))
  exact ⟨⟨fun _ => Subsingleton.elim _ _⟩,
    ⟨fun η => ⟨eqToHom (Discrete.ext (h.1 (e η))), funext fun _ => Subsingleton.elim _ _⟩⟩,
    ⟨fun f => (h.2 fun i => (f i).as).imp' Discrete.mk fun g hg =>
      ⟨eqToIso (funext fun i => congrArg Discrete.mk (congrFun hg i))⟩⟩⟩

/-- A condition on the edges of the spine of a simplex, with the vertices of the edges as vertices of
the simplex. -/
theorem spineEdge_iff {O : Type uO} {s : LabelledSimplex O}
    {P : (t : Fin s.len → LabelledSimplex O) → (∀ i, t i ⟶ s) → Prop} :
    P _ s.spineEdge ↔ P (fun i => ⟨1, s.vert ∘ (SimplexCategory.mkOfSucc i).toOrderHom⟩)
      fun i => ⟨SimplexCategory.mkOfSucc i, fun _ => rfl⟩ := by
  have key (v : Fin s.len → Fin 2 → O)
      (h : (fun i => s.vert ∘ (SimplexCategory.mkOfSucc i).toOrderHom) = v) :
      P (fun i => ⟨1, v i⟩)
          (fun i => ⟨SimplexCategory.mkOfSucc i, fun k => congrFun (congrFun h i) k⟩) ↔
        P (fun i => ⟨1, s.vert ∘ (SimplexCategory.mkOfSucc i).toOrderHom⟩)
          fun i => ⟨SimplexCategory.mkOfSucc i, fun _ => rfl⟩ := by
    subst h
    rfl
  exact key (fun i => ![s.vert i.castSucc, s.vert i.succ]) (funext fun i => funext fun k => by
    fin_cases k <;> rfl)

/-- For a diagram of categories with the Segal condition, as a diagram of bicategories, the strings
of arrows are the families of arrows up to equivalence. -/
theorem segal_locallyDiscrete {O : Type uO} {Q : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}}
    (hQ : IsSegalDiagram Q) (s : LabelledSimplex O) :
    let F (i : Fin s.len) := (Q ⋙ locallyDiscrete).map (Quiver.Hom.op
      (X := ⟨1, s.vert ∘ (SimplexCategory.mkOfSucc i).toOrderHom⟩)
      ⟨SimplexCategory.mkOfSucc i, fun _ => rfl⟩)
    (∀ a b, (Functor.pi' fun i => (F i).mapFunctor a b).IsEquivalence) ∧
      ∀ b : ∀ _ : Fin s.len, (Q ⋙ locallyDiscrete).obj _, ∃ a, ∀ i,
        Equivalent _ ((F i).obj a) (b i) := by
  refine (spineEdge_iff (P := fun t f =>
    (∀ a b, (Functor.pi' fun i =>
      ((Q ⋙ locallyDiscrete).map (f i).op).mapFunctor a b).IsEquivalence) ∧
      ∀ b : ∀ i, (Q ⋙ locallyDiscrete).obj (op (t i)), ∃ a, ∀ i,
        Equivalent _ (((Q ⋙ locallyDiscrete).map (f i).op).obj a) (b i))).1 ?_
  have := hQ s
  exact ⟨isEquivalence_pi'_mapFunctor_toPseudofunctor _, fun b =>
    ⟨⟨(spine Q s).objPreimage fun i => LocallyDiscrete.as (b i)⟩, fun i =>
      equivalent_locallyDiscrete_iff.2
        ⟨Pi.isoApp ((spine Q s).objObjPreimageIso fun i => LocallyDiscrete.as (b i)) i⟩⟩⟩

/-- Functors between sets are together an equivalence with a product if they are together
bijective. -/
theorem isEquivalence_pi'_discrete {ι : Type} {α : Type u} {β : ι → Type u}
    (F : ∀ i, Discrete α ⥤ Discrete (β i))
    (h : Function.Bijective fun x i => ((F i).obj ⟨x⟩).as) : (Functor.pi' F).IsEquivalence :=
  ⟨⟨fun _ => Subsingleton.elim _ _⟩,
    ⟨fun f => ⟨eqToHom (Discrete.ext (h.1 (funext fun i => Discrete.eq_of_hom (f i)))),
      funext fun _ => Subsingleton.elim _ _⟩⟩,
    ⟨fun f => (h.2 fun i => (f i).as).imp' Discrete.mk fun _ hx =>
      ⟨eqToIso (funext fun i => congrArg Discrete.mk (congrFun hx i))⟩⟩⟩

/-- A simplicial set satisfies the Segal condition if its simplices are the families of its
1-simplices. -/
theorem isSegalDiagram_simplices {X : SSet.{t}} (h : ∀ n, Function.Bijective
    fun (x : X _⦋n⦌) (i : Fin n) => X.map (SimplexCategory.mkOfSucc i).op x) :
    IsSegalDiagram (O := PUnit.{1}) (Functor.op { obj s := ⦋s.len⦌, map f := f.1 } ⋙ X ⋙
      typeToCat) := fun s =>
  isEquivalence_pi'_discrete _ (h s.len)

end StatementNotions
