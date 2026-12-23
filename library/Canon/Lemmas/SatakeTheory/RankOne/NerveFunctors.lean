import Canon.Lemmas.InfinityCat.LocalizationDeformation

/-!
# Composite functors before a localisation of a nerve

The nerve of a composite functor is the composite of the nerves; so a transformation from the
identity to a composite of two functors compares a localisation with what remains of it after the
two functors. Both are stated for variable categories: in a category of complexes the comparison of
the two forms is long to check.

## Main results

* `SatakeTheory.RankOne.nerveMap_comp_eq`
* `SatakeTheory.RankOne.nerveMap_comp_assoc`
* `SatakeTheory.RankOne.nerveMap_comp_comp_eq_of_square`
* `SatakeTheory.RankOne.natEquiv_nerveMap_comp_of_unit`
* `SatakeTheory.RankOne.nerveMap_comp_eq_of_app`
* `SatakeTheory.RankOne.nerveMap_comp_eq_of_triangle`
* `SatakeTheory.RankOne.whisker_nerveMap_pairs`
-/

universe v u

open CategoryTheory SSet InfinityCat Simplicial MonoidalCategory

namespace SatakeTheory.RankOne

variable {A A' B : Type u} [Category.{v} A] [Category.{v} A'] [Category.{v} B]

/-- The nerve of a composite functor. -/
theorem nerveMap_comp_eq (F : A ⥤ A') (G : A' ⥤ B) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  rfl

/-- The nerve of a composite functor, before a map. -/
theorem nerveMap_comp_assoc (F : A ⥤ A') (G : A' ⥤ B) {N : SSet.{max u v}} (l : nerve B ⟶ N) :
    nerveMap (F ⋙ G) ≫ l = nerveMap F ≫ nerveMap G ≫ l :=
  Category.assoc (nerveMap F) (nerveMap G) l

/-- The nerves of a commutative square of functors, before a map. -/
theorem nerveMap_comp_comp_eq_of_square {C : Type u} [Category.{v} C] {F : A ⥤ A'} {G : A' ⥤ B}
    {F' : A ⥤ C} {G' : C ⥤ B} (h : F ⋙ G = F' ⋙ G') {N : SSet.{max u v}} (l : nerve B ⟶ N) :
    (nerveMap F ≫ nerveMap G) ≫ l = nerveMap F' ≫ nerveMap G' ≫ l :=
  (congrArg (fun K : A ⥤ B => nerveMap K ≫ l) h).trans (nerveMap_comp_assoc F' G' l)

/-- If the components of a transformation from the identity to a composite of two functors become
invertible in a localisation, the localisation is isomorphic to itself after the two functors. -/
theorem natEquiv_nerveMap_comp_of_unit {L : SSet.{max u v}} [Quasicategory L] {loc : nerve A ⟶ L}
    {W : MorphismProperty A} (hloc : ∀ e, nerveEdges W e → L.IsInvertibleEdge (loc.app _ e))
    (R : B ⥤ A) {M : A ⥤ A'} {T : A' ⥤ A} (η : 𝟭 A ⟶ M ⋙ T) (hη : ∀ a, W (η.app a)) :
    SSet.NatEquiv (nerveMap R ≫ loc) (nerveMap (R ⋙ M) ≫ nerveMap T ≫ loc) :=
  natEquiv_nerveMap_comp_of_app hloc (F := R) (G := (R ⋙ M) ⋙ T) (Functor.whiskerLeft R η)
    fun b => hη (R.obj b)

/-- A map out of a nerve after the nerve of a functor, simplex by simplex. -/
theorem nerveMap_comp_eq_of_app {N : SSet.{max u v}} {F : A ⥤ A'} {g : nerve A' ⟶ N}
    {f : nerve A ⟶ N} (h : ∀ (n : SimplexCategoryᵒᵖ) (x : ComposableArrows A n.unop.len),
      g.app n (x ⋙ F) = f.app n x) : nerveMap F ≫ g = f :=
  SSet.hom_ext fun n => by
    ext x
    exact h n x

/-- Maps out of nerves given by functors to one category, after a functor over it. -/
theorem nerveMap_comp_eq_of_triangle {C : Type*} [Category* C] {F : A ⥤ A'} {P' : A' ⥤ C}
    {P : A ⥤ C} (h : F ⋙ P' = P) {N : SSet.{max u v}}
    (e : ∀ n : SimplexCategoryᵒᵖ, ComposableArrows C n.unop.len → N.obj n) {p' : nerve A' ⟶ N}
    {p : nerve A ⟶ N}
    (hp' : ∀ (n : SimplexCategoryᵒᵖ) (x : ComposableArrows A' n.unop.len),
      p'.app n x = e n (x ⋙ P'))
    (hp : ∀ (n : SimplexCategoryᵒᵖ) (x : ComposableArrows A n.unop.len), p.app n x = e n (x ⋙ P)) :
    nerveMap F ≫ p' = p :=
  nerveMap_comp_eq_of_app fun n x => by
    subst h
    exact (hp' n _).trans (hp n x).symm

/-- If a functor of pairs does not see a functor `F` of the first entries once the second entries
have passed a functor `G`, the maps of pairs of chains do not see it either. -/
theorem whisker_nerveMap_pairs {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    {F : A ⥤ A} {G : B ⥤ C} {R : A × C ⥤ D} (h : F.prod G ⋙ R = (𝟭 A).prod G ⋙ R) (T : D ⥤ E)
    {pairs : nerve A ⊗ nerve C ⟶ nerve (A × C)}
    (hp : ∀ (n : SimplexCategoryᵒᵖ) (x : ComposableArrows A n.unop.len)
      (y : ComposableArrows C n.unop.len), pairs.app n (x, y) = Functor.prod' x y)
    {N : SSet.{max u v}} (l : nerve E ⟶ N) :
    nerveMap F ▷ nerve B ≫ nerve A ◁ nerveMap G ≫ pairs ≫ nerveMap (R ⋙ T) ≫ l =
      nerve A ◁ nerveMap G ≫ pairs ≫ nerveMap (R ⋙ T) ≫ l := by
  refine SSet.hom_ext fun n => ?_
  ext ⟨x, y⟩
  refine (congrArg (fun z => l.app n ((nerveMap (R ⋙ T)).app n z)) (hp n (x ⋙ F) (y ⋙ G))).trans
    (Eq.trans ?_ (congrArg (fun z => l.app n ((nerveMap (R ⋙ T)).app n z)) (hp n x (y ⋙ G))).symm)
  exact congrArg (fun Φ : A × B ⥤ D => l.app n (Functor.prod' x y ⋙ Φ ⋙ T)) h

end SatakeTheory.RankOne
