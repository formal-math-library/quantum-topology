import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Maps between coherent nerves and nerves of ordinary categories

A rule assigning to the simplices of the mapping spaces of a simplicial category morphisms of an
ordinary category, constant on each simplex and compatible with identities and composition, gives
a map from the coherent nerve to the nerve. In the other direction a rule assigning to morphisms
compatible constant simplices gives a map from the nerve to the coherent nerve.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace Canon

variable (C : Type) [EnrichedCategory SSet.{0} C] (D : Type) [Category.{0} D]

/-- A simplicial functor from a simplicial category to an ordinary category, given on the simplices
of the mapping spaces.


-/
structure CoherentProjection where
  /-- The effect on objects. -/
  obj : C → D
  /-- The morphism under a simplex of maps. -/
  map : ∀ {X Y : C} {L : SimplexCategoryᵒᵖ}, (X ⟶[SSet.{0}] Y).obj L → (obj X ⟶ obj Y)
  map_restrict : ∀ {X Y : C} {L L' : SimplexCategoryᵒᵖ} (u : L ⟶ L')
    (f : (X ⟶[SSet.{0}] Y).obj L), map ((X ⟶[SSet.{0}] Y).map u f) = map f
  map_id : ∀ (X : C) (L : SimplexCategoryᵒᵖ), map ((eId SSet.{0} X).app L PUnit.unit) = 𝟙 (obj X)
  map_comp : ∀ {X Y Z : C} {L : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{0}] Y).obj L)
    (g : (Y ⟶[SSet.{0}] Z).obj L), map ((eComp SSet.{0} X Y Z).app L (f, g)) = map f ≫ map g

/-- A simplicial functor from an ordinary category to a simplicial category, given by constant
simplices.


-/
structure CoherentInclusion where
  /-- The effect on objects. -/
  obj : D → C
  /-- The constant simplex of maps of a morphism. -/
  map : ∀ {x y : D}, (x ⟶ y) → ∀ L : SimplexCategoryᵒᵖ, (obj x ⟶[SSet.{0}] obj y).obj L
  map_restrict : ∀ {x y : D} (f : x ⟶ y) {L L' : SimplexCategoryᵒᵖ} (u : L ⟶ L'),
    (obj x ⟶[SSet.{0}] obj y).map u (map f L) = map f L'
  map_id : ∀ (x : D) (L : SimplexCategoryᵒᵖ), map (𝟙 x) L = (eId SSet.{0} (obj x)).app L PUnit.unit
  map_comp : ∀ {x y z : D} (f : x ⟶ y) (g : y ⟶ z) (L : SimplexCategoryᵒᵖ),
    map (f ≫ g) L = (eComp SSet.{0} (obj x) (obj y) (obj z)).app L (map f L, map g L)

variable {C D}

namespace CoherentProjection

variable (P : CoherentProjection C D) {m : SimplexCategoryᵒᵖ}
  (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)

/-- The object at a vertex. -/
def vertex (i : Fin (m.unop.len + 1)) : D :=
  P.obj (ForgetEnrichment.to SSet.{0} (σ.obj ⟨⟨i⟩⟩))

/-- The morphism under the maps assigned to a path. -/
noncomputable def ofPath {i j : SimplicialThickening (ULift (Fin (m.unop.len + 1)))} (p : i ⟶ j) :
    P.vertex σ i.as.down ⟶ P.vertex σ j.as.down :=
  P.map ((σ.map i j).app (op ⦋0⦌) (ComposableArrows.mk₀ p))

theorem ofPath_eq_of_hom {i j : SimplicialThickening (ULift (Fin (m.unop.len + 1)))}
    {p q : i ⟶ j} (f : p ⟶ q) : P.ofPath σ p = P.ofPath σ q := by
  have key : ∀ v : Fin 2,
      P.map ((σ.map i j).app (op ⦋0⦌)
        ((CategoryTheory.nerve (i ⟶ j)).map (SimplexCategory.δ v).op (ComposableArrows.mk₁ f))) =
      P.map ((σ.map i j).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := fun v ↦
    (congrArg P.map (NatTrans.naturality_apply (σ.map i j) (SimplexCategory.δ v).op
      (ComposableArrows.mk₁ f))).trans (P.map_restrict _ _)
  have h₁ : (CategoryTheory.nerve (i ⟶ j)).map (SimplexCategory.δ (1 : Fin 2)).op
      (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ p := ComposableArrows.ext₀ rfl
  have h₀ : (CategoryTheory.nerve (i ⟶ j)).map (SimplexCategory.δ (0 : Fin 2)).op
      (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ q := ComposableArrows.ext₀ rfl
  have k₁ := key 1
  have k₀ := key 0
  rw [h₁] at k₁
  rw [h₀] at k₀
  exact k₁.trans k₀.symm

theorem ofPath_comp {i j k : SimplicialThickening (ULift (Fin (m.unop.len + 1)))} (p : i ⟶ j)
    (q : j ⟶ k) : P.ofPath σ (p ≫ q) = P.ofPath σ p ≫ P.ofPath σ q := by
  let x : (CategoryTheory.nerve (i ⟶ j)).obj (op ⦋0⦌) × (CategoryTheory.nerve (j ⟶ k)).obj (op ⦋0⦌) :=
    (ComposableArrows.mk₀ p, ComposableArrows.mk₀ q)
  have h := congr_arg (fun g ↦ g.app (op ⦋0⦌) x) (σ.map_comp i j k)
  refine Eq.trans ?_ ((congrArg P.map h).trans (P.map_comp _ _))
  exact congrArg (fun c ↦ P.map ((σ.map i k).app (op ⦋0⦌) c)) (ComposableArrows.ext₀ rfl)

theorem ofPath_id (i : SimplicialThickening (ULift (Fin (m.unop.len + 1)))) :
    P.ofPath σ (𝟙 i) = 𝟙 _ := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (σ.map_id i) (op ⦋0⦌)) PUnit.unit
  refine Eq.trans ?_ ((congrArg P.map h).trans (P.map_id _ _))
  exact congrArg (fun c ↦ P.map ((σ.map i i).app (op ⦋0⦌) c)) (ComposableArrows.ext₀ rfl)

/-- The path consisting of two points alone. -/
def twoPointPath {J : Type*} [LinearOrder J] (i j : SimplicialThickening J) (h : i.as ≤ j.as) :
    i ⟶ j where
  I := {i.as, j.as}
  left_le k hk := by rcases hk with rfl | rfl; exacts [le_rfl, h]
  le_right k hk := by rcases hk with rfl | rfl; exacts [h, le_rfl]

/-- The map from the coherent nerve to the nerve: a simplex goes to the chain of its vertices and
of the morphisms under its paths. -/
noncomputable def toNerve : SimplicialNerve (ForgetEnrichment SSet.{0} C) ⟶ nerve D where
  app m := ↾fun σ ↦
    { obj := fun i ↦ P.vertex σ i
      map := fun {i j} f ↦ P.ofPath σ (twoPointPath ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ f.le)
      map_id := fun i ↦ by
        refine Eq.trans (congrArg (P.ofPath σ) ?_) (P.ofPath_id σ _)
        exact SimplicialThickening.hom_ext _ _ _ _ fun t ↦ by
          simp [twoPointPath, SimplicialThickening.id_I]
      map_comp := fun {i j k} f g ↦ by
        rw [← P.ofPath_comp]
        refine P.ofPath_eq_of_hom σ ⟨⟨⟨?_⟩⟩⟩
        rintro t (rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr rfl) }
  naturality m m' u := ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine CategoryTheory.Functor.ext (fun i ↦ rfl) fun i j f ↦ ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine congrArg (fun c ↦ P.map ((σ.map _ _).app (op ⦋0⦌) c)) ?_
    refine ComposableArrows.ext₀ (SimplicialThickening.hom_ext _ _ _ _ fun t ↦ ?_)
    show t ∈ u.unop.toOrderHom.uliftMap '' ({⟨i⟩, ⟨j⟩} : Set _) ↔ t ∈ ({_, _} : Set _)
    rw [Set.image_pair]
    rfl

end CoherentProjection

namespace CoherentInclusion

variable (G : CoherentInclusion C D)

theorem down_le {k : ℕ} {x y : SimplicialThickening (ULift.{0} (Fin (k + 1)))} (p : x ⟶ y) :
    x.as.down ≤ y.as.down :=
  (SimplicialThickening.Path.le (i := x.as) (j := y.as) p :)

/-- The simplex of the coherent nerve of a chain of morphisms, constant on all path spaces. -/
noncomputable def simplex {m : SimplexCategoryᵒᵖ} (c : (nerve D).obj m) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m where
  obj x := ForgetEnrichment.of SSet.{0} (G.obj (c.obj x.as.down))
  map x y :=
    { app := fun L ↦ ↾fun p ↦ G.map (c.map (homOfLE (down_le (p.obj 0)))) L
      naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦ (G.map_restrict _ u).symm }
  map_id x := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    show G.map (c.map _) L = _
    rw [Subsingleton.elim (homOfLE _) (𝟙 x.as.down), c.map_id, G.map_id]
    rfl)
  map_comp x y z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Eq.trans (congrArg (G.map · L) ?_) (G.map_comp
      (c.map (homOfLE (down_le (p.1.obj 0))))
      (c.map (homOfLE (down_le (p.2.obj 0)))) L)
    exact (congrArg c.map (Subsingleton.elim _ _)).trans (c.map_comp _ _))

/-- The map from the nerve to the coherent nerve: a chain goes to the simplex constant on all
spaces of paths. -/
noncomputable def ofNerve : nerve D ⟶ SimplicialNerve (ForgetEnrichment SSet.{0} C) where
  app m := ↾fun c ↦ simplex G c
  naturality m m' u := ConcreteCategory.hom_ext _ _ fun c ↦ rfl

end CoherentInclusion

end Canon
