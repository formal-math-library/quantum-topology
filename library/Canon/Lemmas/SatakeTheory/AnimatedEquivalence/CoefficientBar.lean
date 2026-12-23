import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence

/-!
# The bar construction of a presheaf and a functor to sets

For a presheaf `P` of simplicial sets and a functor `Φ` to sets on a category, the two-sided bar
construction has the chains of objects with an element of `Φ` at the first object and a simplex of
`P` at the last as simplices.  In each degree of `P` it is the nerve of a category of objects with
a simplex and an element, so functors and natural transformations act on it; adjoint functors give
weak equivalences, and with the maps from an object as elements it is the value at that object.

## Main definitions and results

* `SatakeTheory.AnimatedEquivalence.coefficientBar P Φ`, functorial by `coefficientBarMap`.
* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_diag_coefficientBarMap`: pointwise weak
  equivalences of presheaves.
* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_diag_coefficientBarMap_of_adjunction`.
* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_diag_barEvaluation`: the value at an object.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {J J' : Type} [Category.{u} J] [Category.{u} J']

/-- The chains of objects with a coefficient at the first one. -/
abbrev CoefficientChain (Φ : J ⥤ Type u) (n : ℕ) : Type u :=
  Σ c : ComposableArrows J n, Φ.obj (c.obj 0)

/-- The chain along an operator. -/
abbrev pullChain {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (c : ComposableArrows J n.unop.len) :
    ComposableArrows J l.unop.len :=
  c.whiskerLeft θ.unop.toOrderHom.monotone.functor

/-- The map from the first object of a chain to the first one along an operator. -/
abbrev firstMap {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (c : ComposableArrows J n.unop.len) :
    c.obj 0 ⟶ (pullChain θ c).obj 0 :=
  c.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))

/-- The map from the last object along an operator to the last object of a chain. -/
abbrev lastMap {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (c : ComposableArrows J n.unop.len) :
    (pullChain θ c).obj (Fin.last _) ⟶ c.obj (Fin.last _) :=
  c.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _))))

/-- A chain with a coefficient, along an operator. -/
abbrev pullCoefficient {Φ : J ⥤ Type u} {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l)
    (i : CoefficientChain Φ n.unop.len) : CoefficientChain Φ l.unop.len :=
  ⟨pullChain θ i.1, Φ.map (firstMap θ i.1) i.2⟩

/-- An identity acts trivially. -/
theorem presheafMap_id_app (P : Jᵒᵖ ⥤ SSet.{u}) {a : J} {m : SimplexCategoryᵒᵖ}
    (x : (P.obj (op a)).obj m) {f : a ⟶ a} (hf : f = 𝟙 a) : (P.map f.op).app m x = x := by
  rw [hf, op_id, P.map_id]
  rfl

/-- A composite acts by the iterated action. -/
theorem presheafMap_comp_app (P : Jᵒᵖ ⥤ SSet.{u}) {a b c : J} (f : a ⟶ b) (g : b ⟶ c) {h : a ⟶ c}
    (e : h = f ≫ g) {m : SimplexCategoryᵒᵖ} (x : (P.obj (op c)).obj m) :
    (P.map h.op).app m x = (P.map f.op).app m ((P.map g.op).app m x) := by
  rw [e, op_comp, P.map_comp]
  rfl

/-- The simplices of the bar construction: a chain with a coefficient at the first object and a
simplex at the last. -/
abbrev BarSimplex (P : Jᵒᵖ ⥤ SSet.{u}) (Φ : J ⥤ Type u) (n : ℕ) (m : SimplexCategoryᵒᵖ) : Type u :=
  Σ i : CoefficientChain Φ n, (P.obj (op (i.1.obj (Fin.last _)))).obj m

/-- Simplices over one chain agree when their entries do. -/
theorem barSimplex_ext {P : Jᵒᵖ ⥤ SSet.{u}} {Φ : J ⥤ Type u} {n : ℕ} {m : SimplexCategoryᵒᵖ}
    {c : ComposableArrows J n} {g g' : Φ.obj (c.obj 0)}
    {x x' : (P.obj (op (c.obj (Fin.last _)))).obj m} (h : g = g') (h' : x = x') :
    (⟨⟨c, g⟩, x⟩ : BarSimplex P Φ n m) = ⟨⟨c, g'⟩, x'⟩ := by
  subst h h'
  rfl

/-- The two-sided bar construction of a presheaf of simplicial sets and a functor to sets, as a
simplicial object: chains with a coefficient at the first object and a simplex at the last. -/
def coefficientBar (P : Jᵒᵖ ⥤ SSet.{u}) (Φ : J ⥤ Type u) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj n := sigmaSSet fun i : CoefficientChain Φ n.unop.len => P.obj (op (i.1.obj (Fin.last _)))
  map {n l} θ := sigmaDesc fun i => P.map (lastMap θ i.1).op ≫
    sigmaInj (fun i : CoefficientChain Φ l.unop.len => P.obj (op (i.1.obj (Fin.last _))))
      (pullCoefficient θ i)
  map_id n := by
    ext m ⟨⟨c, g⟩, x⟩
    exact barSimplex_ext (P := P) ((congrArg (fun h => Φ.map h g) (c.map_id 0)).trans
      (Functor.map_id_apply Φ _ g)) (presheafMap_id_app P x (c.map_id _))
  map_comp {n l r} θ θ' := by
    ext m ⟨⟨c, g⟩, x⟩
    exact barSimplex_ext (P := P) (c := pullChain (θ ≫ θ') c)
      ((congrArg (fun h => Φ.map h g) (c.map_comp (homOfLE _) (homOfLE _))).trans
        (Functor.map_comp_apply Φ _ _ g))
      (presheafMap_comp_app P (lastMap θ' (pullChain θ c)) (lastMap θ c)
        (c.map_comp (homOfLE _) (homOfLE _)) x)

variable {P : Jᵒᵖ ⥤ SSet.{u}} {P' : J'ᵒᵖ ⥤ SSet.{u}} {Φ : J ⥤ Type u} {Φ' : J' ⥤ Type u}

/-- A functor with maps of the presheaves and of the coefficients acts on the bar
constructions. -/
def coefficientBarMap (F : J ⥤ J') (α : P ⟶ F.op ⋙ P') (β : Φ ⟶ F ⋙ Φ') :
    coefficientBar P Φ ⟶ coefficientBar P' Φ' where
  app n := sigmaDesc fun i => α.app (op (i.1.obj (Fin.last _))) ≫
    sigmaInj (fun i : CoefficientChain Φ' n.unop.len => P'.obj (op (i.1.obj (Fin.last _))))
      ⟨i.1 ⋙ F, β.app (i.1.obj 0) i.2⟩
  naturality n l θ := by
    ext m ⟨⟨c, g⟩, x⟩
    exact barSimplex_ext (P := P') (c := pullChain θ c ⋙ F)
      (NatTrans.naturality_apply β (firstMap θ c) g)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality (lastMap θ c).op) m) x)

/-- **A pointwise weak equivalence of presheaves is one of the bar constructions.** -/
theorem isWeakEquivalence_diag_coefficientBarMap {Q : Jᵒᵖ ⥤ SSet.{u}} (α : P ⟶ (𝟭 J).op ⋙ Q)
    (hα : ∀ a, IsWeakEquivalence (α.app a)) :
    IsWeakEquivalence (diag.map (coefficientBarMap (Φ := Φ) (𝟭 J) α (𝟙 Φ))) := by
  refine isWeakEquivalence_diag_map (coefficientBarMap (𝟭 J) α (𝟙 Φ)) fun n => ?_
  exact isWeakEquivalence_sigmaMap
    (fun i : CoefficientChain Φ n.unop.len => α.app (op (i.1.obj (Fin.last _)))) fun i => hα _

variable (P Φ) in
/-- An object with a simplex of a presheaf and a coefficient. -/
@[ext]
structure TwistedElement (m : SimplexCategoryᵒᵖ) : Type u where
  /-- The object. -/
  base : J
  /-- The simplex. -/
  simplex : (P.obj (op base)).obj m
  /-- The coefficient. -/
  coefficient : Φ.obj base

namespace TwistedElement

variable {m : SimplexCategoryᵒᵖ}

/-- The maps that carry simplices back and coefficients forward. -/
@[ext]
structure Hom (a b : TwistedElement P Φ m) : Type u where
  /-- The map of objects. -/
  base : a.base ⟶ b.base
  map_simplex : (P.map base.op).app m b.simplex = a.simplex
  map_coefficient : Φ.map base a.coefficient = b.coefficient

instance : Category.{u} (TwistedElement P Φ m) where
  Hom := Hom
  id a := ⟨𝟙 _, presheafMap_id_app P _ rfl, Functor.map_id_apply Φ _ _⟩
  comp f g := ⟨f.base ≫ g.base, by
    rw [presheafMap_comp_app P f.base g.base rfl, g.map_simplex, f.map_simplex], by
    rw [Functor.map_comp_apply, f.map_coefficient, g.map_coefficient]⟩
  id_comp f := Hom.ext (Category.id_comp f.base)
  comp_id f := Hom.ext (Category.comp_id f.base)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base)

theorem hom_ext {a b : TwistedElement P Φ m} {f g : a ⟶ b} (h : f.base = g.base) : f = g :=
  Hom.ext h

variable (P Φ m) in
/-- The object of a twisted element. -/
def forget : TwistedElement P Φ m ⥤ J where
  obj a := a.base
  map f := f.base

/-- The map of objects of an identification. -/
theorem eqToHom_base {a b : TwistedElement P Φ m} (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg base h) := by
  subst h
  rfl

variable (P Φ m) in
/-- A chain of twisted elements, as a simplex of the bar construction. -/
def chains : nerve (TwistedElement P Φ m) ⟶ (coefficientBar P Φ).flip.obj m where
  app n := ↾fun s => (⟨⟨s ⋙ forget P Φ m, (s.obj 0).coefficient⟩,
    (s.obj (Fin.last _)).simplex⟩ : BarSimplex P Φ n.unop.len m)
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact barSimplex_ext (P := P) (c := pullChain θ (s ⋙ forget P Φ m))
      (s.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).map_coefficient.symm
      (s.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _))))).map_simplex.symm

/-- The chain of twisted elements of a simplex of the bar construction. -/
def ofBarSimplex {n : ℕ} (s : BarSimplex P Φ n m) : ComposableArrows (TwistedElement P Φ m) n where
  obj i := ⟨s.1.1.obj i, (P.map (s.1.1.map (homOfLE (Fin.le_last i))).op).app m s.2,
    Φ.map (s.1.1.map (homOfLE (Fin.zero_le i))) s.1.2⟩
  map {i j} f := ⟨s.1.1.map f,
    (presheafMap_comp_app P (s.1.1.map f) (s.1.1.map (homOfLE (Fin.le_last j)))
      (s.1.1.map_comp f (homOfLE (Fin.le_last j))) s.2).symm,
    ((congrArg (fun h => Φ.map h s.1.2) (s.1.1.map_comp (homOfLE (Fin.zero_le i)) f)).trans
      (Functor.map_comp_apply Φ _ _ _)).symm⟩
  map_id i := hom_ext (s.1.1.map_id i)
  map_comp f g := hom_ext (s.1.1.map_comp f g)

instance : IsIso (chains P Φ m) := by
  have : ∀ n, IsIso ((chains P Φ m).app n) := fun n => by
    refine (CategoryTheory.isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun s => ofBarSimplex (n := n.unop.len) s, fun s => ?_, fun s => ?_⟩)
    · let t : ComposableArrows (TwistedElement P Φ m) n.unop.len := s
      have h : ∀ i, (ofBarSimplex (n := n.unop.len) ((chains P Φ m).app n s)).obj i = t.obj i :=
        fun i => TwistedElement.ext rfl (heq_of_eq (t.map (homOfLE (Fin.le_last i))).map_simplex)
          (heq_of_eq (t.map (homOfLE (Fin.zero_le i))).map_coefficient)
      refine CategoryTheory.Functor.ext h fun i j f => hom_ext ?_
      change (t.map f).base = (eqToHom (h i)).base ≫ (t.map f).base ≫ (eqToHom (h j).symm).base
      rw [eqToHom_base, eqToHom_base]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact barSimplex_ext (P := P) (c := s.1.1)
        ((congrArg (fun h => Φ.map h s.1.2) (s.1.1.map_id 0)).trans (Functor.map_id_apply Φ _ _))
        (presheafMap_id_app P s.2 (s.1.1.map_id _))
  exact NatIso.isIso_of_isIso_app _

variable (m) in
/-- A functor with maps of the presheaves and of the coefficients acts on twisted elements. -/
def map (F : J ⥤ J') (α : P ⟶ F.op ⋙ P') (β : Φ ⟶ F ⋙ Φ') :
    TwistedElement P Φ m ⥤ TwistedElement P' Φ' m where
  obj a := ⟨F.obj a.base, (α.app (op a.base)).app m a.simplex, β.app a.base a.coefficient⟩
  map {a b} f := ⟨F.map f.base,
    (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f.base.op) m)
      b.simplex).symm.trans (congrArg ((α.app (op a.base)).app m) f.map_simplex),
    (NatTrans.naturality_apply β f.base a.coefficient).symm.trans
      (congrArg (β.app b.base) f.map_coefficient)⟩
  map_id _ := hom_ext (F.map_id _)
  map_comp _ _ := hom_ext (F.map_comp _ _)

theorem nerveMap_map_chains (F : J ⥤ J') (α : P ⟶ F.op ⋙ P') (β : Φ ⟶ F ⋙ Φ') :
    nerveMap (map m F α β) ≫ chains P' Φ' m =
      chains P Φ m ≫ ((flipFunctor _ _ _).map (coefficientBarMap F α β)).app m :=
  rfl

end TwistedElement

/-- The diagonal of a bisimplicial set does not depend on which direction comes first. -/
def diagFlipIso (W : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : diag.obj W.flip ≅ diag.obj W :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {n m} θ => by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact NatTrans.naturality_apply (W.map θ) θ x

/-- The diagonal of a map which is a weak equivalence in each degree of the second direction is a
weak equivalence. -/
theorem isWeakEquivalence_diag_map_of_flip {W Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (α : W ⟶ Z)
    (h : ∀ r, IsWeakEquivalence (X := W.flip.obj r) (Y := Z.flip.obj r)
      (((flipFunctor _ _ _).map α).app r)) : IsWeakEquivalence (diag.map α) := by
  have e : diag.map α = (diagFlipIso W).inv ≫ diag.map ((flipFunctor _ _ _).map α) ≫
      (diagFlipIso Z).hom :=
    SSet.hom_ext fun _ => rfl
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_diag_map _ h).comp (isWeakEquivalence_of_isIso _))

/-- A functor whose action on twisted elements has an inverse up to natural transformations is a
weak equivalence of bar constructions. -/
theorem isWeakEquivalence_diag_coefficientBarMap_of_inverse (F : J ⥤ J') (α : P ⟶ F.op ⋙ P')
    (β : Φ ⟶ F ⋙ Φ')
    (h : ∀ m, ∃ G : TwistedElement P' Φ' m ⥤ TwistedElement P Φ m,
      Nonempty (TwistedElement.map m F α β ⋙ G ⟶ 𝟭 _) ∧
        Nonempty (𝟭 _ ⟶ G ⋙ TwistedElement.map m F α β)) :
    IsWeakEquivalence (diag.map (coefficientBarMap F α β)) := by
  refine isWeakEquivalence_diag_map_of_flip _ fun m => ?_
  obtain ⟨G, ⟨η⟩, ⟨ε⟩⟩ := h m
  refine (isWeakEquivalence_of_isIso (TwistedElement.chains P Φ m)).of_comp_left ?_
  rw [← TwistedElement.nerveMap_map_chains]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_of_isIso _)
  refine isWeakEquivalence_of_homotopyInverse _ (nerveMap G) ?_ ?_
  · exact homotopyClass_nerveMap_eq η
  · exact (homotopyClass_nerveMap_eq ε).symm

/-- **A right adjoint with the restriction of a presheaf along the left adjoint is a weak
equivalence of bar constructions.** -/
theorem isWeakEquivalence_diag_coefficientBarMap_of_adjunction {G : J' ⥤ J} {F : J ⥤ J'}
    (adj : G ⊣ F) (P : Jᵒᵖ ⥤ SSet.{u}) (Φ' : J' ⥤ Type u) :
    IsWeakEquivalence (diag.map (coefficientBarMap (P' := G.op ⋙ P) (Φ := F ⋙ Φ') F
      { app := fun a => P.map (adj.counit.app a.unop).op
        naturality := fun a b f => by
          refine (P.map_comp _ _).symm.trans (Eq.trans (congrArg P.map ?_) (P.map_comp _ _))
          exact congrArg Quiver.Hom.op (adj.counit.naturality f.unop).symm } (𝟙 (F ⋙ Φ')))) := by
  refine isWeakEquivalence_diag_coefficientBarMap_of_inverse F _ _ fun m => ?_
  refine ⟨TwistedElement.map m G (𝟙 (G.op ⋙ P)) (Functor.whiskerRight adj.unit Φ'), ⟨?_⟩, ⟨?_⟩⟩
  · refine ⟨fun a => ⟨adj.counit.app a.base, rfl, ?_⟩, fun a b f => ?_⟩
    · exact (Functor.map_comp_apply Φ' _ _ _).symm.trans
        ((congrArg (fun h => Φ'.map h a.coefficient) (adj.right_triangle_components a.base)).trans
          (Functor.map_id_apply Φ' _ _))
    · exact TwistedElement.hom_ext (adj.counit.naturality f.base)
  · refine ⟨fun a => ⟨adj.unit.app a.base, ?_, rfl⟩, fun a b f => ?_⟩
    · exact (presheafMap_comp_app P (G.map (adj.unit.app a.base))
        (adj.counit.app (G.obj a.base)) rfl a.simplex).symm.trans
          (presheafMap_id_app P a.simplex (adj.left_triangle_components a.base))
    · exact TwistedElement.hom_ext (adj.unit.naturality f.base)

section Evaluation

variable (P) (a : J)

/-- The simplices with a map from a fixed object evaluate to its value. -/
def barEvaluation :
    coefficientBar P (coyoneda.obj (op a)) ⟶ (Functor.const _).obj (P.obj (op a)) where
  app n := sigmaDesc fun i => P.map (i.2 ≫ i.1.map (homOfLE (Fin.zero_le (Fin.last _)))).op
  naturality n l θ := by
    ext m ⟨⟨c, v⟩, x⟩
    refine (presheafMap_comp_app P ((v ≫ firstMap θ c) ≫ c.map (homOfLE _)) (lastMap θ c) ?_ x).symm
    change v ≫ c.map (homOfLE (Fin.zero_le (Fin.last _))) = ((v ≫ c.map _) ≫ c.map _) ≫ c.map _
    rw [Category.assoc, Category.assoc, ← c.map_comp, ← c.map_comp]
    rfl

/-- **The simplices with a map from an object are weakly equivalent to its value.** -/
theorem isWeakEquivalence_diag_barEvaluation :
    IsWeakEquivalence (diag.map (barEvaluation P a)) := by
  refine isWeakEquivalence_diag_map_of_flip _ fun m => ?_
  refine (isWeakEquivalence_of_isIso (TwistedElement.chains P _ m)).of_comp_left ?_
  let L : TwistedElement P (coyoneda.obj (op a)) m ⥤ TwistedElement P (coyoneda.obj (op a)) m :=
    { obj := fun z => ⟨a, (P.map (Quiver.Hom.op (z.coefficient : a ⟶ z.base))).app m z.simplex, 𝟙 a⟩
      map := fun {z z'} f => ⟨𝟙 a, by
        refine (presheafMap_id_app P _ rfl).trans ?_
        have e : (z'.coefficient : a ⟶ z'.base) = z.coefficient ≫ f.base := f.map_coefficient.symm
        rw [presheafMap_comp_app P _ _ e, f.map_simplex], Category.comp_id _⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => TwistedElement.hom_ext (Category.comp_id _).symm }
  let η : L ⟶ 𝟭 _ :=
    { app := fun z => ⟨z.coefficient, rfl, Category.id_comp _⟩
      naturality := fun z z' f => TwistedElement.hom_ext
        ((Category.id_comp _).trans f.map_coefficient.symm) }
  let g : (((Functor.const _).obj (P.obj (op a)) : SimplexCategoryᵒᵖ ⥤ SSet.{u}).flip.obj m :
      SSet.{u}) ⟶ nerve (TwistedElement P (coyoneda.obj (op a)) m) :=
    { app := fun n => ↾fun x => (Functor.const (Fin (n.unop.len + 1))).obj ⟨a, x, 𝟙 a⟩
      naturality := fun _ _ _ => rfl }
  refine isWeakEquivalence_of_homotopyInverse _ g ?_ ?_
  · refine Eq.trans (congrArg HomotopyClass.mk ?_) (homotopyClass_nerveMap_eq η)
    ext n s
    let t : ComposableArrows (TwistedElement P (coyoneda.obj (op a)) m) n.unop.len := s
    let v (i) : a ⟶ (t.obj i).base := (t.obj i).coefficient
    have h : ∀ i, (P.map (v 0 ≫ (t.map (homOfLE (Fin.zero_le (Fin.last _)))).base).op).app m
        (t.obj (Fin.last _)).simplex = (P.map (v i).op).app m (t.obj i).simplex := fun i => by
      rw [← (t.map (homOfLE (Fin.le_last i))).map_simplex]
      refine presheafMap_comp_app P (v i) (t.map (homOfLE (Fin.le_last i))).base ?_ _
      exact (t.map (homOfLE (Fin.zero_le (Fin.last _)))).map_coefficient.trans
        (t.map (homOfLE (Fin.le_last i))).map_coefficient.symm
    have h' : ∀ i, (⟨a, (P.map (v 0 ≫ (t.map (homOfLE (Fin.zero_le (Fin.last _)))).base).op).app m
        (t.obj (Fin.last _)).simplex, 𝟙 a⟩ : TwistedElement P (coyoneda.obj (op a)) m) =
          L.obj (t.obj i) := fun i => TwistedElement.ext rfl (heq_of_eq (h i)) HEq.rfl
    refine CategoryTheory.Functor.ext h' fun i j f => TwistedElement.hom_ext ?_
    change 𝟙 a = (eqToHom (h' i)).base ≫ 𝟙 a ≫ (eqToHom (h' j).symm).base
    rw [TwistedElement.eqToHom_base, TwistedElement.eqToHom_base]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine congrArg HomotopyClass.mk ?_
    ext n x
    exact presheafMap_id_app P x (Category.comp_id _)

end Evaluation

end SatakeTheory.AnimatedEquivalence

end
