import Canon.Lemmas.InfinityCat.ElementsPullback
import Canon.Lemmas.SatakeTheory.Tori.Scalars.PointMoves

/-!
# Spectral points over operations that are read in others

Let a category have two functors to the operations of Hecke actions, such that the labels of an
output of the second are labels of the output of the first or stand for a rational point of the
curve.  A spectral point over the first operation then gives one over the second: the further labels
carry the rational point, and the map to the prestack is restricted.

## Main definitions

* `SatakeTheory.OutputReading`: the outputs of operations read in those of others.
* `SatakeTheory.OutputReading.tuples`: the tuples over the second operations.
* `SatakeTheory.OutputReading.points`: the spectral points over them.
-/

universe v u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad SSet
open LanglandsTheory.SpectralFibration (CountsAt SeesGraphs tupleChains tupleChains_π)

noncomputable section

namespace SatakeTheory

section Tuples

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K : SSet.{u + 1}}

/-- Families of tuples are determined by their values at the vertices. -/
theorem tuples_hom_ext {q q' : K ⟶ (heckeTuples X).left}
    (h : q ≫ (heckeTuples X).hom = q' ≫ (heckeTuples X).hom)
    (hv : ∀ v : K _⦋0⦌, nerveEquiv ((q ≫ tupleChains X).app _ v) =
      nerveEquiv ((q' ≫ tupleChains X).app _ v)) : q = q' := by
  have e : (q ≫ tupleChains X) ≫ nerveMap (CategoryOfElements.π (heckeTupleFunctor X)) =
      (q' ≫ tupleChains X) ≫ nerveMap (CategoryOfElements.π (heckeTupleFunctor X)) := by
    rw [Category.assoc, Category.assoc, tupleChains_π, ← Category.assoc, h, Category.assoc]
  exact pullback.hom_ext h ((isDiscreteLeftFibration_nerveMap_π (heckeTupleFunctor X)).hom_ext e
    fun v => nerveEquiv.injective (hv v))

/-- Families of tuples over the same operations are determined by their points at the vertices. -/
theorem tuples_ext_of_fst {q q' : K ⟶ (heckeTuples X).left}
    (h : q ≫ (heckeTuples X).hom = q' ≫ (heckeTuples X).hom)
    (hv : ∀ v : K _⦋0⦌, (nerveEquiv ((q ≫ tupleChains X).app _ v)).1 =
      (nerveEquiv ((q' ≫ tupleChains X).app _ v)).1 → nerveEquiv ((q ≫ tupleChains X).app _ v) =
        nerveEquiv ((q' ≫ tupleChains X).app _ v)) : q = q' := by
  have e : (q ≫ tupleChains X) ≫ nerveMap (CategoryOfElements.π (heckeTupleFunctor X)) =
      (q' ≫ tupleChains X) ≫ nerveMap (CategoryOfElements.π (heckeTupleFunctor X)) := by
    rw [Category.assoc, Category.assoc, tupleChains_π, ← Category.assoc, h, Category.assoc]
  exact tuples_hom_ext h fun v => hv v
    (congrArg (fun f : K ⟶ nerve (HeckeOperationWithAlgebra k) => nerveEquiv (f.app _ v)) e)

/-- Tuples over the same operation with the same points are equal. -/
theorem tuple_element_ext {ρ ρ' : HeckeOperation.{u}} {R : CommAlgCat.{u} k}
    {x : HeckeTuple X (ρ, R)} {x' : HeckeTuple X (ρ', R)} (h : ρ = ρ')
    (hx : ∀ i i', i.val = i'.val → x.1 i = x'.1 i') :
    (⟨(ρ, R), ⟨x⟩⟩ : (heckeTupleFunctor X).Elements) = ⟨(ρ', R), ⟨x'⟩⟩ := by
  subst h
  obtain rfl : x = x' := Subtype.ext (funext fun i => hx i i rfl)
  rfl

end Tuples

/-- The outputs of operations read in those of others: each label in the second is one in the first
or stands for a rational point. -/
structure OutputReading {C : Type (u + 1)} [Category.{0} C]
    (part whole : C ⥤ HeckeOperation.{u}) where
  /-- The labels, and those at the rational point. -/
  label : ∀ c, Fin (outputSlot (whole.obj c)).labels → Option (Fin (outputSlot (part.obj c)).labels)
  label_outputSlotLabel : ∀ {c c' : C} (f : c ⟶ c') (i : Fin (outputSlot (whole.obj c')).labels),
    label c (outputSlotLabel (whole.map f) i) = (label c' i).map (outputSlotLabel (part.map f))
  cluster : ∀ {c i j}, ¬ (outputSlot (whole.obj c)).SameCluster i j → ∃ i' j',
    label c i = some i' ∧ label c j = some j' ∧ ¬ (outputSlot (part.obj c)).SameCluster i' j'
  module : ∀ {c}, outputSlot (whole.obj c) = .module → outputSlot (part.obj c) = .module
  graphs : ∀ {c}, SeesGraphs (outputSlot (whole.obj c)) → outputSlot (part.obj c) = .module ∨
    SeesGraphs (outputSlot (part.obj c)) ∧ ∀ i, (label c i).isSome

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- The rational point over an algebra. -/
def pointOver (R : CommAlgCat.{u} k) : testScheme R ⟶ X :=
  Over.mkIdTerminal.from _ ≫ x₀

lemma comp_pointOver {R R' : CommAlgCat.{u} k} (f : testScheme R' ⟶ testScheme R) :
    f ≫ pointOver x₀ R = pointOver x₀ R' :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x₀) (Over.mkIdTerminal.hom_ext _ _))

variable (k) in
/-- Operations with an algebra. -/
abbrev operationOver {C : Type (u + 1)} [Category.{0} C] (F : C ⥤ HeckeOperation.{u}) :
    C × CommAlgCat.{u} k ⥤ HeckeOperationWithAlgebra k :=
  F.prod (𝟭 _)

namespace OutputReading

variable {C : Type (u + 1)} [Category.{0} C] {part whole : C ⥤ HeckeOperation.{u}}
  (r : OutputReading part whole)

/-- The points of a tuple, with the rational point at the further labels. -/
def point {c : C} {R : CommAlgCat.{u} k}
    (x : Fin (outputSlot (part.obj c)).labels → (testScheme R ⟶ X))
    (i : Fin (outputSlot (whole.obj c)).labels) : testScheme R ⟶ X :=
  (r.label c i).elim (pointOver x₀ R) x

variable {x₀} in
lemma point_eq {c : C} {R : CommAlgCat.{u} k}
    {x : Fin (outputSlot (part.obj c)).labels → (testScheme R ⟶ X)}
    {i : Fin (outputSlot (whole.obj c)).labels} {j} (h : r.label c i = some j) :
    r.point x₀ x i = x j := by
  rw [point, h]
  rfl

/-- A tuple over an operation, with the rational point at the further labels. -/
def tuple (p : C × CommAlgCat.{u} k) (x : HeckeTuple X ((operationOver k part).obj p)) :
    HeckeTuple X ((operationOver k whole).obj p) :=
  ⟨r.point x₀ x.1, fun i j h => by
    obtain ⟨i', j', hi, hj, h'⟩ := r.cluster h
    exact (congrArg₂ (fun y z : testScheme p.2 ⟶ X => LiesOffGraphs
      (fun _ : PUnit.{1} => y.left) (𝟙 _) z.left) (r.point_eq hi) (r.point_eq hj)).mpr
        (x.2 i' j' h')⟩

/-- It is natural. -/
theorem tuple_map {p p' : C × CommAlgCat.{u} k} (f : p ⟶ p')
    (x : HeckeTuple X ((operationOver k part).obj p)) :
    r.tuple x₀ p' (HeckeTuple.map X ((operationOver k part).map f) x) =
      HeckeTuple.map X ((operationOver k whole).map f) (r.tuple x₀ p x) := by
  refine Subtype.ext (funext fun i => ?_)
  change (r.label p'.1 i).elim (pointOver x₀ p'.2) (fun j =>
      (algSpec (CommRingCat.of k)).map f.2.op ≫ x.1 (outputSlotLabel (part.map f.1) j)) =
    (algSpec (CommRingCat.of k)).map f.2.op ≫
      (r.label p.1 (outputSlotLabel (whole.map f.1) i)).elim (pointOver x₀ p.2) x.1
  rw [r.label_outputSlotLabel]
  rcases r.label p'.1 i with _ | j
  · exact (comp_pointOver x₀ _).symm
  · rfl

/-- The tuples over the second operations. -/
def tupleMap :
    operationOver k part ⋙ heckeTupleFunctor X ⟶ operationOver k whole ⋙ heckeTupleFunctor X where
  app p := ↾fun x => ⟨r.tuple x₀ p x.down⟩
  naturality p p' f := by
    ext x
    exact congrArg ULift.up (r.tuple_map x₀ f x.down)

/-- Every point that counts at the new tuple counts at the given one. -/
theorem countsAt_tuple (e : (operationOver k part ⋙ heckeTupleFunctor X).Elements) :
    CountsAt ((NatTrans.mapElements (r.tupleMap x₀) ⋙
        Functor.Elements.precomp (operationOver k whole) (heckeTupleFunctor X)).obj e)
      ((Functor.Elements.precomp (operationOver k part) (heckeTupleFunctor X)).obj e) where
  algebra := rfl
  module := r.module
  graphs h := (r.graphs h).imp_right fun h' => ⟨h'.1, fun i => by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (h'.2 i)
    exact ⟨j, heq_of_eq (r.point_eq hj)⟩⟩

end OutputReading

section Chains

/-- Maps of products that agree also agree after a map of the second factor. -/
theorem whiskerLeft_comp_eq {A B C D K L : SSet.{v}} (r : A ⟶ B) {f : K ⟶ L} {c : K ⊗ B ⟶ C}
    {c' : L ⊗ B ⟶ D} {g : C ⟶ D} (h : c ≫ g = f ▷ B ≫ c') :
    (K ◁ r ≫ c) ≫ g = f ▷ A ≫ L ◁ r ≫ c' := by
  rw [Category.assoc, h, whisker_exchange_assoc]

variable (k) {C : Type (u + 1)} [Category.{0} C] (F : C ⥤ HeckeOperation.{u})

/-- Chains with chains of algebras. -/
def chainsOver : nerve C ⊗ nerve (CommAlgCat.{u} k) ⟶ nerve (C × CommAlgCat.{u} k) where
  app _ := ↾fun x => x.1.prod' x.2
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The same with animated algebras, by the reduced quotients of `π₀`. -/
def reducedChainsOver : nerve C ⊗ animatedAlgebras k ⟶ nerve (C × CommAlgCat.{u} k) :=
  (nerve C ◁ animatedAlgebras.reducedPiZero k) ≫ chainsOver k

theorem reducedChainsOver_map : reducedChainsOver k ≫ nerveMap (operationOver k F) =
    (nerveMap F ▷ animatedAlgebras k) ≫ reducedHeckeChains :=
  whiskerLeft_comp_eq _ (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

end Chains

namespace OutputReading

variable {C : Type (u + 1)} [Category.{0} C] {part whole : C ⥤ HeckeOperation.{u}}
  (r : OutputReading part whole) {K M : SSet.{u + 1}} {c : K ⟶ nerve C}

section Tuples

variable {q : K ⟶ (heckeTuples X).left}
  (h : c ≫ nerveMap part = q ≫ (heckeTuples X).hom ≫ fst _ _)

include h in
omit r in
theorem tupleChains_read : (q ≫ tupleChains X) ≫ nerveMap (CategoryOfElements.π _) =
    (lift c (q ≫ heckeTuples.toAlgebras X) ≫ reducedChainsOver k) ≫
      nerveMap (operationOver k part) := by
  have e : tupleChains X ≫ nerveMap (CategoryOfElements.π _) =
    (heckeTuples X).hom ≫ reducedHeckeChains := pullback.condition.symm
  have e' : q ≫ (heckeTuples X).hom = lift c (q ≫ heckeTuples.toAlgebras X) ≫
      (nerveMap part ▷ animatedAlgebras k) := by
    rw [lift_whiskerRight, h]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  refine (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) e).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ reducedHeckeChains) e').trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (reducedChainsOver_map k part).symm).trans
    (Category.assoc _ _ _).symm)

omit r in
/-- The tuples over the first operations, as elements over the category. -/
def elements : K ⟶ nerve (operationOver k part ⋙ heckeTupleFunctor X).Elements :=
  (isPullback_nerveMap_elements_precomp (operationOver k part) (heckeTupleFunctor X)).lift
    (q ≫ tupleChains X) (lift c (q ≫ heckeTuples.toAlgebras X) ≫ reducedChainsOver k)
    (tupleChains_read h)

omit r in
theorem elements_precomp : elements h ≫
      nerveMap (Functor.Elements.precomp (operationOver k part) (heckeTupleFunctor X)) =
    q ≫ tupleChains X :=
  IsPullback.lift_fst _ _ _ _

omit r in
theorem elements_π : elements h ≫
      nerveMap (CategoryOfElements.π (operationOver k part ⋙ heckeTupleFunctor X)) =
    lift c (q ≫ heckeTuples.toAlgebras X) ≫ reducedChainsOver k :=
  IsPullback.lift_snd _ _ _ _

theorem elements_whole : lift (c ≫ nerveMap whole) (q ≫ heckeTuples.toAlgebras X) ≫
      reducedHeckeChains =
    (elements h ≫ nerveMap (NatTrans.mapElements (r.tupleMap x₀) ⋙
      Functor.Elements.precomp (operationOver k whole) (heckeTupleFunctor X))) ≫
        nerveMap (CategoryOfElements.π (heckeTupleFunctor X)) := by
  refine Eq.trans ?_ ((congrArg (· ≫ nerveMap (operationOver k whole)) (elements_π h)).symm.trans
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (reducedChainsOver_map k whole))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ reducedHeckeChains (k := k)) (lift_whiskerRight _ _ _).symm

/-- **Tuples over the second operations**, with the rational point at the further labels. -/
def tuples : K ⟶ (heckeTuples X).left :=
  pullback.lift (lift (c ≫ nerveMap whole) (q ≫ heckeTuples.toAlgebras X))
    (elements h ≫ nerveMap (NatTrans.mapElements (r.tupleMap x₀) ⋙
      Functor.Elements.precomp (operationOver k whole) (heckeTupleFunctor X)))
    (r.elements_whole x₀ h)

/-- Their operations are the second ones. -/
theorem tuples_operations :
    r.tuples x₀ h ≫ (heckeTuples X).hom ≫ fst _ _ = c ≫ nerveMap whole :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)

/-- Their algebras are the same. -/
theorem tuples_toAlgebras :
    r.tuples x₀ h ≫ heckeTuples.toAlgebras X = q ≫ heckeTuples.toAlgebras X :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

/-- Their elements. -/
theorem tuples_chains : r.tuples x₀ h ≫ tupleChains X =
    elements h ≫ nerveMap (NatTrans.mapElements (r.tupleMap x₀) ⋙
      Functor.Elements.precomp (operationOver k whole) (heckeTupleFunctor X)) :=
  pullback.lift_snd _ _ _

/-- Their values at a vertex. -/
theorem exists_tuples_app (v : K _⦋0⦌) : ∃ (R : CommAlgCat.{u} k)
    (x : HeckeTuple X ((operationOver k part).obj (nerveEquiv (c.app _ v), R))),
    nerveEquiv ((q ≫ tupleChains X).app _ v) = ⟨_, ⟨x⟩⟩ ∧
      nerveEquiv ((r.tuples x₀ h ≫ tupleChains X).app _ v) = ⟨_, ⟨r.tuple x₀ _ x⟩⟩ := by
  obtain ⟨e, he⟩ : ∃ e, nerveEquiv ((elements h).app _ v) = e := ⟨_, rfl⟩
  have hπ : e.1.1 = nerveEquiv (c.app _ v) :=
    (congrArg (fun e => e.1.1) he).symm.trans (congrArg
      (fun f : K ⟶ nerve (C × CommAlgCat.{u} k) => (nerveEquiv (f.app _ v)).1) (elements_π h))
  obtain ⟨⟨c', R⟩, ⟨x⟩⟩ := e
  obtain rfl : c' = _ := hπ
  refine ⟨R, x, ?_, ?_⟩
  · rw [← elements_precomp h]
    exact congrArg (Functor.Elements.precomp (operationOver k part) (heckeTupleFunctor X)).obj he
  · rw [tuples_chains]
    exact congrArg (NatTrans.mapElements (r.tupleMap x₀) ⋙
      Functor.Elements.precomp (operationOver k whole) (heckeTupleFunctor X)).obj he

/-- Every point that counts at the new tuples counts at the given ones. -/
theorem countsAt_tuples (v : K _⦋0⦌) :
    CountsAt (nerveEquiv ((r.tuples x₀ h ≫ tupleChains X).app _ v))
      (nerveEquiv ((q ≫ tupleChains X).app _ v)) := by
  rw [tuples_chains, ← elements_precomp h]
  exact r.countsAt_tuple x₀ (nerveEquiv ((elements h).app _ v))

/-- The construction is natural. -/
theorem comp_tuples (d : M ⟶ K) (h' : (d ≫ c) ≫ nerveMap part =
    (d ≫ q) ≫ (heckeTuples X).hom ≫ fst _ _) : d ≫ r.tuples x₀ h = r.tuples x₀ h' := by
  have e : elements h' = d ≫ elements h := by
    refine (isPullback_nerveMap_elements_precomp (operationOver k part)
      (heckeTupleFunctor X)).hom_ext ?_ ?_
    · rw [elements_precomp, Category.assoc d (elements h), elements_precomp, Category.assoc]
    · rw [elements_π, Category.assoc d (elements h), elements_π, Category.assoc, comp_lift_assoc]
  refine pullback.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (d ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
    refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    rw [comp_lift, Category.assoc, Category.assoc]
  · refine ((Category.assoc _ _ _).trans (congrArg (d ≫ ·) (r.tuples_chains x₀ h))).trans ?_
    refine Eq.trans ?_ (r.tuples_chains x₀ h').symm
    rw [e, Category.assoc]

end Tuples

variable {W : Prestack k} {w : K ⟶ (localSystemPoints X W).left}
  (h : c ≫ nerveMap part = w ≫ localSystemPoints.toOperation X W)

include h in
theorem exists_points : ∃ w' : K ⟶ (localSystemPoints X W).left,
    w' ≫ (localSystemPoints X W).hom =
      r.tuples x₀ (q := w ≫ (localSystemPoints X W).hom) (h.trans (Category.assoc _ _ _).symm) ∧
    IsMove w w' :=
  exists_isMove w _ ((r.tuples_toAlgebras x₀ _).trans (Category.assoc _ _ _)).symm
    (r.countsAt_tuples x₀ _)

/-- **The spectral points over the second operations**, where the further labels carry the rational
point. -/
def points : K ⟶ (localSystemPoints X W).left :=
  (r.exists_points x₀ h).choose

theorem points_hom : r.points x₀ h ≫ (localSystemPoints X W).hom =
    r.tuples x₀ (q := w ≫ (localSystemPoints X W).hom) (h.trans (Category.assoc _ _ _).symm) :=
  (r.exists_points x₀ h).choose_spec.1

theorem isMove_points : IsMove w (r.points x₀ h) :=
  (r.exists_points x₀ h).choose_spec.2

/-- The construction is natural. -/
theorem comp_points (d : M ⟶ K)
    (h' : (d ≫ c) ≫ nerveMap part = (d ≫ w) ≫ localSystemPoints.toOperation X W) :
    d ≫ r.points x₀ h = r.points x₀ h' := by
  refine ((r.isMove_points x₀ h).comp d).unique (r.isMove_points x₀ h') ?_
  rw [Category.assoc, points_hom, points_hom]
  exact r.comp_tuples x₀ _ d _

/-- Their operations are the second ones. -/
theorem points_toOperation :
    r.points x₀ h ≫ localSystemPoints.toOperation X W = c ≫ nerveMap whole :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (r.points_hom x₀ h)).trans
    (r.tuples_operations x₀ _))

/-- Their algebras are the same. -/
theorem points_toAlgebras :
    r.points x₀ h ≫ localSystemPoints.toAlgebras X W = w ≫ localSystemPoints.toAlgebras X W :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (r.points_hom x₀ h)).trans
    ((r.tuples_toAlgebras x₀ _).trans (Category.assoc _ _ _)))

end OutputReading

end SatakeTheory
