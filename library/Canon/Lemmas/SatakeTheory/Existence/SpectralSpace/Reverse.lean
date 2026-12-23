import Canon.Lemmas.SatakeTheory.Existence.ReverseFamily
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Space

/-!
# The spaces of tuples do not see the orders of operations

A tuple of points over an operation, the classes of its labels and the points of a prestack at
these classes depend on the labels of the output and on the maps of labels alone.  So the spaces
of tuples with a point for each class of labels have an involution over the one that turns the
orders of all operations round; it fixes the simplices over fixed chains of operations.

## Main definitions and results

* `SatakeTheory.variablePower.twist`: the map of powers that involutions of base and exponent give.
* `SatakeTheory.reverseSpectral X W`: the involution of the spaces.
* `SatakeTheory.reverseSpectral_app_eq`: it fixes the simplices over fixed chains.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

namespace variablePower

variable {N S A W : SSet.{u}} {p : N ⟶ S} {a : S ⟶ A} {q : W ⟶ A} {s : S ⟶ S} {c : N ⟶ N}
  (hp : c ≫ p = p ≫ s) (hs : s ≫ s = 𝟙 S) (ha : s ≫ a = a) {n m : SimplexCategoryᵒᵖ}

include hp hs in
theorem app_twist {b : S.obj n} {θ : n ⟶ m} {z : N.obj m} (h : p.app m z = S.map θ (s.app n b)) :
    p.app m (c.app m z) = S.map θ b := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hp m) z
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hs n) b
  refine h₁.trans ((congrArg (s.app m) h).trans ?_)
  exact (NatTrans.naturality_apply s θ _).trans (congrArg (S.map θ) h₂)

/-- A simplex of the power, moved by involutions of base and exponent. -/
def twistSimplex (x : PowerSimplex p a q n) : PowerSimplex p a q n where
  base := s.app n x.base
  value θ z h := x.value θ (c.app _ z) (app_twist hp hs h)
  app_value θ z h := (x.app_value _ _ _).trans ((congrArg (a.app _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hp _) z)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app ha _) _))
  map_value θ φ z h h' := by
    refine (x.map_value θ φ _ _ ?_).trans (PowerSimplex.value_congr rfl rfl
      (NatTrans.naturality_apply c φ z).symm _ _)
    rw [← NatTrans.naturality_apply]
    exact app_twist hp hs h'

/-- The map of powers that involutions of base and exponent give. -/
def twist : variablePower p a q ⟶ variablePower p a q where
  app n := ↾fun x => twistSimplex hp hs ha x
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun (x : PowerSimplex p a q n) => ?_
    refine PowerSimplex.ext_of (x := twistSimplex hp hs ha (x.restrict θ))
      (y := (twistSimplex hp hs ha x).restrict θ) ?_ fun _ _ _ _ => rfl
    exact NatTrans.naturality_apply s θ x.base

theorem twist_hom : twist hp hs ha ≫ hom p a q = hom p a q ≫ s :=
  rfl

theorem twist_comp_self (hc : c ≫ c = 𝟙 N) : twist hp hs ha ≫ twist hp hs ha =
    𝟙 (variablePower p a q) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun
    (x : PowerSimplex p a q n) => ?_)
  refine PowerSimplex.ext_of (x := twistSimplex hp hs ha (twistSimplex hp hs ha x)) (y := x) ?_
    fun {m} θ z h h' => ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hs n) x.base
  · have hz : c.app m (c.app m z) = z := ConcreteCategory.congr_hom (NatTrans.congr_app hc m) z
    exact PowerSimplex.value_congr (x := x) (y := x) rfl rfl hz
      ((congrArg (p.app m) hz).trans h') h'

/-- A simplex is fixed if the simplices of the exponent over its base are. -/
theorem twist_app_eq (x : (variablePower p a q).obj n)
    (hb : s.app n ((hom p a q).app n x) = (hom p a q).app n x)
    (hz : ∀ {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (z : N.obj m),
      p.app m z = S.map θ ((hom p a q).app n x) → c.app m z = z) :
    (twist hp hs ha).app n x = x :=
  PowerSimplex.ext_of (x := twistSimplex hp hs ha x) (y := x) hb fun θ z _ h' =>
    PowerSimplex.value_congr rfl rfl (hz θ z h') _ _

end variablePower

/-- Involutions of a cospan give one of its pullback. -/
theorem pullbackMap_comp_self {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {a : A ⟶ A} {b : B ⟶ B}
    {c : C ⟶ C} (hf : f ≫ c = a ≫ f) (hg : g ≫ c = b ≫ g) (ha : a ≫ a = 𝟙 A) (hb : b ≫ b = 𝟙 B) :
    pullback.map f g f g a b c hf hg ≫ pullback.map f g f g a b c hf hg = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.assoc, ha, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.assoc, hb, Category.comp_id, Category.id_comp]

theorem nerveMap_comp_self {C : Type*} [Category* C] {F : C ⥤ C} (h : F ⋙ F = 𝟭 C) :
    nerveMap F ≫ nerveMap F = 𝟙 (nerve C) :=
  congrArg nerveMap h

theorem whiskerRight_comp_self {A B : SSet.{u}} {f : A ⟶ A} (h : f ≫ f = 𝟙 A) :
    (f ▷ B) ≫ (f ▷ B) = 𝟙 (A ⊗ B) := by
  rw [← comp_whiskerRight, h, id_whiskerRight]

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- A tuple, as one over the operation with its orders turned round. -/
def reverseElements : (operationTupleFunctor X).Elements ⥤ (operationTupleFunctor X).Elements where
  obj e := ⟨(reverseOperation.obj e.1.1, e.1.2), e.2⟩
  map f := ⟨(reverseOperation.map f.1.1, f.1.2), f.2⟩
  map_id _ := rfl
  map_comp f g := Subtype.ext (Prod.ext (reverseOperation.map_comp f.1.1 g.1.1) rfl)

theorem reverseElements_comp_self : reverseElements X ⋙ reverseElements X = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A class of labels, over the operation with its orders turned round. -/
def reverseLabelClasses :
    PresheafElements (labelClasses X) ⥤ PresheafElements (labelClasses X) where
  obj c := ⟨(reverseElements X).obj c.base, c.elt⟩
  map f := ⟨(reverseElements X).map f.1, f.2⟩
  map_id _ := rfl
  map_comp f g := Subtype.ext ((reverseElements X).map_comp f.1 g.1)

theorem reverseLabelClasses_comp_self : reverseLabelClasses X ⋙ reverseLabelClasses X = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem reducedChains_reverse : reducedChains (k := k) ≫ nerveMap (reverseOperation.prod (𝟭 _)) =
    (nerveMap reverseOperation ▷ animatedAlgebras k) ≫ reducedChains :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The tuples over the operations, with the orders turned round. -/
def reverseTuples : (operationTuples X).left ⟶ (operationTuples X).left :=
  pullback.map _ _ _ _ (nerveMap reverseOperation ▷ animatedAlgebras k)
    (nerveMap (reverseElements X)) (nerveMap (reverseOperation.prod (𝟭 _)))
      reducedChains_reverse rfl

@[reassoc]
theorem reverseTuples_hom : reverseTuples X ≫ (operationTuples X).hom =
    (operationTuples X).hom ≫ (nerveMap reverseOperation ▷ animatedAlgebras k) :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem reverseTuples_tupleNerve :
    reverseTuples X ≫ tupleNerve X = tupleNerve X ≫ nerveMap (reverseElements X) :=
  pullback.lift_snd _ _ _

theorem reverseTuples_comp_self : reverseTuples X ≫ reverseTuples X = 𝟙 _ :=
  pullbackMap_comp_self (a := nerveMap reverseOperation ▷ animatedAlgebras k)
    (b := nerveMap (reverseElements X)) (c := nerveMap (reverseOperation.prod (𝟭 _)))
    reducedChains_reverse rfl (whiskerRight_comp_self (nerveMap_comp_self rfl))
    (nerveMap_comp_self (reverseElements_comp_self X))

/-- The classes of labels over the tuples, with the orders turned round. -/
def reverseClasses : (classesOver X).left ⟶ (classesOver X).left :=
  pullback.map _ _ _ _ (reverseTuples X) (nerveMap (reverseLabelClasses X))
    (nerveMap (reverseElements X)) (reverseTuples_tupleNerve X).symm rfl

@[reassoc]
theorem reverseClasses_hom :
    reverseClasses X ≫ (classesOver X).hom = (classesOver X).hom ≫ reverseTuples X :=
  pullback.lift_fst _ _ _

theorem reverseClasses_snd : reverseClasses X ≫ pullback.snd (tupleNerve X)
      (nerveMap (PresheafElements.proj (labelClasses X))) =
    pullback.snd _ _ ≫ nerveMap (reverseLabelClasses X) :=
  pullback.lift_snd _ _ _

theorem reverseClasses_comp_self : reverseClasses X ≫ reverseClasses X = 𝟙 _ :=
  pullbackMap_comp_self (b := nerveMap (reverseLabelClasses X)) (c := nerveMap (reverseElements X))
    (reverseTuples_tupleNerve X).symm rfl (reverseTuples_comp_self X)
    (nerveMap_comp_self (reverseLabelClasses_comp_self X))

/-- A tuple over a fixed operation is fixed. -/
theorem reverseElements_obj_eq (e : (operationTupleFunctor X).Elements)
    (h : reverseOperation.obj e.1.1 = e.1.1) : (reverseElements X).obj e = e := by
  obtain ⟨⟨⟨src, tgt, hom, root⟩, A⟩, x⟩ := e
  have h' : reverseOrders.map hom = hom := eq_of_heq (Operation.mk.inj h).2.2.1
  exact congrArg (fun f => (⟨(⟨src, tgt, f, root⟩, A), x⟩ : (operationTupleFunctor X).Elements)) h'

/-- A class of labels over a fixed operation is fixed. -/
theorem reverseLabelClasses_obj_eq (c : PresheafElements (labelClasses X))
    (h : reverseOperation.obj c.base.1.1 = c.base.1.1) : (reverseLabelClasses X).obj c = c := by
  obtain ⟨⟨⟨⟨src, tgt, hom, root⟩, A⟩, x⟩, c⟩ := c
  have h' : reverseOrders.map hom = hom := eq_of_heq (Operation.mk.inj h).2.2.1
  exact congrArg (fun f =>
    (⟨⟨(⟨src, tgt, f, root⟩, A), x⟩, c⟩ : PresheafElements (labelClasses X))) h'

variable {X} {n : ℕ}

/-- **Tuples over fixed chains of operations are fixed.** -/
theorem reverseTuples_app_eq {t : (operationTuples X).left _⦋n⦌}
    (h : (nerveMap reverseOperation).app _ (((operationTuples X).hom ≫ fst _ _).app _ t) =
      ((operationTuples X).hom ≫ fst _ _).app _ t) : (reverseTuples X).app _ t = t := by
  have hb : (nerveMap reverseOperation ▷ animatedAlgebras k).app _
      ((operationTuples X).hom.app _ t) = (operationTuples X).hom.app _ t := Prod.ext h rfl
  have hc := variablePower.app_snd_pullback reducedChains
    (nerveMap (CategoryOfElements.π (operationTupleFunctor X))) t
  have hπ : (nerveMap (reverseOperation.prod (𝟭 (CommAlgCat.{u} k)))).app _
        ((nerveMap (CategoryOfElements.π (operationTupleFunctor X))).app _
          ((tupleNerve X).app _ t)) =
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X))).app _ ((tupleNerve X).app _ t) :=
    (congrArg _ hc).trans ((congrArg (reducedChains.app _) hb).trans hc.symm)
  refine variablePower.pullbackPoint_ext _ _ ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (reverseTuples_hom X) _) t).trans hb
  · refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (reverseTuples_tupleNerve X) _) t).trans ?_
    refine elements_simplex_ext (operationTupleFunctor X) _ _ hπ ?_
    refine reverseElements_obj_eq X _ ?_
    exact congrArg (fun c : ComposableArrows (OperationWithAlgebra k) n => (c.obj 0).1) hπ

/-- **Classes of labels over fixed chains of operations are fixed.** -/
theorem reverseClasses_app_eq {c : (classesOver X).left _⦋n⦌}
    (h : (nerveMap reverseOperation).app _
        (((classesOver X).hom ≫ (operationTuples X).hom ≫ fst _ _).app _ c) =
      ((classesOver X).hom ≫ (operationTuples X).hom ≫ fst _ _).app _ c) :
    (reverseClasses X).app _ c = c := by
  have ht := reverseTuples_app_eq (t := (classesOver X).hom.app _ c) h
  refine variablePower.pullbackPoint_ext _ _ ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (reverseClasses_hom X) _) c).trans ht
  · have hc := variablePower.app_snd_pullback (tupleNerve X)
      (nerveMap (PresheafElements.proj (labelClasses X))) c
    have hπ : (nerveMap (reverseElements X)).app _ ((nerveMap (PresheafElements.proj
          (labelClasses X))).app _ ((pullback.snd (tupleNerve X) _).app _ c)) =
        (nerveMap (PresheafElements.proj (labelClasses X))).app _
          ((pullback.snd (tupleNerve X) _).app _ c) :=
      (congrArg _ hc).trans (((ConcreteCategory.congr_hom (NatTrans.congr_app
        (reverseTuples_tupleNerve X) _) _).symm.trans
          (congrArg ((tupleNerve X).app _) ht)).trans hc.symm)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (reverseClasses_snd X) _) c).trans ?_
    refine PresheafElements.chain_ext (labelClasses X) _ _ hπ (reverseLabelClasses_obj_eq X _ ?_)
    exact congrArg (fun s : ComposableArrows (operationTupleFunctor X).Elements n =>
      (s.obj (Fin.last n)).1.1) hπ

variable (X) (W : Prestack k)

/-- **The spaces of tuples do not see the orders of operations.** -/
def reverseSpectral : (spectralSpace X W).left ⟶ (spectralSpace X W).left :=
  variablePower.twist (reverseClasses_hom X) (reverseTuples_comp_self X)
    (reverseTuples_hom_assoc X _)

theorem reverseSpectral_toOperation : reverseSpectral X W ≫ spectralSpace.toOperation X W =
    spectralSpace.toOperation X W ≫ nerveMap reverseOperation :=
  congrArg ((spectralSpace X W).hom ≫ · ≫ fst _ _) (reverseTuples_hom X)

theorem reverseSpectral_toAlgebras :
    reverseSpectral X W ≫ spectralSpace.toAlgebras X W = spectralSpace.toAlgebras X W :=
  congrArg ((spectralSpace X W).hom ≫ · ≫ snd _ _) (reverseTuples_hom X)

theorem reverseSpectral_comp_self : reverseSpectral X W ≫ reverseSpectral X W = 𝟙 _ :=
  variablePower.twist_comp_self _ _ _ (reverseClasses_comp_self X)

variable {X W}

/-- **Points over fixed chains of operations are fixed.** -/
theorem reverseSpectral_app_eq {x : (spectralSpace X W).left _⦋n⦌}
    (h : (nerveMap reverseOperation).app _ ((spectralSpace.toOperation X W).app _ x) =
      (spectralSpace.toOperation X W).app _ x) : (reverseSpectral X W).app _ x = x := by
  refine variablePower.twist_app_eq _ _ _ x (reverseTuples_app_eq h) fun {m} θ z hz => ?_
  induction m using Opposite.rec with | _ m =>
  induction m using SimplexCategory.rec with | _ m =>
  refine reverseClasses_app_eq ?_
  have hz' : (((classesOver X).hom ≫ (operationTuples X).hom ≫ fst _ _).app (op ⦋m⦌) z) =
      (nerve FactorisationOperation).map θ ((spectralSpace.toOperation X W).app _ x) :=
    (congrArg (((operationTuples X).hom ≫ fst _ _).app (op ⦋m⦌)) hz).trans
      (NatTrans.naturality_apply ((operationTuples X).hom ≫ fst _ _) θ _)
  rw [hz']
  exact (NatTrans.naturality_apply (nerveMap reverseOperation) θ _).trans
    (congrArg ((nerve FactorisationOperation).map θ) h)

end SatakeTheory

end
