import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.WholeLabels

/-!
# Evaluation at the classes of labels

Over the colour of Hecke kind with one cluster of `n + 1` labels a point of the space of tuples with
a point of `W` for each class of labels has a point of `W` at each label, so the points map to the
power `Wⁿ⁺¹`.  Sheaves that come from the power along this map are given at the labels.

## Main definitions

* `SatakeTheory.powerPoints`: points of a prestack over one dg algebra, as a point of a power.
* `SatakeTheory.classEvaluation X W n`: the points of `W` at the labels.
* `SatakeTheory.IsGivenAtLabels X η n V F`: `F` is the sheaf of the representation `V` at the labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

section Power

variable {k : Type u} [Field k] {W : Prestack k} {m : ℕ} {T T' : SSet.{u + 1}}

/-- A family of points over the animated algebra of a dg algebra, as a dg point of the power. -/
def powerPoints (a : T ⟶ DGAlgebra k) (f : Fin m → (T ⟶ W.points))
    (h : ∀ i, f i ≫ W.proj = a ≫ toAnimated k) :
    T ⟶ (Prestack.dgPoints (prestackPower W m) : SSet.{u + 1}) :=
  let g : Over.mk (a ≫ toAnimated k) ⟶ (prestackPower W m).obj :=
    fibrewisePower.lift (labelFamily f) (labelFamily_comp _ _ _ h)
  toDgPoints g.left a (Over.w g)

/-- The point of the power and the dg algebra. -/
theorem powerPoints_ι (a : T ⟶ DGAlgebra k) (f : Fin m → (T ⟶ W.points))
    (h : ∀ i, f i ≫ W.proj = a ≫ toAnimated k) :
    powerPoints a f h ≫ (Prestack.dgPoints (prestackPower W m)).ι =
      lift (fibrewisePower.lift (X := W.obj) (T := Over.mk (a ≫ toAnimated k)) (labelFamily f)
        (labelFamily_comp _ _ _ h)).left a :=
  rfl

/-- A restricted point is over the restricted algebra. -/
theorem comp_proj {a : T ⟶ DGAlgebra k} {f : T ⟶ W.points} (h : f ≫ W.proj = a ≫ toAnimated k)
    (g : T' ⟶ T) : (g ≫ f) ≫ W.proj = (g ≫ a) ≫ toAnimated k :=
  (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) h).trans (Category.assoc _ _ _).symm)

/-- Families of points restrict along maps. -/
theorem comp_powerPoints (a : T ⟶ DGAlgebra k) (f : Fin m → (T ⟶ W.points))
    (h : ∀ i, f i ≫ W.proj = a ≫ toAnimated k) (g : T' ⟶ T) :
    g ≫ powerPoints a f h = powerPoints (g ≫ a) (fun i => g ≫ f i) fun i => comp_proj (h i) g := by
  let g' : Over.mk ((g ≫ a) ≫ toAnimated k) ⟶ Over.mk (a ≫ toAnimated k) :=
    Over.homMk g (Category.assoc _ _ _).symm
  have key : g' ≫ fibrewisePower.lift (X := W.obj) (labelFamily f) (labelFamily_comp _ _ _ h) =
      fibrewisePower.lift (labelFamily fun i => g ≫ f i)
        (labelFamily_comp _ _ _ fun i => comp_proj (h i) g) := by
    refine fibrewisePower.hom_ext (Eq.trans ?_ (fibrewisePower.lift_ev _ _).symm)
    rw [Over.comp_left, MonoidalCategory.whiskerLeft_comp]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibrewisePower.lift_ev _ _)).trans rfl)
  refine (cancel_mono (Prestack.dgPoints (prestackPower W m)).ι).1 ?_
  rw [Category.assoc, powerPoints_ι, powerPoints_ι]
  exact (comp_lift _ _ _).trans (congrArg (lift · (g ≫ a)) (congrArg Over.Hom.left key))

/-- The dg point only depends on the algebra and the family. -/
theorem powerPoints_congr {a a' : T ⟶ DGAlgebra k} (ha : a = a') {f f' : Fin m → (T ⟶ W.points)}
    (hf : ∀ i, f i = f' i) (h : ∀ i, f i ≫ W.proj = a ≫ toAnimated k)
    (h' : ∀ i, f' i ≫ W.proj = a' ≫ toAnimated k) : powerPoints a f h = powerPoints a' f' h' := by
  obtain rfl : f = f' := funext hf
  subst ha
  rfl

/-- The dg algebra of the dg point. -/
theorem powerPoints_algebra (a : T ⟶ DGAlgebra k) (f : Fin m → (T ⟶ W.points))
    (h : ∀ i, f i ≫ W.proj = a ≫ toAnimated k) :
    powerPoints a f h ≫ Prestack.dgPoints.algebra (prestackPower W m) = a :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (powerPoints_ι a f h)).trans
    (lift_snd _ _))

end Power

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (n : ℕ)

/-- The points over the tuple with one colour, of Hecke kind with `n + 1` labels in one cluster, of
the spaces of tuples with a point of `W` for each class of labels, with dg algebras. -/
abbrev wholeClassPoints [CharZero k] : SSet.{u + 1} :=
  partPoints (pullback.fst (spectralSpace.toAlgebras X W) (toAnimated k) ≫
    spectralSpace.toOperation X W) (wholeVertex n)

namespace wholeClassPoints

variable [CharZero k]

/-- The dg algebra of a point. -/
abbrev algebra : wholeClassPoints X W n ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

/-- The tuple of a point, with the points of `W`. -/
abbrev point : wholeClassPoints X W n ⟶ (spectralSpace X W).left :=
  pullback.snd _ _ ≫ pullback.fst _ _

/-- The part and the tuple of a point. -/
theorem condition :
    pullback.fst _ _ ≫ nerveMap (SubOperation.toOperation (wholeVertex n)) =
      (point X W n ≫ (spectralSpace X W).hom) ≫ (operationTuples X).hom ≫ fst _ _ :=
  pullback.condition.trans ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm)

/-- A point with the label `i`. -/
def withLabel (i : Fin (n + 1)) : wholeClassPoints X W n ⟶ labelledSpace X W :=
  pullback.lift (point X W n) (wholeLabel _ _ (condition X W n) i) (wholeLabel_hom _ _ _ i).symm

/-- The algebra of a point with a label. -/
theorem withLabel_toAlgebras (i : Fin (n + 1)) :
    withLabel X W n i ≫ labelledSpace.toAlgebras X W = algebra X W n ≫ toAnimated k := by
  rw [withLabel, pullback.lift_snd_assoc, ← Category.assoc (labelIncidence X).left,
    Over.w (labelIncidence X), ← Category.assoc, wholeLabel_hom, Category.assoc, Category.assoc,
    Category.assoc]
  exact congrArg (pullback.snd _ _ ≫ ·) pullback.condition

/-- The point of `W` at the label `i`. -/
def value (i : Fin (n + 1)) : wholeClassPoints X W n ⟶ W.points :=
  withLabel X W n i ≫ labelledSpace.classValue X W

/-- The point at a label is over the algebra. -/
theorem value_proj (i : Fin (n + 1)) :
    value X W n i ≫ W.proj = algebra X W n ≫ toAnimated k := by
  rw [value, Category.assoc, labelledSpace.classValue_proj, withLabel_toAlgebras]

end wholeClassPoints

variable [CharZero k]

/-- The points of `W` at the labels. -/
def classEvaluation : wholeClassPoints X W n ⟶
    (Prestack.dgPoints (prestackPower W (n + 1)) : SSet.{u + 1}) :=
  powerPoints (wholeClassPoints.algebra X W n) (wholeClassPoints.value X W n)
    (wholeClassPoints.value_proj X W n)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {W}

/-- The sheaves on the spaces of tuples with a point of `W` for each class that are, over the colour
with one cluster of `n + 1` labels, the sheaf of a representation `V` of `Gⁿ⁺¹` at the labels. -/
def IsGivenAtLabels (η : classifyingPoints k H ⟶ W.obj) (n : ℕ)
    (V : PowerRepresentation k H (n + 1))
    (F : (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) _⦋0⦌) :
    Prop :=
  ∃ (h : F.1 = wholeVertex n)
    (E : (Prestack.QCoh (prestackPower W (n + 1)) : SSet.{u + 1}) _⦋0⦌),
    IsRepresentationSheaf (powerClassifyingMap η (n + 1)) V E ∧
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (eqToHom (congrArg (partPoints _) h.symm) ≫ F.2.1)
      (classEvaluation X W n ≫ Prestack.sectionMap _ E)

end SatakeTheory
