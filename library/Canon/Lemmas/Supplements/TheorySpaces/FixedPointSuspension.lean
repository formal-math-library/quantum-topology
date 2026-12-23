import Canon.Lemmas.FurtherNotions.ReflectionComparison

/-!
# Homotopy fixed points and suspensions

The suspension is an equivalence of the Borel homotopy category of spectra with an involution, and
it commutes with the functor that gives a spectrum the trivial action. So it commutes with homotopy
fixed points, and the spectrum `(Σᵐ A)_H` of Freed–Hopkins, Definition 6.41, is `Σᵐ (A_H)`.

## Main definitions

* `Supplements.TheorySpaces.hoSuspension`: the suspension on the Borel homotopy category.
* `Supplements.TheorySpaces.suspendEval ev`: the class that exhibits `Σ (A_H)` as `(Σ A)_H`.

## Main statements

* `Supplements.TheorySpaces.exists_isHomotopyFixedPointSpectrum_barStarTwist`: `(Σᵐ A)_H` is
  `Σᵐ (A_H)`.
-/

open CategoryTheory GSpectrum FurtherNotions.ReflectionComparison FurtherNotions.TheorySpaces

noncomputable section

namespace Supplements.TheorySpaces

/-- The suspension of spectra with an involution, as a functor. -/
def suspensionFunctor : GSpectrum.{0} ℤˣ ⥤ GSpectrum.{0} ℤˣ where
  obj X := X.suspension
  map f := suspensionMap f
  map_id _ := hom_ext (SequentialSpectrum.suspensionFunctor.map_id _)
  map_comp _ _ := hom_ext (SequentialSpectrum.suspensionFunctor.map_comp _ _)

/-- The loops of spectra with an involution, as a functor. -/
def loopFunctor : GSpectrum.{0} ℤˣ ⥤ GSpectrum.{0} ℤˣ where
  obj X := X.loop
  map f := loopMap f
  map_id _ := hom_ext (SequentialSpectrum.loopFunctor.map_id _)
  map_comp _ _ := hom_ext (SequentialSpectrum.loopFunctor.map_comp _ _)

/-- The suspension on the Borel homotopy category. -/
def hoSuspension : BorelHomotopyCategory.{0} ℤˣ ⥤ BorelHomotopyCategory.{0} ℤˣ :=
  Localization.Construction.lift (suspensionFunctor ⋙ toBorelHomotopyCategory ℤˣ) fun _ _ f hf =>
    MorphismProperty.Q_inverts (borelWeakEquivalences ℤˣ) (suspensionMap f)
      (SequentialSpectrum.weakEquivalences_suspensionMap f.hom hf)

/-- The loops on the Borel homotopy category. -/
def hoLoop : BorelHomotopyCategory.{0} ℤˣ ⥤ BorelHomotopyCategory.{0} ℤˣ :=
  Localization.Construction.lift (loopFunctor ⋙ toBorelHomotopyCategory ℤˣ) fun _ _ f hf =>
    MorphismProperty.Q_inverts (borelWeakEquivalences ℤˣ) (loopMap f)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff f.hom).2 hf)

/-- A spectrum with an involution is the loops of its suspension. -/
def toLoopSuspension : 𝟭 (GSpectrum.{0} ℤˣ) ⋙ toBorelHomotopyCategory ℤˣ ≅
    (suspensionFunctor ⋙ loopFunctor) ⋙ toBorelHomotopyCategory ℤˣ :=
  isoOfZigzag (M := fun X => X.suspension.loop) loopUnit (fun _ => 𝟙 _)
    (fun X => X.toSequentialSpectrum.weakEquivalences_loopUnit)
    (fun _ => MorphismProperty.id_mem _ _)
    fun _ _ f => ⟨loopMap (suspensionMap f), rfl, rfl⟩

/-- A spectrum with an involution is the suspension of its loops. -/
def toSuspensionLoop : 𝟭 (GSpectrum.{0} ℤˣ) ⋙ toBorelHomotopyCategory ℤˣ ≅
    (loopFunctor ⋙ suspensionFunctor) ⋙ toBorelHomotopyCategory ℤˣ :=
  isoOfZigzag (M := fun X => X) (fun _ => 𝟙 _) circleEval (fun _ => MorphismProperty.id_mem _ _)
    (fun _ => SequentialSpectrum.weakEquivalences_loopCounit _)
    fun _ _ f => ⟨f, rfl, hom_ext (SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl)⟩

instance : hoSuspension.IsEquivalence :=
  (CategoryTheory.Equivalence.mk hoSuspension hoLoop
    (liftIso (F := hoSuspension ⋙ hoLoop) toLoopSuspension)
    (liftIso (F := hoLoop ⋙ hoSuspension) toSuspensionLoop).symm).isEquivalence_functor

/-- The suspension of a spectrum with the trivial action has the trivial action. -/
def trivialSuspension : trivial ℤˣ ⋙ suspensionFunctor ≅
    SequentialSpectrum.suspensionFunctor.{0} ⋙ trivial ℤˣ :=
  have h (X : SequentialSpectrum.{0}) : ∀ n g z,
      ((trivial ℤˣ).obj X).suspension.act n g z = z := fun _ _ => Quot.ind fun _ => rfl
  NatIso.ofComponents (fun X => ⟨⟨𝟙 _, h X⟩, ⟨𝟙 _, fun n g z => (h X n g z).symm⟩, rfl, rfl⟩)
    fun _ => rfl

/-- The trivial action commutes with the suspension, on the homotopy categories. -/
def hoTrivialSuspension : Action.trivialHomotopyFunctor ℤˣ ⋙ hoSuspension ≅
    SequentialSpectrum.hoSuspension ⋙ Action.trivialHomotopyFunctor ℤˣ :=
  letI : Localization.Lifting SequentialSpectrum.toHomotopyCategory
    SequentialSpectrum.weakEquivalences.{0}
    ((trivial ℤˣ ⋙ suspensionFunctor) ⋙ toBorelHomotopyCategory ℤˣ)
    (Action.trivialHomotopyFunctor ℤˣ ⋙ hoSuspension) := ⟨Iso.refl _⟩
  letI : Localization.Lifting SequentialSpectrum.toHomotopyCategory
    SequentialSpectrum.weakEquivalences.{0}
    ((SequentialSpectrum.suspensionFunctor ⋙ trivial ℤˣ) ⋙ toBorelHomotopyCategory ℤˣ)
    (SequentialSpectrum.hoSuspension ⋙ Action.trivialHomotopyFunctor ℤˣ) := ⟨Iso.refl _⟩
  Localization.liftNatIso SequentialSpectrum.toHomotopyCategory
    SequentialSpectrum.weakEquivalences.{0} _ _ _ _
    (Functor.isoWhiskerRight trivialSuspension (toBorelHomotopyCategory ℤˣ))

/-- A universal map out of the values of a functor `t` is carried to one by equivalences `S` and
`S'` that commute with `t`. -/
theorem bijective_map_comp {C D : Type*} [Category C] [Category D] {t : C ⥤ D} {S : C ⥤ C}
    {S' : D ⥤ D} [S.IsEquivalence] [S'.Full] [S'.Faithful] (θ : t ⋙ S' ≅ S ⋙ t) {F : C} {X : D}
    {ev : t.obj F ⟶ X} (h : ∀ A, Function.Bijective fun f : A ⟶ F => t.map f ≫ ev) (A : C) :
    Function.Bijective fun f : A ⟶ S.obj F => t.map f ≫ θ.inv.app F ≫ S'.map ev := by
  let i : S.obj (S.objPreimage A) ≅ A := S.objObjPreimageIso A
  let e₁ := (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.trans
    (i.homCongr (Iso.refl (S.obj F)))
  let e₂ := (Functor.FullyFaithful.ofFullyFaithful S').homEquiv.trans
    ((θ.app (S.objPreimage A) ≪≫ t.mapIso i).homCongr (Iso.refl (S'.obj X)))
  have key : (fun f : A ⟶ S.obj F => t.map f ≫ θ.inv.app F ≫ S'.map ev) ∘ e₁ =
      e₂ ∘ fun f => t.map f ≫ ev := funext fun g => by
    have n := θ.inv.naturality g
    simp only [Functor.comp_map] at n
    simp [e₁, e₂, Functor.FullyFaithful.homEquiv, reassoc_of% n]
  exact (e₁.bijective.of_comp_iff _).1 (key ▸ e₂.bijective.comp (h _))

variable {F A : SequentialSpectrum.{0}}

/-- Universality of a class among all objects of the homotopy category. -/
theorem bijective_of_isHomotopyFixedPointSpectrum {X : GSpectrum.{0} ℤˣ}
    {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) X} (h : IsHomotopyFixedPointSpectrum ev)
    (B : SequentialSpectrum.HomotopyCategory.{0}) :
    Function.Bijective fun f : B ⟶ SequentialSpectrum.toHomotopyCategory.obj F =>
      (Action.trivialHomotopyFunctor ℤˣ).map f ≫ ev := by
  obtain ⟨B, rfl⟩ := (Localization.Construction.objEquiv
    SequentialSpectrum.weakEquivalences.{0}).surjective B
  exact h B

/-- Up to equivalence, `(A ∧ S¹)^γ ∧ S^{σ-1}` is the suspension of `A^γ ∧ S^{σ-1}`. -/
def barStarTwistSuspension (A : SequentialSpectrum.{0}) :
    (toBorelHomotopyCategory ℤˣ).obj (barStarTwist A).suspension ≅
      (toBorelHomotopyCategory ℤˣ).obj (barStarTwist A.suspension) :=
  hoSuspension.mapIso (toDeltaGamma.app ((trivial ℤˣ).obj A)).symm ≪≫
    hoTrivialSuspension.app (SequentialSpectrum.toHomotopyCategory.obj A) ≪≫
      toDeltaGamma.app ((trivial ℤˣ).obj A.suspension)

/-- The class of `Σ F` that corresponds to the class `ev` of `F`: if `ev` exhibits `F` as `A_H`,
then this class exhibits `Σ F` as `(Σ A)_H`. -/
def suspendEval (ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (barStarTwist A)) :
    BorelHomotopyClasses ((trivial ℤˣ).obj F.suspension) (barStarTwist A.suspension) :=
  (hoTrivialSuspension.inv.app (SequentialSpectrum.toHomotopyCategory.obj F) ≫
    hoSuspension.map ev) ≫ (barStarTwistSuspension A).hom

/-- If `F` is the spectrum `A_H`, then `Σ F` is `(Σ A)_H`. -/
theorem isHomotopyFixedPointSpectrum_suspendEval
    {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (barStarTwist A)}
    (h : IsHomotopyFixedPointSpectrum ev) : IsHomotopyFixedPointSpectrum (suspendEval ev) := by
  intro B
  have e : (fun f : SequentialSpectrum.HomotopyClasses B F.suspension =>
      (Action.trivialHomotopyFunctor ℤˣ).map f ≫ suspendEval ev) =
        (· ≫ (barStarTwistSuspension A).hom) ∘
          fun f : SequentialSpectrum.HomotopyClasses B F.suspension =>
            (Action.trivialHomotopyFunctor ℤˣ).map f ≫ hoTrivialSuspension.inv.app
              (SequentialSpectrum.toHomotopyCategory.obj F) ≫ hoSuspension.map ev :=
    funext fun f => (Category.assoc _ _ _).symm
  exact e ▸ (barStarTwistSuspension A).homToEquiv.bijective.comp
    (bijective_map_comp hoTrivialSuspension (bijective_of_isHomotopyFixedPointSpectrum h) _)

/-- **The homotopy fixed points commute with suspensions**: if `F` is the spectrum `A_H` of the
homotopy fixed points of `A^γ ∧ S^{σ-1}`, then `Σᵐ F` is `(Σᵐ A)_H`. -/
theorem exists_isHomotopyFixedPointSpectrum_barStarTwist : ∀ (m : ℕ) {F A : SequentialSpectrum.{0}}
    {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (barStarTwist A)},
    IsHomotopyFixedPointSpectrum ev →
      ∃ ev' : BorelHomotopyClasses ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[m] F))
        (barStarTwist (SequentialSpectrum.suspension^[m] A)), IsHomotopyFixedPointSpectrum ev'
  | 0, _, _, _, h => ⟨_, h⟩
  | m + 1, _, _, _, h => exists_isHomotopyFixedPointSpectrum_barStarTwist m
      (isHomotopyFixedPointSpectrum_suspendEval h)

end Supplements.TheorySpaces
