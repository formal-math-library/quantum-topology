import Canon.Lemmas.SatakeTheory.Tori.Localisation.ModuleReadings

/-!
# Marked labels along a functor

Points that are read from tuples over operations, and the local systems with tuples of marks of
spectral points over modules, are natural in the category that indexes the operations.

## Main definitions and results

* `SatakeTheory.readDeRham_precomp`, `SatakeTheory.markedTuple_precomp`: for families of tuples.
* `SatakeTheory.ModuleMarks.precomp`: marked labels of modules, along a functor.
* `SatakeTheory.ModuleMarks.imagePointsMap_toTuples`: the local systems with tuples of marks.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsTheory.ModuleLabels LanglandsTheory.SpectralFibration

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {ι : Type u}

section Tuples

variable {X : Over (Spec (CommRingCat.of k))} {C C' : Type (u + 1)} [Category.{0} C]
  [Category.{0} C'] (P : C' ⥤ C) {T : C ⥤ HeckeOperation.{u}} {F : CommAlgCat.{u} k ⥤ Type u}
  (α : operationOver k T ⋙ heckeTupleFunctor X ⟶ pointsOver C F) (m : OutputMarks T ι)
  {K : SSet.{u + 1}} {c : K ⟶ nerve C'} {q : K ⟶ (heckeTuples X).left}
  (h : c ≫ nerveMap (P ⋙ T) = q ≫ (heckeTuples X).hom ≫ fst _ _)
  (h' : (c ≫ nerveMap P) ≫ nerveMap T = q ≫ (heckeTuples X).hom ≫ fst _ _)

/-- **The points of the de Rham prestack** are natural in the category of operations. -/
theorem readDeRham_precomp :
    readDeRham α h' = readDeRham (T := P ⋙ T) (F := F)
      (Functor.whiskerLeft (P.prod (𝟭 (CommAlgCat.{u} k))) α) h := by
  have e : OutputReading.elements h' = OutputReading.elements h ≫ nerveMap
      (Functor.Elements.precomp (P.prod (𝟭 (CommAlgCat.{u} k)))
        (operationOver k T ⋙ heckeTupleFunctor X)) := by
    refine (isPullback_nerveMap_elements_precomp (operationOver k T)
      (heckeTupleFunctor X)).hom_ext ?_ ?_
    · rw [OutputReading.elements_precomp, Category.assoc]
      exact (OutputReading.elements_precomp h).symm
    · have h₂ : (nerveMap P ▷ animatedAlgebras k) ≫ reducedChainsOver k =
          reducedChainsOver k ≫ nerveMap (P.prod (𝟭 (CommAlgCat.{u} k))) :=
        NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
      rw [OutputReading.elements_π, Category.assoc]
      refine Eq.trans ?_ (congrArg (· ≫ nerveMap (P.prod (𝟭 (CommAlgCat.{u} k))))
        (OutputReading.elements_π h)).symm
      rw [Category.assoc, ← h₂, lift_whiskerRight_assoc]
  refine deRham_hom_ext ?_ fun v => ?_
  · rw [readDeRham_proj, readDeRham_proj]
  · have h₁ : nerveMap (Functor.Elements.precomp (P.prod (𝟭 (CommAlgCat.{u} k)))
        (operationOver k T ⋙ heckeTupleFunctor X)) ≫ nerveMap (readElements α) =
          nerveMap (readElements (T := P ⋙ T) (F := F)
            (Functor.whiskerLeft (P.prod (𝟭 (CommAlgCat.{u} k))) α)) := rfl
    rw [readDeRham_elements, readDeRham_elements, e, Category.assoc]
    exact congrArg (fun f => nerveEquiv ((OutputReading.elements h ≫ f).app _ v)) h₁

/-- Marked labels of outputs, along a functor. -/
def OutputMarks.precomp : OutputMarks (P ⋙ T) ι where
  mark c := m.mark (P.obj c)
  outputSlotLabel_mark f := m.outputSlotLabel_mark (P.map f)

/-- **The tuples of marks** are natural in the category of operations. -/
theorem markedTuple_precomp : markedTuple h' m = markedTuple h (m.precomp P) :=
  congrArg (· ≫ Prestack.Hom.points (tuplesMarks X ι).inv) (readDeRham_precomp P _ h h')

end Tuples

namespace ModuleMarks

variable {D D' : Type (u + 1)} [Category.{0} D] [Category.{0} D']
  {g : D ⥤ HeckeActionOperad.{u + 1}} (m : ModuleMarks g ι) (F : D' ⥤ D)

/-- Marked labels of modules, along a functor. -/
def precomp : ModuleMarks (F ⋙ g) ι where
  card_points d := m.card_points (F.obj d)
  card_scalars d := m.card_scalars (F.obj d)
  mark d := m.mark (F.obj d)
  label_mark f := m.label_mark (F.map f)

variable (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The local systems with the tuples of marks** are natural in the category of modules. -/
theorem imagePointsMap_toTuples :
    imagePointsMap g (dgOperations X W) F ≫ m.toTuples X W = (m.precomp F).toTuples X W := by
  have hs : imagePointsMap g (dgOperations X W) F ≫ pullback.snd _ _ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hP : HasModuleOutput ((imagePointsMap g (dgOperations X W) F ≫ pullback.snd _ _) ≫
      dgPointTuples X W) := by
    rw [Category.assoc]
    exact (m.hasModuleOutput X W).comp _
  have hc : imagePointsMap g (dgOperations X W) F ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ nerveMap (Operation.along F (g ⋙ toFinPtd)) := pullback.lift_fst _ _ _
  have key : ∀ {c c' : imagePoints (F ⋙ g) (dgOperations X W) ⟶ nerve (Operation (g ⋙ toFinPtd))}
      {q q' : imagePoints (F ⋙ g) (dgOperations X W) ⟶ (heckeTuples X).left} (_ : c = c')
      (_ : q = q') (h : c ≫ nerveMap (Operation.along g toFinPtd) =
        q ≫ (heckeTuples X).hom ≫ fst _ _) (h' : c' ≫ nerveMap (Operation.along g toFinPtd) =
        q' ≫ (heckeTuples X).hom ≫ fst _ _),
        markedTuple h m.outputMarks = markedTuple h' m.outputMarks := by
    rintro _ _ _ _ rfl rfl _ _
    rfl
  have h₀ := imagePoints_operations (g := F ⋙ g) X W
  refine (comp_moduleWith _ _ _ _ _ hP ?_).trans (moduleWith_congr _ _ _ _ hs ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((markedTuple_proj _ _).trans (imagePoints_algebras X W))).trans rfl)
  · refine (comp_markedTuple _ _ _ ?_).trans ((key hc ?_ _ h₀).trans
      (markedTuple_precomp (Operation.along F (g ⋙ toFinPtd)) m.outputMarks h₀ h₀))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (imagePoints_operations X W)).trans
        (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ dgPointTuples X W) hs)

end ModuleMarks

end SatakeTheory

end
