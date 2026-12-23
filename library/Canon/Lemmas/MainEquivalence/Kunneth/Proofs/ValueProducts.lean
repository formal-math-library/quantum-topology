import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.GlobalSections
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.MapsFromObjects
import Canon.Lemmas.MainEquivalence.Kunneth.TransportedValues

/-!
# Products of values at exterior products of sheaves

Let `Y` be the stack of local systems of a product of two groups, with the maps `q₁` and `q₂` to
the two factors, and let `e`, `e₁` and `e₂` be the left adjoints of Langlands functors.  Then the
maps to `e (q₂^* N ⊗ q₁^* F)` are the sums of products of maps to `e₂ N` and `e₁ F`, in one way.

## Main definitions and results

* `MainEquivalence.exteriorFunctor`: the exterior products of sheaves.
* `MainEquivalence.nonempty_pointFunctor_iso`: functors on sheaves on the point are tensor products.
* `MainEquivalence.isLeftAdjoint_pullback_toPoint`: global sections exist.
* `MainEquivalence.nonempty_exteriorValues_iso`: sections at exterior products.
* `MainEquivalence.isMapsFrom_sections`: sections of a right adjoint are maps from an object.
* `MainEquivalence.nonempty_valueProducts`: the products.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor

namespace MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours linearColours
  monoidalLinearColours commShiftLeftColours commShiftRightColours isTriangulatedColours
  isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap hasCoproductsColours preservesCoproducts_tensorRight
  Tori.preservesCoproducts_tensorLeft Tori.preservesCoproducts_pullbackColourMap
  linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y Z : Prestack k}

/-- **Exterior products of sheaves**: the tensor products of the values of two functors. -/
def exteriorFunctor {B C : Type*} [Category* B] [Category* C]
    (q : C ⥤ StableHomotopy (isStableCategory_qcoh Y))
    (p : B ⥤ StableHomotopy (isStableCategory_qcoh Y)) :
    C ⥤ B ⥤ StableHomotopy (isStableCategory_qcoh Y) :=
  ((q ⋙ toColours hm Y) ⋙ curriedTensor _ ⋙ (Functor.whiskeringLeft _ _ _).obj
    (p ⋙ toColours hm Y)) ⋙ (Functor.whiskeringRight _ _ _).obj (toColours hm Y).inv

/-- **Functors on sheaves on the point** are tensor products with the value at the unit. -/
theorem nonempty_pointFunctor_iso {W : StableHomotopy (isStableCategory_qcoh (point k)) ⥤
      StableHomotopy (isStableCategory_qcoh Z)} [W.CommShift ℤ] [W.Additive] [W.Linear k]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) W] {A : ColoursQCoh hm Z}
    (e : (toColours hm Z).obj (W.obj (unitObject (point k))) ≅ A) :
    Nonempty (W ⋙ toColours hm Z ≅
      toColours hm (point k) ⋙ pullbackColourMap hm (toPoint Z) ⋙ tensorLeft A) := by
  let E := toColours hm (point k)
  let S := pullbackColourMap hm (toPoint Z)
  let : (toColours hm Z).CommShift ℤ := (chosenColours hm Z).commShift
  let : E.asEquivalence.functor.CommShift ℤ := (chosenColours hm (point k)).commShift
  let : E.inv.CommShift ℤ := E.asEquivalence.toAdjunction.rightAdjointCommShift ℤ
  have : E.asEquivalence.functor.Additive := inferInstanceAs E.Additive
  have : E.asEquivalence.functor.Linear k := inferInstanceAs (E.Linear k)
  have : E.inv.Additive := inferInstanceAs E.asEquivalence.inverse.Additive
  have : E.inv.Linear k := inferInstanceAs (E.asEquivalence.inverse.Linear k)
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm (point k)
  obtain ⟨i⟩ := nonempty_iso_of_unit (F := E.inv ⋙ W ⋙ toColours hm Z) (G := S ⋙ tensorLeft A)
    ((W ⋙ toColours hm Z).mapIso (E.inv.mapIso u.symm ≪≫
      (E.asEquivalence.unitIso.app _).symm) ≪≫ e ≪≫ (ρ_ A).symm ≪≫
        whiskerLeftIso A (Functor.Monoidal.εIso S))
  exact ⟨Functor.isoWhiskerRight E.asEquivalence.unitIso (W ⋙ toColours hm Z) ≪≫
    Functor.isoWhiskerLeft E i⟩

variable (Y) in
/-- Global sections of sheaves on a perfect stack exist. -/
theorem isLeftAdjoint_pullback_toPoint (hY : IsPerfectArtinStack Y) :
    (pullbackColourMap hm (toPoint Y)).IsLeftAdjoint := by
  obtain ⟨_, _, -, h⟩ :=
    exists_pushforward_perfect hm (toPoint Y) hY (isPerfectArtinStack_pointPrestack k)
  exact h

section Sections

variable {Γ : ColoursQCoh hm Y ⥤ ColoursQCoh hm (point k)}
  (adjY : pullbackColourMap hm (toPoint Y) ⊣ Γ)

include adjY

/-- **Sections at exterior products** are tensor products, if `T` is the tensor product with a sheaf
and the pushforwards of `T (p F)` to the second factor are constant up to a sheaf. -/
theorem nonempty_exteriorValues_iso (hY : IsPerfectArtinStack Y) (hZ : IsPerfectArtinStack Z)
    {q : Y ⟶ Z}
    {R : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Z)}
    (adj : hoPull q ⊣ R) {ΓZ : ColoursQCoh hm Z ⥤ ColoursQCoh hm (point k)}
    (adjZ : pullbackColourMap hm (toPoint Z) ⊣ ΓZ)
    {T : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    {c : SheafClasses Y} (hT : Nonempty (T ≅ Tori.tensorClass c))
    {T₁ : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh Z)}
    {d : SheafClasses Z} (hT₁ : Nonempty (T₁ ≅ Tori.tensorClass d))
    {W : StableHomotopy (isStableCategory_qcoh (point k)) ⥤
      StableHomotopy (isStableCategory_qcoh Z)} [W.CommShift ℤ] [W.Additive] [W.Linear k]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) W]
    (w : W.obj (unitObject (point k)) ≅ T₁.obj (unitObject Z)) {B : Type*} [Category* B]
    {p : B ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    {H : B ⥤ StableHomotopy (isStableCategory_qcoh (point k))} (φ : p ⋙ T ⋙ R ≅ H ⋙ W) :
    Nonempty ((T₁ ⋙ toColours hm Z ⋙ ΓZ) ⋙ curriedTensor _ ⋙
        (Functor.whiskeringLeft _ _ _).obj (H ⋙ toColours hm (point k)) ≅
      exteriorFunctor hm (hoPull q) p ⋙
        (Functor.whiskeringRight _ _ _).obj (T ⋙ toColours hm Y ⋙ Γ)) := by
  obtain ⟨hT⟩ := hT
  obtain ⟨hT₁⟩ := hT₁
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨y, rfl⟩ := exists_sheafClass_eq d
  obtain ⟨t⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso ((toColours hm Y).obj (hoObj x))
  obtain ⟨t₁⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso ((toColours hm Z).obj (hoObj y))
  let τ : toColours hm Y ⋙ tensorRight ((toColours hm Y).obj (hoObj x)) ≅ T ⋙ toColours hm Y :=
    t ≪≫ Functor.isoWhiskerRight hT.symm _
  let τ₁ : toColours hm Z ⋙ tensorRight ((toColours hm Z).obj (hoObj y)) ≅ T₁ ⋙ toColours hm Z :=
    t₁ ≪≫ Functor.isoWhiskerRight hT₁.symm _
  obtain ⟨G₀, a, hpf, hl⟩ := exists_pushforward_perfect hm q hY hZ
  have : (pullbackColourMap hm q).IsLeftAdjoint := hl
  let adj' := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm q)
  have : ∀ N M, IsIso (adj'.projectionMap N M) := isIso_projectionMap (C := qcohMonoidal hm Z)
    (D := qcohMonoidal hm Y) (isSymMonFunctor_pullback hm q) a hpf adj'
  have := isIso_projectionMapRight_toPoint hZ adjZ
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm Z
  obtain ⟨w'⟩ := nonempty_pointFunctor_iso hm ((toColours hm Z).mapIso w ≪≫
    (τ₁.app (unitObject Z)).symm ≪≫ whiskerRightIso e _ ≪≫ λ_ _)
  let i := transportedValuesIso adj adj' (toColoursPull hm q).symm τ τ₁ adjZ w' φ
  let j : CategoryTheory.Functor.rightAdjoint (pullbackColourMap hm q) ⋙ ΓZ ≅ Γ :=
    ((adjZ.comp adj').ofNatIsoLeft (pullbackColourMapComp hm _ _ ≪≫
      eqToIso (congrArg (pullbackColourMap hm) (toPoint_ext _ _)))).rightAdjointUniq adjY
  exact ⟨i ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerRight (toColoursPull hm q).symm _) _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso
      (Functor.isoWhiskerLeft ((toColours hm Y).inv ⋙ T ⋙ toColours hm Y) j))⟩

/-- **The sections of a right adjoint** are the maps from the image of the structure sheaf. -/
theorem isMapsFrom_sections {C : Type*} [Category* C] [Preadditive C] [Linear k C] [HasShift C ℤ]
    {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C}
    {c : C ⥤ StableHomotopy (isStableCategory_qcoh Y)} (a : e ⊣ c) [c.CommShift ℤ] [c.Additive]
    [c.Linear k] :
    IsMapsFrom (e.obj (unitObject Y)) (c ⋙ toColours hm Y ⋙ Γ) := by
  let E := toColours hm Y
  let : E.CommShift ℤ := (chosenColours hm Y).commShift
  let : Γ.CommShift ℤ := adjY.rightAdjointCommShift ℤ
  have := linear_pullbackColourMap hm (toPoint Y)
  have := adjY.right_adjoint_additive
  have := adjY.linear_rightAdjoint (R := k)
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm Y
  exact ⟨pullbackColourMap hm (toPoint Y) ⋙ E.inv ⋙ e,
    adjY.comp (E.asEquivalence.symm.toAdjunction.comp a), inferInstance, inferInstance,
    inferInstance, ⟨e.mapIso (E.inv.mapIso ((Functor.Monoidal.εIso _).symm ≪≫ u.symm) ≪≫
      (E.asEquivalence.unitIso.app _).symm)⟩⟩

end Sections

section Products

variable {Y₁ Y₂ : Prestack k} {q₁ : Y ⟶ Y₁} {q₂ : Y ⟶ Y₂}
  {R₁ : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Y₁)}
  (adj₁ : hoPull q₁ ⊣ R₁)
  {R₂ : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Y₂)}
  (adj₂ : hoPull q₂ ⊣ R₂) {C C₁ C₂ : Type*} [Category* C] [Category* C₁] [Category* C₂]
  [Preadditive C] [Preadditive C₁] [Preadditive C₂] [Linear k C] [Linear k C₁] [Linear k C₂]
  [HasShift C ℤ] [HasShift C₁ ℤ] [HasShift C₂ ℤ]
  {e e' : StableHomotopy (isStableCategory_qcoh Y) ⥤ C}
  {c c' : C ⥤ StableHomotopy (isStableCategory_qcoh Y)} (a : e ⊣ c) (a' : e' ⊣ c')
  [c'.CommShift ℤ] [c'.Additive] [c'.Linear k]
  {e₁ : StableHomotopy (isStableCategory_qcoh Y₁) ⥤ C₁}
  {c₁ : C₁ ⥤ StableHomotopy (isStableCategory_qcoh Y₁)} (a₁ : e₁ ⊣ c₁)
  {e₂ e₂' : StableHomotopy (isStableCategory_qcoh Y₂) ⥤ C₂}
  {c₂' : C₂ ⥤ StableHomotopy (isStableCategory_qcoh Y₂)} (a₂' : e₂' ⊣ c₂') [c₂'.CommShift ℤ]
  [c₂'.Additive] [c₂'.Linear k] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) c₂']
  {l : C₁ ⥤ C} {κ₁ : C ⥤ C₁} (b : l ⊣ κ₁) {κ₂ : C ⥤ C₂}
  {v : C₁ ⥤ StableHomotopy (isStableCategory_qcoh (point k))}
  {w : StableHomotopy (isStableCategory_qcoh (point k)) ⥤ C₂} [w.CommShift ℤ] [w.Additive]
  [w.Linear k] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) w]

include adj₁ adj₂ a a' a₁ a₂' b in
/-- **Products of values at exterior products of sheaves.** -/
theorem nonempty_valueProducts (hY : IsPerfectArtinStack Y) (hY₂ : IsPerfectArtinStack Y₂)
    {A : SheafClasses Y} (hA : Nonempty (e ⋙ c' ≅ Tori.tensorClass A))
    {A₂ : SheafClasses Y₂} (hA₂ : Nonempty (e₂ ⋙ c₂' ≅ Tori.tensorClass A₂))
    (i₁ : κ₁ ⋙ c₁ ≅ c ⋙ R₁) (i₂ : κ₂ ⋙ c₂' ≅ c' ⋙ R₂) (m : l ⋙ κ₂ ≅ v ⋙ w)
    (hw : w.obj (unitObject (point k)) ≅ e₂.obj (unitObject Y₂)) {u₁ : C₁}
    (hv : IsMapsFrom u₁ (v ⋙ toColours hm (point k))) :
    Nonempty (ValueProducts k (e₂'.obj (unitObject Y₂)) u₁ (e'.obj (unitObject Y)) e₂ e₁ e
      (exteriorFunctor hm (hoPull q₂) (hoPull q₁))) := by
  have := isLeftAdjoint_pullback_toPoint hm Y hY
  have := isLeftAdjoint_pullback_toPoint hm Y₂ hY₂
  let adjY := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toPoint Y))
  let adjY₂ := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toPoint Y₂))
  obtain ⟨J⟩ := nonempty_exteriorValues_iso hm adjY hY hY₂ adj₂ adjY₂ hA hA₂ (W := w ⋙ c₂')
    (c₂'.mapIso hw) (pushedValuesIso a a₁ adj₁ b i₁ i₂ m)
  exact (isMapsFrom_sections hm adjY₂ a₂').nonempty_valueProducts hv
    (isMapsFrom_sections hm adjY a') J

end Products

end MainEquivalence

end
