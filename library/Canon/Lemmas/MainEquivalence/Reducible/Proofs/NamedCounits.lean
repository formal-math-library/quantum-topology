import Canon.Lemmas.CategoryTheory.EqToHomIdentification
import Canon.Lemmas.MainEquivalence.Reducible.ImageForms
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FunctionImages

/-!
# Functions on reduced local systems, with their restriction to the smaller group

Let `Z` be a prestack with an open part and `BM` a prestack over this part that is affine over `Z`,
with direct image `T` of functions.  The functions on the local systems with values in the open part
that are reduced to `BM` at a point `x` are the values of `T` at `x`.  On the local systems with
values in `BM` their counit is the value at `x` of the counit of `T`.

## Main definitions and results

* `MainEquivalence.IsPulledForm`: inverse images of forms.
* `MainEquivalence.exists_couniversal_isPulledForm`: couniversal forms and base change.
* `MainEquivalence.exists_couniversal_toReducedSystems`: functions on reduced local systems.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  Simplicial MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor

namespace MainEquivalence

section

variable {A B C : Type*} [Category* A] [Category* B] [MonoidalCategory B] [Category* C]
  [MonoidalCategory C] {r : A ⥤ C} {F : A ⥤ B} {J : B ⥤ C} [J.Monoidal] [J.IsEquivalence]

/-- Under an equivalence forms and their images correspond to each other. -/
theorem bijective_imageForm (e : r ≅ F ⋙ J) (X : A) :
    Function.Bijective fun β : F.obj X ⟶ 𝟙_ B => imageForm e β := by
  refine ⟨fun β β' h => J.map_injective ?_, fun α => ?_⟩
  · exact (cancel_mono (η J)).1 ((cancel_epi (e.hom.app X)).1 h)
  · obtain ⟨β, hβ⟩ := J.map_surjective (e.inv.app X ≫ α ≫ ε J)
    exact ⟨β, by simp [imageForm, hβ]⟩

/-- Under an equivalence the image of a form is couniversal exactly when the form is. -/
theorem bijective_map_comp_imageForm_iff (e : r ≅ F ⋙ J) {X : A} (β : F.obj X ⟶ 𝟙_ B) :
    (∀ N, Function.Bijective fun φ : N ⟶ X => r.map φ ≫ imageForm e β) ↔
      ∀ N, Function.Bijective fun φ : N ⟶ X => F.map φ ≫ β := by
  refine forall_congr' fun N => ?_
  rw [← Function.Bijective.of_comp_iff' (bijective_imageForm e N)]
  exact iff_of_eq (congrArg Function.Bijective (funext fun φ => map_comp_imageForm e φ β))

end

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (x : point k ⟶ schemeDeRham X)
  {Z BP BM : Prestack k}

/-- The local systems of a subgroup, as reduced local systems, over those with values in `Z`. -/
theorem toReducedSystems_comp (i : BM ⟶ BP) (c : BP ⟶ Z) {p : reducedSystems x i ⟶ localSystems X Z}
    (hp : fibreProduct.fst _ _ ≫ localSystemsMap X c = p) :
    toReducedSystems x i ≫ p = localSystemsMap X (i ≫ c) := by
  subst hp
  rw [toReducedSystems]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fibreProduct.lift_fst _ _ _)).trans
    (localSystemsMap_comp X _ _).symm)

/-- The local systems of a subgroup, as reduced local systems, have constant paths. -/
theorem toReducedSystems_comp_toPathReplacement (i : BM ⟶ BP) :
    toReducedSystems x i ≫ fibreProduct.toPathReplacement (evaluationAt x BP) i =
      evaluationAt x BM ≫ pathReplacement.incl i := by
  have h := localSystemsMap_comp_evaluationAt x i
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (fibreProduct.toPathReplacement_fst _ _)).trans ((Category.assoc _ _ _).symm.trans ?_))
    refine (congrArg (· ≫ _) (fibreProduct.lift_fst _ _ _)).trans (h.trans ?_)
    exact (congrArg (_ ≫ ·) (pathReplacement.incl_proj i).symm).trans (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (fibreProduct.toPathReplacement_snd _ _)).trans ((fibreProduct.lift_snd _ _ _).trans ?_))
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      (pathReplacement.incl_snd i).symm).trans (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (fibreProduct.toPathReplacement_path _ _)).trans ((fibreProduct.lift_path _ _ _).trans ?_))
    refine (congrArg (fun m : localSystems X BM ⟶ BP => m.hom.left ≫ _) h).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg ((evaluationAt x BM).hom.left ≫ ·) (Eq.trans ?_ (fibreProduct.lift_path i (𝟙 BM)
      ((Category.comp_id i).trans (Category.id_comp i).symm)).symm)
    exact congrArg (fun m : BM ⟶ BP => m.hom.left ≫ _) (Category.comp_id i).symm

/-- Reduced local systems do not depend on equivalences of the larger group. -/
theorem exists_isPointwiseEquivalence_toReducedSystems {U : Prestack k} {t : BP ⟶ U}
    (ht : IsPointwiseEquivalence t) (i : BM ⟶ BP) :
    ∃ θ : reducedSystems x i ⟶ reducedSystems x (i ≫ t), IsPointwiseEquivalence θ ∧
      θ ≫ fibreProduct.fst _ _ = fibreProduct.fst _ _ ≫ localSystemsMap X t ∧
      toReducedSystems x i ≫ θ = toReducedSystems x (i ≫ t) := by
  obtain ⟨θ, hθ, h₁, h₂, h₃⟩ := exists_isPointwiseEquivalence_of_comm (f := evaluationAt x BP)
    (g := i) (f' := evaluationAt x U) (g' := i ≫ t) (b := 𝟙 BM)
    (isPointwiseEquivalence_localSystemsMap ht) (isPointwiseEquivalence_id BM) ht
    (localSystemsMap_comp_evaluationAt x t).symm (Category.id_comp _).symm
  refine ⟨θ, hθ, h₁, fibreProduct.hom_ext ?_ ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fibreProduct.lift_fst _ _ _)).trans
        ((localSystemsMap_comp X _ _).symm.trans (fibreProduct.lift_fst _ _ _).symm))))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₂.trans (Category.comp_id _))).trans
      ((fibreProduct.lift_snd _ _ _).trans (fibreProduct.lift_snd _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (fibreProduct.lift_path _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (SSet.VerticalPath.refl_map _ _)).trans
      (Eq.trans ?_ (fibreProduct.lift_path _ _ _).symm))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    have h : (localSystemsMap X i ≫ evaluationAt x BP) ≫ t =
        localSystemsMap X (i ≫ t) ≫ evaluationAt x U := by
      rw [localSystemsMap_comp_evaluationAt, localSystemsMap_comp_evaluationAt, Category.assoc]
    exact congrArg (fun m : localSystems X BM ⟶ U => m.hom.left) h

end

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

section Forms

variable {V Y Y' : Prestack k}

/-- The form `φ` is the inverse image of the form `h` along `a`. -/
def IsPulledForm (a : Y ⟶ V) {Q : ColoursQCoh hm V} (h : Q ⟶ 𝟙_ _) {M : ColoursQCoh hm Y}
    (φ : M ⟶ 𝟙_ _) : Prop :=
  ∃ e, φ = eqToHom e ≫ (pullbackColourMap hm a).map h ≫ η (pullbackColourMap hm a)

variable {a : Y ⟶ V} {Q : ColoursQCoh hm V} {h : Q ⟶ 𝟙_ _}

/-- Inverse images of a form along one map agree. -/
theorem IsPulledForm.eq {M : ColoursQCoh hm Y} {φ ψ : M ⟶ 𝟙_ _} (hφ : IsPulledForm a h φ)
    (hψ : IsPulledForm a h ψ) : φ = ψ := by
  obtain ⟨_, rfl⟩ := hφ
  obtain ⟨_, rfl⟩ := hψ
  rfl

/-- Inverse images of forms along composites. -/
theorem IsPulledForm.image {A : Type*} [Category* A] {F : A ⥤ ColoursQCoh hm Y} {M : A}
    {φ : F.obj M ⟶ 𝟙_ _} (hφ : IsPulledForm a h φ) {f : Y' ⟶ Y} {r : A ⥤ ColoursQCoh hm Y'}
    (E : r ≅ F ⋙ pullbackColourMap hm f) (hE : ∃ q, E.hom.app M = eqToHom q) {c : Y' ⟶ V}
    (hc : f ≫ a = c) : IsPulledForm c h (imageForm E φ) := by
  subst hc
  obtain ⟨e, rfl⟩ := hφ
  obtain ⟨q, hq⟩ := hE
  obtain ⟨e', he⟩ := exists_pullbackColourMapComp_app hm f a Q
  refine ⟨(q.trans (congrArg (pullbackColourMap hm f).obj e)).trans e', ?_⟩
  have hn := (pullbackColourMapComp hm f a).hom.naturality h
  have hu := NatTrans.IsMonoidal.app_unit_comp_η (pullbackColourMapComp hm f a).hom
  rw [comp_η] at hu
  simp only [Functor.comp_map] at hn
  rw [imageForm, hq, Functor.map_comp, Functor.map_comp, eqToHom_map, Category.assoc,
    Category.assoc, ← hu, reassoc_of% hn, he, eqToHom_trans_assoc, eqToHom_trans_assoc]

/-- **Couniversal forms and base change** along affine maps. -/
theorem exists_couniversal_isPulledForm {P L Z : Prestack k} {w : P ⟶ Z}
    (hw : SSet.leftFibrations (Hom.points w)) (ha : IsAffineMorphism (Hom.points w)) (f : L ⟶ Z)
    {a : Y ⟶ P} {p : Y ⟶ L} (hc : a ≫ w = p ≫ f)
    (sq : IsPullback (Hom.points a) (Hom.points p) (Hom.points w) (Hom.points f))
    {T : ColoursQCoh hm Z} {h : (pullbackColourMap hm w).obj T ⟶ 𝟙_ _}
    (hh : ∀ N, Function.Bijective fun φ : N ⟶ T => (pullbackColourMap hm w).map φ ≫ h) :
    ∃ γ : (pullbackColourMap hm p).obj ((pullbackColourMap hm f).obj T) ⟶ 𝟙_ _,
      (∀ N, Function.Bijective fun φ : N ⟶ (pullbackColourMap hm f).obj T =>
        (pullbackColourMap hm p).map φ ≫ γ) ∧ IsPulledForm a h γ := by
  have hp : SSet.leftFibrations (Hom.points p) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq hw
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Z
  have hpa : IsAffineMorphism (Hom.points p) :=
    ha.of_isPullback_over hw Z.property (by rw [Hom.points_proj f]; exact L.property) sq
  obtain ⟨_, adj, -⟩ := exists_affineProjection hm w hw ha
  obtain ⟨_, adj', -⟩ := exists_affineProjection hm p hp hpa
  obtain ⟨e, -, he, hE⟩ := exists_baseChangeSquare hm w hw ha f hc sq
  have := hE adj adj' (𝟙_ _)
  have := (isUniversalArrowTo_op_iff adj h).1 ((isUniversalArrowTo_op_iff_bijective h).2 hh)
  have h₁ : IsIso (adj'.homEquiv _ _ (e.hom.app T ≫ (pullbackColourMap hm a).map h)) :=
    RankOne.map_homEquiv_exchangeMap adj adj' e.hom h ▸ inferInstance
  have h₂ := (isUniversalArrowTo_op_iff_bijective _).1 ((isUniversalArrowTo_op_iff adj' _).2 h₁)
  obtain ⟨q, hq⟩ := he T
  exact ⟨_, bijective_map_comp_iso h₂ (η (pullbackColourMap hm a)), q, by
    rw [hq, Category.assoc]⟩

/-- A couniversal form along an affine map comes from one on a path replacement. -/
theorem exists_couniversal_pathReplacement {B U Z : Prestack k} {i : B ⟶ U} {j : U ⟶ Z} {b : B ⟶ Z}
    (hij : i ≫ j = b) (hj : SSet.leftFibrations (Hom.points j))
    (hb : IsAffineMorphism (Hom.points b)) {T : ColoursQCoh hm Z}
    {β : (pullbackColourMap hm b).obj T ⟶ 𝟙_ _}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ T => (pullbackColourMap hm b).map φ ≫ β) :
    SSet.leftFibrations (Hom.points (pathReplacement.proj i ≫ j)) ∧
      IsAffineMorphism (Hom.points (pathReplacement.proj i ≫ j)) ∧
      ∃ h : (pullbackColourMap hm (pathReplacement.proj i ≫ j)).obj T ⟶ 𝟙_ _,
        (∀ N, Function.Bijective fun φ : N ⟶ T =>
          (pullbackColourMap hm (pathReplacement.proj i ≫ j)).map φ ≫ h) ∧
        IsPulledForm (pathReplacement.incl i) h β := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (pathFibreProduct (𝟙 U.obj) i.hom).left :=
    quasicategory_of_leftFibrations (pathReplacement i).property
  let v := pathReplacement.incl i
  have hv : v ≫ pathReplacement.proj i ≫ j = b := by
    rw [← Category.assoc, pathReplacement.incl_proj, hij]
  have hv' : InfinityCat.IsEquivalence (Hom.points v) := isEquivalence_section_of_rlp
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id i.hom U.property)
      (congrArg Hom.points (pathReplacement.incl_snd i))
  have := isEquivalence_pullbackColourMap hm v hv'
  let E := pullbackColourMapOfEq hm hv
  obtain ⟨h, rfl⟩ := (bijective_imageForm E T).2 β
  exact ⟨MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
    (pathReplacement.leftFibrations_points i) hj, IsAffineMorphism.of_isEquivalence_comp
      (i := Hom.points v) ((congrArg (fun m => IsAffineMorphism (Hom.points m)) hv).mpr hb) hv', h,
    (bijective_map_comp_imageForm_iff E h).1 hβ,
    (exists_pullbackColourMapOfEq_app hm hv T).imp fun _ hq => congrArg (· ≫ _) hq⟩

end Forms

variable {X : Over (Spec (CommRingCat.of k))} (x : point k ⟶ schemeDeRham X) {Z : Prestack k}

/-- The comparison of values at `x` is an equality on colours. -/
theorem exists_evaluationIso_app {W : Prestack k} (f : Z ⟶ W) (T : ColoursQCoh hm W) :
    ∃ q, (evaluationIso x f).hom.app T = eqToHom q :=
  exists_eqToHom_comp (exists_pullbackColourMapComp_app hm _ _ T)
    (exists_pullbackColourMapOfEq_app hm _ T)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {BP BM : Prestack k}
  {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
  (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : SSet.Edge z z'),
    (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
  {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
  (hSJ : ∀ z, z ∈ S ↔ J z = ⊤) {t : BP ⟶ subprestack Z hS}
  (ht : InfinityCat.IsEquivalence (Hom.points t)) {i : BM ⟶ BP}
  (hb : IsAffineMorphism (Hom.points (i ≫ t ≫ subprestackMap Z hS))) {T : ColoursQCoh hm Z}
  {β : (pullbackColourMap hm (i ≫ t ≫ subprestackMap Z hS)).obj T ⟶ 𝟙_ _}
  (hβ : ∀ N, Function.Bijective fun φ : N ⟶ T =>
    (pullbackColourMap hm (i ≫ t ≫ subprestackMap Z hS)).map φ ≫ β)

include hJ hSJ ht hb hβ

/-- **Functions on the reduced local systems**, with their restriction to the local systems of the
subgroup. -/
theorem exists_couniversal_toReducedSystems {p : reducedSystems x i ⟶ localSystems X Z}
    (hp : fibreProduct.fst _ _ ≫ localSystemsMap X (t ≫ subprestackMap Z hS) = p) :
    ∃ γ : (pullbackColourMap hm p).obj ((pullbackColourMap hm (evaluationAt x Z)).obj T) ⟶ 𝟙_ _,
      (∀ N, Function.Bijective fun φ : N ⟶ (pullbackColourMap hm (evaluationAt x Z)).obj T =>
        (pullbackColourMap hm p).map φ ≫ γ) ∧
      imageForm (pullbackColourMapOfEq hm (toReducedSystems_comp x i _ hp)) γ =
        (evaluationIso x (i ≫ t ≫ subprestackMap Z hS)).inv.app T ≫
          imageForm (.refl _) β := by
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  let j := subprestackMap Z hS
  obtain ⟨hw, ha, h, hh, h₁⟩ := exists_couniversal_pathReplacement (Category.assoc i t j)
    (InfinityCat.leftFibrations_fullSubcomplex_ι S hS) hb hβ
  have hc : fibreProduct.toPathReplacement (evaluationAt x (subprestack Z hS)) (i ≫ t) ≫
      pathReplacement.proj (i ≫ t) ≫ j =
        (fibreProduct.fst _ _ ≫ localSystemsMap X j) ≫ evaluationAt x Z := by
    rw [Category.assoc, localSystemsMap_comp_evaluationAt, ← Category.assoc,
      fibreProduct.toPathReplacement_proj, Category.assoc]
  obtain ⟨γ, hγ, hf⟩ := exists_couniversal_isPulledForm hw ha (evaluationAt x Z) hc
    ((isPullback_points_toPathReplacement _ (i ≫ t)).paste_vert
      (SatakeTheory.MainEquivalence.PointIdeals.isPullback_localSystemsMap hJ hS hSJ x).flip) hh
  obtain ⟨θ, hθ, θ₁, θ₂⟩ := exists_isPointwiseEquivalence_toReducedSystems x
    (isWeakEquivalence_fibre_of_isEquivalence t ht) i
  have : (pullbackColourMap hm θ).IsEquivalence := Tori.isEquivalence_colourPullback hθ
  have hp' : θ ≫ (fibreProduct.fst _ _ ≫ localSystemsMap X j) = p :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) θ₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (localSystemsMap_comp X _ _).symm).trans hp)))
  let E := pullbackColourMapOfEq hm hp'
  refine ⟨imageForm E γ, (bijective_map_comp_imageForm_iff E γ).2 hγ, ?_⟩
  -- both sides are inverse images of `h`
  have h₂ := (hf.image E (exists_pullbackColourMapOfEq_app hm hp' _) rfl).image
    (pullbackColourMapOfEq hm (toReducedSystems_comp x i _ hp))
      (exists_pullbackColourMapOfEq_app hm _ _) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) θ₂).trans (toReducedSystems_comp_toPathReplacement x (i ≫ t))))
  have h₃ := h₁.image (evaluationIso x _).symm
    (exists_eqToHom_inv (i := (evaluationIso x _).app T) (exists_evaluationIso_app x _ T)) rfl
  exact (h₂.eq h₃).trans (congrArg ((evaluationIso x _).inv.app T ≫ ·) (Category.id_comp _).symm)

end MainEquivalence

end
