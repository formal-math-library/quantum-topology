import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.MilnorTriangle
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.OppositeShift
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Transformations on derived categories

A transformation from an exact functor to a composite of exact functors gives a transformation of
the functors on derived categories. The example to keep in mind is the transition map from a member
of a projective system to the member before.

## Main definition

* `Supplements.Towers.derivedTransition θ`: the transformation on derived categories.

## Main results

* `Supplements.Towers.derivedTransition_app_comp`: the composites with a further functor.
* `Supplements.Towers.isIso_lift_difference_derived`: the condition for the triangle of a tower,
  on derived categories.
-/

open CategoryTheory Limits DerivedCategory
open HomologicalComplex (single single_map_f_self singleMapHomologicalComplex
  singleMapHomologicalComplex_hom_app_self singleObjXSelf to_single_hom_ext)

noncomputable section

namespace Supplements.Towers

section Complexes

variable {A P P' : Type*} [Category* A] [Category* P] [Category* P'] [Preadditive A] [Preadditive P]
  [Preadditive P'] {M : A ⥤ P'} {N : A ⥤ P} {s : P ⥤ P'} [M.Additive] [N.Additive] [s.Additive]
  (θ : M ⟶ N ⋙ s)

/-- A transformation to a composite, applied to complexes. -/
@[simps]
def complexTransition : M.mapHomologicalComplex (.up ℤ) ⟶
    N.mapHomologicalComplex (.up ℤ) ⋙ s.mapHomologicalComplex (.up ℤ) where
  app K := { f i := θ.app (K.X i), comm' i j _ := (θ.naturality (K.d i j)).symm }
  naturality _ _ f := by ext i; exact θ.naturality (f.f i)

instance : NatTrans.CommShift (complexTransition θ) ℤ where
  shift_comm a := by
    ext K i
    simp only [NatTrans.comp_app, HomologicalComplex.comp_f, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.commShiftIso_comp_hom_app,
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
    exact (Category.id_comp _).trans ((congrArg (_ ≫ ·) ((Category.comp_id _).trans
      (s.map_id _))).trans (Category.comp_id _)).symm

variable [HasZeroObject A] [HasZeroObject P] [HasZeroObject P'] in
/-- On a complex in one degree, the transformation is given by its value at the object. -/
theorem exists_complexTransition_single (V : A) (i : ℤ) :
    ∃ (a : _ ≅ (single P' (.up ℤ) i).obj (M.obj V)) (b : _ ≅ (single P' (.up ℤ) i).obj _),
      (complexTransition θ).app ((single A (.up ℤ) i).obj V) =
        a.hom ≫ (single P' (.up ℤ) i).map (θ.app V) ≫ b.inv := by
  have h : M.map (singleObjXSelf (.up ℤ) i V).hom ≫ θ.app V =
      θ.app _ ≫ s.map (N.map (singleObjXSelf (.up ℤ) i V).hom) := θ.naturality _
  refine ⟨(singleMapHomologicalComplex M (.up ℤ) i).app V, (s.mapHomologicalComplex _).mapIso
    ((singleMapHomologicalComplex N (.up ℤ) i).app V) ≪≫
      (singleMapHomologicalComplex s (.up ℤ) i).app (N.obj V), ?_⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  apply to_single_hom_ext
  have h₁ : θ.app _ ≫ s.map (((singleMapHomologicalComplex N (.up ℤ) i).hom.app V).f i) ≫
      ((singleMapHomologicalComplex s (.up ℤ) i).hom.app (N.obj V)).f i =
        M.map (singleObjXSelf (.up ℤ) i V).hom ≫ θ.app V ≫
          (singleObjXSelf (.up ℤ) i (s.obj (N.obj V))).inv := by
    rw [singleMapHomologicalComplex_hom_app_self, singleMapHomologicalComplex_hom_app_self,
      ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← reassoc_of% h]
  have h₂ : ((singleMapHomologicalComplex M (.up ℤ) i).hom.app V).f i ≫
      ((single P' (.up ℤ) i).map (θ.app V)).f i = M.map (singleObjXSelf (.up ℤ) i V).hom ≫
        θ.app V ≫ (singleObjXSelf (.up ℤ) i (s.obj (N.obj V))).inv := by
    rw [singleMapHomologicalComplex_hom_app_self, single_map_f_self]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))
  exact h₁.trans h₂.symm

end Complexes

universe w₁ w₂ w₃ w₄ w₅ v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

section Transitions

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {P : Type u₂} [Category.{v₂} P] [Abelian P]
  {P' : Type u₃} [Category.{v₃} P'] [Abelian P'] [HasDerivedCategory.{w₁} A]
  [HasDerivedCategory.{w₂} P] [HasDerivedCategory.{w₃} P'] {M : A ⥤ P'} {N : A ⥤ P} {s : P ⥤ P'}
  [M.Additive] [N.Additive] [s.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
  [PreservesFiniteLimits N] [PreservesFiniteColimits N] [PreservesFiniteLimits s]
  [PreservesFiniteColimits s] (θ : M ⟶ N ⋙ s)

variable (N s) in
/-- The composite of the functors that `N` and `s` induce is induced by the composite on
complexes. -/
@[implicit_reducible]
def liftingComp : Localization.Lifting Q (HomologicalComplex.quasiIso A (.up ℤ))
    ((N.mapHomologicalComplex (.up ℤ) ⋙ s.mapHomologicalComplex (.up ℤ)) ⋙ Q)
    (N.mapDerivedCategory ⋙ s.mapDerivedCategory) :=
  ⟨Functor.isoWhiskerRight N.mapDerivedCategoryFactors s.mapDerivedCategory ≪≫
    Functor.isoWhiskerLeft (N.mapHomologicalComplex (.up ℤ)) s.mapDerivedCategoryFactors⟩

attribute [local instance] liftingComp

/-- A transformation from an exact functor to a composite of exact functors, on derived
categories. -/
def derivedTransition : M.mapDerivedCategory ⟶ N.mapDerivedCategory ⋙ s.mapDerivedCategory :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso A (.up ℤ))
    (M.mapHomologicalComplex (.up ℤ) ⋙ Q)
    ((N.mapHomologicalComplex (.up ℤ) ⋙ s.mapHomologicalComplex (.up ℤ)) ⋙ Q) _ _
    (Functor.whiskerRight (complexTransition θ) Q)

theorem derivedTransition_app (K : CochainComplex A ℤ) :
    (derivedTransition θ).app (Q.obj K) = M.mapDerivedCategoryFactors.hom.app K ≫
      Q.map ((complexTransition θ).app K) ≫ s.mapDerivedCategoryFactors.inv.app _ ≫
        s.mapDerivedCategory.map (N.mapDerivedCategoryFactors.inv.app K) :=
  Localization.liftNatTrans_app ..

instance : NatTrans.CommShift (derivedTransition θ) ℤ := by
  have h : Functor.whiskerLeft Q (derivedTransition θ) = M.mapDerivedCategoryFactors.hom ≫
      Functor.whiskerRight (complexTransition θ) Q ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ s.mapDerivedCategoryFactors.inv ≫ (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight N.mapDerivedCategoryFactors.inv _ ≫
            (Functor.associator _ _ _).hom := by
    ext K
    exact (derivedTransition_app θ K).trans (by simp)
  have : NatTrans.CommShift (Functor.whiskerLeft Q (derivedTransition θ)) ℤ := by
    rw [h]
    infer_instance
  exact NatTrans.commShift_of_whiskerLeft Q (HomologicalComplex.quasiIso A (.up ℤ)) _

instance [IsIso θ] : IsIso (derivedTransition θ) := by
  have (K : DerivedCategory A) : IsIso ((derivedTransition θ).app K) := by
    refine (NatTrans.isIso_app_iff_of_iso (derivedTransition θ) (Q.objObjPreimageIso K)).1 ?_
    generalize Q.objPreimage K = Z
    have (i : ℤ) : IsIso (((complexTransition θ).app Z).f i) :=
      inferInstanceAs (IsIso (θ.app (Z.X i)))
    have : IsIso ((complexTransition θ).app Z) := HomologicalComplex.Hom.isIso_of_components _
    rw [derivedTransition_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- An isomorphism of an exact functor with a composite of exact functors, on derived categories. -/
@[simps! hom]
def derivedTransitionIso (θ : M ≅ N ⋙ s) :
    M.mapDerivedCategory ≅ N.mapDerivedCategory ⋙ s.mapDerivedCategory :=
  asIso (derivedTransition θ.hom)

/-- On an object in one degree, the transformation is zero, if and only if its value at the object
is. -/
theorem derivedTransition_app_singleFunctor_eq_zero_iff {V : A} {i : ℤ} :
    (derivedTransition θ).app ((singleFunctor A i).obj V) = 0 ↔ θ.app V = 0 := by
  obtain ⟨a, b, h⟩ := exists_complexTransition_single θ V i
  let Z := (single A (.up ℤ) i).obj V
  have h' : (derivedTransition θ).app (Q.obj Z) =
      (M.mapDerivedCategoryFactors.hom.app Z ≫ Q.map a.hom) ≫
        Q.map ((single P' (.up ℤ) i).map (θ.app V)) ≫ Q.map b.inv ≫
          s.mapDerivedCategoryFactors.inv.app _ ≫
            s.mapDerivedCategory.map (N.mapDerivedCategoryFactors.inv.app Z) := by
    rw [derivedTransition_app, h]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  have h₁ : (derivedTransition θ).app (Q.obj Z) = 0 ↔
      Q.map ((single P' (.up ℤ) i).map (θ.app V)) = 0 := by
    rw [h', Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero]
  exact h₁.trans (singleFunctor P' i).map_eq_zero_iff

end Transitions

section Composites

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {P : Type u₂} [Category.{v₂} P] [Abelian P]
  {R : Type u₃} [Category.{v₃} R] [Abelian R] {R' : Type u₄} [Category.{v₄} R'] [Abelian R']
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} P] [HasDerivedCategory.{w₃} R]
  [HasDerivedCategory.{w₄} R'] {F : A ⥤ R'} {N : A ⥤ P} {T : P ⥤ R'} {U : A ⥤ R} {s : P ⥤ R}
  {r : R ⥤ R'} [F.Additive] [N.Additive] [T.Additive] [U.Additive] [s.Additive] [r.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits N]
  [PreservesFiniteColimits N] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] [PreservesFiniteLimits s]
  [PreservesFiniteColimits s] [PreservesFiniteLimits r] [PreservesFiniteColimits r]

/-- Two factorisations of a transformation to a composite of three exact functors agree on derived
categories, if they agree. -/
theorem derivedTransition_app_comp {α : F ⟶ N ⋙ T} {β : T ⟶ s ⋙ r} {γ : F ⟶ U ⋙ r}
    {δ : U ⟶ N ⋙ s} (h : ∀ V, α.app V ≫ β.app (N.obj V) = γ.app V ≫ r.map (δ.app V))
    (K : DerivedCategory A) :
    (derivedTransition α).app K ≫ (derivedTransition β).app (N.mapDerivedCategory.obj K) =
      (derivedTransition γ).app K ≫ r.mapDerivedCategory.map ((derivedTransition δ).app K) := by
  let lhs : F.mapDerivedCategory ⟶
      N.mapDerivedCategory ⋙ s.mapDerivedCategory ⋙ r.mapDerivedCategory :=
    derivedTransition α ≫ Functor.whiskerLeft _ (derivedTransition β)
  let rhs : F.mapDerivedCategory ⟶
      N.mapDerivedCategory ⋙ s.mapDerivedCategory ⋙ r.mapDerivedCategory :=
    derivedTransition γ ≫ Functor.whiskerRight (derivedTransition δ) _
  suffices lhs = rhs from congr(($this).app K)
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ)) fun Z ↦ ?_
  let a : N.mapDerivedCategory.obj (Q.obj Z) ≅ Q.obj _ := N.mapDerivedCategoryFactors.app Z
  change (derivedTransition α).app (Q.obj Z) ≫
      (derivedTransition β).app (N.mapDerivedCategory.obj (Q.obj Z)) =
        (derivedTransition γ).app (Q.obj Z) ≫
          r.mapDerivedCategory.map ((derivedTransition δ).app (Q.obj Z))
  have h₁ : T.mapDerivedCategory.map (N.mapDerivedCategoryFactors.inv.app Z) ≫
      (derivedTransition β).app (N.mapDerivedCategory.obj (Q.obj Z)) =
        (derivedTransition β).app (Q.obj ((N.mapHomologicalComplex (.up ℤ)).obj Z)) ≫
          r.mapDerivedCategory.map (s.mapDerivedCategory.map
            (N.mapDerivedCategoryFactors.inv.app Z)) :=
    (derivedTransition β).naturality _
  have h₂ : (complexTransition α).app Z ≫
      (complexTransition β).app ((N.mapHomologicalComplex (.up ℤ)).obj Z) =
        (complexTransition γ).app Z ≫
          (r.mapHomologicalComplex (.up ℤ)).map ((complexTransition δ).app Z) := by
    ext i
    exact h (Z.X i)
  have h₃ := r.mapDerivedCategoryFactors.inv.naturality ((complexTransition δ).app Z)
  dsimp only [Functor.comp_map] at h₃
  rw [derivedTransition_app, derivedTransition_app, derivedTransition_app]
  simp only [Category.assoc, Functor.map_comp]
  rw [h₁, derivedTransition_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc]
  rw [h₂, Functor.map_comp, Functor.map_comp r.mapDerivedCategory, Category.assoc, Category.assoc,
    ← reassoc_of% h₃]

end Composites

section Adjunction

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {P : Type u₂} [Category.{v₂} P] [Abelian P]
  {M : A ⥤ P} {G : P ⥤ A} {s : P ⥤ P} [M.Additive] [G.Additive] [s.Additive]
  [PreservesFiniteLimits M] [PreservesFiniteColimits M] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits s] [PreservesFiniteColimits s]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} P] (θ : M ⟶ M ⋙ s) (adj : M ⊣ G)

theorem mapDerived_counit_app (K : CochainComplex P ℤ) :
    adj.mapDerived.counit.app (Q.obj K) =
      M.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app K) ≫
        M.mapDerivedCategoryFactors.hom.app _ ≫ Q.map (adj.mapComplexes.counit.app K) :=
  letI : CatCommSq (M.mapHomologicalComplex (.up ℤ)) Q Q M.mapDerivedCategory :=
    ⟨M.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (.up ℤ)) Q Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  Adjunction.localization_counit_app ..

include adj in
theorem isIso_lift_derived (h : ∀ W, IsIso (biprod.lift (adj.counit.app W) (θ.app (G.obj W))))
    (W : DerivedCategory P) : IsIso (biprod.lift (adj.mapDerived.counit.app W)
      ((derivedTransition θ).app (G.mapDerivedCategory.obj W))) := by
  refine isIso_biprod_lift_app adj.mapDerived.counit
    (Functor.whiskerLeft G.mapDerivedCategory (derivedTransition θ)) (Q.objObjPreimageIso W) ?_
  generalize Q.objPreimage W = K
  let K' := (G.mapHomologicalComplex (.up ℤ)).obj K
  let f := adj.mapComplexes.counit.app K
  let g := (complexTransition θ).app K'
  have h₁ (i : ℤ) : IsIso ((biprod.lift f g).f i) :=
    (isIso_map_biprod_lift_iff (HomologicalComplex.eval P (.up ℤ) i)).2 (h (K.X i))
  have h₂ : IsIso (biprod.lift f g) := HomologicalComplex.Hom.isIso_of_components _
  have h₃ : IsIso (biprod.lift (Q.map f) (Q.map g)) :=
    (isIso_map_biprod_lift_iff Q).1 inferInstance
  let a : G.mapDerivedCategory.obj (Q.obj K) ≅ Q.obj K' := G.mapDerivedCategoryFactors.app K
  let m := M.mapDerivedCategory.mapIso a ≪≫ M.mapDerivedCategoryFactors.app K'
  let l := s.mapDerivedCategoryFactors.symm.app ((M.mapHomologicalComplex (.up ℤ)).obj K') ≪≫
    s.mapDerivedCategory.mapIso m.symm
  have h₄ : adj.mapDerived.counit.app (Q.obj K) = m.hom ≫ Q.map f ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact (mapDerived_counit_app adj K).trans (Category.assoc _ _ _).symm
  have h₅ : (derivedTransition θ).app (G.mapDerivedCategory.obj (Q.obj K)) =
      m.hom ≫ Q.map g ≫ l.hom := by
    rw [← cancel_mono (s.mapDerivedCategory.map (M.mapDerivedCategory.map a.hom))]
    refine ((derivedTransition θ).naturality a.hom).symm.trans ?_
    rw [derivedTransition_app]
    simp [m, l, g, ← Functor.map_comp]
  have := isIso_biprod_lift_comp m.hom (𝟙 _) l.hom h₃
  rw [← h₄, ← h₅] at this
  exact this

section Levels

/-- An exact functor inverts a map of the derived category, if it inverts its cohomology. -/
theorem isIso_mapDerivedCategory_map_iff {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] (F : P ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {X Y : DerivedCategory P} (f : X ⟶ Y) :
    IsIso (F.mapDerivedCategory.map f) ↔ ∀ i, IsIso (F.map ((homologyFunctor P i).map f)) :=
  (DerivedCategory.isIso_iff _ _).trans (forall_congr' fun i ↦
    NatIso.isIso_map_iff (F.mapDerivedHomologyIso i) f)

variable {B : Type*} [Category* B] [Abelian B] (E : ℕ → P ⥤ B) [∀ n, (E n).Additive]
  [∀ n, PreservesFiniteLimits (E n)] [∀ n, PreservesFiniteColimits (E n)]
  (hG : ∀ W, IsIso (biprod.lift (adj.counit.app W) (θ.app (G.obj W))))
  (hE : ∀ {X Y : P} (f : X ⟶ Y), (∀ n, IsIso ((E n).map f)) → IsIso f)
  (hE₀ : ∀ {X Y : P} (f : X ⟶ Y), IsIso ((E 0).map (s.map f)))
  (hE₁ : ∀ {X Y : P} (f : X ⟶ Y) (n), IsIso ((E n).map f) → IsIso ((E (n + 1)).map (s.map f)))

include E hG hE hE₀ hE₁

/-- The splitting. -/
theorem isIso_lift_difference_derived {W : DerivedCategory P} (u : W ⟶ s.mapDerivedCategory.obj W) :
    IsIso (biprod.lift (adj.mapDerived.counit.app W)
      (M.mapDerivedCategory.map (difference (derivedTransition θ) adj.mapDerived u))) := by
  let _ : HasDerivedCategory B := .standard B
  have hs (n : ℕ) {X Y : DerivedCategory P} (f : X ⟶ Y) :
      IsIso ((E n).mapDerivedCategory.map (s.mapDerivedCategory.map f)) ↔
        ∀ i, IsIso ((E n).map (s.map ((homologyFunctor P i).map f))) :=
    (isIso_mapDerivedCategory_map_iff _ _).trans (forall_congr' fun i ↦
      NatIso.isIso_map_iff (Functor.isoWhiskerRight (s.mapDerivedHomologyIso i) (E n)) f)
  refine isIso_lift_difference (derivedTransition θ) adj.mapDerived
    (isIso_lift_derived θ adj hG) (fun n ↦ (E n).mapDerivedCategory) (fun f h ↦ ?_) (fun f ↦ ?_)
      (fun f n h ↦ ?_) u
  · exact (DerivedCategory.isIso_iff _ _).2 fun i ↦ hE _ fun n ↦
      (isIso_mapDerivedCategory_map_iff _ _).1 (h n) i
  · exact (hs 0 f).2 fun i ↦ hE₀ _
  · exact (hs (n + 1) f).2 fun i ↦ hE₁ _ n ((isIso_mapDerivedCategory_map_iff _ _).1 h i)

end Levels

end Adjunction

end Supplements.Towers
