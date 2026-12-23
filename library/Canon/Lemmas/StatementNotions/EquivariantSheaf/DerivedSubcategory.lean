/-
The derived category of an abelian subcategory.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# The derived category of an abelian subcategory

Let `Q` be an abelian subcategory of `A` closed under kernels, cokernels and finite products.
Suppose that complexes map by quasi-isomorphisms to complexes `T K`, which have terms in `Q` if `K`
does, and that `C K ⟶ T K` is natural with all terms of `C K` in `Q` and a quasi-isomorphism if the
cohomology of `K` is in `Q`.  Then the derived category of `Q` is the part of that of `A` with
cohomology in `Q`.

## Main definitions and results

* `StatementNotions.EquivariantSheaf.hasHomologyIn`
* `StatementNotions.EquivariantSheaf.derivedInclusion`
* `StatementNotions.EquivariantSheaf.isEquivalence_derivedInclusion`
-/

open CategoryTheory Limits CochainComplex

universe w w' v u

noncomputable section

namespace StatementNotions.EquivariantSheaf

variable {A : Type u} [Category.{v} A] [Abelian A] (Q : ObjectProperty A)

section Lift

variable {Z : Type*} [Category* Z] (F : Z ⥤ CochainComplex A ℤ) (h : ∀ z p, Q ((F.obj z).X p))

/-- Complexes with terms in the subcategory, as complexes of the subcategory. -/
def liftComplexes : Z ⥤ CochainComplex Q.FullSubcategory ℤ where
  obj z :=
    { X := fun p => ⟨(F.obj z).X p, h z p⟩
      d := fun p q => Q.homMk ((F.obj z).d p q)
      shape := fun p q hpq => Q.hom_ext ((F.obj z).shape p q hpq)
      d_comp_d' := fun p q r _ _ => Q.hom_ext ((F.obj z).d_comp_d p q r) }
  map f :=
    { f := fun p => Q.homMk ((F.map f).f p)
      comm' := fun p q _ => Q.hom_ext ((F.map f).comm p q) }
  map_id z := HomologicalComplex.hom_ext _ _ fun p => Q.hom_ext <|
    congrArg (fun g => HomologicalComplex.Hom.f g p) (F.map_id z)
  map_comp f g := HomologicalComplex.hom_ext _ _ fun p => Q.hom_ext <|
    congrArg (fun g => HomologicalComplex.Hom.f g p) (F.map_comp f g)

/-- They are the complexes one began with. -/
def liftComplexesIso : liftComplexes Q F h ⋙ Q.ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅ F :=
  NatIso.ofComponents
    (fun _ => HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
      fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)
    fun _ => HomologicalComplex.hom_ext _ _ fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm

/-- Transformations of functors to complexes lift. -/
def liftComplexesMap {F' : Z ⥤ CochainComplex A ℤ} (h' : ∀ z p, Q ((F'.obj z).X p)) (τ : F ⟶ F') :
    liftComplexes Q F h ⟶ liftComplexes Q F' h' where
  app z :=
    { f := fun p => Q.homMk ((τ.app z).f p)
      comm' := fun p q _ => Q.hom_ext ((τ.app z).comm p q) }
  naturality _ _ f := HomologicalComplex.hom_ext _ _ fun p => Q.hom_ext <|
    congrArg (fun g => HomologicalComplex.Hom.f g p) (τ.naturality f)

end Lift

variable [Q.ContainsZero] [Q.IsClosedUnderKernels] [Q.IsClosedUnderCokernels]
  [Q.IsClosedUnderFiniteProducts]

instance preservesFiniteLimits_ι : PreservesFiniteLimits Q.ι :=
  have (X Y : Q.FullSubcategory) (f : X ⟶ Y) := Q.preservesKernels_ι f
  Q.ι.preservesFiniteLimits_of_preservesKernels

instance preservesFiniteColimits_ι : PreservesFiniteColimits Q.ι :=
  have (X Y : Q.FullSubcategory) (f : X ⟶ Y) := Q.preservesCokernels_ι f
  Q.ι.preservesFiniteColimits_of_preservesCokernels

/-- A map of complexes of the subcategory is a quasi-isomorphism if it is one in the category. -/
theorem quasiIso_of_map_ι {K L : CochainComplex Q.FullSubcategory ℤ} (f : K ⟶ L)
    (hf : QuasiIso ((Q.ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) : QuasiIso f :=
  (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f Q.ι).1 hf

variable [HasDerivedCategory.{w} A]

omit [Q.ContainsZero] [Q.IsClosedUnderKernels] [Q.IsClosedUnderCokernels]
  [Q.IsClosedUnderFiniteProducts] in
/-- The objects of the derived category with cohomology in `Q`. -/
def hasHomologyIn : ObjectProperty (DerivedCategory A) := fun X =>
  ∀ n, Q ((DerivedCategory.homologyFunctor A n).obj X)

omit [Q.ContainsZero] [Q.IsClosedUnderKernels] [Q.IsClosedUnderCokernels]
  [Q.IsClosedUnderFiniteProducts] in
theorem hasHomologyIn_Q_iff [Q.IsClosedUnderIsomorphisms] (K : CochainComplex A ℤ) :
    hasHomologyIn Q (DerivedCategory.Q.obj K) ↔ ∀ n, Q (K.homology n) :=
  forall_congr' fun n => Q.prop_iff_of_iso ((DerivedCategory.homologyFunctorFactors A n).app K)

instance [Q.IsClosedUnderIsomorphisms] : (hasHomologyIn Q).IsClosedUnderIsomorphisms where
  of_iso e h n := Q.prop_of_iso ((DerivedCategory.homologyFunctor A n).mapIso e) (h n)

variable [HasDerivedCategory.{w'} Q.FullSubcategory] [Q.IsClosedUnderIsomorphisms]

theorem hasHomologyIn_map (X : DerivedCategory Q.FullSubcategory) :
    hasHomologyIn Q (Q.ι.mapDerivedCategory.obj X) := by
  let K := DerivedCategory.Q.objPreimage X
  refine (hasHomologyIn Q).prop_of_iso
    ((Q.ι.mapDerivedCategoryFactors.app K).symm ≪≫
      Q.ι.mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso X)) ?_
  refine (hasHomologyIn_Q_iff Q _).2 fun n => ?_
  exact Q.prop_of_iso ((K.sc n).mapHomologyIso Q.ι).symm (K.homology n).property

/-- **The derived category of the subcategory maps to the objects with cohomology in it.** -/
def derivedInclusion : DerivedCategory Q.FullSubcategory ⥤ (hasHomologyIn Q).FullSubcategory :=
  (hasHomologyIn Q).lift Q.ι.mapDerivedCategory (hasHomologyIn_map Q)

variable {C T : CochainComplex A ℤ ⥤ CochainComplex A ℤ} [MapsQuasiIsos C]
  (hC : ∀ K p, Q ((C.obj K).X p))
  (hT : ∀ K : CochainComplex A ℤ, (∀ p, Q (K.X p)) → ∀ p, Q ((T.obj K).X p))
  (a : 𝟭 _ ⟶ T) (ha : ∀ K, QuasiIso (a.app K)) (γ : C ⟶ T)
  (hγ : ∀ K, (∀ n, Q (K.homology n)) → QuasiIso (γ.app K))

instance : MapsQuasiIsos (liftComplexes Q C hC) where
  quasiIso_map {K L} f _ := by
    have : QuasiIso (C.map f) := MapsQuasiIsos.quasiIso_map f
    exact quasiIso_of_map_ι Q _ this

/-- The functor back to the derived category of the subcategory. -/
abbrev coherator : DerivedCategory A ⥤ DerivedCategory Q.FullSubcategory :=
  descend (liftComplexes Q C hC)

/-- It is induced by `C`. -/
def coheratorFactors : DerivedCategory.Q ⋙ coherator Q hC ⋙ Q.ι.mapDerivedCategory ≅
    C ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (descendFactors _) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ Q.ι.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (liftComplexesIso Q C hC) DerivedCategory.Q

include ha in
theorem isIso_whiskerRight_a : IsIso (Functor.whiskerRight a DerivedCategory.Q) :=
  have (K : CochainComplex A ℤ) : IsIso ((Functor.whiskerRight a DerivedCategory.Q).app K) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (ha K)
  NatIso.isIso_of_isIso_app _

/-- The map back to an object. -/
def coheratorCounit : coherator Q hC ⋙ Q.ι.mapDerivedCategory ⟶ 𝟭 (DerivedCategory A) :=
  have := isIso_whiskerRight_a a ha
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (C ⋙ DerivedCategory.Q) (coherator Q hC ⋙ Q.ι.mapDerivedCategory) := ⟨coheratorFactors Q hC⟩
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (𝟭 _ ⋙ DerivedCategory.Q) (𝟭 (DerivedCategory A)) := ⟨Iso.refl _⟩
  Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (C ⋙ DerivedCategory.Q) (𝟭 _ ⋙ DerivedCategory.Q) _ _
    (Functor.whiskerRight γ DerivedCategory.Q ≫ inv (Functor.whiskerRight a DerivedCategory.Q))

include hγ in
theorem isIso_coheratorCounit_app (X : DerivedCategory A) (hX : hasHomologyIn Q X) :
    IsIso ((coheratorCounit Q hC a ha γ).app X) := by
  let K := DerivedCategory.Q.objPreimage X
  refine (NatTrans.isIso_app_iff_of_iso (coheratorCounit Q hC a ha γ)
    (DerivedCategory.Q.objObjPreimageIso X)).1 ?_
  have h : ∀ n, Q (K.homology n) := (hasHomologyIn_Q_iff Q K).1
    ((hasHomologyIn Q).prop_of_iso (DerivedCategory.Q.objObjPreimageIso X).symm hX)
  have : IsIso ((Functor.whiskerRight γ DerivedCategory.Q).app K) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (hγ K h)
  rw [coheratorCounit, Localization.liftNatTrans_app]
  have := isIso_whiskerRight_a a ha
  have : IsIso ((Functor.whiskerRight γ DerivedCategory.Q ≫
      inv (Functor.whiskerRight a DerivedCategory.Q)).app K) := by
    rw [NatTrans.comp_app]
    infer_instance
  infer_instance

/-- The complexes of the subcategory as complexes of the category. -/
abbrev complexInclusion :
    CochainComplex Q.FullSubcategory ℤ ⥤ CochainComplex A ℤ :=
  Q.ι.mapHomologicalComplex (ComplexShape.up ℤ)

include hT a ha γ hγ in
/-- **On the derived category of the subcategory the functors are inverse.** -/
theorem nonempty_unit :
    Nonempty (Q.ι.mapDerivedCategory ⋙ coherator Q hC ≅ 𝟭 (DerivedCategory Q.FullSubcategory)) := by
  let I := complexInclusion Q
  have hI (K : CochainComplex Q.FullSubcategory ℤ) (p : ℤ) : Q ((I.obj K).X p) :=
    (K.X p).property
  let T' := liftComplexes Q (I ⋙ T) fun K => hT (I.obj K) (hI K)
  let θ : I ⋙ liftComplexes Q C hC ⟶ T' :=
    liftComplexesMap Q (I ⋙ C) (fun K => hC (I.obj K)) _ (Functor.whiskerLeft I γ)
  let b : 𝟭 _ ⟶ T' := liftComplexesMap Q I hI _ (Functor.whiskerLeft I a)
  have hθ (K : CochainComplex Q.FullSubcategory ℤ) :
      IsIso ((Functor.whiskerRight θ DerivedCategory.Q).app K) := by
    refine (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_of_map_ι Q _ ?_)
    exact hγ (I.obj K) fun n =>
      Q.prop_of_iso ((K.sc n).mapHomologyIso Q.ι).symm (K.homology n).property
  have hb (K : CochainComplex Q.FullSubcategory ℤ) :
      IsIso ((Functor.whiskerRight b DerivedCategory.Q).app K) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_of_map_ι Q _ (ha (I.obj K)))
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight θ DerivedCategory.Q)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight b DerivedCategory.Q)
  let : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso Q.FullSubcategory (ComplexShape.up ℤ))
      ((I ⋙ liftComplexes Q C hC) ⋙ DerivedCategory.Q)
      (Q.ι.mapDerivedCategory ⋙ coherator Q hC) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Q.ι.mapDerivedCategoryFactors _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (descendFactors _) ≪≫ (Functor.associator _ _ _).symm⟩
  let : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso Q.FullSubcategory (ComplexShape.up ℤ))
      (𝟭 _ ⋙ DerivedCategory.Q) (𝟭 (DerivedCategory Q.FullSubcategory)) := ⟨Iso.refl _⟩
  exact ⟨Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso Q.FullSubcategory (ComplexShape.up ℤ))
    ((I ⋙ liftComplexes Q C hC) ⋙ DerivedCategory.Q) (𝟭 _ ⋙ DerivedCategory.Q) _ _
    (asIso (Functor.whiskerRight θ DerivedCategory.Q) ≪≫
      (asIso (Functor.whiskerRight b DerivedCategory.Q)).symm)⟩

include hC hT a ha γ hγ in
/-- **The derived category of the subcategory is the part of the derived category with cohomology
in it.** -/
theorem isEquivalence_derivedInclusion : (derivedInclusion Q).IsEquivalence := by
  obtain ⟨η⟩ := nonempty_unit Q hC hT a ha γ hγ
  let ε (X : (hasHomologyIn Q).FullSubcategory) :=
    @asIso _ _ _ _ _ (isIso_coheratorCounit_app Q hC a ha γ hγ X.obj X.property)
  let ε' : ((hasHomologyIn Q).ι ⋙ coherator Q hC) ⋙ derivedInclusion Q ≅ 𝟭 _ :=
    NatIso.ofComponents (fun X => (hasHomologyIn Q).isoMk (ε X)) fun {X Y} f =>
      (hasHomologyIn Q).hom_ext ((coheratorCounit Q hC a ha γ).naturality f.hom)
  exact (CategoryTheory.Equivalence.mk (derivedInclusion Q) ((hasHomologyIn Q).ι ⋙ coherator Q hC)
    η.symm ε').isEquivalence_functor

end StatementNotions.EquivariantSheaf

end
