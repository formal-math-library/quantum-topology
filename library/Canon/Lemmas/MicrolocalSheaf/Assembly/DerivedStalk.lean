import Canon.Lemmas.MicrolocalSheaf.Derived.Cut
import Canon.Lemmas.MicrolocalSheaf.Derived.DirectImage
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Basic

/-!
# Stalks, supports and restriction on derived categories of sheaves

On the derived category of sheaves of modules being zero and being an isomorphism are checked on
derived stalks. An object whose stalks vanish outside an open subspace is the extension by zero of
its restriction, so morphisms out of it are those of the restrictions.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology

noncomputable section

namespace CategoryTheory

/-- The identity functor induces the identity functor of the derived category. -/
def Functor.mapDerivedId {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A] :
    (𝟭 A).mapDerivedCategory ≅ 𝟭 (DerivedCategory A) :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      ((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (𝟭 (DerivedCategory A)) :=
    ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (NatIso.ofComponents fun K ↦
        HomologicalComplex.Hom.isoOfComponents fun _ ↦ Iso.refl _) _⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    ((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    ((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) _ _ (Iso.refl _)

end CategoryTheory

namespace DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- A complex is zero in the derived category exactly when it is acyclic. -/
theorem isZero_Q_obj_iff_exactAt (K : CochainComplex A ℤ) :
    IsZero (Q.obj K) ↔ ∀ n, K.ExactAt n := by
  simp only [HomologicalComplex.exactAt_iff_isZero_homology]
  refine ⟨fun h n ↦ ((homologyFunctorFactors A n).app K).isZero_iff.1
    (Functor.map_isZero (homologyFunctor A n) h), fun h ↦ ?_⟩
  have : QuasiIso (0 : K ⟶ K) := ⟨fun n ↦ by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ⟨0, (h n).eq_of_src _ _, (h n).eq_of_src _ _⟩⟩
  have h0 : IsIso (Q.map (0 : K ⟶ K)) := (isIso_Q_map_iff_quasiIso A _).2 this
  have hz : Q.map (0 : K ⟶ K) = 0 := Functor.map_zero _ _ _
  have hq : IsIso (0 : Q.obj K ⟶ Q.obj K) := hz ▸ h0
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : Q.obj K ⟶ Q.obj K), zero_comp]

end DerivedCategory

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

variable (R) in
/-- The derived category of sheaves of modules on a space. -/
abbrev SheafDerived (X : TopCat.{u}) := DerivedCategory (TopCat.Sheaf (ModuleCat.{u} R) X)

variable (R) in
/-- The inverse image on derived categories. -/
abbrev derivedPullback (f : X ⟶ Y) : SheafDerived R Y ⥤ SheafDerived R X :=
  (pullback (ModuleCat.{u} R) f).mapDerivedCategory

variable (R) in
/-- The extension by zero on derived categories. -/
abbrev derivedExtendByZero {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    SheafDerived R X ⥤ SheafDerived R Y :=
  (extendByZero hj).mapDerivedCategory

variable (R) in
/-- The stalk on derived categories. -/
abbrev derivedStalk (x : X) : SheafDerived R X ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (moduleStalk R x).mapDerivedCategory

/-- The stalk at `x` of a derived inverse image is the stalk at `f x`. -/
def derivedPullbackStalkIso (f : X ⟶ Y) (x : X) :
    derivedPullback R f ⋙ derivedStalk R x ≅ derivedStalk R (f x) :=
  (Functor.mapDerivedComp (pullback (ModuleCat.{u} R) f) (moduleStalk R x)).symm ≪≫
    NatIso.mapDerived (pullbackStalkIso f x)

/-- Derived inverse image along a composite. -/
def derivedPullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    derivedPullback R g ⋙ derivedPullback R f ≅ derivedPullback R (f ≫ g) :=
  (Functor.mapDerivedComp _ _).symm ≪≫ NatIso.mapDerived (pullbackCompIso R f g)

/-- Derived inverse images along the two sides of a commutative square agree. -/
def derivedPullbackSquareIso {W : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ W} {g' : W ⟶ Z}
    (h : f ≫ g = f' ≫ g') :
    derivedPullback R g ⋙ derivedPullback R f ≅ derivedPullback R g' ⋙ derivedPullback R f' :=
  derivedPullbackCompIso f g ≪≫
    NatIso.mapDerived (eqToIso (congrArg (pullback (ModuleCat.{u} R)) h)) ≪≫
      (derivedPullbackCompIso f' g').symm

/-- An object of the derived category of sheaves is zero when its stalks are. -/
theorem isZero_iff_derivedStalk (F : SheafDerived R X) :
    IsZero F ↔ ∀ x, IsZero ((derivedStalk R x).obj F) := by
  refine ⟨fun h x ↦ Functor.map_isZero _ h, fun h ↦ ?_⟩
  let K := DerivedCategory.Q.objPreimage F
  let e : DerivedCategory.Q.obj K ≅ F := DerivedCategory.Q.objObjPreimageIso F
  refine IsZero.of_iso ((DerivedCategory.isZero_Q_obj_iff_exactAt K).2 fun n ↦ ?_) e.symm
  rw [HomologicalComplex.exactAt_iff, exact_iff_stalkFunctor_map_exact]
  intro x
  have hx : IsZero (DerivedCategory.Q.obj
      (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
    (h x).of_iso (((moduleStalk R x).mapDerivedCategoryFactors.app K).symm ≪≫
      (derivedStalk R x).mapIso e)
  exact (DerivedCategory.isZero_Q_obj_iff_exactAt _).1 hx n

/-- A morphism in the derived category of sheaves is invertible when it is so on stalks. -/
theorem isIso_iff_derivedStalk {F G : SheafDerived R X} (f : F ⟶ G) :
    IsIso f ↔ ∀ x, IsIso ((derivedStalk R x).map f) := by
  refine ⟨fun _ x ↦ inferInstance, fun h ↦ ?_⟩
  obtain ⟨C, g, δ, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  refine (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1
    ((isZero_iff_derivedStalk C).2 fun x ↦ ?_)
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    ((derivedStalk R x).map_distinguished _ hT)).2 (h x)

/-- The derived stalks of `F` vanish outside `S`. -/
def HasStalksIn (S : Set X) (F : SheafDerived R X) : Prop :=
  ∀ x, x ∉ S → IsZero ((derivedStalk R x).obj F)

/-- An inverse image has stalks in the preimage. -/
theorem HasStalksIn.derivedPullback {S : Set Y} {F : SheafDerived R Y} (h : HasStalksIn S F)
    (f : X ⟶ Y) : HasStalksIn (f ⁻¹' S) ((derivedPullback R f).obj F) :=
  fun x hx ↦ (h (f x) hx).of_iso ((derivedPullbackStalkIso f x).app F)

/-- An object with stalks in a smaller set has them in a larger one. -/
theorem HasStalksIn.mono {S T : Set X} {F : SheafDerived R X} (h : HasStalksIn S F)
    (hST : S ⊆ T) : HasStalksIn T F :=
  fun x hx ↦ h x fun hS ↦ hx (hST hS)

section Restriction

variable {j : X ⟶ Y} (hj : IsOpenEmbedding j)
include hj

/-- An extension by zero has stalks in the open subspace. -/
theorem hasStalksIn_derivedExtendByZero (F : SheafDerived R X) :
    HasStalksIn (Set.range j) ((derivedExtendByZero R hj).obj F) := by
  intro y hy
  let K := DerivedCategory.Q.objPreimage F
  let e : DerivedCategory.Q.obj K ≅ F := DerivedCategory.Q.objObjPreimageIso F
  have hz : IsZero (DerivedCategory.Q.obj
      (((extendByZero hj ⋙ moduleStalk R y).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
    (DerivedCategory.isZero_Q_obj_iff_exactAt _).2 fun n ↦
      HomologicalComplex.ExactAt.of_isZero (isZero_extendByZero_stalk hj hy (K.X n))
  refine hz.of_iso ?_
  exact (derivedStalk R y).mapIso ((derivedExtendByZero R hj).mapIso e.symm) ≪≫
    ((Functor.mapDerivedComp (extendByZero hj) (moduleStalk R y)).symm.app _) ≪≫
    (extendByZero hj ⋙ moduleStalk R y).mapDerivedCategoryFactors.app K

variable (R) in
/-- Extension by zero is left adjoint to inverse image on derived categories. -/
abbrev derivedExtendAdjunction : derivedExtendByZero R hj ⊣ derivedPullback R j :=
  (extendByZeroAdjunction hj).mapDerived

omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- The unit of extension by zero and inverse image on derived categories is invertible. -/
theorem isIso_derivedExtendUnit : IsIso (derivedExtendAdjunction R hj).unit :=
  (derivedExtendAdjunction R hj).isIso_unit_of_iso
    ((Functor.mapDerivedComp _ _).symm ≪≫
      haveI := isIso_extendByZeroUnit (R := R) hj
      NatIso.mapDerived (asIso (extendByZeroAdjunction (R := R) hj).unit).symm ≪≫
        Functor.mapDerivedId)

omit hj in
/-- A morphism is invertible after restriction exactly when it is so on the stalks there. -/
theorem isIso_derivedPullback_map_iff {F G : SheafDerived R Y} (f : F ⟶ G) :
    IsIso ((derivedPullback R j).map f) ↔ ∀ x, IsIso ((derivedStalk R (j x)).map f) := by
  rw [isIso_iff_derivedStalk]
  exact forall_congr' fun x ↦ NatIso.isIso_map_iff (derivedPullbackStalkIso j x) f

/-- The counit of extension by zero is invertible on objects with stalks in the subspace. -/
theorem isIso_derivedExtendCounit {F : SheafDerived R Y} (h : HasStalksIn (Set.range j) F) :
    IsIso ((derivedExtendAdjunction R hj).counit.app F) := by
  rw [isIso_iff_derivedStalk]
  intro y
  by_cases hy : y ∈ Set.range j
  · obtain ⟨x, rfl⟩ := hy
    refine (isIso_derivedPullback_map_iff _).1 ?_ x
    have := isIso_derivedExtendUnit (R := R) hj
    have : IsIso ((derivedExtendAdjunction R hj).unit.app _ ≫
        (derivedPullback R j).map ((derivedExtendAdjunction R hj).counit.app F)) := by
      rw [(derivedExtendAdjunction R hj).right_triangle_components]; exact IsIso.id _
    exact IsIso.of_isIso_comp_left ((derivedExtendAdjunction R hj).unit.app _) _
  · exact ⟨0, (hasStalksIn_derivedExtendByZero hj _ y hy).eq_of_src _ _,
      (h y hy).eq_of_src _ _⟩

/-- Morphisms out of an object with stalks in an open subspace are those of the restrictions. -/
theorem derivedPullback_map_bijective {E G : SheafDerived R Y} (h : HasStalksIn (Set.range j) E) :
    Function.Bijective ((derivedPullback R j).map : (E ⟶ G) → _) := by
  have := isIso_derivedExtendCounit hj h
  let adj := derivedExtendAdjunction R hj
  have e : ((derivedPullback R j).map : (E ⟶ G) → _) =
      adj.homEquiv _ G ∘ (fun f ↦ adj.counit.app E ≫ f) := by
    funext f
    simp [Adjunction.homEquiv_unit]
  rw [e]
  exact (adj.homEquiv _ G).bijective.comp
    ((asIso (adj.counit.app E)).homFromEquiv.symm.bijective)

/-- Composing with a map that is invertible on the stalks of the subspace is bijective on
morphisms out of objects with stalks there. -/
theorem comp_bijective_of_hasStalksIn {E G H : SheafDerived R Y}
    (h : HasStalksIn (Set.range j) E) (f : G ⟶ H)
    (hf : ∀ x, IsIso ((derivedStalk R (j x)).map f)) :
    Function.Bijective (fun φ : E ⟶ G ↦ φ ≫ f) := by
  have := (isIso_derivedPullback_map_iff f).2 hf
  refine (derivedPullback_map_bijective (G := H) hj h).of_comp_iff' _ |>.1 ?_
  have e : (derivedPullback R j).map ∘ (fun φ : E ⟶ G ↦ φ ≫ f) =
      (fun ψ ↦ ψ ≫ (derivedPullback R j).map f) ∘ (derivedPullback R j).map := by
    funext φ
    simp
  rw [e]
  exact ((asIso ((derivedPullback R j).map f)).homToEquiv.bijective).comp
    (derivedPullback_map_bijective hj h)

/-- Every object on an open subspace is the restriction of one with stalks there. -/
theorem exists_hasStalksIn_extension (F : SheafDerived R X) :
    ∃ E : SheafDerived R Y, HasStalksIn (Set.range j) E ∧
      Nonempty ((derivedPullback R j).obj E ≅ F) :=
  have := isIso_derivedExtendUnit (R := R) hj
  ⟨_, hasStalksIn_derivedExtendByZero hj F,
    ⟨(asIso ((derivedExtendAdjunction R hj).unit.app F)).symm⟩⟩

end Restriction

end TopCat.Sheaf.Microlocal
