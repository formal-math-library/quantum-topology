import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Derived sections with support in the closed part

Let `E ⊣ L ⊣ R` be the extension by zero, the restriction and the direct image for an open part. The
kernel of `𝟭 ⟶ R L` are the sections with support in the closed part. Its right derived functor
vanishes on objects without extensions by objects that vanish on the open part, and does not change
the objects that vanish on the open part.
-/

open CategoryTheory Limits DerivedCategory Abelian Pretriangulated

noncomputable section

namespace WebsterWilliamson

universe w

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- A complex is zero in the derived category if its cocycles, placed in one degree, have no maps to
it. -/
theorem isZero_Q_obj_of_cycles {N : CochainComplex A ℤ}
    (h : ∀ n, ∀ f : (singleFunctor A n).obj (N.cycles n) ⟶ Q.obj N, f = 0) : IsZero (Q.obj N) := by
  have h₀ (n : ℤ) : IsZero (N.homology n) := by
    let φ := HomologicalComplex.mkHomFromSingle (N.iCycles n) fun i hi ↦ N.iCycles_d n i
    have h₁ : Q.map φ = 0 :=
      (cancel_epi ((singleFunctorIsoCompQ A n).hom.app (N.cycles n))).1
        ((h n _).trans comp_zero.symm)
    have h₂ : HomologicalComplex.homologyMap φ n = 0 := by
      have h₃ := (homologyFunctorFactors A n).hom.naturality φ
      rw [Functor.comp_map, h₁, Functor.map_zero, zero_comp] at h₃
      exact (cancel_epi ((homologyFunctorFactors A n).hom.app _)).1 (h₃.symm.trans comp_zero.symm)
    let e := HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n (N.cycles n)
    have h₃ : e.inv ≫ HomologicalComplex.cyclesMap φ n = 𝟙 _ := by
      rw [← cancel_mono (N.iCycles n), Category.assoc, HomologicalComplex.cyclesMap_i]
      simp [e, φ]
    have h₄ : N.homologyπ n = 0 := by
      rw [← Category.id_comp (N.homologyπ n), ← h₃, Category.assoc,
        ← HomologicalComplex.homologyπ_naturality, h₂, comp_zero, comp_zero]
    exact (IsZero.iff_id_eq_zero _).2
      ((cancel_epi (N.homologyπ n)).1 (by rw [h₄, zero_comp, zero_comp]))
  have h₁ (n : ℤ) : IsZero ((homologyFunctor A n).obj (Q.obj N)) :=
    (h₀ n).of_iso ((homologyFunctorFactors A n).app N)
  have := (isGE_iff _ 1).2 fun n _ ↦ h₁ n
  have := (isLE_iff _ 0).2 fun n _ ↦ h₁ n
  exact TStructure.t.isZero _ 0 1

/-- The same for maps from the cocycles in degree zero to the shifts of the complex. -/
theorem isZero_Q_obj_of_cycles_zero {N : CochainComplex A ℤ}
    (h : ∀ n, ∀ f : (singleFunctor A 0).obj (N.cycles n) ⟶ (Q.obj N)⟦n⟧, f = 0) :
    IsZero (Q.obj N) := by
  refine isZero_Q_obj_of_cycles fun n f ↦ ?_
  let e := ((singleFunctors A).shiftIso n 0 n (add_zero n)).app (N.cycles n)
  have h₁ : f⟦n⟧' = 0 := (cancel_epi e.inv).1 ((h n _).trans comp_zero.symm)
  exact (shiftFunctor _ n).map_injective (h₁.trans (Functor.map_zero _ _ _).symm)

end

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {E R : B ⥤ A}
  {L : A ⥤ B} (adj : E ⊣ L) (adj' : L ⊣ R) [E.Additive] [L.Additive] [R.Additive]

omit [L.Additive] [R.Additive] in
/-- An object that vanishes on the open part is its restriction to the closed part. -/
theorem isIso_cokernel_π_app {X : A} (hX : IsZero (L.obj X)) :
    IsIso ((cokernel.π adj.counit).app X) :=
  CokernelCofork.IsColimit.isIso_π _ (isColimitCokernelApp adj.counit X)
    ((E.map_isZero hX).eq_of_src _ _)

omit [E.Additive] [R.Additive] in
/-- The sections with support in the closed part vanish on the open part. -/
theorem isZero_map_kernel [IsIso adj'.counit] [PreservesFiniteLimits L] (X : A) :
    IsZero (L.obj ((kernel adj'.unit).obj X)) := by
  have := isIso_map_unit_app adj' X
  have : Mono ((kernel.ι adj'.unit).app X) := inferInstance
  refine IsZero.of_mono_eq_zero (L.map ((kernel.ι adj'.unit).app X)) ?_
  rw [← cancel_mono (L.map (adj'.unit.app X)), ← L.map_comp, zero_comp]
  exact (congrArg L.map (kernel_condition_app adj'.unit X)).trans (L.map_zero _ _)

variable [∀ Y, Mono (adj.counit.app Y)] [IsIso adj'.counit] [HasDerivedCategory A]
  [EnoughInjectives A]

include adj in
/-- An object that vanishes on the open part has no maps to the derived sections with support in
the closed part of an object without extensions by it. -/
theorem eq_zero_of_ext [HasExt.{w} A] {X Y : A} (hX : IsZero (L.obj X))
    (hY : ∀ (n : ℕ) (x : Ext X Y n), x = 0) (n : ℤ) (f : (singleFunctor A 0).obj X ⟶ (Plus.ι.obj
      ((kernel adj'.unit).rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj Y)))⟦n⟧) :
    f = 0 := by
  have h (g : (singleFunctor A 0).obj X ⟶ ((singleFunctor A 0).obj Y)⟦n⟧) : g = 0 := by
    obtain ⟨m, rfl⟩ | hn := le_or_gt 0 n |>.imp_left Int.eq_ofNat_of_zero_le
    · exact Ext.homEquiv.symm.injective ((hY m _).trans (hY m _).symm)
    · have := TStructure.t.isGE_shift ((singleFunctor A 0).obj Y) 0 n (-n)
      exact TStructure.t.zero g 0 (-n)
  exact (bijective_comp_support adj adj' (isIso_cokernel_π_app adj hX)
    ((Plus.singleFunctor A 0).obj Y) n).injective ((h _).trans (h _).symm)

include adj in
/-- An object without extensions by objects that vanish on the open part has no derived sections
with support in the closed part. -/
theorem isZero_support_single_of_ext [HasExt.{w} A] {Y : A}
    (hY : ∀ (X : A) (n : ℕ), IsZero (L.obj X) → ∀ x : Ext X Y n, x = 0) :
    IsZero ((kernel adj'.unit).rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj Y)) := by
  let M := (Plus.modelFunctor A).objPreimage ((Plus.singleFunctor A 0).obj Y)
  let K := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj M
  let i : Plus.Qh.obj K ≅ (Plus.singleFunctor A 0).obj Y :=
    (Plus.modelFunctor A).objObjPreimageIso _
  have hK (n : ℤ) : Injective (K.obj.as.X n) := (M.obj.as.X n).property
  let N := ((kernel adj'.unit).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj.as
  have := (kernel adj'.unit).isIso_rightDerivedUnit_of_injective hK
  let e : Plus.Qh.obj ((kernel adj'.unit).mapHomotopyCategoryPlus.obj K) ≅
      (kernel adj'.unit).rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj Y) :=
    asIso ((kernel adj'.unit).rightDerivedFunctorPlusUnit.app K) ≪≫
      (kernel adj'.unit).rightDerivedFunctorPlus.mapIso i
  let e' : Q.obj N ≅ Plus.ι.obj ((kernel adj'.unit).rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor A 0).obj Y)) := (quotientCompQhIso A).symm.app N ≪≫ Plus.ι.mapIso e
  have := adj.rightAdjoint_preservesLimits
  have h : IsZero (Q.obj N) := isZero_Q_obj_of_cycles_zero fun n f ↦ by
    have hX : IsZero (L.obj (N.cycles n)) :=
      .of_mono (L.map (N.iCycles n)) (isZero_map_kernel adj' (K.obj.as.X n))
    exact (cancel_mono (e'.hom⟦n⟧' )).1
      ((eq_zero_of_ext adj adj' hX (fun m ↦ hY _ m hX) n _).trans zero_comp.symm)
  exact (IsZero.iff_id_eq_zero _).2 (Plus.ι.map_injective ((h.of_iso e'.symm).eq_of_src _ _))

include adj in
/-- An object that vanishes on the open part is its derived sections with support in the closed
part. -/
theorem isIso_support_single {M : A} (hM : IsZero (L.obj M)) :
    IsIso ((derivedMap (kernel.ι adj'.unit) ≫ (rightDerivedIdIso A).hom).app
      ((Plus.singleFunctor A 0).obj M)) := by
  obtain ⟨h₁, h₂, h₃⟩ := isLocalisation_directImage adj adj'
  let P := (Plus.singleFunctor A 0).obj M
  let τ := (derivedMap (kernel.ι adj'.unit) ≫ (rightDerivedIdIso A).hom).app P
  let z := shiftFunctorZero (DerivedCategory A) ℤ
  obtain ⟨g, hg⟩ := (bijective_comp_support adj adj' (isIso_cokernel_π_app adj hM) P 0).surjective
    (z.inv.app _)
  obtain ⟨s, hs⟩ := Plus.ι.map_surjective (X := P) (g ≫ z.hom.app _)
  have hs' : s ≫ τ = 𝟙 P := Plus.ι.map_injective <|
    (Plus.ι.map_comp s τ).trans <| (congrArg (· ≫ Plus.ι.map τ) hs).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (g ≫ ·) (z.hom.naturality (Plus.ι.map τ)).symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ z.hom.app _) hg).trans <|
    (z.inv_hom_id_app _).trans (Plus.ι.map_id P).symm
  obtain ⟨δ, hδ⟩ := h₁ P
  let C := (L ⋙ R).rightDerivedFunctorPlus
  have hC : C.map s ≫ C.map τ = 𝟙 (C.obj P) := by rw [← C.map_comp, hs', C.map_id]
  exact (Triangle.isZero₃_iff_isIso₁ _ hδ).1 ((IsZero.iff_id_eq_zero _).2
    (hC.symm.trans ((congrArg (· ≫ C.map τ) ((h₃ P).eq_of_tgt (C.map s) 0)).trans zero_comp)))

include adj adj' in
/-- The maps to an object that vanishes on the open part depend only on the restriction to the
closed part. -/
theorem bijective_single_comp_of_isZero {X X' M : A} {f : X ⟶ X'}
    (hf : IsIso ((cokernel adj.counit).map f)) (hM : IsZero (L.obj M)) (n : ℤ) :
    Function.Bijective fun g : (singleFunctor A 0).obj X' ⟶ ((singleFunctor A 0).obj M)⟦n⟧ ↦
      (singleFunctor A 0).map f ≫ g := by
  have := isIso_support_single adj adj' hM
  let e := (shiftFunctor _ n).mapIso (Plus.ι.mapIso (asIso ((derivedMap (kernel.ι adj'.unit) ≫
    (rightDerivedIdIso A).hom).app ((Plus.singleFunctor A 0).obj M))))
  let e' (Y : A) := e.homToEquiv (Z := (singleFunctor A 0).obj Y)
  exact (Function.Bijective.of_comp_iff _ (e' X').bijective).1
    ((congrArg Function.Bijective (funext fun g ↦ Category.assoc _ _ _)).mp
      ((e' X).bijective.comp (bijective_single_comp adj adj' hf _ n)))

end WebsterWilliamson
