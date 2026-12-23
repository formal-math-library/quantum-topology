import Canon.Lemmas.InfinityCat.Operators.TensorShift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables

/-!
# Functors of two variables and translates

Let a functor of two variables on stable infinity-categories preserve colimits in the second one. It
takes suspension squares in the second variable to suspension squares, naturally in the first one.
So on homotopy categories its values on translates are the translates of the values.

## Main result

* `SatakeTheory.StableHomotopy.nonempty_map₂_shift_iso`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityFoundations SSet.Truncated

noncomputable section

/-- Functors to functors that commute with the translation by one commute with all translations. -/
theorem CategoryTheory.nonempty_obj_shift_iso {𝒞 𝒜 𝒟 : Type*} [Category* 𝒞] [Category* 𝒜]
    [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] {F : 𝒞 ⥤ 𝒜 ⥤ 𝒟}
    (h : ∀ X, Nonempty (F.obj (X⟦(1 : ℤ)⟧) ≅ F.obj X ⋙ shiftFunctor 𝒟 (1 : ℤ))) (X : 𝒞) (n : ℤ) :
    Nonempty (F.obj (X⟦n⟧) ≅ F.obj X ⋙ shiftFunctor 𝒟 n) := by
  have hs (n : ℤ) : Nonempty (F.obj (X⟦n + 1⟧) ≅ F.obj (X⟦n⟧) ⋙ shiftFunctor 𝒟 (1 : ℤ)) :=
    ⟨F.mapIso ((shiftFunctorAdd 𝒞 n 1).app X) ≪≫ (h (X⟦n⟧)).some⟩
  induction n using Int.induction_on with
  | zero => exact ⟨F.mapIso ((shiftFunctorZero 𝒞 ℤ).app X) ≪≫
      Functor.isoWhiskerLeft (F.obj X) (shiftFunctorZero 𝒟 ℤ).symm⟩
  | succ n ih =>
    obtain ⟨i⟩ := ih
    exact ⟨(hs n).some ≪≫ Functor.isoWhiskerRight i _ ≪≫
      Functor.isoWhiskerLeft (F.obj X) (shiftFunctorAdd 𝒟 (n : ℤ) 1).symm⟩
  | pred n ih =>
    obtain ⟨i⟩ := ih
    have h₁ : -(n : ℤ) - 1 + 1 = -n := by abel
    exact ⟨((Functor.whiskeringRight 𝒜 𝒟 𝒟).obj (shiftFunctor 𝒟 (1 : ℤ))).preimageIso
      ((hs _).some.symm ≪≫ eqToIso (by rw [h₁]) ≪≫ i ≪≫ Functor.isoWhiskerLeft (F.obj X)
        (shiftFunctorAdd' 𝒟 _ 1 _ h₁))⟩

namespace SatakeTheory.StableHomotopy

variable {A C D : SSet.{u}} {T : A ⊗ C ⟶ D}
  (hT : ∀ a, PreservesSmallColimits.{w} (lift (SSet.const a) (𝟙 C) ≫ T))

include hT

/-- The values on a suspension square in the second variable are suspension squares. -/
theorem exists_suspensionSquares [Quasicategory C] [Quasicategory D] (_ : ∃ z, IsZeroVertex C z)
    (hz' : ∃ z, IsZeroVertex D z) (S : (suspensionDiagrams C : SSet.{u}) _⦋0⦌) :
    ∃ Z : A ⟶ (suspensionDiagrams D : SSet.{u}), ∀ q, Z ≫ (suspensionDiagrams D).ι ≫ evalAt D q =
      lift (𝟙 _) (SSet.const ((homOfVertex S.1).app _ q)) ≫ T := by
  let B : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ A ⟶ D := lift (snd _ _) (fst _ _ ≫ homOfVertex S.1) ≫ T
  have hsq : ∀ x, homOfVertex ((MonoidalClosed.curry B).app _ x) =
      homOfVertex S.1 ≫ lift (SSet.const x) (𝟙 _) ≫ T := fun x => by
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry]
    simp only [B, ← Category.assoc]
    congr 1
  have hmem : ∀ x, (MonoidalClosed.curry B).app _ x ∈
      (suspensionDiagrams D).obj (op ⦋0⦌) := fun x => by
    have h := mem_suspensionDiagrams_map (F := lift (SSet.const x) (𝟙 _) ≫ T)
      ((preservesSmallColimits_iff _).1 (hT x) _ fun _ => inferInstance)
      (fun _ hy => isZeroVertex_app_of_preservesSmallColimits (hT x) hz' hy) S.2
    rwa [← diagramVertex_homOfVertex_eq S.1, ihom_map_app_diagramVertex, ← hsq,
      diagramVertex_homOfVertex_eq] at h
  have hrange : Subcomplex.range (MonoidalClosed.curry B) ≤ suspensionDiagrams D :=
    range_le_fullSubcomplex (P := {v | IsCoexactTriangle D v ∧
        IsZeroVertex D (squareCorner D v 1 0)}) (MonoidalClosed.curry B) fun x => by
      have h := hmem x
      rwa [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred] at h
  refine ⟨Subcomplex.lift _ hrange, fun q => ?_⟩
  rw [Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry, comp_lift_assoc,
    lift_snd, lift_fst_assoc, const_comp]

omit hT

variable {hA : IsStableCategory A} (hC : IsStableCategory C) {hD : IsStableCategory D}

/-- A corner of the suspension squares. -/
abbrev suspensionCorner (i : Fin 2) :
    hoFunctor.obj (suspensionDiagrams C : SSet.{u}) ⥤ StableHomotopy hC :=
  (hoFunctor.map ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex i i))).toFunctor

/-- The last corner is the translate of the first one. -/
def suspensionCornerIso : suspensionCorner hC 0 ⋙ shiftFunctor _ (1 : ℤ) ≅ suspensionCorner hC 1 :=
  (suspensionShiftIso hC).toIso

variable {hC}

include hT in
/-- **Values on translates** in the second variable are translates of the values, naturally in the
first variable. -/
theorem nonempty_map₂_shift_iso (X : StableHomotopy hC) (n : ℤ) :
    Nonempty ((map₂ hA hC hD T).flip.obj (X⟦n⟧) ≅
      (map₂ hA hC hD T).flip.obj X ⋙ shiftFunctor _ n) := by
  refine nonempty_obj_shift_iso (F := (map₂ hA hC hD T).flip) (fun X => ?_) X n
  have := hC.quasicategory
  have := hD.quasicategory
  have : (suspensionCorner hC 0).IsEquivalence := isEquivalence_hoFunctor_suspensionSource hC
  obtain ⟨S, hS⟩ := HomotopyCategory.mk_surjective ((suspensionCorner hC 0).objPreimage X)
  let i : (suspensionCorner hC 0).obj (hoObj S) ≅ X :=
    eqToIso (congrArg _ hS) ≪≫ (suspensionCorner hC 0).objObjPreimageIso X
  obtain ⟨Z, hZ⟩ := exists_suspensionSquares hT hC.exists_zero hD.exists_zero S
  let F := (map₂ hA hC hD T).flip
  have hF q : F.obj ((suspensionCorner hC q).obj (hoObj S)) =
      (hoFunctor.map Z).toFunctor ⋙ suspensionCorner hD q := by
    refine (map₂_flip_obj T _).trans (congrArg Cat.Hom.toFunctor (Eq.trans ?_
      (hoFunctor.map_comp Z _)))
    rw [hZ]
    exact congrArg (fun c => hoFunctor.map (lift (𝟙 A) (SSet.const c) ≫ T))
      (homOfVertex_app_app (suspensionDiagrams C).ι S _).symm
  exact ⟨F.mapIso ((shiftFunctor _ (1 : ℤ)).mapIso i.symm ≪≫
      (suspensionCornerIso hC).app (hoObj S)) ≪≫ eqToIso (hF _) ≪≫
    Functor.isoWhiskerLeft (hoFunctor.map Z).toFunctor (suspensionCornerIso hD).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (hF _).symm ≪≫ F.mapIso i) (shiftFunctor _ (1 : ℤ))⟩

end SatakeTheory.StableHomotopy

end
