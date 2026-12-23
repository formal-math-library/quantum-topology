import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables

/-!
# Shifts in functors of two variables

Let a map out of the product of two stable infinity-categories preserve small colimits in one
variable.  The functor of two variables on homotopy categories takes shifts of this variable to
shifts, and this is natural in the other variable: a suspension square in the one variable gives a
family of suspension squares.

See more: Lurie, *Higher algebra*, 1.1.2.

## Main results

* `SatakeTheory.StableHomotopy.map₂_whiskerRight`: a functor before the first variable.
* `SatakeTheory.StableHomotopy.nonempty_map₂_flip_shift_iso`: shifts of the second variable.
* `SatakeTheory.StableHomotopy.nonempty_map₂_shift_fst`: shifts of the first variable.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  InfinityFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.StableHomotopy

variable {A C D : SSet.{u}} {hA : IsStableCategory A} {hC : IsStableCategory C}
  {hD : IsStableCategory D} {T : A ⊗ C ⟶ D}

variable (T) in
/-- A functor before the first variable. -/
theorem map₂_whiskerRight {E : SSet.{u}} {hE : IsStableCategory E} (g : E ⟶ A) :
    map₂ hE hC hD (g ▷ C ≫ T) = map hE hA g ⋙ map₂ hA hC hD T := by
  have h : mapHomotopyCategory ((truncation 2).map (g ▷ C ≫ T)) =
      mapHomotopyCategory ((truncation 2).map (g ⊗ₘ 𝟙 C)) ⋙
        mapHomotopyCategory ((truncation 2).map T) := by
    rw [tensorHom_id]
    exact congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (g ▷ C) T)
  have h' : mapHomotopyCategory ((truncation 2).map (𝟙 C)) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id C)
  have e : hoPair E C ⋙ mapHomotopyCategory ((truncation 2).map (g ▷ C ≫ T)) =
      ((mapHomotopyCategory ((truncation 2).map g)).prod (𝟭 _) ⋙ hoPair A C) ⋙
        mapHomotopyCategory ((truncation 2).map T) := by
    rw [h, ← Functor.assoc, ← prod_comp_hoPair, h']
  exact congrArg Functor.curry.obj e

/-- **Families of suspension squares**: a suspension square in the second variable. -/
theorem exists_suspensionMap [UnivLE.{w, u}] [Quasicategory C] [Quasicategory D]
    (hT : ∀ a : A _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (SSet.const a) (𝟙 C) ≫ T))
    (hD : ∃ z, IsZeroVertex D z) (Y : (suspensionDiagrams C : SSet.{u}) _⦋0⦌) :
    ∃ G : A ⟶ suspensionDiagrams D,
      G ≫ suspensionSource D = lift (𝟙 A) (SSet.const ((suspensionSource C).app _ Y)) ≫ T ∧
      G ≫ suspensionTarget D = lift (𝟙 A) (SSet.const ((suspensionTarget C).app _ Y)) ≫ T := by
  let K : SSet.{u} := Δ[1] ⊗ Δ[1]
  let z : K ⟶ C := homOfVertex Y.1
  let G₀ : A ⟶ (ihom K).obj D := MonoidalClosed.curry (lift (snd K A) (fst K A ≫ z) ≫ T)
  have hG₀ (a : A _⦋0⦌) : G₀.app _ a =
      ((ihom K).map (lift (SSet.const a) (𝟙 C) ≫ T)).app _ Y.1 := by
    have h : homOfVertex (G₀.app _ a) = z ≫ lift (SSet.const a) (𝟙 C) ≫ T := by
      rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry, comp_lift_assoc, comp_lift_assoc,
        lift_snd, lift_fst_assoc, comp_const, Category.comp_id, Category.id_comp]
    rw [← diagramVertex_homOfVertex_eq (G₀.app _ a), h, ← ihom_map_app_diagramVertex,
      diagramVertex_homOfVertex_eq]
  have he (k : K _⦋0⦌) :
      G₀ ≫ evalAt D k = lift (𝟙 A) (SSet.const ((evalAt C k).app _ Y.1)) ≫ T := by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, evalAt_app_eq_homOfVertex_app, comp_lift_assoc,
      lift_snd, lift_fst_assoc, SSet.const_comp]
  refine ⟨Subcomplex.lift G₀ ?_, ?_, ?_⟩
  · rintro n _ ⟨σ, rfl⟩ f
    have h := mem_suspensionDiagrams_map (F := lift (SSet.const (A.map f.op σ)) (𝟙 C) ≫ T)
      ((preservesSmallColimits_iff _).1 (hT _) _ fun _ => inferInstance)
      (fun _ hx => isZeroVertex_app_of_preservesSmallColimits (hT _) hD hx) Y.2
    rw [← hG₀, suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred] at h
    rw [NatTrans.naturality_apply] at h
    exact h
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalAt D _)
      (Subcomplex.lift_ι _ _)).trans (he _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalAt D _)
      (Subcomplex.lift_ι _ _)).trans (he _))

/-- Suspension of the second variable. -/
theorem nonempty_map₂_flip_shift_one_iso [UnivLE.{w, u}]
    (hT : ∀ a : A _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (SSet.const a) (𝟙 C) ≫ T))
    (y : StableHomotopy hC) : Nonempty ((map₂ hA hC hD T).flip.obj (y⟦(1 : ℤ)⟧) ≅
      (map₂ hA hC hD T).flip.obj y ⋙ shiftFunctor (StableHomotopy hD) (1 : ℤ)) := by
  have := hC.quasicategory
  have := hD.quasicategory
  let F := (map₂ hA hC hD T).flip
  let S : hoFunctor.obj (suspensionDiagrams C : SSet.{u}) ⥤ StableHomotopy hC :=
    (hoFunctor.map (suspensionSource C)).toFunctor
  have : S.IsEquivalence := isEquivalence_hoFunctor_suspensionSource hC
  obtain ⟨Z, ⟨i⟩⟩ : ∃ Z, Nonempty (S.obj Z ≅ y) := ⟨_, ⟨S.objObjPreimageIso y⟩⟩
  obtain ⟨Y, rfl⟩ := HomotopyCategory.mk_surjective Z
  obtain ⟨G, hG, hG'⟩ := exists_suspensionMap hT hD.exists_zero Y
  let g := (hoFunctor.map G).toFunctor
  have e : F.obj (hoObj ((suspensionSource C).app _ Y)) =
      g ⋙ (hoFunctor.map (suspensionSource D)).toFunctor :=
    (map₂_flip_obj T _).trans ((congrArg (map hA hD) hG.symm).trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  have e' : F.obj (hoObj ((suspensionTarget C).app _ Y)) =
      g ⋙ (hoFunctor.map (suspensionTarget D)).toFunctor :=
    (map₂_flip_obj T _).trans ((congrArg (map hA hD) hG'.symm).trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  exact ⟨F.mapIso ((shiftFunctor _ (1 : ℤ)).mapIso i.symm ≪≫ (suspensionShiftIso hC).app _) ≪≫
    eqToIso e' ≪≫ Functor.isoWhiskerLeft g (suspensionShiftIso hD).symm ≪≫
      Functor.isoWhiskerRight (eqToIso e.symm ≪≫ F.mapIso i)
        (shiftFunctor (StableHomotopy hD) (1 : ℤ))⟩

/-- **Shifts of the second variable** give shifts, naturally in the first variable. -/
theorem nonempty_map₂_flip_shift_iso [UnivLE.{w, u}]
    (hT : ∀ a : A _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (SSet.const a) (𝟙 C) ≫ T))
    (y : StableHomotopy hC) (n : ℤ) : Nonempty ((map₂ hA hC hD T).flip.obj (y⟦n⟧) ≅
      (map₂ hA hC hD T).flip.obj y ⋙ shiftFunctor (StableHomotopy hD) n) := by
  let F := (map₂ hA hC hD T).flip
  have h₁ := nonempty_map₂_flip_shift_one_iso (hA := hA) (hC := hC) (hD := hD) hT
  induction n with
  | zero => exact ⟨F.mapIso ((shiftFunctorZero _ ℤ).app y) ≪≫ (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ).symm⟩
  | succ n h =>
    obtain ⟨i⟩ := h
    obtain ⟨j⟩ := h₁ (y⟦(n : ℤ)⟧)
    exact ⟨F.mapIso ((shiftFunctorAdd _ (n : ℤ) 1).app y) ≪≫ j ≪≫ Functor.isoWhiskerRight i _ ≪≫
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (shiftFunctorAdd _ (n : ℤ) 1).symm⟩
  | pred n h =>
    obtain ⟨i⟩ := h
    obtain ⟨j⟩ := h₁ (y⟦-(n : ℤ) - 1⟧)
    have a (E : SSet.{u}) (hE : IsStableCategory E) : shiftFunctor (StableHomotopy hE) (-(n : ℤ)) ≅
        shiftFunctor _ (-(n : ℤ) - 1) ⋙ shiftFunctor _ (1 : ℤ) :=
      shiftFunctorAdd' _ _ _ _ (sub_add_cancel _ _)
    exact ⟨Functor.fullyFaithfulCancelRight (shiftFunctor (StableHomotopy hD) (1 : ℤ))
      (j.symm ≪≫ F.mapIso ((a C hC).symm.app y) ≪≫ i ≪≫ Functor.isoWhiskerLeft _ (a D hD) ≪≫
        (Functor.associator _ _ _).symm)⟩

/-- **Shifts of the first variable** give shifts, naturally in the second variable. -/
theorem nonempty_map₂_shift_fst [UnivLE.{w, u}]
    (hT : ∀ c : C _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 A) (SSet.const c) ≫ T))
    (x : StableHomotopy hA) (n : ℤ) : Nonempty ((map₂ hA hC hD T).obj (x⟦n⟧) ≅
      (map₂ hA hC hD T).obj x ⋙ shiftFunctor (StableHomotopy hD) n) := by
  have e (x : StableHomotopy hA) :
      (map₂ hC hA hD ((β_ C A).hom ≫ T)).flip.obj x = (map₂ hA hC hD T).obj x := by
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective x
    exact (map₂_flip_obj _ a).trans ((congrArg (map hC hD) (lift_braiding_hom_assoc _ _ _)).trans
      (map₂_obj T a).symm)
  obtain ⟨i⟩ := nonempty_map₂_flip_shift_iso (hA := hC) (hC := hA) (hD := hD)
    (T := (β_ C A).hom ≫ T) (fun c => by rw [lift_braiding_hom_assoc]; exact hT c) x n
  exact ⟨eqToIso (e _).symm ≪≫ i ≪≫ Functor.isoWhiskerRight (eqToIso (e x)) _⟩

end SatakeTheory.StableHomotopy

end
