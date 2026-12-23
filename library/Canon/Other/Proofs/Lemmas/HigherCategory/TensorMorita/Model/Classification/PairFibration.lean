import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Square
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Levels
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance

/-!
# Classification of a pair of maps

A pair of maps to a quasicategory which is jointly an inner fibration lifting horns with invertible
first edge, and jointly a Kan fibration on objects, gives jointly Kan fibrations of classifications.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- A fibre product over an object with at most one map into it from anywhere is a product. -/
theorem isIso_lift_of_isPullback {P A B Z : SSet.{u}} {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ Z}
    {g : B ⟶ Z} (pb : IsPullback p q f g) (hZ : ∀ {C : SSet.{u}} (u v : C ⟶ Z), u = v) :
    IsIso (lift p q) := by
  refine ⟨pb.lift (fst A B) (snd A B) (hZ _ _), pb.hom_ext ?_ ?_,
    CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, pb.lift_fst, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  · rw [Category.assoc, pb.lift_snd, CartesianMonoidalCategory.lift_snd, Category.id_comp]
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, pb.lift_fst, Category.id_comp]
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, pb.lift_snd, Category.id_comp]

/-- A map to pinned maps into the point is the only one. -/
theorem pinnedMaps_point_hom_ext {C P : SSet.{u}} {T : (Δ[0] : SSet.{u}).Subcomplex}
    (u v : C ⟶ (pinnedMaps T P : SSet.{u})) : u = v :=
  (cancel_mono (pinnedMaps T P).ι).1
    (MonoidalClosed.uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

variable {S S' S₁ S₂ : SSet.{u}} {π₁ : S' ⟶ S₁} {π₂ : S' ⟶ S₂}
  {g₁ : S₁ ⟶ (Δ[0] : SSet.{u})} {g₂ : S₂ ⟶ (Δ[0] : SSet.{u})}
  {T₁ : S₁.Subcomplex} {T₂ : S₂.Subcomplex}

/-- Pairs of objects are products of objects. -/
theorem isIso_lift_restrictMap (sq : IsPullback π₁ π₂ g₁ g₂) :
    IsIso (lift (SSet.restrictMap π₁ (inf_le_left :
        T₁.preimage π₁ ⊓ T₂.preimage π₂ ≤ T₁.preimage π₁))
      (SSet.restrictMap π₂ (inf_le_right :
        T₁.preimage π₁ ⊓ T₂.preimage π₂ ≤ T₂.preimage π₂))) := by
  let U := T₁.preimage π₁ ⊓ T₂.preimage π₂
  have pb : IsPullback (SSet.restrictMap π₁ (T := U) (T' := T₁) inf_le_left)
      (SSet.restrictMap π₂ (T := U) (T' := T₂) inf_le_right) (T₁.ι ≫ g₁) (T₂.ι ≫ g₂) := by
    refine IsPullback.mk' (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (fun C u u' e₁ e₂ ↦ ?_)
      fun C u v _ ↦ ?_
    · exact (cancel_mono U.ι).1 (sq.hom_ext (e₁ =≫ T₁.ι) (e₂ =≫ T₂.ι))
    · let l := sq.lift (u ≫ T₁.ι) (v ≫ T₂.ι) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      have hl : SSet.Subcomplex.range l ≤ U := by
        rintro m _ ⟨x, rfl⟩
        refine ⟨?_, ?_⟩
        · show π₁.app m (l.app m x) ∈ T₁.obj m
          exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app
            (sq.lift_fst (u ≫ T₁.ι) (v ≫ T₂.ι) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) m) x)
            (u.app m x).2
        · show π₂.app m (l.app m x) ∈ T₂.obj m
          exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app
            (sq.lift_snd (u ≫ T₁.ι) (v ≫ T₂.ι) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) m) x)
            (v.app m x).2
      exact ⟨SSet.Subcomplex.lift l hl, (cancel_mono T₁.ι).1 (sq.lift_fst _ _ _),
        (cancel_mono T₂.ι).1 (sq.lift_snd _ _ _)⟩
  exact isIso_lift_of_isPullback pb fun u v ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext u v

variable {T : S.Subcomplex} {F : S ⟶ S'} {f₁ : S ⟶ S₁} {f₂ : S ⟶ S₂}
  [SSet.Quasicategory S] [SSet.Quasicategory S'] [SSet.InnerFibration F]

/-- A pair of maps which is jointly an inner fibration lifting horns with invertible first edge
and a Kan fibration on objects gives Kan fibrations onto products of classifications. -/
theorem fibration_lift_pinnedDiagramMap_app (sq : IsPullback π₁ π₂ g₁ g₂)
    (hS' : S'.HasEquivalenceHornFillers) (hF : SSet.HasEquivalenceHornLifts F)
    (e₁ : F ≫ π₁ = f₁) (e₂ : F ≫ π₂ = f₂) (hT : T ≤ S.core) (h₁ : T ≤ T₁.preimage f₁)
    (h₂ : T ≤ T₂.preimage f₂)
    (hf : Fibration (lift (SSet.restrictMap f₁ h₁) (SSet.restrictMap f₂ h₂)))
    (b : SimplexCategoryᵒᵖ) :
    Fibration (lift ((pinnedDiagramMap f₁ h₁).app b) ((pinnedDiagramMap f₂ h₂).app b)) := by
  subst e₁ e₂
  let U := T₁.preimage π₁ ⊓ T₂.preimage π₂
  have h : T ≤ U.preimage F := fun l x hx ↦ ⟨h₁ l hx, h₂ l hx⟩
  have := isIso_lift_restrictMap (T₁ := T₁) (T₂ := T₂) sq
  have hTU : Fibration (SSet.restrictMap F h) := by
    rw [fibration_iff] at hf ⊢
    refine (MorphismProperty.cancel_right_of_respectsIso _ _
      (lift (SSet.restrictMap π₁ (T := U) (T' := T₁) inf_le_left)
        (SSet.restrictMap π₂ (T := U) (T' := T₂) inf_le_right))).1 ?_
    rw [CartesianMonoidalCategory.comp_lift]
    exact hf
  have hp := fibration_pinnedDiagramMap_app hS' hF hT h hTU b
  have pb := isPullback_pinnedDiagramMap_app (T₀ := (⊤ : (Δ[0] : SSet.{u}).Subcomplex)) sq
    (rfl : U = _) inf_le_left inf_le_right (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) b
  have := isIso_lift_of_isPullback pb fun u v ↦ pinnedMaps_point_hom_ext u v
  rw [fibration_iff] at hp ⊢
  have e : lift ((pinnedDiagramMap (F ≫ π₁) h₁).app b) ((pinnedDiagramMap (F ≫ π₂) h₂).app b) =
      (pinnedDiagramMap F h).app b ≫ lift ((pinnedDiagramMap π₁ (inf_le_left : U ≤ _)).app b)
        ((pinnedDiagramMap π₂ (inf_le_right : U ≤ _)).app b) := by
    rw [CartesianMonoidalCategory.comp_lift, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← pinnedDiagramMap_comp, ← pinnedDiagramMap_comp]
  rw [e]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hp

omit [SSet.Quasicategory S] [SSet.Quasicategory S'] [SSet.InnerFibration F] in
/-- A pair which jointly restricts to a Kan fibration of cores restricts to one onto the product of
the two cores. -/
theorem fibration_lift_coreMap (sq : IsPullback π₁ π₂ g₁ g₂)
    (k₁ : SSet.KanComplex (S₁.core : SSet.{u})) (k₂ : SSet.KanComplex (S₂.core : SSet.{u}))
    (e₁ : F ≫ π₁ = f₁) (e₂ : F ≫ π₂ = f₂) (hc : Fibration (SSet.coreMap F)) :
    Fibration (lift (SSet.coreMap f₁) (SSet.coreMap f₂)) := by
  subst e₁ e₂
  let U := S₁.core.preimage π₁ ⊓ S₂.core.preimage π₂
  have := isIso_lift_restrictMap (T₁ := S₁.core) (T₂ := S₂.core) sq
  have : SSet.KanComplex (U : SSet.{u}) := by
    have : SSet.KanComplex ((S₁.core : SSet.{u}) ⊗ (S₂.core : SSet.{u})) := kanComplex_tensor
    exact isFibrant_of_fibration (lift (SSet.restrictMap π₁ (T := U) (T' := S₁.core) inf_le_left)
      (SSet.restrictMap π₂ (T := U) (T' := S₂.core) inf_le_right))
  have le : U ≤ S'.core := SSet.le_core_of_isKan _
  have ge : S'.core ≤ U := fun l x hx ↦
    ⟨SSet.core_le_preimage π₁ l hx, SSet.core_le_preimage π₂ l hx⟩
  have : IsIso (SSet.Subcomplex.homOfLE ge) := ⟨SSet.Subcomplex.homOfLE le, rfl, rfl⟩
  rw [fibration_iff] at hc ⊢
  have e : lift (SSet.coreMap (F ≫ π₁)) (SSet.coreMap (F ≫ π₂)) = SSet.coreMap F ≫
      SSet.Subcomplex.homOfLE ge ≫ lift (SSet.restrictMap π₁ (T := U) (T' := S₁.core) inf_le_left)
        (SSet.restrictMap π₂ (T := U) (T' := S₂.core) inf_le_right) :=
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  rw [e]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hc

end Canon
