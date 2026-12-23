import Canon.Lemmas.InfinityCat.Multilinear.FreePart

/-!
# Copowers of infinity-categories with small colimits

A map `τ : A ⊗ L ⟶ T` that preserves colimits in `L` is universal if `T` is the tensor product of
`L` with the presheaves on `A`.

## Main definitions and results

* `Supplements.IsCopower τ`: the universal property.
* `Supplements.isCopower_of_isUniversalMultilinear`: universal multilinear maps, restricted to
  objects that generate all variables but one freely.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat

noncomputable section

namespace Supplements

variable {A L T : SSet.{u}}

/-- The map `τ (a, -)`. -/
abbrev column (τ : A ⊗ L ⟶ T) (a : A _⦋0⦌) : L ⟶ T :=
  lift (SSet.const a) (𝟙 L) ≫ τ

/-- The map `τ : A ⊗ L ⟶ T` exhibits `T` as the *copower* of `L` by `A`: restriction along `τ` is
an equivalence from the functors out of `T` that preserve small colimits to the functors of two
variables that preserve them in the second one. -/
def IsCopower (τ : A ⊗ L ⟶ T) : Prop :=
  ∀ (E : SSet.{u}) [Quasicategory E],
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
      RestrictsToEquivalence τ (cocontinuousMaps.{w} T E)
        {v | ∀ a, PreservesSmallColimits.{w} (column (homOfVertex v) a)}

/-- Objects of all variables but one and an object of that one. -/
def insertObjects {ι : Type} [DecidableEq ι] (i₀ : ι) {X : ι → SSet.{u}}
    {B : {i // i ≠ i₀} → SSet.{u}} (j : ∀ i, B i ⟶ X i.1) : piSSet B ⊗ X i₀ ⟶ piSSet X :=
  piSSetLift fun i => if h : i = i₀ then snd _ _ ≫ eqToHom (congrArg X h.symm) else
    fst _ _ ≫ piSSetProj ⟨i, h⟩ ≫ j ⟨i, h⟩

/-- A map in one variable is multilinear if it preserves colimits. -/
theorem preservesColimitsSeparately_single_iff {E : SSet.{u}}
    (g : piSSet (fun _ : Unit => T) ⟶ E) : PreservesColimitsSeparately.{w} g ↔
      PreservesSmallColimits.{w} (piSSetLift (X := fun _ : Unit => T) (fun _ => 𝟙 T) ≫ g) := by
  have key : ∀ x, piSSetInsert (X := fun _ : Unit => T) () x =
      piSSetLift (X := fun _ : Unit => T) fun _ => 𝟙 T := fun x => piSSet_hom_ext fun _ =>
    (piSSetInsert_proj_self () x).trans
      (piSSetLift_proj (X := fun _ : Unit => T) (fun _ => 𝟙 T) ()).symm
  exact ⟨fun h => key (fun i hi => (hi rfl).elim) ▸ h () _, fun h i x => key x ▸ h⟩

/-- **Copowers from universal multilinear maps**, restricted to objects that generate all variables
but one freely. -/
theorem isCopower_of_isUniversalMultilinear {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {X : ι → SSet.{u}} [∀ i, Quasicategory (X i)] {r : piSSet X ⟶ T}
    (hr : IsUniversalMultilinear.{w} (Y := fun _ : Unit => T) (piSSetLift fun _ => r))
    {B : {i // i ≠ i₀} → SSet.{u}} (j : ∀ i, B i ⟶ X i.1)
    (hj : ∀ i, IsFreeCocompletion.{w} (j i)) : IsCopower.{w} (insertObjects i₀ j ≫ r) := by
  intro E _ hE
  have hab : Function.Bijective
      (Sum.elim (fun i : {i // i ≠ i₀} => i.1) fun _ : Unit => i₀) := by
    refine ⟨?_, fun i => ?_⟩
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (a.2 h).elim
      · exact (b.2 h.symm).elim
      · rfl
    · by_cases h : i = i₀
      · exact ⟨Sum.inr (), h.symm⟩
      · exact ⟨Sum.inl ⟨i, h⟩, rfl⟩
  have := isIso_piSSetSplit (X := X) hab
  have h₀ : IsIso (piSSetLift (X := fun _ : Unit => X i₀) fun _ => 𝟙 (X i₀)) :=
    ⟨piSSetProj (), piSSetLift_proj _ _, piSSet_hom_ext fun _ => by
      rw [Category.assoc, piSSetLift_proj]
      rfl⟩
  have hT : IsIso (piSSetProj (X := fun _ : Unit => T) ()) :=
    ⟨piSSetLift fun _ => 𝟙 _, piSSet_hom_ext fun _ => rfl, piSSetLift_proj _ _⟩
  have h₁ : RestrictsToEquivalence r (cocontinuousMaps.{w} T E) (multilinearMaps.{w} X E) := by
    have h := (restrictsToEquivalence_of_isIso (E := E) (piSSetProj (X := fun _ : Unit => T) ())
      (P := cocontinuousMaps.{w} T E) (Q := multilinearMaps.{w} (fun _ : Unit => T) E)
      fun v => by
        change PreservesColimitsSeparately.{w} (homOfVertex _) ↔
          PreservesSmallColimits.{w} (homOfVertex v)
        rw [preservesColimitsSeparately_single_iff, homOfVertex_pre, ← Category.assoc,
          piSSetLift_proj, Category.id_comp]).comp (hr E hE)
    rwa [piSSetLift_proj] at h
  refine h₁.comp (RestrictsToEquivalence.of_comp_isIso
    (ψ := piSSetSplit X (fun i : {i // i ≠ i₀} => i.1) fun _ : Unit => i₀)
    (mem_biMultilinearMaps_split_iff hab) ?_)
  have h₂ := ((isFreeMultilinear_pi j hj).restrictsToEquivalence_whiskerRight
    (W := fun _ : Unit => X i₀) hE).comp (restrictsToEquivalence_of_isIso
    (piSSet B ◁ piSSetLift (X := fun _ : Unit => X i₀) fun _ => 𝟙 (X i₀))
    (Q := {v | ∀ a, PreservesSmallColimits.{w} (column (homOfVertex v) a)}) fun v => by
      refine forall_congr' fun a => ?_
      rw [preservesColimitsSeparately_single_iff, homOfVertex_pre, column, lift_whiskerLeft_assoc,
        comp_lift_assoc, SSet.comp_const, Category.id_comp, Category.comp_id])
  refine (congrArg (RestrictsToEquivalence · _ _) ?_).mp h₂
  rw [piSSetSplit, comp_lift, MonoidalCategory.whisker_exchange]
  refine CartesianMonoidalCategory.hom_ext _ _ (piSSet_hom_ext fun i => ?_)
    (piSSet_hom_ext fun _ => ?_)
  · simp only [Category.assoc, lift_fst, piSSetLift_proj, whiskerLeft_fst_assoc,
      whiskerRight_fst_assoc, insertObjects, dif_neg i.2]
  · simp [piSSetLift_proj, insertObjects]

end Supplements

end
