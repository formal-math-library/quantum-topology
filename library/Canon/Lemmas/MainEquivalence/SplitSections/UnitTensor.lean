import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula

/-!
# Maps into objects over the image of the unit

Let `F` be a monoidal functor with a right adjoint `G` that satisfies the projection formula.  The
unit of the adjunction at `T` is `T` tensored with `𝟙 ⟶ G 𝟙`.  So `F` is bijective on the maps into
`T` as soon as this is an isomorphism.

## Main results

* `MainEquivalence.unit_app_eq_whiskerRight`: the unit of the adjunction.
* `MainEquivalence.bijective_map_of_isIso_whiskerRight`: maps into `T`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-- The unit of a monoidal left adjoint is tensoring with the image of the unit, up to the
projection map. -/
theorem unit_app_eq_whiskerRight (T : C) : adj.unit.app T =
    (λ_ T).inv ≫ adj.homEquiv (𝟙_ C) (𝟙_ D) (η F) ▷ T ≫ adj.projectionMapRight (𝟙_ D) T ≫
      G.map (λ_ (F.obj T)).hom := by
  have hu : F.map (adj.homEquiv (𝟙_ C) (𝟙_ D) (η F)) ≫ adj.counit.app _ = η F :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  rw [Adjunction.projectionMapRight, ← adj.homEquiv_naturality_right,
    ← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, ← adj.homEquiv_id]
  congr 1
  rw [Category.assoc, ← δ_natural_left_assoc, ← comp_whiskerRight_assoc, hu]
  simp

/-- **Objects that do not change when tensored with the image of the unit**: a monoidal left adjoint
that satisfies the projection formula is bijective on the maps into them. -/
theorem bijective_map_of_isIso_whiskerRight {T : C} [IsIso (adj.projectionMapRight (𝟙_ D) T)]
    (h : IsIso (adj.homEquiv (𝟙_ C) (𝟙_ D) (η F) ▷ T)) (N : C) :
    Function.Bijective (F.map : (N ⟶ T) → _) := by
  have : IsIso (adj.unit.app T) := by
    rw [unit_app_eq_whiskerRight]
    infer_instance
  refine (Function.Bijective.of_comp_iff' (adj.homEquiv N (F.obj T)).bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((asIso (adj.unit.app T)).homToEquiv (Z := N)).bijective
  simp [Adjunction.homEquiv_unit]

open Limits Pretriangulated

/-- **Objects that kill the kernel**: if the projection formula holds and the right adjoint is fully
faithful at the unit, the left adjoint is bijective on maps into the objects whose tensor products
with the objects of its kernel vanish. -/
theorem bijective_map_of_isZero_tensor [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [F.CommShift ℤ]
    [F.IsTriangulated] {T : C} [(tensorRight T).CommShift ℤ] [(tensorRight T).IsTriangulated]
    [IsIso (adj.projectionMapRight (𝟙_ D) T)] [IsIso (adj.counit.app (𝟙_ D))]
    (h : ∀ K : C, IsZero (F.obj K) → IsZero (K ⊗ T)) (N : C) :
    Function.Bijective (F.map : (N ⟶ T) → _) := by
  let u := adj.homEquiv (𝟙_ C) (𝟙_ D) (η F)
  have hu : F.map u ≫ adj.counit.app _ = η F :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have hu' : IsIso (F.map u) :=
    (isIso_comp_right_iff (F.map u) (adj.counit.app (𝟙_ D))).1 (hu ▸ inferInstance)
  obtain ⟨K, c, d, hK⟩ := distinguished_cocone_triangle₁ u
  exact bijective_map_of_isIso_whiskerRight adj ((Triangle.isZero₁_iff_isIso₂ _
    ((tensorRight T).map_distinguished _ hK)).1 (h K (Triangle.isZero₁_of_isIso₂ _
      (F.map_distinguished _ hK) hu'))) N

end MainEquivalence
