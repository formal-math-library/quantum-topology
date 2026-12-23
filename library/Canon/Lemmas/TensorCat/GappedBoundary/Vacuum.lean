/-
The vacuum component of inserted plaquette loops.
-/
import Canon.Lemmas.TensorCat.GappedBoundary.CornerNaturality
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The vacuum between plaquette loops

An edge with the label `𝟙_ C` between loops coloured `s` and `t` carries `s ⊗ (𝟙_ C ⊗ tᘁ)`.

* `TensorCat.GappedBoundary.unitEdgeIn`, `TensorCat.GappedBoundary.unitEdgeOut`: the cup and the
  pivotal cap between the vacuum and that label for `s = t`.
* `TensorCat.GappedBoundary.eq_zero_of_unit_to_bulkEdge`,
  `TensorCat.GappedBoundary.exists_smul_unitEdgeIn`, and the same for maps out: for simple
  colours the vacuum is absent unless the colours agree, and then occurs once.
* `TensorCat.GappedBoundary.splitInsert_unitEdge`, `mergeInsert_unitEdge`, `inInsert_unitEdge`,
  `outInsert_unitEdge`: at a vertex of vacuum edges the inserted loops reduce to the vertex.
* `TensorCat.GappedBoundary.unitEdgeProj`: the projection dual to the cup, and the coefficients
  `d⁻¹`, `1`, `1`, `d⁻¹` of the four vertices.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction StringNet

noncomputable section

namespace TensorCat.GappedBoundary

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The cup from the vacuum into an edge between two loops of the same colour. -/
def unitEdgeIn (s : C) : 𝟙_ C ⟶ bulkEdge s s (𝟙_ C) :=
  η_ s (sᘁ : C) ≫ s ◁ (λ_ (sᘁ : C)).inv

variable [PivotalCategoryB C]

/-- The pivotal cap from an edge between two loops of the same colour to the vacuum. -/
def unitEdgeOut (s : C) : bulkEdge s s (𝟙_ C) ⟶ 𝟙_ C :=
  s ◁ (λ_ (sᘁ : C)).hom ≫ pivotalEvaluation s

/-- The pivotal cup and cap straighten. -/
theorem pivotal_zigzag (s : C) :
    s ◁ pivotalCoevaluation s ≫ (α_ s (sᘁ : C) s).inv ≫ pivotalEvaluation s ▷ s =
      (ρ_ s).hom ≫ (λ_ s).inv :=
  @ExactPairing.coevaluation_evaluation' C _ _ _ _ (PivotalCategoryB.leftDualPairing s)

/-- The cup followed by the cap is the dimension of the dual colour, a right trace. -/
theorem unitEdgeIn_comp_unitEdgeOut (s : C) :
    unitEdgeIn s ≫ unitEdgeOut s = PivotalCategoryB.rightTrace (𝟙 s) := by
  dsimp only [unitEdgeIn, unitEdgeOut, PivotalCategoryB.rightTrace, pivotalEvaluation]
  simp

/-- **A splitting vertex of vacuum edges.** -/
theorem splitInsert_unitEdge (s : C) :
    splitInsert s s s (λ_ (𝟙_ C)).inv ≫ (unitEdgeOut s ⊗ₘ unitEdgeOut s) =
      unitEdgeOut s ≫ (λ_ (𝟙_ C)).inv := by
  calc
    _ = 𝟙 _ ⊗≫ (s ◁ pivotalCoevaluation s ≫ (α_ s (sᘁ : C) s).inv ≫
          pivotalEvaluation s ▷ s) ▷ (sᘁ : C) ⊗≫ pivotalEvaluation s ⊗≫ 𝟙 _ := by
      dsimp only [splitInsert, unitEdgeOut, bulkEdge]
      rw [tensorHom_def]
      monoidal
    _ = _ := by
      rw [pivotal_zigzag]
      dsimp only [unitEdgeOut]
      monoidal

omit [PivotalCategoryB C] in
/-- **A merging vertex of vacuum edges.** -/
theorem mergeInsert_unitEdge (s : C) :
    (unitEdgeIn s ⊗ₘ unitEdgeIn s) ≫ mergeInsert s s s (λ_ (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).hom ≫ unitEdgeIn s := by
  calc
    _ = 𝟙 _ ⊗≫ η_ s (sᘁ : C) ⊗≫ s ◁ ((sᘁ : C) ◁ η_ s (sᘁ : C) ≫ (α_ (sᘁ : C) s (sᘁ : C)).inv ≫
          ε_ s (sᘁ : C) ▷ (sᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [mergeInsert, unitEdgeIn, bulkEdge]
      rw [tensorHom_def]
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation s (sᘁ : C)]
      dsimp only [unitEdgeIn]
      monoidal

omit [PivotalCategoryB C] in
/-- Every map from the vacuum into an edge comes from a morphism of the colours. -/
theorem exists_eq_coevaluation_comp {s t : C} (f : 𝟙_ C ⟶ bulkEdge s t (𝟙_ C)) :
    ∃ g : t ⟶ s, f = η_ t (tᘁ : C) ≫ g ▷ (tᘁ : C) ≫ s ◁ (λ_ (tᘁ : C)).inv := by
  obtain ⟨h, hh⟩ := (tensorRightHomEquiv (𝟙_ C) t (tᘁ : C) s).surjective
    (f ≫ s ◁ (λ_ (tᘁ : C)).hom)
  refine ⟨(λ_ t).inv ≫ h, ?_⟩
  rw [← cancel_mono (s ◁ (λ_ (tᘁ : C)).hom), ← hh]
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- Every map from an edge to the vacuum comes from a morphism of the colours. -/
theorem exists_eq_comp_pivotalEvaluation {s t : C} (f : bulkEdge s t (𝟙_ C) ⟶ 𝟙_ C) :
    ∃ g : s ⟶ t, f = s ◁ (λ_ (tᘁ : C)).hom ≫ g ▷ (tᘁ : C) ≫ pivotalEvaluation t := by
  let _ := PivotalCategoryB.leftDualPairing t
  obtain ⟨h, hh⟩ := (tensorRightHomEquiv s (tᘁ : C) t (𝟙_ C)).symm.surjective
    (s ◁ (λ_ (tᘁ : C)).inv ≫ f)
  refine ⟨h ≫ (λ_ t).hom, ?_⟩
  rw [← cancel_epi (s ◁ (λ_ (tᘁ : C)).inv), ← hh]
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, Equiv.symm, Equiv.coe_fn_mk]
  have he : ε_ (tᘁ : C) t = pivotalEvaluation t := rfl
  rw [he]
  monoidal

section Action

variable {M : Type u'} [Category.{v'} M] [MonoidalLeftAction C M]

omit [PivotalCategoryB C] in
/-- A cap after a cup. -/
theorem unitEdgeIn_whiskerRight_capAt (A : C) :
    unitEdgeIn A ▷ A ≫ capAt A A (𝟙_ C) = (λ_ A).hom ≫ (ρ_ A).inv := by
  calc
    _ = 𝟙 _ ⊗≫ (η_ A (Aᘁ : C) ▷ A ≫ (α_ A (Aᘁ : C) A).hom ≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [unitEdgeIn, capAt, bulkEdge]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation A (Aᘁ : C)]
      monoidal

/-- A pivotal cap after a pivotal cup. -/
theorem cupAt_comp_unitEdgeOut_whiskerRight (A : C) :
    cupAt A A (𝟙_ C) ≫ unitEdgeOut A ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ pivotalCoevaluation A ≫ (α_ A (Aᘁ : C) A).inv ≫
          pivotalEvaluation A ▷ A) ⊗≫ 𝟙 _ := by
      dsimp only [unitEdgeOut, cupAt, bulkEdge]
      monoidal
    _ = _ := by
      rw [pivotal_zigzag]
      monoidal

omit [PivotalCategoryB C] in
/-- **A boundary vertex where a vacuum edge enters.** -/
theorem inInsert_unitEdge (A : C) (m : M) :
    unitEdgeIn A ⊵ₗ (A ⊙ₗ m) ≫ inInsert A A (λₗ[C] m).hom = (λₗ[C] (A ⊙ₗ m)).hom := by
  calc
    _ = (αₗ (𝟙_ C) A m).inv ≫ (unitEdgeIn A ▷ A ≫ capAt A A (𝟙_ C)) ⊵ₗ m ≫
          (αₗ A (𝟙_ C) m).hom ≫ A ⊴ₗ (λₗ[C] m).hom := by
      dsimp only [inInsert]
      simp
    _ = _ := by
      rw [unitEdgeIn_whiskerRight_capAt, ← rightUnitor_actionHom, comp_actionHomLeft,
        Category.assoc, inv_hom_actionHomLeft, Category.comp_id, leftUnitor_actionHom,
        Iso.inv_hom_id_assoc]

/-- **A boundary vertex where a vacuum edge leaves.** -/
theorem outInsert_unitEdge (A : C) (m : M) :
    outInsert A A (λₗ[C] m).inv ≫ unitEdgeOut A ⊵ₗ (A ⊙ₗ m) = (λₗ[C] (A ⊙ₗ m)).inv := by
  calc
    _ = A ⊴ₗ (λₗ[C] m).inv ≫ (αₗ A (𝟙_ C) m).inv ≫
          (cupAt A A (𝟙_ C) ≫ unitEdgeOut A ▷ A) ⊵ₗ m ≫ (αₗ (𝟙_ C) A m).hom := by
      dsimp only [outInsert]
      simp
    _ = _ := by
      rw [cupAt_comp_unitEdgeOut_whiskerRight, ← cancel_mono (λₗ[C] (A ⊙ₗ m)).hom]
      simp [← leftUnitor_actionHom]

end Action

section Scalar

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

open PivotalCategoryB

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The cup followed by the cap is the dimension, in a spherical category. -/
theorem unitEdgeIn_comp_unitEdgeOut_eq_smul [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (s : C) :
    unitEdgeIn s ≫ unitEdgeOut s = scalarDim k s • 𝟙 (𝟙_ C) := by
  rw [unitEdgeIn_comp_unitEdgeOut, ← IsSpherical.leftTrace_eq_rightTrace]
  exact (TensorCat.endScalar_smul_id_eq hunit (dim s)).symm

/-- The projection of an edge between two loops of the same colour onto the vacuum. -/
def unitEdgeProj (s : C) : bulkEdge s s (𝟙_ C) ⟶ 𝟙_ C :=
  (scalarDim k s)⁻¹ • unitEdgeOut s

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The projection is dual to the cup when the dimension does not vanish. -/
theorem unitEdgeIn_comp_unitEdgeProj [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {s : C} (hs : scalarDim k s ≠ 0) :
    unitEdgeIn s ≫ unitEdgeProj k s = 𝟙 (𝟙_ C) := by
  rw [unitEdgeProj, Linear.comp_smul, unitEdgeIn_comp_unitEdgeOut_eq_smul k hunit, smul_smul,
    inv_mul_cancel₀ hs, one_smul]

/-- **The coefficient of a splitting vertex is `d⁻¹`.** -/
theorem splitInsert_vacuum [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {s : C} (hs : scalarDim k s ≠ 0) :
    unitEdgeIn s ≫ splitInsert s s s (λ_ (𝟙_ C)).inv ≫ (unitEdgeProj k s ⊗ₘ unitEdgeProj k s) =
      (scalarDim k s)⁻¹ • (λ_ (𝟙_ C)).inv := by
  simp only [unitEdgeProj, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, smul_smul]
  rw [← tensorHom_def, splitInsert_unitEdge, ← Category.assoc,
    unitEdgeIn_comp_unitEdgeOut_eq_smul k hunit, Linear.smul_comp, Category.id_comp, smul_smul,
    mul_assoc, inv_mul_cancel₀ hs, mul_one]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The coefficient of a merging vertex is `1`.** -/
theorem mergeInsert_vacuum [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {s : C} (hs : scalarDim k s ≠ 0) :
    (unitEdgeIn s ⊗ₘ unitEdgeIn s) ≫ mergeInsert s s s (λ_ (𝟙_ C)).hom ≫ unitEdgeProj k s =
      (λ_ (𝟙_ C)).hom := by
  rw [← Category.assoc, mergeInsert_unitEdge, Category.assoc,
    unitEdgeIn_comp_unitEdgeProj k hunit hs, Category.comp_id]

variable {M : Type u'} [Category.{v'} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

omit [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Preadditive M] [Linear k M] in
/-- **The coefficient of a boundary vertex where the edge enters is `1`.** -/
theorem inInsert_vacuum (A : C) {m m' : M} (j : m' ⟶ A ⊙ₗ m) (q : A ⊙ₗ m ⟶ m') :
    (unitEdgeIn A ⊵ₗ m') ≫ _ ⊴ₗ j ≫ inInsert A A (λₗ[C] m).hom ≫ q =
      (λₗ[C] m').hom ≫ j ≫ q := by
  rw [← action_exchange_assoc, ← Category.assoc (unitEdgeIn A ⊵ₗ _), inInsert_unitEdge,
    unit_actionHomRight]
  simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The coefficient of a boundary vertex where the edge leaves is `d⁻¹`.** -/
theorem outInsert_vacuum [TensorCat.ActionLinear k C M] (A : C) {m m' : M} (j : m' ⟶ A ⊙ₗ m)
    (q : A ⊙ₗ m ⟶ m') :
    j ≫ outInsert A A (λₗ[C] m).inv ≫ unitEdgeProj k A ⊵ₗ (A ⊙ₗ m) ≫ 𝟙_ C ⊴ₗ q =
      (scalarDim k A)⁻¹ • ((j ≫ q) ≫ (λₗ[C] m').inv) := by
  rw [unitEdgeProj, ActionLinear.smul_actionHomLeft, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, ← Category.assoc (outInsert _ _ _), outInsert_unitEdge, Category.assoc,
    unit_actionHomRight]
  simp

end Scalar

section Simple

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [Limits.HasKernels C]

omit [PivotalCategoryB C] in
/-- **Between simple loops of different colours there is no vacuum.** -/
theorem eq_zero_of_unit_to_bulkEdge {s t : C} [Simple s] [Simple t] (h : IsEmpty (t ≅ s))
    (f : 𝟙_ C ⟶ bulkEdge s t (𝟙_ C)) : f = 0 := by
  obtain ⟨g, rfl⟩ := exists_eq_coevaluation_comp f
  have hg : g = 0 := by
    by_contra hg
    have := isIso_of_hom_simple hg
    exact h.false (asIso g)
  simp [hg]

/-- Between simple loops of different colours there is no map to the vacuum. -/
theorem eq_zero_of_bulkEdge_to_unit {s t : C} [Simple s] [Simple t] (h : IsEmpty (s ≅ t))
    (f : bulkEdge s t (𝟙_ C) ⟶ 𝟙_ C) : f = 0 := by
  obtain ⟨g, rfl⟩ := exists_eq_comp_pivotalEvaluation f
  have hg : g = 0 := by
    by_contra hg
    have := isIso_of_hom_simple hg
    exact h.false (asIso g)
  simp [hg]

variable [MonoidalLinear k C]

omit [PivotalCategoryB C] [Limits.HasKernels C] in
/-- **Between loops of one colour with scalar endomorphisms the cup spans the maps from the
vacuum.** -/
theorem exists_smul_unitEdgeIn {s : C} (hs : ∀ g : s ⟶ s, ∃ c : k, g = c • 𝟙 s)
    (f : 𝟙_ C ⟶ bulkEdge s s (𝟙_ C)) : ∃ c : k, f = c • unitEdgeIn s := by
  obtain ⟨g, rfl⟩ := exists_eq_coevaluation_comp f
  obtain ⟨c, rfl⟩ := hs g
  exact ⟨c, by simp [unitEdgeIn, MonoidalLinear.smul_whiskerRight]⟩

omit [Limits.HasKernels C] in
/-- The cap spans the maps to the vacuum. -/
theorem exists_smul_unitEdgeOut {s : C} (hs : ∀ g : s ⟶ s, ∃ c : k, g = c • 𝟙 s)
    (f : bulkEdge s s (𝟙_ C) ⟶ 𝟙_ C) : ∃ c : k, f = c • unitEdgeOut s := by
  obtain ⟨g, rfl⟩ := exists_eq_comp_pivotalEvaluation f
  obtain ⟨c, rfl⟩ := hs g
  exact ⟨c, by simp [unitEdgeOut, MonoidalLinear.smul_whiskerRight]⟩

end Simple

end TensorCat.GappedBoundary
