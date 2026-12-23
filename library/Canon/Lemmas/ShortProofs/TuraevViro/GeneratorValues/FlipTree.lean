/-
The two cuts of a labelled quadrilateral.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipStates
import Canon.Lemmas.FurtherProofs.StateSum.FlipBackOrder

/-!
# The vertices of the two cuts of a quadrilateral

The places `3, 2, 1, 0` go round a quadrilateral; any order of the places says how its labels and
states are read.  The contraction of the vertices of the two triangles at the diagonal `1 3`,
turned by one side, is the sum over the labels of the diagonal `0 2` of the dimension of the label
times the sum over the states of the two new triangles of the weight of the tetrahedron times the
contraction of their vertices.

## Main definitions

* `quadStates`: the recorded states of the four triangles.
* `oldCut`, `newCut`: the two contractions, read from the same side.

## Main results

* `oldCut_eq_sum_newCut`: the flip.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork StringNet
open ShortProofs.TuraevViroRelative (StateIndex)
open TuraevViro (label)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsSpherical C] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The duals of the representatives of the simple objects are again a splitting family. -/
theorem isSplittingFamily_rightDual_out :
    IsSplittingFamily k fun j : SimpleClass C => (j.outᘁ : C) := by
  have hC : IsFusion k C := inferInstance
  have h : IsSplittingFamily k fun j : SimpleClass C => j.out := isSplittingFamily_out k
  have e : ∀ j : SimpleClass C, Nonempty ((SimpleClass.dual k j).out ≅ (j.outᘁ : C)) := fun j => by
    have h := nonempty_out_iso_rightDual_out_dual k hC (SimpleClass.dual k j)
    rwa [SimpleClass.dual_dual] at h
  refine h.of_complete (fun j => ?_) (fun i j ⟨f⟩ => ?_) fun X hX => ?_
  · obtain ⟨f⟩ := e j
    have := Simple.of_iso f.symm
    exact (isSimpleObject_iff_simple_of_isSemisimple k _).2 this
  · obtain ⟨ei⟩ := e i
    obtain ⟨ej⟩ := e j
    exact (Function.Involutive.injective (SimpleClass.dual_dual k (C := C)))
      (h.2.1 _ _ ⟨ei ≪≫ f ≪≫ ej.symm⟩)
  · obtain ⟨a, ⟨f⟩⟩ := h.exists_iso hX
    obtain ⟨g⟩ := nonempty_out_iso_rightDual_out_dual k hC a
    exact ⟨_, ⟨f ≪≫ g⟩⟩

omit [IsAlgClosed k] in
/-- The dimension of a label, at either orientation of its edge. -/
theorem scalarTraceForm_id_modelObj {V : Type*} [LinearOrder V] (χ : V → V → SimpleClass C)
    {a b : V} (h : a ≠ b) :
    scalarTraceForm k _ (𝟙 ((modelEdges k χ).obj a b)) =
      if a < b then PivotalCategoryB.scalarDim k (χ a b).out
      else PivotalCategoryB.scalarDim k (χ b a).out := by
  rcases h.lt_or_gt with h | h
  · rw [if_pos h, modelObj_of_lt k χ h, scalarTraceForm_id k (IsFusion.unit_end (k := k) (C := C))]
  · rw [if_neg (not_lt.2 h.le), modelObj_of_gt k χ h,
      scalarTraceForm_id k (IsFusion.unit_end (k := k) (C := C)),
      PivotalCategoryB.scalarDim_rightDual_of_isSpherical k
        (IsFusion.unit_end (k := k) (C := C))]

section Places

variable [LinearOrder (Fin 4)] [Fintype (SimpleClass C)]

/-- The labels round a quadrilateral `3, 2, 1, 0` with `x` at the diagonal `1 3` and `j` at the
diagonal `0 2`. -/
abbrev quadLabels (e01 e12 e23 e03 x j : SimpleClass C) : Fin 4 → Fin 4 → SimpleClass C :=
  placeLabels e01 j e12 e23 x e03

variable (e01 e12 e23 e03 x : SimpleClass C) (σ₀ σ₂ : StateIndex k C)

/-- The recorded states of the four triangles: `σ₀`, `σ₂` at the diagonal `1 3`, `p`, `q` at the
diagonal `0 2`. -/
abbrev quadStates (p q : StateIndex k C) : Fin 4 → Fin 4 → Fin 4 → StateIndex k C :=
  statesFour σ₀ p σ₂ q

/-- The contraction along the diagonal `1 3`, turned by one side. -/
def oldCut (j : SimpleClass C) (p q : StateIndex k C) :
    𝟙_ C ⟶ (modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 1 2 ⊗
      ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 0 1 ⊗
        ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 3 0 ⊗
          ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 2 3 ⊗ 𝟙_ C))) :=
  let O := modelEdges k (quadLabels e01 e12 e23 e03 x j)
  let T := modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q)
  turnEquiv (O.obj 2 3) _
      (cornerVertex O (by decide)
          (T 0 1 3 (by decide) (by decide) (by decide)) ≫
        contractLeg (O.dual 3 1 (by decide)).ε
            (cornerVertex O (by decide) (T 2 3 1 (by decide) (by decide) (by decide))) ▷
          (O.obj 0 1 ⊗ (O.obj 3 0 ⊗ 𝟙_ C)) ≫
        (α_ _ _ _).hom ≫ O.obj 2 3 ◁ (ρ_ _).hom ▷ _) ≫
    (α_ _ _ _).hom ≫ O.obj 1 2 ◁ ((α_ _ _ _).hom ≫
      O.obj 0 1 ◁ ((ρ_ _).hom ▷ _ ≫ O.obj 3 0 ◁ (ρ_ _).inv))

/-- The contraction along the diagonal `0 2`. -/
def newCut (j : SimpleClass C) (p q : StateIndex k C) :
    𝟙_ C ⟶ (modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 1 2 ⊗
      ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 0 1 ⊗
        ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 3 0 ⊗
          ((modelEdges k (quadLabels e01 e12 e23 e03 x j)).obj 2 3 ⊗ 𝟙_ C))) :=
  let O := modelEdges k (quadLabels e01 e12 e23 e03 x j)
  let T := modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q)
  cornerVertex O (by decide) (T 3 0 2 (by decide) (by decide) (by decide)) ≫
      contractLeg (O.dual 2 0 (by decide)).ε
          (cornerVertex O (by decide) (T 1 2 0 (by decide) (by decide) (by decide))) ▷
        (O.obj 3 0 ⊗ (O.obj 2 3 ⊗ 𝟙_ C)) ≫
    (α_ _ _ _).hom ≫ O.obj 1 2 ◁ (ρ_ _).hom ▷ _

omit [Fintype (SimpleClass C)] [LinearOrder (Fin 4)] in
/-- The states see only the triangle that their corners span. -/
theorem quadStates_eq (p q : StateIndex k C) {a b c y₀ y₁ y₂ : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h₀ : y₀ ≠ y₁) (h₁ : y₀ ≠ y₂) (h₂ : y₁ ≠ y₂)
    (hset : ({a, b, c} : Set (Fin 4)) = {y₀, y₁, y₂}) :
    quadStates k σ₀ σ₂ p q a b c = quadStates k σ₀ σ₂ p q y₀ y₁ y₂ := by
  have e : ({a, b, c} : Finset (Fin 4)) = {y₀, y₁, y₂} :=
    Finset.coe_injective (by simpa using hset)
  have e' := congrArg (fun F : Finset (Fin 4) => F.sum id) e
  beta_reduce at e'
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, Finset.sum_insert (by simp [h₀, h₁]),
    Finset.sum_insert (by simp [h₂]), Finset.sum_singleton] at e'
  show ![σ₀, p, σ₂, q] (2 - (a + b + c)) = ![σ₀, p, σ₂, q] (2 - (y₀ + y₁ + y₂))
  rw [show a + b + c = y₀ + y₁ + y₂ by simpa [add_assoc] using e']

/-- **The flip.** -/
theorem oldCut_eq_sum_newCut (j₀ : SimpleClass C) (p₀ q₀ : StateIndex k C) :
    oldCut k e01 e12 e23 e03 x σ₀ σ₂ j₀ p₀ q₀ =
      ∑ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out • ∑ q : StateIndex k C,
        ∑ p : StateIndex k C,
          (modelEdges k (quadLabels e01 e12 e23 e03 x j)).weightAt
              (modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q))
              false (id : Fin 4 → Fin 4) Function.injective_id •
            newCut k e01 e12 e23 e03 x σ₀ σ₂ j p q := by
  let O := fun j => modelEdges k (quadLabels e01 e12 e23 e03 x j)
  let T := fun j (p q : StateIndex k C) =>
    modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q)
  have hT := fun j p q =>
    isEquivariant_modelState k (quadLabels e01 e12 e23 e03 x j) (quadStates k σ₀ σ₂ p q)
  have hO := fun j => hasPivotalTurns_modelEdges k (quadLabels e01 e12 e23 e03 x j)
  have hdim : ∀ j, scalarTraceForm k _ (𝟙 ((O j).obj 0 2)) =
      PivotalCategoryB.scalarDim k j.out := fun j => by
    rw [scalarTraceForm_id_modelObj k _ (by decide)]
    exact ite_self _
  have hs : IsSplittingFamily k fun j => (O j).obj 0 2 := by
    rcases (show (0 : Fin 4) ≠ 2 by decide).lt_or_gt with h | h
    · have e : (fun j => (O j).obj 0 2) = fun j : SimpleClass C => j.out :=
        funext fun j => modelObj_of_lt k _ h
      rw [e]
      exact isSplittingFamily_out k
    · have e : (fun j => (O j).obj 0 2) = fun j : SimpleClass C => (j.outᘁ : C) :=
        funext fun j => modelObj_of_gt k _ h
      rw [e]
      exact isSplittingFamily_rightDual_out k
  have hb₃ : ∀ j, IsDualPair (tracePairing (scalarTraceForm k) ((O j).obj 0 2)
        ((O j₀).obj 1 2 ⊗ (O j₀).obj 0 1))
      (fun q => (T j p₀ q 0 1 2 (by decide) (by decide) (by decide)).1)
      fun q => (T j p₀ q 0 1 2 (by decide) (by decide) (by decide)).2 := fun j =>
    isDualPair_labelledState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
      (fun _ => traceDualOfIso k (Iso.refl _)) (quadLabels e01 e12 e23 e03 x j)
      (stateVec k) (stateCovec k)
      (isDualPair_stateVec k) (scalarTraceForm_cyclic k) (fun q => quadStates k σ₀ σ₂ p₀ q)
      (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide) fun a b c hab hbc hset => ⟨Equiv.refl _, fun q =>
        (quadStates_eq k σ₀ σ₂ _ _ (ne_of_irrefl hab) (ne_of_irrefl (_root_.trans hab hbc))
          (ne_of_irrefl hbc) (by decide) (by decide) (by decide) hset).symm⟩
  have hb₁ : ∀ j, IsDualPair (tracePairing (scalarTraceForm k) ((O j₀).obj 0 3)
        ((O j₀).obj 2 3 ⊗ (O j).obj 0 2))
      (fun p => (T j p q₀ 0 2 3 (by decide) (by decide) (by decide)).1)
      fun p => (T j p q₀ 0 2 3 (by decide) (by decide) (by decide)).2 := fun j =>
    isDualPair_labelledState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
      (fun _ => traceDualOfIso k (Iso.refl _)) (quadLabels e01 e12 e23 e03 x j)
      (stateVec k) (stateCovec k)
      (isDualPair_stateVec k) (scalarTraceForm_cyclic k) (fun p => quadStates k σ₀ σ₂ p q₀)
      (x := 0) (y := 2) (z := 3) (by decide) (by decide) (by decide) fun a b c hab hbc hset => ⟨Equiv.refl _, fun q =>
        (quadStates_eq k σ₀ σ₂ _ _ (ne_of_irrefl hab) (ne_of_irrefl (_root_.trans hab hbc))
          (ne_of_irrefl hbc) (by decide) (by decide) (by decide) hset).symm⟩
  have hcompl := sum_tr_id_smul_sum_comp (scalarTraceForm k) hs
    ((O j₀).obj 1 2 ⊗ (O j₀).obj 0 1) _ _ hb₃
  have key := tree_eq_sum_negWeight (scalarTraceForm k) Finset.univ
    (a := (O j₀).obj 0 1) (c := (O j₀).obj 1 2) (d := (O j₀).obj 2 3) (e := (O j₀).obj 1 3)
    (f := (O j₀).obj 0 3) (b := fun j => (O j).obj 0 2) _ _ _ _ hcompl (fun j _ => hb₁ j)
    (T j₀ p₀ q₀ 1 2 3 (by decide) (by decide) (by decide)).1
    (T j₀ p₀ q₀ 0 1 3 (by decide) (by decide) (by decide)).1
  have hlhs : oldCut k e01 e12 e23 e03 x σ₀ σ₂ j₀ p₀ q₀ =
      turnEquiv ((O j₀).obj 2 3) _ (quadVertex (O j₀) (by decide : (0 : Fin 4) ≠ 3)
        ((T j₀ p₀ q₀ 0 1 3 (by decide) (by decide) (by decide)).1 ≫
          (T j₀ p₀ q₀ 1 2 3 (by decide) (by decide) (by decide)).1 ▷ (O j₀).obj 0 1 ≫
          (α_ _ _ _).hom)) ≫
        (α_ _ _ _).hom ≫ (O j₀).obj 1 2 ◁ ((α_ _ _ _).hom ≫
          (O j₀).obj 0 1 ◁ ((ρ_ _).hom ▷ _ ≫ (O j₀).obj 3 0 ◁ (ρ_ _).inv)) :=
    congrArg (fun f => turnEquiv ((O j₀).obj 2 3) _ f ≫ _)
      (cornerVertex_comp_contractLeg (hT j₀ p₀ q₀) (x := 2) (y := 3) (z := 1) (w := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [hlhs, key]
  let τ : (𝟙_ C ⟶ (O j₀).obj 2 3 ⊗ ((O j₀).obj 1 2 ⊗ ((O j₀).obj 0 1 ⊗ ((O j₀).obj 3 0 ⊗ 𝟙_ C))))
      →ₗ[k] (𝟙_ C ⟶ ((O j₀).obj 1 2 ⊗ ((O j₀).obj 0 1 ⊗ ((O j₀).obj 3 0 ⊗ 𝟙_ C))) ⊗
        (O j₀).obj 2 3) :=
    { toFun := turnEquiv _ _
      map_add' := turnEquiv_add _ _
      map_smul' := turnEquiv_smul _ _ }
  have hτ : ∀ f, turnEquiv ((O j₀).obj 2 3) _ f = τ f := fun _ => rfl
  rw [hτ]
  simp only [quadVertex, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hdim j]
  refine congrArg _ (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg₂ (· • ·) rfl ?_
  exact turnEquiv_quadVertex (hT j p q) (hO j) (x := 2) (y := 3) (z := 1) (w := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Places

end ShortProofs.TuraevViroExtended
