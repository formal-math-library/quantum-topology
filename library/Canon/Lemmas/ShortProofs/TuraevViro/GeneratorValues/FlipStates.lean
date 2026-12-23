/-
The states of the state sum model in every order of the corners of a triangle.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipCorner
import Canon.Lemmas.ShortProofs.TuraevViro.RelativeMoves.UniformModel
import Canon.Lemmas.StateSum.DirectedLabels
import Canon.Lemmas.StateSum.SphericalTraceDual
import Canon.Lemmas.TuraevViro.Extended.Composition.StateBasis

/-!
# The states of the model on labelled directed edges

With a label on every pair of ordered vertices, the directed edge along the order carries the
representative of its label and the opposite one the dual.  Turning is then bending, the states
of the model extend to every order of the corners, and their vertices are the two vectors that a
triangle of either orientation gets in a triangulated surface.

## Main definitions

* `modelEdges`: the objects of the labelled directed edges.
* `stateVec`, `stateCovec`: the bases of the model on states that record their labels.
* `modelState`: the states in every order, from a recorded state for every triple.

## Main results

* `hasPivotalTurns_modelEdges`: turning is bending with these dualities.
* `isEquivariant_modelState`, `isDualPair_modelBasis`: the laws of the states.
* `cornerVertex_modelState_of_lt`, `cornerVertex_modelState_of_gt`: their vertices on increasing
  and on decreasing corners.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork StringNet
open ShortProofs.TuraevViroRelative (StateIndex extendStates extendStates_mk isDualPair_extendStates
  stateRank)
open TuraevViro (label modelBasis modelDualBasis)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [Preadditive C] [MonoidalPreadditive C] [IsSpherical C] in
/-- The coevaluation of the pivotal structure at a dual, seen from the object. -/
theorem pivotalCoevaluation_rightDual (X : C) :
    pivotalCoevaluation (Xᘁ : C) =
      η_ X (Xᘁ : C) ≫ (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) := by
  have hinv : (PivotalCategoryB.pivotalIso (Xᘁ : C)).inv =
      ((PivotalCategoryB.pivotalIso X).hom)ᘁ := by
    rw [← cancel_epi (PivotalCategoryB.pivotalIso (Xᘁ : C)).hom, Iso.hom_inv_id,
      PivotalCategoryB.pivotalIso_rightDual_hom_comp]
  rw [pivotalCoevaluation, hinv, coevaluation_comp_rightAdjointMate]

variable {V : Type*} [LinearOrder V] (χ : V → V → SimpleClass C)

/-- The objects of the directed edges: the representative of the label along the order, its dual
against it. -/
abbrev modelEdges : EdgeObjects (scalarTraceForm k (C := C)) V :=
  labelledEdges (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
    (fun _ => traceDualOfIso k (Iso.refl _)) χ

omit [IsAlgClosed k] [IsFusion k C] in
/-- The object of an edge along the order. -/
theorem modelObj_of_lt {x y : V} (h : x < y) : (modelEdges k χ).obj x y = (χ x y).out :=
  edgeObject_of_lt (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C)) χ h

omit [IsAlgClosed k] [IsFusion k C] in
/-- The object of an edge against the order. -/
theorem modelObj_of_gt {x y : V} (h : y < x) : (modelEdges k χ).obj x y = ((χ y x).outᘁ : C) :=
  edgeObject_of_gt (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C)) χ h

omit [IsAlgClosed k] [IsFusion k C] in
/-- Turning, along an identification of the objects, for data of an edge along the order. -/
theorem turnEquiv_ofEq {X A A' W : C} (hA : X = A) (hA' : (Xᘁ : C) = A') (ψ : 𝟙_ C ⟶ A ⊗ W) :
    turnEquiv A W ψ = ((traceDualOfIso k (Iso.refl (Xᘁ : C))).ofEq hA hA').η' ≫
      contractLeg ((traceDualOfIso k (Iso.refl (Xᘁ : C))).ofEq hA hA').ε ψ ▷ A := by
  subst hA hA'
  rw [turnEquiv_apply]
  simp only [TraceDual.ofEq, traceDualOfIso_η', traceDualOfIso_ε, contractLeg, Pivotal.bendLeft,
    pivotalCoevaluation, Iso.refl_inv, Iso.refl_hom, id_whiskerRight, Category.comp_id,
    Category.id_comp]

omit [IsAlgClosed k] [IsFusion k C] in
/-- Turning, along an identification of the objects, for data of an edge against the order. -/
theorem turnEquiv_ofEq_symm {X A A' W : C} (hA : (Xᘁ : C) = A) (hA' : X = A')
    (ψ : 𝟙_ C ⟶ A ⊗ W) :
    turnEquiv A W ψ = ((traceDualOfIso k (Iso.refl (Xᘁ : C))).symm.ofEq hA hA').η' ≫
      contractLeg ((traceDualOfIso k (Iso.refl (Xᘁ : C))).symm.ofEq hA hA').ε ψ ▷ A := by
  subst hA hA'
  rw [turnEquiv_apply, pivotalCoevaluation_rightDual]
  simp only [TraceDual.ofEq, TraceDual.symm, traceDualOfIso_η, traceDualOfIso_ε', Iso.refl_inv,
    Iso.refl_hom, contractLeg, Pivotal.bendLeft, MonoidalCategory.whiskerLeft_id,
    Category.comp_id, Category.id_comp, Category.assoc]
  refine congrArg (η_ X (Xᘁ : C) ≫ ·) ?_
  rw [← comp_whiskerRight]
  congr 1
  calc
    _ = 𝟙 _ ⊗≫ ((PivotalCategoryB.pivotalIso X).hom ▷ (𝟙_ C) ≫ ((Xᘁ : C)ᘁ : C) ◁ ψ) ⊗≫
        ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

omit [IsAlgClosed k] [IsFusion k C] in
/-- **Turning is bending with the dualities of the labelled edges.** -/
theorem hasPivotalTurns_modelEdges : HasPivotalTurns (modelEdges k χ) := fun x y h W ψ => by
  by_cases hxy : x < y
  · simp only [modelEdges, labelledEdges, dif_pos hxy]
    exact turnEquiv_ofEq k _ _ ψ
  · simp only [modelEdges, labelledEdges, dif_neg hxy]
    exact turnEquiv_ofEq_symm k _ _ ψ

omit [IsAlgClosed k] [IsFusion k C] [IsSpherical C] [PivotalCategoryB C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A corner vertex along identifications of its objects. -/
theorem cornerVertex_ofEq {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {A₀ B₀ D₀ D₀' A B D D' : C}
    (TD : TraceDual tr D₀ D₀') (h₁ : A = A₀) (h₂ : B = B₀) (h₃ : D = D₀) (h₄ : D' = D₀')
    (x : D₀ ⟶ A₀ ⊗ B₀) :
    (TD.ofEq h₃.symm h₄.symm).η ≫ (eqToHom h₃ ≫ x ≫ (eqToHom h₁.symm ⊗ₘ eqToHom h₂.symm)) ▷ D' ≫
        (α_ A B D').hom ≫ A ◁ B ◁ (ρ_ D').inv =
      (TD.η ≫ x ▷ D₀' ≫ (α_ A₀ B₀ D₀').hom ≫ A₀ ◁ B₀ ◁ (ρ_ D₀').inv) ≫
        (eqToHom h₁.symm ⊗ₘ (eqToHom h₂.symm ⊗ₘ (eqToHom h₄.symm ⊗ₘ 𝟙 _))) := by
  subst h₁ h₂ h₃ h₄
  simp [TraceDual.ofEq]

omit [IsAlgClosed k] [IsFusion k C] [IsSpherical C] [PivotalCategoryB C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A vertex of a reversed order along identifications of its objects. -/
theorem cornerVertex_reverse_ofEq {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
    {A₀ A₀' B₀ B₀' D₀ A A' B B' D : C} (TA : TraceDual tr A₀ A₀') (TB : TraceDual tr B₀ B₀')
    (h₁ : A = A₀) (h₁' : A' = A₀') (h₂ : B = B₀) (h₂' : B' = B₀') (h₃ : D = D₀)
    (w : A₀ ⊗ B₀ ⟶ D₀) :
    (TB.ofEq h₂.symm h₂'.symm).η' ≫ B' ◁ ((λ_ B).inv ≫
        (TA.ofEq h₁.symm h₁'.symm).η' ▷ B ≫ (α_ A' A B).hom ≫
        A' ◁ ((eqToHom h₁ ⊗ₘ eqToHom h₂) ≫ w ≫ eqToHom h₃.symm) ≫ A' ◁ (ρ_ D).inv) =
      (TB.η' ≫ B₀' ◁ ((λ_ B₀).inv ≫ TA.η' ▷ B₀ ≫ (α_ A₀' A₀ B₀).hom ≫ A₀' ◁ w ≫
        A₀' ◁ (ρ_ D₀).inv)) ≫
        (eqToHom h₂'.symm ⊗ₘ (eqToHom h₁'.symm ⊗ₘ (eqToHom h₃.symm ⊗ₘ 𝟙 _))) := by
  subst h₁ h₁' h₂ h₂' h₃
  simp [TraceDual.ofEq]

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The trace form is cyclic. -/
theorem scalarTraceForm_cyclic (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X) :
    scalarTraceForm k X (f ≫ g) = scalarTraceForm k Y (g ≫ f) :=
  scalarTraceForm_comp_comm k f g

omit [IsSpherical C] in
/-- A covector of the model takes the coordinate of its state. -/
theorem tracePairing_modelDualBasis [IsSpherical C] (a b c : {X : C // IsSimpleObject k X})
    (x : b.1 ⟶ a.1 ⊗ c.1) (j) :
    tracePairing (scalarTraceForm k) b.1 (a.1 ⊗ c.1) x (modelDualBasis k a b c j) =
      (modelBasis k a b c).repr x j := by
  have hb := TuraevViro.bijective_tracePairing_sphericalTrace k (a.1 ⊗ c.1) b.1
  have h : tracePairing (sphericalTrace k) (a.1 ⊗ c.1) b.1 (modelDualBasis k a b c j) x =
      (modelBasis k a b c).coord j x := by
    refine LinearMap.congr_fun ?_ x
    unfold modelDualBasis inverseOrZero
    rw [dif_pos hb]
    exact (LinearEquiv.ofBijective _ hb).apply_symm_apply _
  refine Eq.trans ?_ h
  rw [tracePairing_apply, tracePairing_apply, sphericalTrace_eq_scalarTraceForm]
  exact scalarTraceForm_comp_comm k _ _

/-- The basis of the model and its covectors form a dual pair. -/
theorem isDualPair_modelBasis (a b c : {X : C // IsSimpleObject k X}) :
    IsDualPair (tracePairing (scalarTraceForm k) b.1 (a.1 ⊗ c.1)) (modelBasis k a b c)
      (modelDualBasis k a b c) := by
  obtain ⟨e, e', he⟩ := exists_isDualPair_scalarTraceForm k ‹IsFusion k C› b.1 (a.1 ⊗ c.1)
  obtain ⟨W, hW, hW'⟩ := he.exists_dual_of_basis (modelBasis k a b c)
  have hi : modelDualBasis k a b c = W := funext fun j => by
    refine (TuraevViro.bijective_tracePairing_sphericalTrace k (a.1 ⊗ c.1) b.1).1
      (LinearMap.ext fun x => ?_)
    have h1 := tracePairing_modelDualBasis k a b c x j
    have h2 := hW' x j
    rw [sphericalTrace_eq_scalarTraceForm]
    simp only [tracePairing_apply] at h1 h2 ⊢
    rw [scalarTraceForm_comp_comm k, scalarTraceForm_comp_comm k (W j) x]
    exact h1.trans h2.symm
  rwa [hi]

/-- The basis vectors of the model, zero on the states that record other labels. -/
def stateVec (a b c : SimpleClass C) : StateIndex k C → (b.out ⟶ a.out ⊗ c.out) :=
  extendStates k (X := b.out ⟶ a.out ⊗ c.out)
    fun i => modelBasis k (label k a) (label k b) (label k c) i

/-- The dual covectors of the model, zero on the states that record other labels. -/
def stateCovec (a b c : SimpleClass C) : StateIndex k C → (a.out ⊗ c.out ⟶ b.out) :=
  extendStates k (X := a.out ⊗ c.out ⟶ b.out)
    fun i => modelDualBasis k (label k a) (label k b) (label k c) i

/-- Vectors and covectors are dual bases on the recorded states. -/
theorem isDualPair_stateVec [Fintype (SimpleClass C)] (a b c : SimpleClass C) :
    IsDualPair (tracePairing (scalarTraceForm k) b.out (a.out ⊗ c.out)) (stateVec k a b c)
      (stateCovec k a b c) :=
  isDualPair_extendStates k (isDualPair_modelBasis k (label k a) (label k b) (label k c))

/-- The vector of a recorded state. -/
theorem stateVec_mk (a b c : SimpleClass C) (i : Fin (stateRank k a b c)) :
    stateVec k a b c ⟨a, b, c, i⟩ = modelBasis k (label k a) (label k b) (label k c) i :=
  extendStates_mk k (X := b.out ⟶ a.out ⊗ c.out) _ i

/-- The covector of a recorded state. -/
theorem stateCovec_mk (a b c : SimpleClass C) (i : Fin (stateRank k a b c)) :
    stateCovec k a b c ⟨a, b, c, i⟩ = modelDualBasis k (label k a) (label k b) (label k c) i :=
  extendStates_mk k (X := a.out ⊗ c.out ⟶ b.out) _ i

/-- The states of the model in every order of the corners. -/
abbrev modelState (s : V → V → V → StateIndex k C) :
    ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → (modelEdges k χ).TriState x y z :=
  labelledState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
    (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) s

variable (s : V → V → V → StateIndex k C)

omit [IsSpherical C] in
/-- The trace form separates. -/
theorem eq_of_scalarTraceForm {X Y : C} (y y' : Y ⟶ X)
    (h : ∀ g : X ⟶ Y, scalarTraceForm k X (g ≫ y) = scalarTraceForm k X (g ≫ y')) : y = y' := by
  obtain ⟨b, b', hb⟩ := exists_isDualPair_scalarTraceForm k ‹IsFusion k C› X Y
  rw [← hb.2 y, ← hb.2 y']
  exact Finset.sum_congr rfl fun i _ => by rw [tracePairing_apply, tracePairing_apply, h]

/-- The states agree under the exchanges of corners. -/
theorem isEquivariant_modelState : (modelEdges k χ).IsEquivariant (modelState k χ s) :=
  EdgeObjects.isEquivariant_toOrder _ (scalarTraceForm_cyclic k) (eq_of_scalarTraceForm k) _

/-- The vertex of increasing corners is the vector of a negatively oriented triangle. -/
theorem cornerVertex_modelState_of_lt {x y z : V} (h : x < y) (h' : y < z)
    (i : Fin (stateRank k (χ y z) (χ x z) (χ x y)))
    (hi : s x y z = ⟨χ y z, χ x z, χ x y, i⟩) :
    cornerVertex (modelEdges k χ) (h.trans h').ne
        (modelState k χ s x y z h.ne (h.trans h').ne h'.ne) =
      (η_ (χ x z).out ((χ x z).outᘁ : C) ≫ modelBasis k (label k _) (label k _) (label k _) i ▷ ((χ x z).outᘁ : C) ≫
        (α_ _ _ _).hom ≫ (χ y z).out ◁ (χ x y).out ◁ (ρ_ ((χ x z).outᘁ : C)).inv) ≫
        (eqToHom (modelObj_of_lt k χ h').symm ⊗ₘ
          (eqToHom (modelObj_of_lt k χ h).symm ⊗ₘ
            (eqToHom (modelObj_of_gt k χ (h.trans h')).symm ⊗ₘ 𝟙 _))) := by
  rw [modelState, labelledState, EdgeObjects.toOrder_of_lt _ _ h h']
  simp only [cornerVertex, increasingState, modelEdges, labelledEdges, dif_pos (h.trans h'),
    hi, stateVec_mk]
  refine (cornerVertex_ofEq k (traceDualOfIso k (Iso.refl ((χ x z).outᘁ : C)))
    (modelObj_of_lt k χ h') (modelObj_of_lt k χ h) (modelObj_of_lt k χ (h.trans h'))
    (modelObj_of_gt k χ (h.trans h')) (modelBasis k (label k _) (label k _) (label k _) i)).trans ?_
  simp only [traceDualOfIso_η, Iso.refl_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rfl

/-- The vertex of decreasing corners is the vector of a positively oriented triangle. -/
theorem cornerVertex_modelState_of_gt {x y z : V} (h : x < y) (h' : y < z)
    (i : Fin (stateRank k (χ y z) (χ x z) (χ x y)))
    (hi : s x y z = ⟨χ y z, χ x z, χ x y, i⟩) :
    cornerVertex (modelEdges k χ) (h.trans h').ne'
        (modelState k χ s z y x h'.ne' (h.trans h').ne' h.ne') =
      (pivotalCoevaluation (χ x y).out ≫ ((χ x y).outᘁ : C) ◁ ((λ_ _).inv ≫
        pivotalCoevaluation (χ y z).out ▷ (χ x y).out ≫ (α_ _ _ _).hom ≫
        ((χ y z).outᘁ : C) ◁ modelDualBasis k (label k _) (label k _) (label k _) i ≫
        ((χ y z).outᘁ : C) ◁ (ρ_ (χ x z).out).inv)) ≫
        (eqToHom (modelObj_of_gt k χ h).symm ⊗ₘ
          (eqToHom (modelObj_of_gt k χ h').symm ⊗ₘ
            (eqToHom (modelObj_of_lt k χ (h.trans h')).symm ⊗ₘ 𝟙 _))) := by
  rw [cornerVertex_reverse (isEquivariant_modelState k χ s) h.ne (h.trans h').ne h'.ne,
    modelState, labelledState, EdgeObjects.toOrder_of_lt _ _ h h']
  simp only [increasingState, modelEdges, labelledEdges, dif_pos h, dif_pos h', hi, stateCovec_mk]
  refine (cornerVertex_reverse_ofEq k (traceDualOfIso k (Iso.refl ((χ y z).outᘁ : C)))
    (traceDualOfIso k (Iso.refl ((χ x y).outᘁ : C))) (modelObj_of_lt k χ h')
    (modelObj_of_gt k χ h') (modelObj_of_lt k χ h) (modelObj_of_gt k χ h)
    (modelObj_of_lt k χ (h.trans h')) (modelDualBasis k (label k _) (label k _) (label k _) i)).trans ?_
  simp only [traceDualOfIso_η', Iso.refl_inv, id_whiskerRight, Category.comp_id]
  rfl

end ShortProofs.TuraevViroExtended
