/-
The weight of a tetrahedron read in the places of a quadrilateral.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipTree
import Canon.Lemmas.TuraevViro.Extended.Composition.StateMaps

/-!
# The weight of a tetrahedron in its places

The weight of a tetrahedron of a relative complex is the weight of the recorded states of its
faces.  When the four corners are named by places, it is the negative weight in the places if the
tetrahedron is positive exactly when the renaming is even.  A state that records other labels
than those of its triangle has zero vertices.

## Main results

* `tetrahedronWeight_eq_tetScalar`: the weight at recorded states.
* `tetrahedronWeight_eq_weightAt`: the weight in the places.
* `modelState_eq_zero`: states with other labels.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork
open PreAbstractSimplicialComplex
open TuraevViro (label modelBasis modelDualBasis DiscClosure)
open TuraevViro.RelativeComplex (LabelledState)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex extendStates_of_labels_ne)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  [Fintype (SimpleClass C)]

/-- The weights of the model on recorded states. -/
abbrev recordedModel : LabelModel k (SimpleClass C) (StateIndex k C) :=
  categoryLabelModel (scalarTraceForm k) (fun j : SimpleClass C => j.out) (stateVec k)
    (stateCovec k) (isDualPair_stateVec k)

open Classical in
/-- **The weight of a tetrahedron at recorded states.** -/
theorem tetrahedronWeight_eq_tetScalar {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
    (P : Set (Fin 4 → Fin m)) (z : LabelledState k C L) (σ : L.OrdTetrahedron) :
    (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) P
        (fun e => label k (z.1 e)) z.2 σ =
      tetScalar (recordedModel k).gp (recordedModel k).gn P z.1
        (fun t => stateIndex k z.1 t (z.2 t)) σ := by
  have hb : ∀ t : L.OrdTriangle, stateVec k (z.1 t.edge0) (z.1 t.edge1) (z.1 t.edge2)
      (stateIndex k z.1 t (z.2 t)) =
        modelBasis k (label k (z.1 t.edge0)) (label k (z.1 t.edge1)) (label k (z.1 t.edge2))
          (z.2 t) := fun t => stateVec_mk k _ _ _ _
  have hb' : ∀ t : L.OrdTriangle, stateCovec k (z.1 t.edge0) (z.1 t.edge1) (z.1 t.edge2)
      (stateIndex k z.1 t (z.2 t)) =
        modelDualBasis k (label k (z.1 t.edge0)) (label k (z.1 t.edge1)) (label k (z.1 t.edge2))
          (z.2 t) := fun t => stateCovec_mk k _ _ _ _
  have htr : (sphericalTrace k : ∀ X : C, (X ⟶ X) →ₗ[k] k) = scalarTraceForm k :=
    sphericalTrace_eq_scalarTraceForm k
  symm
  unfold tetScalar Model.tetrahedronWeight
  by_cases h : σ.toFun ∈ P
  · rw [if_pos h, if_pos h]
    show posWeightₗ (scalarTraceForm k) _ _ _ _ _ _ (stateVec k _ _ _ _) (stateVec k _ _ _ _)
      (stateCovec k _ _ _ _) (stateCovec k _ _ _ _) = _
    erw [hb σ.face1, hb σ.face3, hb' σ.face0, hb' σ.face2]
    simp only [categoryModel, htr]
    exact ((repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (isDualPair_modelBasis (C := C) k (label k _) (label k _) (label k _))
      (isDualPair_modelBasis (C := C) k (label k _) (label k _) (label k _)) (tracePairing_modelDualBasis (C := C) k (label k _) (label k _) (label k _))
      (tracePairing_modelDualBasis (C := C) k (label k _) (label k _) (label k _)) _ _ _).trans
        (posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm
  · rw [if_neg h, if_neg h]
    show negWeightₗ (scalarTraceForm k) _ _ _ _ _ _ (stateVec k _ _ _ _) (stateVec k _ _ _ _)
      (stateCovec k _ _ _ _) (stateCovec k _ _ _ _) = _
    erw [hb σ.face0, hb σ.face2, hb' σ.face1, hb' σ.face3]
    simp only [categoryModel, htr]
    exact ((repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (isDualPair_modelBasis (C := C) k (label k _) (label k _) (label k _))
      (isDualPair_modelBasis (C := C) k (label k _) (label k _) (label k _)) (tracePairing_modelDualBasis (C := C) k (label k _) (label k _) (label k _))
      (tracePairing_modelDualBasis (C := C) k (label k _) (label k _) (label k _)) _ _ _).trans
        (negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm

open Classical in
/-- **The weight of a tetrahedron in the places** of its corners, `τ p` being the rank of the
corner in the place `p`. -/
theorem tetrahedronWeight_eq_weightAt [L₀ : LinearOrder (Fin 4)] {m : ℕ}
    {L : PreAbstractSimplicialComplex (Fin m)} (Q : Set (Fin 4 → Fin m)) (z : LabelledState k C L)
    (σ : L.OrdTetrahedron) (τ : Equiv.Perm (Fin 4))
    (hτ : ∀ p q : Fin 4, L₀.lt p q ↔ (τ p).val < (τ q).val)
    (hQ : σ.toFun ∈ Q ↔ Equiv.Perm.sign τ = 1)
    (χ : Fin 4 → Fin 4 → SimpleClass C) (s : Fin 4 → Fin 4 → Fin 4 → StateIndex k C)
    (hχ : ∀ (e : L.OrdEdge) (x y : Fin 4), e.1 = (σ.toFun (τ x), σ.toFun (τ y)) → z.1 e = χ x y)
    (hs : ∀ (t : L.OrdTriangle) (a b c : Fin 4),
      t.1 = (σ.toFun (τ a), σ.toFun (τ b), σ.toFun (τ c)) →
      s a b c = stateIndex k z.1 t (z.2 t)) :
    (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
        (fun e => label k (z.1 e)) z.2 σ =
      (modelEdges k χ).weightAt (modelState k χ s) false (id : Fin 4 → Fin 4)
        Function.injective_id := by
  rw [tetrahedronWeight_eq_tetScalar, weightAt_id_labelledState (fun j : SimpleClass C => j.out)
    (fun j => (j.outᘁ : C)) (fun _ => traceDualOfIso k (Iso.refl _)) (stateVec k) (stateCovec k)
    (scalarTraceForm_cyclic k) (isDualPair_stateVec k) (eq_of_scalarTraceForm k) false τ hτ χ s]
  have hsign : σ.toFun ∈ Qᶜ ↔ (false ^^ decide (Equiv.Perm.sign τ = -1)) = true := by
    rw [Set.mem_compl_iff, hQ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  unfold tetScalar
  by_cases hmem : σ.toFun ∈ Qᶜ
  case' pos => rw [if_pos hmem, if_pos (hsign.1 hmem)]
  case' neg => rw [if_neg hmem, if_neg (hsign.not.1 hmem)]
  all_goals
    congr 1
    all_goals first
      | exact hχ _ _ _ (by simp only [τ.apply_symm_apply]; rfl)
      | exact (hs _ _ _ _ (by simp only [τ.apply_symm_apply]; rfl)).symm

omit [Fintype (SimpleClass C)] in
/-- A state that records other labels than those of its triangle has zero vertices. -/
theorem modelState_eq_zero {V : Type*} [LinearOrder V] (χ : V → V → SimpleClass C)
    (s : V → V → V → StateIndex k C) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ a b c, a < b → b < c → ({a, b, c} : Set V) = {x, y, z} →
      (s a b c).labels ≠ (χ b c, χ a c, χ a b)) :
    modelState k χ s x y z hxy hxz hyz = 0 := by
  have key : ∀ a b c (hab : a < b) (hbc : b < c), ({a, b, c} : Set V) = {x, y, z} →
      increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
        (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) a b c hab hbc
          (s a b c) = 0 := fun a b c hab hbc hset => by
    have h₁ : stateVec k (χ b c) (χ a c) (χ a b) (s a b c) = 0 :=
      extendStates_of_labels_ne k _ (h a b c hab hbc hset)
    have h₂ : stateCovec k (χ b c) (χ a c) (χ a b) (s a b c) = 0 :=
      extendStates_of_labels_ne k _ (h a b c hab hbc hset)
    simp only [increasingState, h₁, h₂, Limits.comp_zero, Limits.zero_comp]
    rfl
  unfold modelState labelledState EdgeObjects.toOrder
  split_ifs
  all_goals
    beta_reduce
    rw [key _ _ _ _ _ (by ext; simp [or_comm, or_left_comm])]
    try simp [EdgeObjects.swapFirst, EdgeObjects.swapLast, TraceDual.bendR, TraceDual.bendL,
      TraceDual.unbendR, TraceDual.unbendL, Prod.ext_iff]

end ShortProofs.TuraevViroExtended
