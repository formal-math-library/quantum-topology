/-
The scalar weights of a fusion category with one index set for the states of all triangles.
-/
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StateSum.OneFour
import Canon.Lemmas.StateSum.PivotalSwap
import Canon.Lemmas.StateSum.SphericalTraceDual
import Canon.Lemmas.StateSum.TwoThree
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.Lemmas.StringNet.ThetaRotation
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.TuraevViro.Extended.StateVector

/-!
# A label model whose states record their labels

In the state sum of a relative complex the states of a triangle are numbers below the rank of
its space, which depends on the labels of its sides.  For the calculus of positional sums they
are recorded together with the three labels, so that all triangles have the same states, and
the chosen families vanish on the states with other labels.

## Main definitions

* `ShortProofs.TuraevViroRelative.StateIndex`: a state with the three labels of its sides.
* `ShortProofs.TuraevViroRelative.stateIndex`: the recorded state of a labelled triangle.

## Main results

* `ShortProofs.TuraevViroRelative.exists_labelModel`: a label model on these states with the
  weights of the tetrahedra of the category, its symmetry and the identities of the two moves.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroRelative

open CategoryTheory MonoidalCategory TensorCat StateSum TuraevViro TensorNetwork
  PreAbstractSimplicialComplex
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The rank of the space of a triangle with the labels `a`, `b`, `c`. -/
abbrev stateRank (a b c : SimpleClass C) : ℕ :=
  Module.finrank k ((categoryModel k C).H (label k a) (label k b) (label k c))

variable (C) in
/-- A state of a triangle together with the labels of its three sides. -/
abbrev StateIndex : Type u :=
  Σ a : SimpleClass C, Σ b : SimpleClass C, Σ c : SimpleClass C, Fin (stateRank k a b c)

/-- The recorded state of a triangle of a labelled complex. -/
abbrev stateIndex {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    [K.IsOrdered]
    (ℓ : K.OrdEdge → SimpleClass C) (t : K.OrdTriangle)
    (i : Fin (stateRank k (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))) : StateIndex k C :=
  ⟨ℓ t.edge0, ℓ t.edge1, ℓ t.edge2, i⟩

/-- The labels recorded by a state. -/
abbrev StateIndex.labels {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    (i : StateIndex k C) : SimpleClass C × SimpleClass C × SimpleClass C :=
  (i.1, i.2.1, i.2.2.1)

instance nonempty_stateIndex : Nonempty (StateIndex k C) := by
  let a := TensorCat.SimpleClass.unit k C
  obtain ⟨e⟩ : Nonempty (a.out ≅ 𝟙_ C) := Quotient.exact (Quotient.out_eq a)
  suffices 0 < stateRank k a a a from ⟨⟨a, a, a, ⟨0, this⟩⟩⟩
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  suffices (e.hom ≫ (λ_ (𝟙_ C)).inv ≫ (e.inv ⊗ₘ e.inv) : a.out ⟶ a.out ⊗ a.out) ≠ 0 by
    have : Nontrivial (a.out ⟶ a.out ⊗ a.out) := nontrivial_of_ne _ _ this
    exact Module.finrank_pos (R := k) (M := a.out ⟶ a.out ⊗ a.out)
  intro h
  have h' := congrArg (fun g => g ≫ (e.hom ⊗ₘ e.hom) ≫ (λ_ (𝟙_ C)).hom ≫ e.inv) h
  simp only [Category.assoc, CategoryTheory.Limits.zero_comp] at h'
  rw [reassoc_of% (tensorHom_comp_tensorHom e.inv e.inv e.hom e.hom)] at h'
  simp at h'
  exact id_nonzero a.out h'

open Classical in
/-- A family indexed by the states of given labels, extended by zero to all states. -/
def extendStates {a b c : SimpleClass C} {X : Type*} [Zero X] (f : Fin (stateRank k a b c) → X) :
    StateIndex k C → X :=
  Function.extend (fun i => (⟨a, b, c, i⟩ : StateIndex k C)) f 0

theorem injective_mkState (a b c : SimpleClass C) :
    Function.Injective fun i : Fin (stateRank k a b c) => (⟨a, b, c, i⟩ : StateIndex k C) := by
  intro i j h
  simpa using h

theorem extendStates_mk {a b c : SimpleClass C} {X : Type*} [Zero X]
    (f : Fin (stateRank k a b c) → X) (i : Fin (stateRank k a b c)) :
    extendStates k f ⟨a, b, c, i⟩ = f i :=
  (injective_mkState k a b c).extend_apply f 0 i

theorem labels_eq_of_extendStates_ne_zero {a b c : SimpleClass C} {X : Type*} [Zero X]
    {f : Fin (stateRank k a b c) → X} {i : StateIndex k C} (h : extendStates k f i ≠ 0) :
    i.labels = (a, b, c) := by
  by_contra hne
  refine h (Function.extend_apply' _ _ _ ?_)
  rintro ⟨j, rfl⟩
  exact hne rfl

theorem extendStates_of_labels_ne {a b c : SimpleClass C} {X : Type*} [Zero X]
    (f : Fin (stateRank k a b c) → X) {i : StateIndex k C} (hi : i.labels ≠ (a, b, c)) :
    extendStates k f i = 0 :=
  not_not.1 (mt (labels_eq_of_extendStates_ne_zero k) hi)

/-- A sum over the states that vanishes off given labels. -/
theorem sum_stateIndex [Fintype (SimpleClass C)] {a b c : SimpleClass C} {M : Type*}
    [AddCommMonoid M] (f : StateIndex k C → M) (hf : ∀ i, i.labels ≠ (a, b, c) → f i = 0) :
    ∑ i, f i = ∑ i : Fin (stateRank k a b c), f ⟨a, b, c, i⟩ := by
  refine (Finset.sum_of_injOn (fun i => ⟨a, b, c, i⟩) (injective_mkState k a b c).injOn
    (fun i _ => Finset.mem_univ _) (fun i _ hi => hf i fun hl => hi ?_) fun i _ => rfl).symm
  obtain ⟨a', b', c', j⟩ := i
  simp only [StateIndex.labels, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl, rfl⟩ := hl
  exact ⟨j, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩

/-- Extending a dual pair by zero keeps it dual. -/
theorem isDualPair_extendStates [Fintype (SimpleClass C)] {a b c : SimpleClass C}
    {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {p : X →ₗ[k] Y →ₗ[k] k} {e : Fin (stateRank k a b c) → X} {e' : Fin (stateRank k a b c) → Y}
    (h : IsDualPair p e e') :
    IsDualPair p (extendStates k e) (extendStates k e') := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [sum_stateIndex k _ fun i hi => by rw [extendStates_of_labels_ne k e hi, smul_zero]]
    simp only [extendStates_mk]
    exact h.1 x
  · rw [sum_stateIndex k _ fun i hi => by rw [extendStates_of_labels_ne k e' hi, smul_zero]]
    simp only [extendStates_mk]
    exact h.2 y

/-- **A label model of the category on recorded states.**  Its weights of labels are the
dimensions, its tetrahedron weights at recorded states are the coefficients of the model in the
chosen bases and vanish unless every state records the labels of the sides of its triangle, and
it has the symmetry and the two identities that make state sums invariant. -/
theorem exists_labelModel [Fintype (SimpleClass C)] :
    ∃ (M : LabelModel.{w, u, u, v} k (SimpleClass C) (StateIndex k C)) (D : M.SwapData),
      (∀ j, D.star j = SimpleClass.dual k j) ∧
      (∀ j, M.d j = PivotalCategoryB.scalarDim k j.out) ∧
      IsTwoThree M.d M.gp ∧ IsOneFour M.d M.gp M.gn ∧
      (∀ a b c d e f i₀ i₁ i₂ i₃, (M.gp a b c d e f i₀ i₁ i₂ i₃ ≠ 0 ∨
          M.gn a b c d e f i₀ i₁ i₂ i₃ ≠ 0) →
        i₀.labels = (d, e, c) ∧ i₁.labels = (d, f, b) ∧ i₂.labels = (e, f, a) ∧
          i₃.labels = (c, b, a)) ∧
      ∀ {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} (P : Set (Fin 4 → Fin m))
        (ℓ : L.OrdEdge → SimpleClass C) (s : ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t)
        (σ : L.OrdTetrahedron),
        tetScalar M.gp M.gn P ℓ (fun t => stateIndex k ℓ t (s t)) σ =
          (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) P
            (fun e => label k (ℓ e)) s σ := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have hC : IsFusion k C := inferInstance
  have hdual : ∀ a b c : SimpleClass C, ∃ W : Fin (stateRank k a b c) → (a.out ⊗ c.out ⟶ b.out),
      IsDualPair (tracePairing (scalarTraceForm k) b.out (a.out ⊗ c.out))
        (modelBasis k (label k a) (label k b) (label k c)) W ∧
      ∀ x i, tracePairing (scalarTraceForm k) b.out (a.out ⊗ c.out) x (W i) =
        (modelBasis k (label k a) (label k b) (label k c)).repr x i := fun a b c => by
    obtain ⟨e, e', he⟩ := exists_isDualPair_scalarTraceForm k hC b.out (a.out ⊗ c.out)
    exact he.exists_dual_of_basis (modelBasis k (label k a) (label k b) (label k c))
  choose W hW hW' using hdual
  let S : SimpleClass C → C := fun a => a.out
  let B : ∀ a b c : SimpleClass C, StateIndex k C → (S b ⟶ S a ⊗ S c) := fun a b c =>
    extendStates k (X := b.out ⟶ a.out ⊗ c.out)
      fun i => modelBasis k (label k a) (label k b) (label k c) i
  let B' : ∀ a b c : SimpleClass C, StateIndex k C → (S a ⊗ S c ⟶ S b) := fun a b c =>
    extendStates k (W a b c)
  have hB : ∀ a b c, IsDualPair (tracePairing (scalarTraceForm k) (S b) (S a ⊗ S c)) (B a b c)
      (B' a b c) := fun a b c => isDualPair_extendStates k (hW a b c)
  have hstar : Function.Involutive (SimpleClass.dual k (C := C)) := SimpleClass.dual_dual k
  have hiso : ∀ j, Nonempty (S (hstar.toPerm _ j) ≅ ((S j)ᘁ : C)) := fun j => by
    have h := StringNet.nonempty_out_iso_rightDual_out_dual k hC (SimpleClass.dual k j)
    rwa [SimpleClass.dual_dual] at h
  have hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
      scalarTraceForm k X (f ≫ g) = scalarTraceForm k Y (g ≫ f) :=
    fun _ _ f g => scalarTraceForm_comp_comm k f g
  have hsplit : IsSplittingFamily k S := isSplittingFamily_out k
  refine ⟨categoryLabelModel (scalarTraceForm k) S B B' hB,
    categoryLabelModel_swapData hcyc S (hstar.toPerm _)
      (fun j => traceDualOfIso k (hiso j).some) B B' hB,
    fun j => rfl, fun j => scalarTraceForm_id k hC.unit_end _,
    categoryLabelModel_isTwoThree _ hsplit B B' hB, ?_, ?_, ?_⟩
  · exact categoryLabelModel_isOneFour _ S B B' hsplit.exists_smul_id_eq hB
      (fun j => by
        rw [scalarTraceForm_id k hC.unit_end]
        exact scalarDim_ne_zero_of_isSimpleObject k hC.unit_end
          (isNonDegenerate_of_isFusion k hC)
          ((isSimpleObject_iff_simple_of_isSemisimple k j.out).2 inferInstance))
      (sum_scalarTraceForm_id_mul_finrank k hC.unit_end hsplit)
      (fun p r => sum_tr_id_smul_sum_comp _ hsplit (S p ⊗ S r) (fun q => B p q r)
        (fun q => B' p q r) (fun q => hB p q r))
  · intro a b c d e f i₀ i₁ i₂ i₃ h
    have hp : ∀ (x₁ : StateIndex k C) (x₀ x₂ x₃),
        (categoryLabelModel (scalarTraceForm k) S B B' hB).gp a b c d e f x₀ x₁ x₂ x₃ =
          posWeightₗ (scalarTraceForm k) (S a) (S b) (S c) (S d) (S e) (S f) (B d f b x₁)
            (B c b a x₃) (B' d e c x₀) (B' e f a x₂) := fun _ _ _ _ => rfl
    have hn : ∀ (x₁ : StateIndex k C) (x₀ x₂ x₃),
        (categoryLabelModel (scalarTraceForm k) S B B' hB).gn a b c d e f x₀ x₁ x₂ x₃ =
          negWeightₗ (scalarTraceForm k) (S a) (S b) (S c) (S d) (S e) (S f) (B d e c x₀)
            (B e f a x₂) (B' d f b x₁) (B' c b a x₃) := fun _ _ _ _ => rfl
    rw [hp, hn] at h
    have hzero : ∀ (x y z : SimpleClass C) (i : StateIndex k C), i.labels ≠ (x, y, z) →
        B x y z i = 0 ∧ B' x y z i = 0 := fun x y z i hi =>
      ⟨extendStates_of_labels_ne k _ hi, extendStates_of_labels_ne k _ hi⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hne <;>
      obtain ⟨h₁, h₂⟩ := hzero _ _ _ _ hne <;> simp [h₁, h₂, posWeight, negWeight] at h
  · intro m L P ℓ s σ
    have hb : ∀ t : L.OrdTriangle,
        B (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) (stateIndex k ℓ t (s t)) =
          modelBasis k (label k (ℓ t.edge0)) (label k (ℓ t.edge1)) (label k (ℓ t.edge2)) (s t) :=
      fun t => extendStates_mk k (X := (ℓ t.edge1).out ⟶ (ℓ t.edge0).out ⊗ (ℓ t.edge2).out) _ _
    have hb' : ∀ t : L.OrdTriangle,
        B' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) (stateIndex k ℓ t (s t)) =
          W (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) (s t) := fun t => extendStates_mk k _ _
    have htr : (sphericalTrace k : ∀ X : C, (X ⟶ X) →ₗ[k] k) = scalarTraceForm k :=
      sphericalTrace_eq_scalarTraceForm k
    unfold tetScalar Model.tetrahedronWeight
    by_cases h : σ.toFun ∈ P
    · rw [if_pos h, if_pos h]
      show posWeightₗ (scalarTraceForm k) _ _ _ _ _ _ (B _ _ _ _) (B _ _ _ _) (B' _ _ _ _)
        (B' _ _ _ _) = _
      erw [hb σ.face1, hb σ.face3, hb' σ.face0, hb' σ.face2]
      simp only [categoryModel, htr]
      exact ((repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (hW _ _ _) (hW _ _ _) (hW' _ _ _)
        (hW' _ _ _) _ _ _).trans (posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm
    · rw [if_neg h, if_neg h]
      show negWeightₗ (scalarTraceForm k) _ _ _ _ _ _ (B _ _ _ _) (B _ _ _ _) (B' _ _ _ _)
        (B' _ _ _ _) = _
      erw [hb σ.face0, hb σ.face2, hb' σ.face1, hb' σ.face3]
      simp only [categoryModel, htr]
      exact ((repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (hW _ _ _) (hW _ _ _) (hW' _ _ _)
        (hW' _ _ _) _ _ _).trans (negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm

end ShortProofs.TuraevViroRelative
