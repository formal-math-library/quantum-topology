/-
The state sum weights of graded vector spaces.
-/
import Canon.Lemmas.StateSum.Examples
import Canon.Lemmas.StateSum.InvariantBridge
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Pivotal

/-!
# The state sum weights of `Vec_G^ω`

The label model of the category `TensorCat.VecG k ω` of graded vector spaces, for the family of
the simple objects `δ_g`: every triple of labels has one state, given by the morphisms
`δ_b ⟶ δ_a ⊗ δ_c` and `δ_a ⊗ δ_c ⟶ δ_b` with matrix entry `1` when `b = a * c`, and the weights
of the two tetrahedra are the values of the cocycle.

* `TensorCat.VecG.labelModel k ω`: the label model.
* `TensorCat.VecG.labelModel_gp`, `TensorCat.VecG.labelModel_gn`: the weight of the positive
  tetrahedron with labels `a, b, c, d, e, f` on the edges `(01)`, `(02)`, `(12)`, `(23)`, `(13)`,
  `(03)` is `(ω d c a)⁻¹` if `b = c * a`, `e = d * c`, `f = d * b` and `f = e * a`, and zero
  otherwise; the weight of the negative one is `ω d c a` under the same condition.

No declaration of this file is a notion of a source.
-/

open CategoryTheory MonoidalCategory TensorNetwork PreAbstractSimplicialComplex

universe u v

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- Over a field, the trace form of the state sum sends an endomorphism of an object of
`Vec_G^ω` to the trace of its matrix. -/
theorem scalarTraceForm_eq {X : VecG k ω} (f : X ⟶ X) :
    StateSum.scalarTraceForm k X f = (mat f).trace := by
  unfold StateSum.scalarTraceForm
  rw [dif_pos unit_end]
  exact scalarTrace_eq f

open Classical in
/-- The morphism from `δ_b` to `δ_a ⊗ δ_c` whose matrix has the entry `1` when `b = a * c`, and
the zero morphism otherwise. -/
noncomputable def splitHom (a b c : G) : single k ω b ⟶ single k ω a ⊗ single k ω c :=
  ofMat (Matrix.of fun _ _ => if b = a * c then 1 else 0) fun _ _ h => if_neg h

open Classical in
/-- The morphism from `δ_a ⊗ δ_c` to `δ_b` whose matrix has the entry `1` when `a * c = b`, and
the zero morphism otherwise. -/
noncomputable def fuseHom (a b c : G) : single k ω a ⊗ single k ω c ⟶ single k ω b :=
  ofMat (Matrix.of fun _ _ => if a * c = b then 1 else 0) fun _ _ h => if_neg h

open Classical in
theorem mat_splitHom (a b c : G) (i : PUnit) (j : PUnit × PUnit) :
    mat (splitHom (k := k) (ω := ω) a b c) i j = if b = a * c then 1 else 0 := rfl

open Classical in
theorem mat_fuseHom (a b c : G) (i : PUnit × PUnit) (j : PUnit) :
    mat (fuseHom (k := k) (ω := ω) a b c) i j = if a * c = b then 1 else 0 := rfl

instance instUniqueιTensorSingle (a c : G) :
    Unique (Obj.ι (single k ω a ⊗ single k ω c)) :=
  ⟨⟨(PUnit.unit, PUnit.unit)⟩, fun _ => rfl⟩

instance instUniqueιTensorSingleLeft (a b c : G) :
    Unique (Obj.ι ((single k ω a ⊗ single k ω b) ⊗ single k ω c)) :=
  ⟨⟨((PUnit.unit, PUnit.unit), PUnit.unit)⟩, fun _ => rfl⟩

instance instUniqueιTensorSingleRight (a b c : G) :
    Unique (Obj.ι (single k ω a ⊗ (single k ω b ⊗ single k ω c))) :=
  ⟨⟨(PUnit.unit, (PUnit.unit, PUnit.unit))⟩, fun _ => rfl⟩

/-- The trace form of an endomorphism of `δ_g` is the entry of its matrix. -/
theorem scalarTraceForm_single (g : G) (f : single k ω g ⟶ single k ω g) :
    StateSum.scalarTraceForm k (single k ω g) f = mat f PUnit.unit PUnit.unit := by
  rw [scalarTraceForm_eq, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply]

/-- The two families of morphisms form a dual pair for the trace pairing. -/
theorem isDualPair_splitHom_fuseHom (a b c : G) :
    IsDualPair (StateSum.tracePairing (StateSum.scalarTraceForm k) (single k ω b)
        (single k ω a ⊗ single k ω c))
      (fun _ : Unit => splitHom a b c) (fun _ : Unit => fuseHom a b c) := by
  classical
  constructor
  · intro x
    rw [Fintype.sum_unique, StateSum.tracePairing_apply, scalarTraceForm_eq]
    refine hom_ext (X := single k ω b) (Y := single k ω a ⊗ single k ω c) ?_
    rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
    rw [mat_smul, Matrix.smul_apply, mat_splitHom, Matrix.trace, Fintype.sum_unique,
      Matrix.diag_apply, mat_comp_apply, Fintype.sum_unique, mat_fuseHom]
    by_cases h : b = a * c
    · rw [if_pos h, if_pos h.symm]
      simp
      rfl
    · rw [if_neg h, mat_eq_zero x (i := PUnit.unit) (j := (PUnit.unit, PUnit.unit)) h]
      simp
  · intro y
    rw [Fintype.sum_unique, StateSum.tracePairing_apply, scalarTraceForm_eq]
    refine hom_ext (X := single k ω a ⊗ single k ω c) (Y := single k ω b) ?_
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
    rw [mat_smul, Matrix.smul_apply, mat_fuseHom, Matrix.trace, Fintype.sum_unique,
      Matrix.diag_apply, mat_comp_apply, Fintype.sum_unique, mat_splitHom]
    by_cases h : b = a * c
    · rw [if_pos h, if_pos h.symm]
      simp
      rfl
    · rw [if_neg h, if_neg (Ne.symm h),
        mat_eq_zero y (i := (PUnit.unit, PUnit.unit)) (j := PUnit.unit) (Ne.symm h)]
      simp

variable (k ω) in
/-- The label model of `Vec_G^ω`: the labels are the elements of the group, the object of the
label `g` is `δ_g`, and every triple of labels has one state. -/
noncomputable def labelModel [Finite G] : StateSum.LabelModel k G Unit :=
  haveI : ∀ X Y : VecG k ω, Module.Finite k (X ⟶ Y) := finite_hom
  StateSum.categoryLabelModel (StateSum.scalarTraceForm k) (fun g : G => single k ω g)
    (fun a b c _ => splitHom a b c) (fun a b c _ => fuseHom a b c) isDualPair_splitHom_fuseHom

open Classical in
/-- The weight of the positive tetrahedron with labels `a, b, c, d, e, f` on the edges `(01)`,
`(02)`, `(12)`, `(23)`, `(13)`, `(03)`: the inverse of `ω d c a` when the four triangles satisfy
the cocycle condition, zero otherwise. -/
theorem labelModel_gp [Finite G] (a b c d e f : G) (i0 i1 i2 i3 : Unit) :
    (labelModel k ω).gp a b c d e f i0 i1 i2 i3 =
      if f = d * b ∧ b = c * a ∧ d * c = e ∧ e * a = f then (((ω.1 d c a)⁻¹ : kˣ) : k) else 0 := by
  change StateSum.scalarTraceForm k (single k ω f)
    ((splitHom d f b : single k ω f ⟶ single k ω d ⊗ single k ω b) ≫
      single k ω d ◁ (splitHom c b a : single k ω b ⟶ single k ω c ⊗ single k ω a) ≫
      (α_ (single k ω d) (single k ω c) (single k ω a)).inv ≫
      (fuseHom d e c : single k ω d ⊗ single k ω c ⟶ single k ω e) ▷ single k ω a ≫
      (fuseHom e f a : single k ω e ⊗ single k ω a ⟶ single k ω f)) = _
  rw [scalarTraceForm_single, mat_comp_apply, Fintype.sum_unique, mat_comp_apply,
    Fintype.sum_unique, mat_comp_apply, Fintype.sum_unique, mat_comp_apply, Fintype.sum_unique,
    mat_splitHom, mat_whiskerLeft, mat_splitHom, mat_associator_inv, mat_whiskerRight,
    mat_fuseHom, mat_fuseHom, if_pos rfl, if_pos rfl]
  change (if f = d * b then (1 : k) else 0) * ((if b = c * a then 1 else 0) *
    ((((ω.1 d c a)⁻¹ : kˣ) : k) * ((if d * c = e then 1 else 0) * if e * a = f then 1 else 0))) = _
  by_cases h : f = d * b ∧ b = c * a ∧ d * c = e ∧ e * a = f
  · obtain ⟨h1, h2, h3, h4⟩ := h
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos ⟨h1, h2, h3, h4⟩]
    ring
  · rw [if_neg h]
    rw [not_and_or, not_and_or, not_and_or] at h
    rcases h with h | h | h | h <;> simp [h]

open Classical in
/-- The weight of the negative tetrahedron: `ω d c a` when the four triangles satisfy the
cocycle condition, zero otherwise. -/
theorem labelModel_gn [Finite G] (a b c d e f : G) (i0 i1 i2 i3 : Unit) :
    (labelModel k ω).gn a b c d e f i0 i1 i2 i3 =
      if e = d * c ∧ f = e * a ∧ d * b = f ∧ c * a = b then ((ω.1 d c a : kˣ) : k) else 0 := by
  change StateSum.scalarTraceForm k (single k ω f)
    ((splitHom e f a : single k ω f ⟶ single k ω e ⊗ single k ω a) ≫
      (splitHom d e c : single k ω e ⟶ single k ω d ⊗ single k ω c) ▷ single k ω a ≫
      (α_ (single k ω d) (single k ω c) (single k ω a)).hom ≫
      single k ω d ◁ (fuseHom c b a : single k ω c ⊗ single k ω a ⟶ single k ω b) ≫
      (fuseHom d f b : single k ω d ⊗ single k ω b ⟶ single k ω f)) = _
  rw [scalarTraceForm_single, mat_comp_apply, Fintype.sum_unique, mat_comp_apply,
    Fintype.sum_unique, mat_comp_apply, Fintype.sum_unique, mat_comp_apply, Fintype.sum_unique,
    mat_splitHom, mat_whiskerRight, mat_splitHom, mat_associator_hom, mat_whiskerLeft,
    mat_fuseHom, mat_fuseHom, if_pos rfl, if_pos rfl]
  change (if f = e * a then (1 : k) else 0) * ((if e = d * c then 1 else 0) *
    (((ω.1 d c a : kˣ) : k) * ((if c * a = b then 1 else 0) * if d * b = f then 1 else 0))) = _
  by_cases h : e = d * c ∧ f = e * a ∧ d * b = f ∧ c * a = b
  · obtain ⟨h1, h2, h3, h4⟩ := h
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos ⟨h1, h2, h3, h4⟩]
    ring
  · rw [if_neg h]
    rw [not_and_or, not_and_or, not_and_or] at h
    rcases h with h | h | h | h <;> simp [h]

end VecG

end TensorCat
