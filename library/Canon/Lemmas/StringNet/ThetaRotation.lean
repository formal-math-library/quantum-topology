/-
Rotation of the theta graph in a spherical fusion category.
-/
import Canon.Lemmas.Pivotal.Rotation
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.StringNet.Loop

/-!
# Rotation of the theta graph

A strand coloured `Z` next to a strand coloured `I` is resolved into simple objects by morphisms
`c : Z ⊗ J ⟶ I` and `c' : I ⟶ Z ⊗ J`. Bending the strand `J` of such a vertex to the other side
and the strand `I` around gives morphisms `StringNet.thetaIn c : Iᘁ ⊗ Z ⟶ Jᘁ` and
`StringNet.thetaOut c' : Jᘁ ⟶ Iᘁ ⊗ Z`, which resolve the strand `Z` next to the strand `Iᘁ` on
its other side. In a spherical fusion category the bent vertices of a dual pair, summed over the
classes of simple objects with the dimensions as weights, resolve the identity of `Iᘁ ⊗ Z`; the
reason is that the trace of `c' ≫ c` on `I` and the trace of `thetaOut c' ≫ thetaIn c` on `Jᘁ`
are two ways to close the same theta graph on the sphere.

## Main results

* `StringNet.coevaluation_comp_whiskerLeft_thetaIn`, `StringNet.whiskerLeft_thetaOut_comp`: the
  bent vertices with the strand `I` bent back are the vertices with the strand `J` bent.
* `StringNet.scalarTrace_thetaOut_comp_thetaIn`: rotation of the theta graph.
* `StringNet.isDualPair_thetaOut_thetaIn`: the bent vertices of a dual pair for the trace
  pairing form a dual pair.
* `StringNet.sum_scalarDim_smul_sum_thetaIn_comp_thetaOut`: the completeness relation for the
  bent vertices.
-/

universe w v u

namespace TensorNetwork

variable {k : Type*} [CommRing k] {X Y X' Y' : Type*} [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
  {ι : Type*} [Fintype ι]

/-- The images of a dual pair of families under surjective linear maps `Φ` and `Ψ` form a dual
pair, in the other order, for every pairing `q` with `q (Ψ y) (Φ x) = p x y`. -/
theorem IsDualPair.map_flip {p : X →ₗ[k] Y →ₗ[k] k} {b : ι → X} {b' : ι → Y}
    (h : IsDualPair p b b') {q : Y' →ₗ[k] X' →ₗ[k] k} (Φ : X →ₗ[k] X') (Ψ : Y →ₗ[k] Y')
    (hΦ : Function.Surjective Φ) (hΨ : Function.Surjective Ψ)
    (hq : ∀ x y, q (Ψ y) (Φ x) = p x y) :
    IsDualPair q (fun i => Ψ (b' i)) (fun i => Φ (b i)) := by
  refine ⟨fun y' => ?_, fun x' => ?_⟩
  · obtain ⟨y, rfl⟩ := hΨ y'
    calc ∑ i, q (Ψ y) (Φ (b i)) • Ψ (b' i) = Ψ (∑ i, p (b i) y • b' i) := by
          simp only [hq, map_sum, map_smul]
      _ = Ψ y := by rw [h.2 y]
  · obtain ⟨x, rfl⟩ := hΦ x'
    calc ∑ i, q (Ψ (b' i)) (Φ x) • Φ (b i) = Φ (∑ i, p x (b' i) • b i) := by
          simp only [hq, map_sum, map_smul]
      _ = Φ x := by rw [h.1 x]

end TensorNetwork

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat TensorNetwork StateSum

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The vertex `c : Z ⊗ J ⟶ I` with its strand `J` bent up on the right and its strand `I` bent
down on the left. -/
def thetaIn {I J Z : C} (c : Z ⊗ J ⟶ I) : (Iᘁ : C) ⊗ Z ⟶ (Jᘁ : C) :=
  (Iᘁ : C) ◁ ((ρ_ Z).inv ≫ Z ◁ η_ J (Jᘁ : C) ≫ (α_ Z J (Jᘁ : C)).inv ≫ c ▷ (Jᘁ : C)) ≫
    (α_ (Iᘁ : C) I (Jᘁ : C)).inv ≫ ε_ I (Iᘁ : C) ▷ (Jᘁ : C) ≫ (λ_ (Jᘁ : C)).hom

/-- The bent vertex `thetaIn c` with the strand `I` bent back is the vertex `c` with the strand
`J` bent. -/
theorem coevaluation_comp_whiskerLeft_thetaIn {I J Z : C} (c : Z ⊗ J ⟶ I) :
    (λ_ Z).inv ≫ η_ I (Iᘁ : C) ▷ Z ≫ (α_ I (Iᘁ : C) Z).hom ≫ I ◁ thetaIn c =
      (ρ_ Z).inv ≫ Z ◁ η_ J (Jᘁ : C) ≫ (α_ Z J (Jᘁ : C)).inv ≫ c ▷ (Jᘁ : C) :=
  (tensorLeftHomEquiv Z I (Iᘁ : C) (Jᘁ : C)).apply_symm_apply
    (tensorRightHomEquiv Z J (Jᘁ : C) I c)

end Rigid

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The vertex `c' : I ⟶ Z ⊗ J` with its strand `J` bent down on the right, by the evaluation of
the pivotal structure, and its strand `I` bent up on the left, by the coevaluation of the pivotal
structure. -/
def thetaOut {I J Z : C} (c' : I ⟶ Z ⊗ J) : (Jᘁ : C) ⟶ (Iᘁ : C) ⊗ Z :=
  (λ_ (Jᘁ : C)).inv ≫ pivotalCoevaluation I ▷ (Jᘁ : C) ≫ (α_ (Iᘁ : C) I (Jᘁ : C)).hom ≫
    (Iᘁ : C) ◁ (c' ▷ (Jᘁ : C) ≫ (α_ Z J (Jᘁ : C)).hom ≫ Z ◁ pivotalEvaluation J ≫ (ρ_ Z).hom)

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The bent vertex `thetaOut c'` with the strand `I` bent back is the vertex `c'` with the
strand `J` bent. -/
theorem whiskerLeft_thetaOut_comp {I J Z : C} (c' : I ⟶ Z ⊗ J) :
    I ◁ thetaOut c' ≫ (α_ I (Iᘁ : C) Z).inv ≫ pivotalEvaluation I ▷ Z ≫ (λ_ Z).hom =
      c' ▷ (Jᘁ : C) ≫ (α_ Z J (Jᘁ : C)).hom ≫ Z ◁ pivotalEvaluation J ≫ (ρ_ Z).hom :=
  (tensorLeftHomEquiv (Jᘁ : C) (Iᘁ : C) I Z).symm_apply_apply
    ((tensorRightHomEquiv I (Jᘁ : C) J Z).symm c')

/-- Rotation of the theta graph: in a spherical category the trace of `thetaOut c' ≫ thetaIn c`
is the trace of `c' ≫ c`. -/
theorem leftTrace_thetaOut_comp_thetaIn [IsSpherical C] {I J Z : C} (c' : I ⟶ Z ⊗ J)
    (c : Z ⊗ J ⟶ I) :
    PivotalCategoryB.leftTrace (thetaOut c' ≫ thetaIn c) = PivotalCategoryB.leftTrace (c' ≫ c) := by
  rw [IsSpherical.leftTrace_eq_rightTrace (thetaOut c' ≫ thetaIn c),
    PivotalCategoryB.rightTrace_eq,
    ← Pivotal.rightTrace_eq_of_matesAgree (Jᘁ : C) J ((Jᘁ : C)ᘁ : C)
      (PivotalCategoryB.matesAgree_id_rightDual J),
    PivotalCategoryB.leftTrace_eq]
  exact (Pivotal.leftTrace_comp_eq_rightTrace_rotate (X' := (Iᘁ : C)) (Y' := (Jᘁ : C)) c' c).symm

end Pivotal

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- Bending the vertices `Z ⊗ J ⟶ I` is a linear bijection. -/
noncomputable def thetaInLinearEquiv (I J Z : C) :
    (Z ⊗ J ⟶ I) ≃ₗ[k] ((Iᘁ : C) ⊗ Z ⟶ (Jᘁ : C)) :=
  (Semisimple.tensorRightHomLinearEquiv (k := k) Z J (Jᘁ : C) I).trans
    (Semisimple.tensorLeftHomLinearEquiv (k := k) Z I (Iᘁ : C) (Jᘁ : C)).symm

/-- Bending the vertices `I ⟶ Z ⊗ J` is a linear bijection. -/
noncomputable def thetaOutLinearEquiv (I J Z : C) :
    (I ⟶ Z ⊗ J) ≃ₗ[k] ((Jᘁ : C) ⟶ (Iᘁ : C) ⊗ Z) :=
  (Semisimple.tensorRightHomLinearEquiv (k := k) I (Jᘁ : C) J Z).symm.trans
    (Semisimple.tensorLeftHomLinearEquiv (k := k) (Jᘁ : C) (Iᘁ : C) I Z)

omit [PivotalCategoryB C] in
/-- The linear rotation of an incoming vertex is the rotation. -/
@[simp]
theorem thetaInLinearEquiv_apply {I J Z : C} (c : Z ⊗ J ⟶ I) :
    thetaInLinearEquiv k I J Z c = thetaIn c :=
  rfl

/-- The linear rotation of an outgoing vertex is the rotation. -/
@[simp]
theorem thetaOutLinearEquiv_apply {I J Z : C} (c' : I ⟶ Z ⊗ J) :
    thetaOutLinearEquiv k I J Z c' = thetaOut c' :=
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Rotation of the theta graph, for the scalars of the traces. -/
theorem scalarTrace_thetaOut_comp_thetaIn [IsSpherical C] {I J Z : C} (c' : I ⟶ Z ⊗ J)
    (c : Z ⊗ J ⟶ I) :
    PivotalCategoryB.scalarTrace k (thetaOut c' ≫ thetaIn c) =
      PivotalCategoryB.scalarTrace k (c' ≫ c) := by
  rw [PivotalCategoryB.scalarTrace, PivotalCategoryB.scalarTrace,
    leftTrace_thetaOut_comp_thetaIn]

end Linear

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- In a fusion category the representative of a class of simple objects is isomorphic to the
right dual of the representative of the dual class. -/
theorem nonempty_out_iso_rightDual_out_dual (hC : IsFusion k C) (a : SimpleClass C) :
    Nonempty (a.out ≅ (((SimpleClass.dual k a).out)ᘁ : C)) := by
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k (SimpleClass.dual k a)
  rw [SimpleClass.dual_dual] at p
  exact ⟨rightDualIso p inferInstance⟩

omit [IsAlgClosed k] in
/-- The bent vertices of a dual pair of families of morphisms `Z ⊗ J ⟶ I` and `I ⟶ Z ⊗ J` for
the trace pairing, carried to an object `A` isomorphic to `Jᘁ`, form a dual pair of families of
morphisms `A ⟶ Iᘁ ⊗ Z` and `Iᘁ ⊗ Z ⟶ A` for the trace pairing. -/
theorem isDualPair_thetaOut_thetaIn (hC : IsFusion k C) {I J Z A : C} (ψ : A ≅ (Jᘁ : C))
    {ι : Type*} [Fintype ι] {c : ι → (Z ⊗ J ⟶ I)} {c' : ι → (I ⟶ Z ⊗ J)}
    (hc : IsDualPair (tracePairing (scalarTraceForm k) (Z ⊗ J) I) c c') :
    IsDualPair (tracePairing (scalarTraceForm k) A ((Iᘁ : C) ⊗ Z))
      (fun t => ψ.hom ≫ thetaOut (c' t)) (fun t => thetaIn (c t) ≫ ψ.inv) := by
  have hunit := hC.unit_end
  refine hc.map_flip
    ((Linear.rightComp k _ ψ.inv).comp (thetaInLinearEquiv k I J Z).toLinearMap)
    ((Linear.leftComp k _ ψ.hom).comp (thetaOutLinearEquiv k I J Z).toLinearMap)
    (fun f => ⟨(thetaInLinearEquiv k I J Z).symm (f ≫ ψ.hom), by simp⟩)
    (fun g => ⟨(thetaOutLinearEquiv k I J Z).symm (ψ.inv ≫ g), by simp⟩) fun x y => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, thetaInLinearEquiv_apply,
    thetaOutLinearEquiv_apply, Linear.rightComp_apply, Linear.leftComp_apply,
    tracePairing_apply, scalarTraceForm_apply k hunit]
  rw [Category.assoc, PivotalCategoryB.scalarTrace_comp_comm, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, scalarTrace_thetaOut_comp_thetaIn,
    PivotalCategoryB.scalarTrace_comp_comm]

/-- **The completeness relation for the bent vertices.** For every class `j` of simple objects
let `c j`, `c' j` be a dual pair of families of morphisms `Z ⊗ j.out ⟶ I` and `I ⟶ Z ⊗ j.out`
for the trace pairing. In a spherical fusion category the identity of `Iᘁ ⊗ Z` is the sum over
the classes `j` of the dimension of `j.out` times the sum of the composites of the bent
vertices through `(j.out)ᘁ`. -/
theorem sum_scalarDim_smul_sum_thetaIn_comp_thetaOut (hC : IsFusion k C)
    [Fintype (SimpleClass C)] (I Z : C) {ι : SimpleClass C → Type*} [∀ j, Fintype (ι j)]
    (c : ∀ j, ι j → (Z ⊗ j.out ⟶ I)) (c' : ∀ j, ι j → (I ⟶ Z ⊗ j.out))
    (hc : ∀ j, IsDualPair (tracePairing (scalarTraceForm k) (Z ⊗ j.out) I) (c j) (c' j)) :
    ∑ j, PivotalCategoryB.scalarDim k j.out • ∑ t, thetaIn (c j t) ≫ thetaOut (c' j t) =
      𝟙 ((Iᘁ : C) ⊗ Z) := by
  have hunit := hC.unit_end
  let ψ : ∀ a : SimpleClass C, a.out ≅ (((SimpleClass.dual k a).out)ᘁ : C) := fun a =>
    (nonempty_out_iso_rightDual_out_dual k hC a).some
  have key := sum_scalarDim_smul_sum_comp k hC ((Iᘁ : C) ⊗ Z)
    (ι := fun a => ι (SimpleClass.dual k a))
    (fun a t => (ψ a).hom ≫ thetaOut (c' (SimpleClass.dual k a) t))
    (fun a t => thetaIn (c (SimpleClass.dual k a) t) ≫ (ψ a).inv)
    (fun a => isDualPair_thetaOut_thetaIn k hC (ψ a) (hc (SimpleClass.dual k a)))
  have hd : ∀ a : SimpleClass C, PivotalCategoryB.scalarDim k (SimpleClass.dual k a).out =
      PivotalCategoryB.scalarDim k a.out := fun a => by
    rw [PivotalCategoryB.scalarDim_eq_of_iso k (ψ a),
      PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit]
  rw [← key, ← Equiv.sum_comp (SimpleClass.dual_involutive k (C := C)).toPerm]
  refine Finset.sum_congr rfl fun a _ => ?_
  change PivotalCategoryB.scalarDim k (SimpleClass.dual k a).out •
      ∑ t : ι (SimpleClass.dual k a), thetaIn (c (SimpleClass.dual k a) t) ≫
        thetaOut (c' (SimpleClass.dual k a) t) = _
  rw [hd]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Category.assoc, Iso.inv_hom_id_assoc]

end Fusion

end StringNet
