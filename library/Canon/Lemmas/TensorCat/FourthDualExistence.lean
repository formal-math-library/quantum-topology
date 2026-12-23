/-
Existence of the canonical isomorphism between the identity and the fourth dual of a fusion
category.
-/
import Canon.Lemmas.TensorCat.FourthDual
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TensorCat.DoubleDualMonoidal

/-!
# The fourth dual of a fusion category is trivial

A fusion category `C` over an algebraically closed field has a canonical isomorphism between
the identity functor and the fourth dual `X ↦ Xᘁᘁᘁᘁ`, compatible with the tensor product
(Etingof, Nikshych, Ostrik, *On fusion categories*, Theorem 2.6):
`TensorCat.exists_natural_tensor_iso_fourthDual`. No pivotal structure on `C` is assumed, and
nothing is assumed on the characteristic.

The proof uses traces only. An isomorphism `ψ : V ≅ Vᘁᘁ` makes `Vᘁ` a two-sided dual of `V`
and so gives two traces on the endomorphisms of `V`; it is balanced
(`TensorCat.IsBalancedIso`) when they agree.

* `TensorCat.IsBalancedIso.tensor`: balanced isomorphisms are closed under tensor products,
  because a trace over `X ⊗ Y` is an iterated partial trace and partial traces over different
  factors, on different sides, commute. This holds in every right rigid monoidal category.
* `TensorCat.stdIso`: isomorphisms `a c` of the representatives of the classes of simple
  objects with their double duals extend along direct sum decompositions to a natural family
  of isomorphisms `V ≅ Vᘁᘁ` (`TensorCat.comp_stdIso_hom`), in general not compatible with the
  tensor product. If each `a c` has the same quantum trace as the dual of its inverse, every
  member of the family is balanced (`TensorCat.isBalancedIso_stdIso`).
* `TensorCat.IsBalancedIso.comp_doubleMate_eq`: every balanced `ψ : V ≅ Vᘁᘁ` has the same
  composite `ψ ≫ ψᘁᘁ` as the member `s` of that family at `V`. The trace
  `f ↦ quantumTraceB (f ≫ s)` is cyclic and, the dimensions of the simple objects being nonzero,
  nondegenerate (`TensorCat.eq_zero_of_quantumTrace_comp_stdIso`); the two traces of `ψ` then
  force `ψ ≫ s⁻¹` to be its own inverse.

The canonical isomorphism is `g_V = s ≫ sᘁᘁ` (`TensorCat.stdFourthIso`). It is natural because
`s` is; on `X ⊗ Y` the isomorphism that the comparison of double duals turns into `s_X ⊗ s_Y`
is balanced, so its composite with its double dual is `g_{X ⊗ Y}`, which is the compatibility
with the tensor product.

For such a family `g`, an isomorphism `ψ : V ≅ Vᘁᘁ` satisfies `ψ ≫ ψᘁᘁ = g` exactly when it
is balanced (`TensorCat.isBalancedIso_iff_comp_doubleMate_eq`), and every object has one
(`TensorCat.exists_iso_comp_doubleMate_eq`).

There is also a natural family of isomorphisms `t : V ≅ Vᘁᘁ` of quantum trace `1` on simple objects
(`TensorCat.exists_natural_iso_quantumTrace_eq_one`), and `g` is `t` followed by the inverse of the
dual of `t` (`TensorCat.hom_eq_comp_mate_inv`).
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

section DoubleDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C]

/-- The double dual of a zero morphism. -/
theorem doubleDual_zero (X Y : C) : (((0 : X ⟶ Y)ᘁ)ᘁ) = 0 := by
  have h := rightAdjointMate_sum (∅ : Finset Empty) (fun _ => (0 : X ⟶ Y))
  rw [Finset.sum_empty, Finset.sum_empty] at h
  rw [h]
  have h' := rightAdjointMate_sum (∅ : Finset Empty) (fun _ => (0 : (Yᘁ : C) ⟶ (Xᘁ : C)))
  rw [Finset.sum_empty, Finset.sum_empty] at h'
  exact h'

/-- The double dual of a finite sum. -/
theorem doubleDual_sum {X Y : C} {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) :
    ((∑ j ∈ s, f j)ᘁ)ᘁ = ∑ j ∈ s, ((f j)ᘁ)ᘁ := by
  rw [rightAdjointMate_sum, rightAdjointMate_sum]

end DoubleDual

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An isomorphism `ψ : V ≅ Vᘁᘁ` is balanced when the two traces that it defines on the
endomorphisms of `V` agree: the quantum trace of `f ≫ ψ` is the quantum trace of the dual of
`ψ⁻¹ ≫ f`, for every endomorphism `f` of `V`. -/
def IsBalancedIso {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) : Prop :=
  ∀ f : V ⟶ V, quantumTraceB (f ≫ ψ.hom) = quantumTraceB ((ψ.inv ≫ f)ᘁ)

/-- The quantum trace of `f ≫ ψ`, for `ψ : X ≅ Xᘁᘁ`, is the right trace of `f` for the
two-sided dual `Xᘁ` whose second pairing is given by `ψ`. -/
theorem quantumTrace_comp_hom_eq_rightTrace {X : C} (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (f : X ⟶ X) :
    quantumTraceB (f ≫ ψ.hom) =
      @Pivotal.rightTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψ) f := by
  unfold Pivotal.rightTrace quantumTraceB
  change _ = η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ ψ.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
  simp

/-- The quantum trace of the dual of `ψ⁻¹ ≫ f`, for `ψ : X ≅ Xᘁᘁ`, is the left trace of `f`
for the two-sided dual `Xᘁ` whose second pairing is given by `ψ`. -/
theorem quantumTrace_mate_inv_comp_eq_leftTrace {X : C} (ψ : X ≅ ((Xᘁ : C)ᘁ : C))
    (f : X ⟶ X) :
    quantumTraceB ((ψ.inv ≫ f)ᘁ) =
      @Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψ) f := by
  unfold Pivotal.leftTrace
  rw [quantumTrace_mate_eq_loop]
  change _ = (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv) ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C)
  simp

/-- **Balanced isomorphisms are closed under tensor products.** If `ψ : X ≅ Xᘁᘁ` and
`φ : Y ≅ Yᘁᘁ` are balanced, so is the isomorphism `Ψ : X ⊗ Y ≅ (X ⊗ Y)ᘁᘁ` which the canonical
comparison of double duals turns into `ψ ⊗ φ`: each of its two traces is an iterated partial
trace, and partial traces over different factors on different sides commute. -/
theorem IsBalancedIso.tensor {X Y : C} {ψ : X ≅ ((Xᘁ : C)ᘁ : C)} {φ : Y ≅ ((Yᘁ : C)ᘁ : C)}
    {Ψ : X ⊗ Y ≅ (((X ⊗ Y)ᘁ : C)ᘁ : C)} (hψ : IsBalancedIso ψ) (hφ : IsBalancedIso φ)
    (h : Ψ.hom ≫ doubleDualTensorHom X Y = ψ.hom ⊗ₘ φ.hom) : IsBalancedIso Ψ := by
  intro f
  let pX : ExactPairing (Xᘁ : C) X := exactPairingCongrRight ψ
  let pY : ExactPairing (Yᘁ : C) Y := exactPairingCongrRight φ
  have hX : ∀ g : X ⟶ X, Pivotal.rightTrace X (Xᘁ : C) g = Pivotal.leftTrace X (Xᘁ : C) g :=
    fun g => by
      rw [← quantumTrace_comp_hom_eq_rightTrace, ← quantumTrace_mate_inv_comp_eq_leftTrace]
      exact hψ g
  have hY : ∀ g : Y ⟶ Y, Pivotal.rightTrace Y (Yᘁ : C) g = Pivotal.leftTrace Y (Yᘁ : C) g :=
    fun g => by
      rw [← quantumTrace_comp_hom_eq_rightTrace, ← quantumTrace_mate_inv_comp_eq_leftTrace]
      exact hφ g
  have hF : Pivotal.rightTrace (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) f =
      Pivotal.leftTrace (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) f := by
    rw [Pivotal.rightTrace_tensor Y (Yᘁ : C) f, hX,
      ← Pivotal.rightTrace_leftPartialTrace X (Xᘁ : C) Y (Yᘁ : C) f, hY,
      ← Pivotal.leftTrace_tensor X (Xᘁ : C) f]
  -- the evaluation of the tensor pairing, through the pairing of the double duals
  have hεX : ε_ (Xᘁ : C) X = ψ.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := rfl
  have hεY : ε_ (Yᘁ : C) Y = φ.hom ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) := rfl
  have hE : ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y) =
      (ψ.hom ⊗ₘ φ.hom) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) := by
    rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation, tensorHom_def', hεX, hεY]
    calc
      _ = 𝟙 _ ⊗≫ X ◁ ((φ.hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
            (X ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C)) ≫
              ψ.hom ▷ (𝟙_ C ⊗ (Xᘁ : C))) ⊗≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
        monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((φ.hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
            (ψ.hom ▷ ((((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ⊗ (Xᘁ : C)) ≫
              ((Xᘁ : C)ᘁ : C) ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C))) ⊗≫
            ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
        rw [whisker_exchange]
      _ = _ := by
        monoidal
  have hdd : doubleDualTensorHom X Y ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) =
      (((X ⊗ Y)ᘁ : C)ᘁ : C) ◁ (rightDualTensorIso X Y).inv ≫
        ε_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) :=
    Pivotal.RigidDuals.doubleDual_comparison_evaluation X Y
  -- the evaluation of the tensor pairing, through the chosen dual of `X ⊗ Y`
  have hT : ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y) =
      (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ Ψ.hom ▷ ((X ⊗ Y)ᘁ : C) ≫
        ε_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) := by
    rw [hE, ← h, comp_whiskerRight, Category.assoc, hdd, ← Category.assoc, ← Category.assoc,
      whisker_exchange]
  have hη : η_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv =
      η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) :=
    Pivotal.RigidDuals.coevaluation_comp_whiskerLeft_rightDualIso_inv
      (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))
  have hA : quantumTraceB (f ≫ Ψ.hom) =
      Pivotal.rightTrace (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) f := by
    unfold Pivotal.rightTrace quantumTraceB
    rw [hT, ← hη]
    simp only [Category.assoc, comp_whiskerRight]
    rw [← whisker_exchange_assoc]
  -- the coevaluation of the tensor pairing, through the chosen dual of `X ⊗ Y`
  have hC : η_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y) =
      (η_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) ≫ ((X ⊗ Y)ᘁ : C) ◁ Ψ.inv) ≫
        (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) :=
    ExactPairing.coevaluation_eq_of_evaluation_eq
      (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X pY pX)
      (@exactPairingCongrLeft C _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
        (exactPairingCongrRight Ψ) (rightDualTensorIso X Y).symm) hT
  have hD : (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) =
      ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) :=
    Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation
      (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))
  have hB : quantumTraceB ((Ψ.inv ≫ f)ᘁ) =
      Pivotal.leftTrace (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) f := by
    unfold Pivotal.leftTrace
    rw [quantumTrace_mate_eq_loop, hC, ← hD]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [whisker_exchange_assoc]
  rw [hA, hB, hF]

end Tensor

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

include k in
/-- Any isomorphisms of the representatives of the classes of simple objects with their double
duals are natural with respect to the morphisms between representatives. -/
theorem comp_hom_out (a : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C))
    {c c' : SimpleClass C} (u : c.out ⟶ c'.out) :
    u ≫ (a c').hom = (a c).hom ≫ (uᘁ)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  by_cases h : c = c'
  · subst h
    obtain ⟨t, rfl⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k c.out) u
    rw [rightAdjointMate_smul, rightAdjointMate_smul, doubleDual_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id]
  · let _ := IsLocallyFinite.toAbelian k C
    have h0 : u = 0 := SimpleClass.homOrthogonal_out.eq_zero h u
    rw [h0, doubleDual_zero, Limits.zero_comp, Limits.comp_zero]


/-- The morphism `V ⟶ Vᘁᘁ` assembled, along a decomposition `D` of `V` into representatives of
classes of simple objects, from isomorphisms `a` of the representatives with their double
duals. -/
noncomputable def stdHom (a : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C)) {V : C}
    (D : Decomposition (fun c : SimpleClass C => c.out) V) : V ⟶ ((Vᘁ : C)ᘁ : C) :=
  ∑ j, D.π j ≫ (a (D.idx j)).hom ≫ ((D.ι j)ᘁ)ᘁ

/-- The morphism `Vᘁᘁ ⟶ V` assembled from the inverses of the isomorphisms `a`; it is inverse
to `TensorCat.stdHom`. -/
noncomputable def stdInv (a : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C)) {V : C}
    (D : Decomposition (fun c : SimpleClass C => c.out) V) : ((Vᘁ : C)ᘁ : C) ⟶ V :=
  ∑ j, ((D.π j)ᘁ)ᘁ ≫ (a (D.idx j)).inv ≫ D.ι j

variable (a : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C))

include k in
/-- The assembled morphisms are natural: a morphism `f : V ⟶ W` commutes with them, for any
decompositions of `V` and `W`. -/
theorem comp_stdHom {V W : C} (D : Decomposition (fun c : SimpleClass C => c.out) V)
    (E : Decomposition (fun c : SimpleClass C => c.out) W) (f : V ⟶ W) :
    f ≫ stdHom a E = stdHom a D ≫ (fᘁ)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  unfold stdHom
  have hL : ∀ l, f ≫ E.π l ≫ (a (E.idx l)).hom ≫ ((E.ι l)ᘁ)ᘁ =
      ∑ j, D.π j ≫ (a (D.idx j)).hom ≫ ((D.ι j ≫ f ≫ E.π l)ᘁ)ᘁ ≫ ((E.ι l)ᘁ)ᘁ := by
    intro l
    conv_lhs => rw [← D.total_comp (f ≫ E.π l ≫ (a (E.idx l)).hom ≫ ((E.ι l)ᘁ)ᘁ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have key := comp_hom_out k a (D.ι j ≫ f ≫ E.π l)
    calc D.π j ≫ D.ι j ≫ f ≫ E.π l ≫ (a (E.idx l)).hom ≫ ((E.ι l)ᘁ)ᘁ
        = D.π j ≫ ((D.ι j ≫ f ≫ E.π l) ≫ (a (E.idx l)).hom) ≫ ((E.ι l)ᘁ)ᘁ := by
          simp only [Category.assoc]
      _ = D.π j ≫ (a (D.idx j)).hom ≫ ((D.ι j ≫ f ≫ E.π l)ᘁ)ᘁ ≫ ((E.ι l)ᘁ)ᘁ := by
          rw [key, Category.assoc]
  have hR : ∀ j, D.π j ≫ (a (D.idx j)).hom ≫ ((D.ι j)ᘁ)ᘁ ≫ (fᘁ)ᘁ =
      ∑ l, D.π j ≫ (a (D.idx j)).hom ≫ ((D.ι j ≫ f ≫ E.π l)ᘁ)ᘁ ≫ ((E.ι l)ᘁ)ᘁ := by
    intro j
    rw [← doubleDual_comp, ← E.comp_total (D.ι j ≫ f), doubleDual_sum]
    simp only [Preadditive.comp_sum, doubleDual_comp, Category.assoc]
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun l _ => hL l, Finset.sum_congr rfl fun j _ => hR j,
    Finset.sum_comm]

include k in
/-- The assembled morphism does not depend on the decomposition. -/
theorem stdHom_eq {V : C} (D E : Decomposition (fun c : SimpleClass C => c.out) V) :
    stdHom a D = stdHom a E := by
  have h := comp_stdHom k a E D (𝟙 V)
  rw [Category.id_comp, doubleDual_id, Category.comp_id] at h
  exact h

omit [IsAlgClosed k] in
include k in
/-- `TensorCat.stdInv` is a right inverse of `TensorCat.stdHom`. -/
theorem stdHom_comp_stdInv {V : C} (D : Decomposition (fun c : SimpleClass C => c.out) V) :
    stdHom a D ≫ stdInv a D = 𝟙 V := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  unfold stdHom stdInv
  rw [Preadditive.sum_comp, ← D.total]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · have h : ((D.ι j)ᘁ)ᘁ ≫ ((D.π j)ᘁ)ᘁ = 𝟙 _ := by
      rw [← doubleDual_comp, D.ι_π, doubleDual_id]
    simp only [Category.assoc]
    rw [reassoc_of% h, Iso.hom_inv_id_assoc]
  · intro l _ hl
    have h : ((D.ι j)ᘁ)ᘁ ≫ ((D.π l)ᘁ)ᘁ = 0 := by
      rw [← doubleDual_comp, D.ι_π_ne j l (Ne.symm hl), doubleDual_zero]
    simp only [Category.assoc]
    rw [reassoc_of% h, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [IsAlgClosed k] in
include k in
/-- `TensorCat.stdInv` is a left inverse of `TensorCat.stdHom`. -/
theorem stdInv_comp_stdHom {V : C} (D : Decomposition (fun c : SimpleClass C => c.out) V) :
    stdInv a D ≫ stdHom a D = 𝟙 (((Vᘁ : C)ᘁ : C)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  unfold stdHom stdInv
  rw [Preadditive.sum_comp, ← doubleDual_id, ← D.total, doubleDual_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · simp only [Category.assoc]
    rw [reassoc_of% D.ι_π j, Iso.inv_hom_id_assoc, doubleDual_comp]
  · intro l _ hl
    simp only [Category.assoc]
    rw [reassoc_of% D.ι_π_ne j l (Ne.symm hl), Limits.zero_comp, Limits.comp_zero,
      Limits.comp_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h


/-- The representative of a class of simple objects, decomposed as itself. -/
noncomputable def outDecomposition (c : SimpleClass C) :
    Decomposition (fun c : SimpleClass C => c.out) c.out where
  n := 1
  idx := fun _ => c
  ι := fun _ => 𝟙 _
  π := fun _ => 𝟙 _
  ι_π := fun _ => Category.id_comp _
  ι_π_ne := fun j j' h => absurd (Subsingleton.elim j j') h
  total := by simp

/-- The isomorphism `V ≅ Vᘁᘁ` assembled from isomorphisms `a` of the representatives of the
classes of simple objects with their double duals. -/
noncomputable def stdIso (V : C) : V ≅ ((Vᘁ : C)ᘁ : C) where
  hom := stdHom a (Classical.choice
    (nonempty_decomposition_out k V))
  inv := stdInv a (Classical.choice
    (nonempty_decomposition_out k V))
  hom_inv_id := stdHom_comp_stdInv k a _
  inv_hom_id := stdInv_comp_stdHom k a _

/-- The assembled isomorphisms are natural. -/
theorem comp_stdIso_hom {V W : C} (f : V ⟶ W) :
    f ≫ (stdIso k a W).hom = (stdIso k a V).hom ≫ (fᘁ)ᘁ :=
  comp_stdHom k a _ _ f

/-- The inverses of the assembled isomorphisms are natural. -/
theorem stdIso_inv_comp {V W : C} (f : V ⟶ W) :
    (fᘁ)ᘁ ≫ (stdIso k a W).inv = (stdIso k a V).inv ≫ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← comp_stdIso_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- On the representative of a class the assembled isomorphism is the given one. -/
theorem stdIso_hom_out (c : SimpleClass C) : (stdIso k a c.out).hom = (a c).hom := by
  have h : (stdIso k a c.out).hom = stdHom a (outDecomposition c) := stdHom_eq k a _ _
  rw [h]
  change ∑ _j : Fin 1, 𝟙 c.out ≫ (a c).hom ≫ ((𝟙 c.out)ᘁ)ᘁ = _
  rw [Fin.sum_univ_one, doubleDual_id, Category.id_comp, Category.comp_id]


/-- On the representative of a class the inverse of the assembled isomorphism is the inverse
of the given one. -/
theorem stdIso_inv_out (c : SimpleClass C) : (stdIso k a c.out).inv = (a c).inv := by
  rw [← cancel_epi (stdIso k a c.out).hom, Iso.hom_inv_id, stdIso_hom_out, Iso.hom_inv_id]

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C] in
/-- Cyclicity of the quantum trace of a dual morphism: a morphism `u : A ⟶ B` passes from the
back to the front as its double dual. -/
theorem quantumTrace_mate_comp {A B : C} (u : A ⟶ B) (m : ((Bᘁ : C)ᘁ : C) ⟶ A) :
    quantumTraceB ((m ≫ u)ᘁ) = quantumTraceB (((uᘁ)ᘁ ≫ m)ᘁ) := by
  rw [quantumTrace_mate_eq_loop, quantumTrace_mate_eq_loop,
    coevaluation_whiskerLeft_comp_evaluation]

/-- If the given isomorphisms of the representatives have equal quantum traces of themselves
and of the duals of their inverses, every assembled isomorphism is balanced. -/
theorem isBalancedIso_stdIso
    (ha : ∀ c : SimpleClass C, quantumTraceB (a c).hom = quantumTraceB ((a c).invᘁ)) (V : C) :
    IsBalancedIso (stdIso k a V) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨D⟩ := nonempty_decomposition_out k V
  intro f
  have hL : ∀ j, quantumTraceB (D.π j ≫ D.ι j ≫ f ≫ (stdIso k a V).hom) =
      quantumTraceB (((stdIso k a V).inv ≫ f ≫ D.π j ≫ D.ι j)ᘁ) := by
    intro j
    obtain ⟨t, ht⟩ := exists_smul_id_eq
      (IsLocallyFinite.bijective_algebraMap_end k (D.idx j).out) (D.ι j ≫ f ≫ D.π j)
    have h1 : quantumTraceB (D.π j ≫ D.ι j ≫ f ≫ (stdIso k a V).hom) =
        t • quantumTraceB (a (D.idx j)).hom := by
      rw [quantumTrace_comp, Category.assoc, Category.assoc, ← comp_stdIso_hom,
        ← Category.assoc, ← Category.assoc, Category.assoc (D.ι j), ← ht, Linear.smul_comp,
        Category.id_comp, quantumTrace_const_smul, stdIso_hom_out]
    have h2 : quantumTraceB (((stdIso k a V).inv ≫ f ≫ D.π j ≫ D.ι j)ᘁ) =
        t • quantumTraceB ((a (D.idx j)).invᘁ) := by
      rw [← Category.assoc, ← Category.assoc, quantumTrace_mate_comp, Category.assoc,
        ← Category.assoc, stdIso_inv_comp, Category.assoc, ← ht, Linear.comp_smul,
        Category.comp_id, rightAdjointMate_smul, quantumTrace_const_smul, stdIso_inv_out]
    rw [h1, h2, ha]
  calc quantumTraceB (f ≫ (stdIso k a V).hom)
      = ∑ j, quantumTraceB (D.π j ≫ D.ι j ≫ f ≫ (stdIso k a V).hom) := by
        rw [← quantumTrace_sum, D.total_comp]
    _ = ∑ j, quantumTraceB (((stdIso k a V).inv ≫ f ≫ D.π j ≫ D.ι j)ᘁ) :=
        Finset.sum_congr rfl fun j _ => hL j
    _ = quantumTraceB (((stdIso k a V).inv ≫ f)ᘁ) := by
        rw [← quantumTrace_sum, ← rightAdjointMate_sum]
        congr 2
        conv_rhs => rw [← D.comp_total ((stdIso k a V).inv ≫ f)]
        simp only [Category.assoc]


/-- The trace `f ↦ quantumTraceB (f ≫ s)` of the assembled isomorphism `s` is nondegenerate: an
endomorphism `n` of `V` with `quantumTraceB (f ≫ n ≫ s) = 0` for every `f` is zero. -/
theorem eq_zero_of_quantumTrace_comp_stdIso {V : C} (n : V ⟶ V)
    (h : ∀ f : V ⟶ V, quantumTraceB (f ≫ n ≫ (stdIso k a V).hom) = 0) : n = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  let _ := IsLocallyFinite.toAbelian k C
  obtain ⟨D⟩ := nonempty_decomposition_out k V
  have key : ∀ j l, D.ι j ≫ n ≫ D.π l = 0 := by
    intro j l
    by_contra hne
    have hiso : IsIso (D.ι j ≫ n ≫ D.π l) := isIso_of_hom_simple hne
    obtain ⟨v, hv⟩ : ∃ v, v ≫ D.ι j ≫ n ≫ D.π l = 𝟙 _ := ⟨inv _, IsIso.inv_hom_id _⟩
    have h1 := h (D.π l ≫ v ≫ D.ι j)
    rw [Category.assoc, quantumTrace_comp, Category.assoc, Category.assoc, Category.assoc,
      ← comp_stdIso_hom, reassoc_of% hv, stdIso_hom_out] at h1
    exact quantumTrace_hom_ne_zero k (a (D.idx l)) h1
  rw [← D.total_comp n]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← D.comp_total (D.ι j ≫ n)]
  simp only [Category.assoc]
  rw [Finset.sum_eq_zero fun l _ => by rw [reassoc_of% key j l, Limits.zero_comp],
    Limits.comp_zero]

/-- **Uniqueness.** Suppose the given isomorphisms of the representatives have equal quantum
traces of themselves and of the duals of their inverses. Then every balanced isomorphism
`ψ : V ≅ Vᘁᘁ` has the same composite `ψ ≫ ψᘁᘁ` as the assembled isomorphism of `V`. -/
theorem IsBalancedIso.comp_doubleMate_eq
    (ha : ∀ c : SimpleClass C, quantumTraceB (a c).hom = quantumTraceB ((a c).invᘁ)) {V : C}
    {ψ : V ≅ ((Vᘁ : C)ᘁ : C)} (hψ : IsBalancedIso ψ) :
    ψ.hom ≫ (ψ.homᘁ)ᘁ = (stdIso k a V).hom ≫ ((stdIso k a V).homᘁ)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  set s := stdIso k a V with hs
  have hbal : IsBalancedIso s := isBalancedIso_stdIso k a ha V
  have hψs : ψ.hom = (ψ.hom ≫ s.inv) ≫ s.hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hψi : ψ.inv = s.inv ≫ s.hom ≫ ψ.inv := by rw [Iso.inv_hom_id_assoc]
  -- the two traces force `ψ ≫ s⁻¹` to be its own inverse
  have hm : ψ.hom ≫ s.inv = s.hom ≫ ψ.inv := by
    rw [← sub_eq_zero]
    refine eq_zero_of_quantumTrace_comp_stdIso k a _ fun f => ?_
    have h1 : quantumTraceB (f ≫ (ψ.hom ≫ s.inv) ≫ s.hom) =
        quantumTraceB (f ≫ (s.hom ≫ ψ.inv) ≫ s.hom) := by
      calc quantumTraceB (f ≫ (ψ.hom ≫ s.inv) ≫ s.hom)
          = quantumTraceB (f ≫ ψ.hom) := by rw [← hψs]
        _ = quantumTraceB ((ψ.inv ≫ f)ᘁ) := hψ f
        _ = quantumTraceB ((s.inv ≫ (s.hom ≫ ψ.inv) ≫ f)ᘁ) := by
            rw [Category.assoc, Iso.inv_hom_id_assoc]
        _ = quantumTraceB (((s.hom ≫ ψ.inv) ≫ f) ≫ s.hom) := (hbal _).symm
        _ = quantumTraceB (f ≫ (s.hom ≫ ψ.inv) ≫ s.hom) := by
            rw [Category.assoc, quantumTrace_comp, Category.assoc, hs, ← comp_stdIso_hom]
    rw [Preadditive.sub_comp, Preadditive.comp_sub]
    have hsub : ∀ x y : V ⟶ ((Vᘁ : C)ᘁ : C), quantumTraceB (x - y) =
        quantumTraceB x - quantumTraceB y := by
      intro x y
      have hw : (x - y) ▷ (Vᘁ : C) = x ▷ (Vᘁ : C) - y ▷ (Vᘁ : C) :=
        (tensorRight (Vᘁ : C)).map_sub
      unfold quantumTraceB
      rw [hw, Preadditive.sub_comp, Preadditive.comp_sub]
    rw [hsub, h1, sub_self]
  have hmm : (ψ.hom ≫ s.inv) ≫ ψ.hom ≫ s.inv = 𝟙 V := by
    calc (ψ.hom ≫ s.inv) ≫ ψ.hom ≫ s.inv
        = (ψ.hom ≫ s.inv) ≫ s.hom ≫ ψ.inv := by rw [← hm]
      _ = 𝟙 V := by rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  calc ψ.hom ≫ (ψ.homᘁ)ᘁ
      = ((ψ.hom ≫ s.inv) ≫ s.hom) ≫ ((((ψ.hom ≫ s.inv) ≫ s.hom)ᘁ)ᘁ) := by rw [← hψs]
    _ = (ψ.hom ≫ s.inv) ≫ (s.hom ≫ ((ψ.hom ≫ s.inv)ᘁ)ᘁ) ≫ (s.homᘁ)ᘁ := by
        rw [doubleDual_comp]
        simp only [Category.assoc]
    _ = ((ψ.hom ≫ s.inv) ≫ ψ.hom ≫ s.inv) ≫ s.hom ≫ (s.homᘁ)ᘁ := by
        rw [hs, ← comp_stdIso_hom]
        simp only [Category.assoc]
    _ = s.hom ≫ (s.homᘁ)ᘁ := by rw [hmm, Category.id_comp]


/-- The isomorphism `V ≅ Vᘁᘁᘁᘁ` assembled from isomorphisms `a` of the representatives of the
classes of simple objects with their double duals: the assembled isomorphism `s : V ≅ Vᘁᘁ`
followed by its double dual. -/
noncomputable def stdFourthIso (V : C) : V ≅ ((((Vᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C) where
  hom := (stdIso k a V).hom ≫ ((stdIso k a V).homᘁ)ᘁ
  inv := ((stdIso k a V).invᘁ)ᘁ ≫ (stdIso k a V).inv
  hom_inv_id := by
    have h : ((stdIso k a V).homᘁ)ᘁ ≫ ((stdIso k a V).invᘁ)ᘁ = 𝟙 _ := by
      rw [← doubleDual_comp, Iso.hom_inv_id, doubleDual_id]
    rw [Category.assoc, reassoc_of% h, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← doubleDual_comp, Iso.inv_hom_id, doubleDual_id]

/-- The isomorphisms `TensorCat.stdFourthIso` are natural. -/
theorem stdFourthIso_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (stdFourthIso k a Y).hom = (stdFourthIso k a X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ := by
  change f ≫ (stdIso k a Y).hom ≫ ((stdIso k a Y).homᘁ)ᘁ =
    ((stdIso k a X).hom ≫ ((stdIso k a X).homᘁ)ᘁ) ≫ (((fᘁ)ᘁ)ᘁ)ᘁ
  rw [← Category.assoc, comp_stdIso_hom, Category.assoc, Category.assoc, ← doubleDual_comp,
    ← doubleDual_comp, comp_stdIso_hom]

/-- If the given isomorphisms of the representatives have equal quantum traces of themselves
and of the duals of their inverses, then on a simple object `X` the isomorphism
`TensorCat.stdFourthIso` is `b ≫ bᘁᘁ` for every isomorphism `b : X ≅ Xᘁᘁ` whose quantum trace
equals that of the dual of its inverse. -/
theorem stdFourthIso_hom_of_simple
    (ha : ∀ c : SimpleClass C, quantumTraceB (a c).hom = quantumTraceB ((a c).invᘁ)) (X : C)
    [Simple X] (b : X ≅ ((Xᘁ : C)ᘁ : C)) (hb : quantumTraceB b.hom = quantumTraceB (b.invᘁ)) :
    (stdFourthIso k a X).hom = b.hom ≫ (b.homᘁ)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hbal : IsBalancedIso b := by
    intro f
    obtain ⟨t, rfl⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X) f
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id,
      rightAdjointMate_smul, quantumTrace_const_smul, quantumTrace_const_smul, hb]
  exact (hbal.comp_doubleMate_eq k a ha).symm

/-- If the given isomorphisms of the representatives have equal quantum traces of themselves
and of the duals of their inverses, the isomorphisms `TensorCat.stdFourthIso` are compatible
with the tensor product, through the canonical comparisons of double duals. -/
theorem stdFourthIso_tensor
    (ha : ∀ c : SimpleClass C, quantumTraceB (a c).hom = quantumTraceB ((a c).invᘁ)) (X Y : C) :
    (stdFourthIso k a (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
        doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) =
      (stdFourthIso k a X).hom ⊗ₘ (stdFourthIso k a Y).hom := by
  change ((stdIso k a (X ⊗ Y)).hom ≫ ((stdIso k a (X ⊗ Y)).homᘁ)ᘁ) ≫
      ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
        doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) =
    ((stdIso k a X).hom ≫ ((stdIso k a X).homᘁ)ᘁ) ⊗ₘ
      ((stdIso k a Y).hom ≫ ((stdIso k a Y).homᘁ)ᘁ)
  let Ψ : X ⊗ Y ≅ (((X ⊗ Y)ᘁ : C)ᘁ : C) :=
    ((stdIso k a X) ⊗ᵢ (stdIso k a Y)) ≪≫ (asIso (doubleDualTensorHom X Y)).symm
  have hΨ : Ψ.hom ≫ doubleDualTensorHom X Y = (stdIso k a X).hom ⊗ₘ (stdIso k a Y).hom := by
    change (((stdIso k a X).hom ⊗ₘ (stdIso k a Y).hom) ≫ inv (doubleDualTensorHom X Y)) ≫
      doubleDualTensorHom X Y = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hbal : IsBalancedIso Ψ :=
    (isBalancedIso_stdIso k a ha X).tensor (isBalancedIso_stdIso k a ha Y) hΨ
  rw [← hbal.comp_doubleMate_eq k a ha, Category.assoc, ← Category.assoc ((Ψ.homᘁ)ᘁ),
    ← doubleDual_comp, hΨ, doubleDualTensorHom_natural, reassoc_of% hΨ,
    MonoidalCategory.tensorHom_comp_tensorHom]

include k in
/-- **The fourth dual of a fusion category is trivial** (Etingof, Nikshych, Ostrik, *On fusion
categories*, Theorem 2.6). A fusion category over an algebraically closed field has
isomorphisms `g X : X ≅ Xᘁᘁᘁᘁ` that are natural in `X`, compatible with the tensor product
through the canonical comparisons of double duals, and equal to `a ≫ aᘁᘁ` on a simple object
`X` for every isomorphism `a : X ≅ Xᘁᘁ` whose quantum trace equals that of the dual of its
inverse. -/
theorem exists_natural_tensor_iso_fourthDual :
    ∃ g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C),
      (∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ) ∧
      (∀ X Y : C, (g (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
          doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) = (g X).hom ⊗ₘ (g Y).hom) ∧
      ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
        quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ := by
  choose a ha using fun c : SimpleClass C => exists_iso_quantumTrace_eq k c.out
  exact ⟨stdFourthIso k a, fun f => stdFourthIso_naturality k a f, stdFourthIso_tensor k a ha,
    fun X _ b hb => stdFourthIso_hom_of_simple k a ha X b hb⟩

include k in
/-- Let `g` be a natural family of isomorphisms `X ≅ Xᘁᘁᘁᘁ` of a fusion category over an
algebraically closed field whose component at a simple object `X` is `a ≫ aᘁᘁ` for every
isomorphism `a : X ≅ Xᘁᘁ` whose quantum trace equals that of the dual of its inverse. An
isomorphism `ψ : V ≅ Vᘁᘁ` satisfies `ψ ≫ ψᘁᘁ = g` exactly when it is balanced. -/
theorem isBalancedIso_iff_comp_doubleMate_eq
    {g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) :
    IsBalancedIso ψ ↔ ψ.hom ≫ (ψ.homᘁ)ᘁ = (g V).hom := by
  choose a ha using fun c : SimpleClass C => exists_iso_quantumTrace_eq k c.out
  have hg : (g V).hom = (stdFourthIso k a V).hom :=
    hom_eq_of_natural_of_simple k hnat hsimple (fun f => stdFourthIso_naturality k a f)
      (fun X _ b hb => stdFourthIso_hom_of_simple k a ha X b hb) V
  constructor
  · intro hψ
    rw [hg]
    exact hψ.comp_doubleMate_eq k a ha
  · intro hψ f
    have hinv : (ψ.homᘁ)ᘁ ≫ (g V).inv = ψ.inv := by
      rw [← cancel_epi ψ.hom, ← Category.assoc, hψ, Iso.hom_inv_id, Iso.hom_inv_id]
    rw [← loop_eq_quantumTrace k hnat hsimple V (f ≫ ψ.hom), doubleDual_comp, Category.assoc,
      hinv, coevaluation_whiskerLeft_comp_evaluation, quantumTrace_mate_eq_loop]

include k in
/-- Let `g` be as in `TensorCat.isBalancedIso_iff_comp_doubleMate_eq`. Every object `V` has an
isomorphism `ψ : V ≅ Vᘁᘁ` with `ψ ≫ ψᘁᘁ = g`. -/
theorem exists_iso_comp_doubleMate_eq
    {g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    (V : C) : ∃ ψ : V ≅ ((Vᘁ : C)ᘁ : C), ψ.hom ≫ (ψ.homᘁ)ᘁ = (g V).hom := by
  choose a ha using fun c : SimpleClass C => exists_iso_quantumTrace_eq k c.out
  exact ⟨stdIso k a V, (isBalancedIso_iff_comp_doubleMate_eq k hnat hsimple _).mp
    (isBalancedIso_stdIso k a ha V)⟩

include k in
/-- In a fusion category over an algebraically closed field, a simple object `X` has an
isomorphism `a : X ≅ Xᘁᘁ` of quantum trace `1`. -/
theorem exists_iso_quantumTrace_eq_one (X : C) [Simple X] :
    ∃ a : X ≅ ((Xᘁ : C)ᘁ : C), quantumTraceB a.hom = 𝟙 (𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) (quantumTraceB ψ.hom)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact quantumTrace_hom_ne_zero k ψ (by rw [← hc, zero_smul])
  refine ⟨⟨c⁻¹ • ψ.hom, c • ψ.inv, ?_, ?_⟩, ?_⟩
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul,
      ψ.hom_inv_id]
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
      ψ.inv_hom_id]
  · rw [quantumTrace_const_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

include k in
/-- A fusion category over an algebraically closed field has isomorphisms `t X : X ≅ Xᘁᘁ` that are
natural in `X` and have quantum trace `1` on simple objects. -/
theorem exists_natural_iso_quantumTrace_eq_one :
    ∃ t : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C),
      (∀ {X Y : C} (f : X ⟶ Y), f ≫ (t Y).hom = (t X).hom ≫ (fᘁ)ᘁ) ∧
      ∀ (X : C) [Simple X], quantumTraceB (t X).hom = 𝟙 (𝟙_ C) := by
  choose a ha using fun c : SimpleClass C => exists_iso_quantumTrace_eq_one k c.out
  refine ⟨stdIso k a, fun f => comp_stdIso_hom k a f, fun X hX => ?_⟩
  obtain ⟨c, ⟨e⟩⟩ := SimpleClass.exists_nonempty_iso_out X hX
  rw [quantumTrace_eq_of_iso_comp_eq e _ _ (comp_stdIso_hom k a e.hom), stdIso_hom_out, ha]

include k in
/-- Let `X` be a simple object of a fusion category over an algebraically closed field, and let
`a : X ≅ Xᘁᘁ` and `b : Xᘁ ≅ Xᘁᘁᘁ` have quantum trace `1`. Then `a` followed by the inverse of the
dual of `b` is `c ≫ cᘁᘁ` for every isomorphism `c : X ≅ Xᘁᘁ` whose quantum trace equals that of the
dual of its inverse. -/
theorem comp_mate_inv_eq_comp_doubleMate {X : C} [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C))
    (b : (Xᘁ : C) ≅ (((Xᘁ : C)ᘁ : C)ᘁ : C)) (ha : quantumTraceB a.hom = 𝟙 (𝟙_ C))
    (hb : quantumTraceB b.hom = 𝟙 (𝟙_ C)) (c : X ≅ ((Xᘁ : C)ᘁ : C))
    (hc : quantumTraceB c.hom = quantumTraceB (c.invᘁ)) :
    a.hom ≫ b.invᘁ = c.hom ≫ (c.homᘁ)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit := IsTensor.unit_end (k := k) (C := C)
  have : Simple (Xᘁ : C) := IsMultitensor.simple_of_exactPairing k X (Xᘁ : C)
  obtain ⟨s, hs⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X)
    (c.hom ≫ a.inv)
  obtain ⟨r, hr⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k (Xᘁ : C))
    (b.hom ≫ c.homᘁ)
  have h1 : c.hom = s • a.hom := by
    rw [← Category.comp_id c.hom, ← a.inv_hom_id, ← Category.assoc, ← hs, Linear.smul_comp,
      Category.id_comp]
  have h2 : c.homᘁ = r • b.inv := by
    rw [← Category.id_comp (c.homᘁ), ← b.inv_hom_id, Category.assoc, ← hr, Linear.comp_smul,
      Category.comp_id]
  have h3 : b.hom = r • c.invᘁ := by
    have h : c.homᘁ ≫ c.invᘁ = 𝟙 _ := by
      rw [← comp_rightAdjointMate, c.inv_hom_id, rightAdjointMate_id]
    rw [← Category.comp_id b.hom, ← h, ← Category.assoc, ← hr, Linear.smul_comp, Category.id_comp]
  have h4 : (r * s) • 𝟙 (𝟙_ C) = (1 : k) • 𝟙 (𝟙_ C) := by
    rw [one_smul, mul_smul]
    conv_lhs => rw [← ha, ← quantumTrace_const_smul, ← h1, hc, ← quantumTrace_const_smul, ← h3, hb]
  have h5 : r * s = 1 := smul_id_injective k (id_ne_zero_of_bijective_algebraMap hunit) h4
  rw [h2, h1, rightAdjointMate_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm, h5,
    one_smul]

include k in
/-- Let `g` be as in `TensorCat.isBalancedIso_iff_comp_doubleMate_eq`, and let `t X : X ≅ Xᘁᘁ` be
natural in `X` and have quantum trace `1` on simple objects. Then `g` is `t` followed by the inverse
of the dual of `t`. -/
theorem hom_eq_comp_mate_inv
    {g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    {t : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C)}
    (ht : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (t Y).hom = (t X).hom ≫ (fᘁ)ᘁ)
    (ht1 : ∀ (X : C) [Simple X], quantumTraceB (t X).hom = 𝟙 (𝟙_ C)) (V : C) :
    (g V).hom = (t V).hom ≫ ((t (Vᘁ : C)).inv)ᘁ := by
  let d (X : C) : ((Xᘁ : C)ᘁ : C) ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C) :=
    ⟨((t (Xᘁ : C)).inv)ᘁ, ((t (Xᘁ : C)).hom)ᘁ,
      by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id],
      by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]⟩
  refine hom_eq_of_natural_of_simple k hnat hsimple (g' := fun X => t X ≪≫ d X)
    (fun {X Y} f => ?_) (fun X _ c hc => ?_) V
  · have h : (t (Yᘁ : C)).inv ≫ fᘁ = ((fᘁ)ᘁ)ᘁ ≫ (t (Xᘁ : C)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← ht, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    change f ≫ (t Y).hom ≫ ((t (Yᘁ : C)).inv)ᘁ = ((t X).hom ≫ ((t (Xᘁ : C)).inv)ᘁ) ≫ _
    rw [← Category.assoc, ht, Category.assoc, Category.assoc, ← comp_rightAdjointMate, h,
      comp_rightAdjointMate]
  · have : Simple (Xᘁ : C) := IsMultitensor.simple_of_exactPairing k X (Xᘁ : C)
    exact comp_mate_inv_eq_comp_doubleMate k (t X) (t (Xᘁ : C)) (ht1 X) (ht1 _) c hc

end Fusion

end TensorCat
