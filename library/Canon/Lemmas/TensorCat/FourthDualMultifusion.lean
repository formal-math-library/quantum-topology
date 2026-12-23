/-
Existence and uniqueness of the canonical isomorphism between the identity and the fourth dual
of a multifusion category.
-/
import Canon.Lemmas.TensorCat.FourthDualExistence
import Canon.Lemmas.TensorCat.UnitEndTrace.Simple

/-!
# The fourth dual of a multifusion category is trivial

A multifusion category `C` over an algebraically closed field `k` has isomorphisms
`g X : X ≅ Xᘁᘁᘁᘁ`, natural in `X` and compatible with the tensor product, with
`g X = a ≫ aᘁᘁ` for a simple object `X` and every isomorphism `a : X ≅ Xᘁᘁ` whose quantum trace
and the quantum trace of the dual of whose inverse have the same scalar
(`TensorCat.exists_natural_tensor_iso_fourthDual_of_isMultifusion`), and there is only one such
family (`TensorCat.hom_eq_of_natural_of_simple_of_isMultifusion`).  The unit object need not be
simple: the two quantum traces are endomorphisms of the unit object, in general in two different
simple summands of it, and each is read as a scalar by `TensorCat.unitEndTrace`, the trace of the
composition with it.  For a fusion category this is the theorem of Etingof, Nikshych and Ostrik
proved in `Canon.Lemmas.TensorCat.FourthDualExistence`, whose argument is followed here with the
scalars in place of the traces.

* `TensorCat.IsTraceBalancedIso`: an isomorphism `ψ : V ≅ Vᘁᘁ` is balanced when the two traces
  that it defines on the endomorphisms of `V` have the same scalars.
* `TensorCat.IsTraceBalancedIso.tensor`: balanced isomorphisms are closed under tensor
  products, in every linear monoidal category with right duals.
* `TensorCat.IsTraceBalancedIso.comp_doubleMate_eq`,
  `TensorCat.isTraceBalancedIso_iff_comp_doubleMate_eq`: in a multifusion category, `ψ` is
  balanced exactly when `ψ ≫ ψᘁᘁ` is the isomorphism `g` at `V`.
* `TensorCat.exists_iso_comp_doubleMate_eq_of_isMultifusion`: every object `V` has an
  isomorphism `ψ : V ≅ Vᘁᘁ` with `ψ ≫ ψᘁᘁ = g`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

section Tensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- An isomorphism `ψ : V ≅ Vᘁᘁ` is balanced when the two traces that it defines on the
endomorphisms of `V` have the same scalars: the quantum trace of `f ≫ ψ` and the quantum trace
of the dual of `ψ⁻¹ ≫ f` have the same trace of composition, for every endomorphism `f` of
`V`. -/
def IsTraceBalancedIso {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) : Prop :=
  ∀ f : V ⟶ V, unitEndTrace k C (quantumTraceB (f ≫ ψ.hom)) =
    unitEndTrace k C (quantumTraceB ((ψ.inv ≫ f)ᘁ))

variable {k}

/-- **Balanced isomorphisms are closed under tensor products.** If `ψ : X ≅ Xᘁᘁ` and
`φ : Y ≅ Yᘁᘁ` are balanced, so is the isomorphism `Ψ : X ⊗ Y ≅ (X ⊗ Y)ᘁᘁ` which the canonical
comparison of double duals turns into `ψ ⊗ φ`: each of its two traces is an iterated partial
trace, and partial traces over different factors on different sides commute. -/
theorem IsTraceBalancedIso.tensor {X Y : C} {ψ : X ≅ ((Xᘁ : C)ᘁ : C)}
    {φ : Y ≅ ((Yᘁ : C)ᘁ : C)} {Ψ : X ⊗ Y ≅ (((X ⊗ Y)ᘁ : C)ᘁ : C)}
    (hψ : IsTraceBalancedIso k ψ) (hφ : IsTraceBalancedIso k φ)
    (h : Ψ.hom ≫ doubleDualTensorHom X Y = ψ.hom ⊗ₘ φ.hom) : IsTraceBalancedIso k Ψ := by
  intro f
  let pX : ExactPairing (Xᘁ : C) X := exactPairingCongrRight ψ
  let pY : ExactPairing (Yᘁ : C) Y := exactPairingCongrRight φ
  have hX : ∀ g : X ⟶ X, unitEndTrace k C (Pivotal.rightTrace X (Xᘁ : C) g) =
      unitEndTrace k C (Pivotal.leftTrace X (Xᘁ : C) g) := fun g => by
    rw [← quantumTrace_comp_hom_eq_rightTrace, ← quantumTrace_mate_inv_comp_eq_leftTrace]
    exact hψ g
  have hY : ∀ g : Y ⟶ Y, unitEndTrace k C (Pivotal.rightTrace Y (Yᘁ : C) g) =
      unitEndTrace k C (Pivotal.leftTrace Y (Yᘁ : C) g) := fun g => by
    rw [← quantumTrace_comp_hom_eq_rightTrace, ← quantumTrace_mate_inv_comp_eq_leftTrace]
    exact hφ g
  have hF : unitEndTrace k C (Pivotal.rightTrace (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) f) =
      unitEndTrace k C (Pivotal.leftTrace (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) f) := by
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

section Multifusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C]

include k in
/-- In a multifusion category, any isomorphisms of the representatives of the classes of simple
objects with their double duals are natural with respect to the morphisms between
representatives. -/
theorem comp_hom_out_of_isMultifusion (a : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C))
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

variable (a : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C))

include k in
/-- In a multifusion category the morphisms `TensorCat.stdHom` are natural: a morphism
`f : V ⟶ W` commutes with them, for any decompositions of `V` and `W`. -/
theorem comp_stdHom_of_isMultifusion {V W : C}
    (D : Decomposition (fun c : SimpleClass C => c.out) V)
    (E : Decomposition (fun c : SimpleClass C => c.out) W) (f : V ⟶ W) :
    f ≫ stdHom a E = stdHom a D ≫ (fᘁ)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  unfold stdHom
  have hL : ∀ l, f ≫ E.π l ≫ (a (E.idx l)).hom ≫ ((E.ι l)ᘁ)ᘁ =
      ∑ j, D.π j ≫ (a (D.idx j)).hom ≫ ((D.ι j ≫ f ≫ E.π l)ᘁ)ᘁ ≫ ((E.ι l)ᘁ)ᘁ := by
    intro l
    conv_lhs => rw [← D.total_comp (f ≫ E.π l ≫ (a (E.idx l)).hom ≫ ((E.ι l)ᘁ)ᘁ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have key := comp_hom_out_of_isMultifusion k a (D.ι j ≫ f ≫ E.π l)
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

omit [IsAlgClosed k] in
include k in
/-- In a multifusion category, `TensorCat.stdInv` is a right inverse of `TensorCat.stdHom`. -/
theorem stdHom_comp_stdInv_of_isMultifusion {V : C}
    (D : Decomposition (fun c : SimpleClass C => c.out) V) :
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
/-- In a multifusion category, `TensorCat.stdInv` is a left inverse of `TensorCat.stdHom`. -/
theorem stdInv_comp_stdHom_of_isMultifusion {V : C}
    (D : Decomposition (fun c : SimpleClass C => c.out) V) :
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

/-- The isomorphism `V ≅ Vᘁᘁ` of an object of a multifusion category assembled, along a
decomposition of `V` into simple objects, from isomorphisms `a` of the representatives of the
classes of simple objects with their double duals. -/
noncomputable def multifusionStdIso (V : C) : V ≅ ((Vᘁ : C)ᘁ : C) :=
  haveI : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  { hom := stdHom a (Classical.choice (nonempty_decomposition_out k V))
    inv := stdInv a (Classical.choice (nonempty_decomposition_out k V))
    hom_inv_id := stdHom_comp_stdInv_of_isMultifusion k a _
    inv_hom_id := stdInv_comp_stdHom_of_isMultifusion k a _ }

/-- The assembled isomorphisms are natural. -/
theorem comp_multifusionStdIso_hom {V W : C} (f : V ⟶ W) :
    f ≫ (multifusionStdIso k a W).hom = (multifusionStdIso k a V).hom ≫ (fᘁ)ᘁ :=
  comp_stdHom_of_isMultifusion k a _ _ f

/-- The inverses of the assembled isomorphisms are natural. -/
theorem multifusionStdIso_inv_comp {V W : C} (f : V ⟶ W) :
    (fᘁ)ᘁ ≫ (multifusionStdIso k a W).inv = (multifusionStdIso k a V).inv ≫ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← comp_multifusionStdIso_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- On the representative of a class the assembled isomorphism is the given one. -/
theorem multifusionStdIso_hom_out (c : SimpleClass C) :
    (multifusionStdIso k a c.out).hom = (a c).hom := by
  have h : (multifusionStdIso k a c.out).hom = stdHom a (outDecomposition c) := by
    have h := comp_stdHom_of_isMultifusion k a
      (Classical.choice (nonempty_decomposition_out k c.out)) (outDecomposition c) (𝟙 c.out)
    rw [Category.id_comp, doubleDual_id, Category.comp_id] at h
    exact h.symm
  rw [h]
  change ∑ _j : Fin 1, 𝟙 c.out ≫ (a c).hom ≫ ((𝟙 c.out)ᘁ)ᘁ = _
  rw [Fin.sum_univ_one, doubleDual_id, Category.id_comp, Category.comp_id]

/-- On the representative of a class the inverse of the assembled isomorphism is the inverse
of the given one. -/
theorem multifusionStdIso_inv_out (c : SimpleClass C) :
    (multifusionStdIso k a c.out).inv = (a c).inv := by
  rw [← cancel_epi (multifusionStdIso k a c.out).hom, Iso.hom_inv_id, multifusionStdIso_hom_out,
    Iso.hom_inv_id]

/-- If the given isomorphisms of the representatives are balanced, every assembled isomorphism
is balanced. -/
theorem isTraceBalancedIso_multifusionStdIso
    (ha : ∀ c : SimpleClass C, unitEndTrace k C (quantumTraceB (a c).hom) =
      unitEndTrace k C (quantumTraceB ((a c).invᘁ))) (V : C) :
    IsTraceBalancedIso k (multifusionStdIso k a V) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨D⟩ := nonempty_decomposition_out k V
  intro f
  have hL : ∀ j,
      unitEndTrace k C (quantumTraceB (D.π j ≫ D.ι j ≫ f ≫ (multifusionStdIso k a V).hom)) =
        unitEndTrace k C
          (quantumTraceB (((multifusionStdIso k a V).inv ≫ f ≫ D.π j ≫ D.ι j)ᘁ)) := by
    intro j
    obtain ⟨t, ht⟩ := exists_smul_id_eq
      (IsLocallyFinite.bijective_algebraMap_end k (D.idx j).out) (D.ι j ≫ f ≫ D.π j)
    have h1 : quantumTraceB (D.π j ≫ D.ι j ≫ f ≫ (multifusionStdIso k a V).hom) =
        t • quantumTraceB (a (D.idx j)).hom := by
      rw [quantumTrace_comp, Category.assoc, Category.assoc, ← comp_multifusionStdIso_hom,
        ← Category.assoc, ← Category.assoc, Category.assoc (D.ι j), ← ht, Linear.smul_comp,
        Category.id_comp, quantumTrace_const_smul, multifusionStdIso_hom_out]
    have h2 : quantumTraceB (((multifusionStdIso k a V).inv ≫ f ≫ D.π j ≫ D.ι j)ᘁ) =
        t • quantumTraceB ((a (D.idx j)).invᘁ) := by
      rw [← Category.assoc, ← Category.assoc, quantumTrace_mate_comp, Category.assoc,
        ← Category.assoc, multifusionStdIso_inv_comp, Category.assoc, ← ht, Linear.comp_smul,
        Category.comp_id, rightAdjointMate_smul, quantumTrace_const_smul,
        multifusionStdIso_inv_out]
    rw [h1, h2, map_smul, map_smul, ha]
  calc unitEndTrace k C (quantumTraceB (f ≫ (multifusionStdIso k a V).hom))
      = ∑ j, unitEndTrace k C
          (quantumTraceB (D.π j ≫ D.ι j ≫ f ≫ (multifusionStdIso k a V).hom)) := by
        rw [← map_sum, ← quantumTrace_sum, D.total_comp]
    _ = ∑ j, unitEndTrace k C
          (quantumTraceB (((multifusionStdIso k a V).inv ≫ f ≫ D.π j ≫ D.ι j)ᘁ)) :=
        Finset.sum_congr rfl fun j _ => hL j
    _ = unitEndTrace k C (quantumTraceB (((multifusionStdIso k a V).inv ≫ f)ᘁ)) := by
        rw [← map_sum, ← quantumTrace_sum, ← rightAdjointMate_sum]
        congr 3
        conv_rhs => rw [← D.comp_total ((multifusionStdIso k a V).inv ≫ f)]
        simp only [Category.assoc]

/-- The trace `f ↦ unitEndTrace (quantumTraceB (f ≫ s))` of the assembled isomorphism `s` is
nondegenerate: an endomorphism `n` of `V` for which the scalar of the quantum trace of
`f ≫ n ≫ s` is zero for every `f` is zero. -/
theorem eq_zero_of_unitEndTrace_quantumTrace_comp_multifusionStdIso {V : C} (n : V ⟶ V)
    (h : ∀ f : V ⟶ V,
      unitEndTrace k C (quantumTraceB (f ≫ n ≫ (multifusionStdIso k a V).hom)) = 0) :
    n = 0 := by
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
      ← comp_multifusionStdIso_hom, reassoc_of% hv, multifusionStdIso_hom_out] at h1
    exact unitEndTrace_quantumTraceB_hom_ne_zero k (a (D.idx l)) h1
  rw [← D.total_comp n]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← D.comp_total (D.ι j ≫ n)]
  simp only [Category.assoc]
  rw [Finset.sum_eq_zero fun l _ => by rw [reassoc_of% key j l, Limits.zero_comp],
    Limits.comp_zero]

omit [IsAlgClosed k] [IsMultifusion k C] in
/-- The quantum trace of a difference. -/
theorem quantumTrace_sub [MonoidalPreadditive C] {V : C} (x y : V ⟶ ((Vᘁ : C)ᘁ : C)) :
    quantumTraceB (x - y) = quantumTraceB x - quantumTraceB y := by
  have hw : (x - y) ▷ (Vᘁ : C) = x ▷ (Vᘁ : C) - y ▷ (Vᘁ : C) :=
    (tensorRight (Vᘁ : C)).map_sub
  unfold quantumTraceB
  rw [hw, Preadditive.sub_comp, Preadditive.comp_sub]

/-- Suppose the given isomorphisms of the representatives are balanced.  An isomorphism
`ψ : V ≅ Vᘁᘁ` is balanced exactly when its composite with the inverse of the assembled
isomorphism of `V` is its own inverse. -/
theorem isTraceBalancedIso_iff_comp_multifusionStdIso_inv
    (ha : ∀ c : SimpleClass C, unitEndTrace k C (quantumTraceB (a c).hom) =
      unitEndTrace k C (quantumTraceB ((a c).invᘁ))) {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) :
    IsTraceBalancedIso k ψ ↔
      ψ.hom ≫ (multifusionStdIso k a V).inv = (multifusionStdIso k a V).hom ≫ ψ.inv := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  set s := multifusionStdIso k a V with hs
  have hbal : IsTraceBalancedIso k s := isTraceBalancedIso_multifusionStdIso k a ha V
  have hψs : ψ.hom = (ψ.hom ≫ s.inv) ≫ s.hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- the two traces of `ψ`, through the trace of `s`
  have h1 : ∀ f : V ⟶ V, quantumTraceB (f ≫ ψ.hom) =
      quantumTraceB (f ≫ (ψ.hom ≫ s.inv) ≫ s.hom) := fun f => by rw [← hψs]
  have h2 : ∀ f : V ⟶ V, unitEndTrace k C (quantumTraceB ((ψ.inv ≫ f)ᘁ)) =
      unitEndTrace k C (quantumTraceB (f ≫ (s.hom ≫ ψ.inv) ≫ s.hom)) := fun f => by
    calc unitEndTrace k C (quantumTraceB ((ψ.inv ≫ f)ᘁ))
        = unitEndTrace k C (quantumTraceB ((s.inv ≫ (s.hom ≫ ψ.inv) ≫ f)ᘁ)) := by
          rw [Category.assoc, Iso.inv_hom_id_assoc]
      _ = unitEndTrace k C (quantumTraceB (((s.hom ≫ ψ.inv) ≫ f) ≫ s.hom)) := (hbal _).symm
      _ = unitEndTrace k C (quantumTraceB (f ≫ (s.hom ≫ ψ.inv) ≫ s.hom)) := by
          rw [Category.assoc, quantumTrace_comp, Category.assoc, hs,
            ← comp_multifusionStdIso_hom]
  constructor
  · intro hψ
    rw [← sub_eq_zero]
    refine eq_zero_of_unitEndTrace_quantumTrace_comp_multifusionStdIso k a _ fun f => ?_
    rw [Preadditive.sub_comp, Preadditive.comp_sub, quantumTrace_sub, map_sub, ← h1, ← h2,
      hψ f, sub_self]
  · intro hm f
    rw [h1, h2, hm]

/-- **Uniqueness.** Suppose the given isomorphisms of the representatives are balanced.  Then
every balanced isomorphism `ψ : V ≅ Vᘁᘁ` has the same composite `ψ ≫ ψᘁᘁ` as the assembled
isomorphism of `V`. -/
theorem IsTraceBalancedIso.comp_doubleMate_eq
    (ha : ∀ c : SimpleClass C, unitEndTrace k C (quantumTraceB (a c).hom) =
      unitEndTrace k C (quantumTraceB ((a c).invᘁ))) {V : C}
    {ψ : V ≅ ((Vᘁ : C)ᘁ : C)} (hψ : IsTraceBalancedIso k ψ) :
    ψ.hom ≫ (ψ.homᘁ)ᘁ =
      (multifusionStdIso k a V).hom ≫ ((multifusionStdIso k a V).homᘁ)ᘁ := by
  set s := multifusionStdIso k a V with hs
  have hψs : ψ.hom = (ψ.hom ≫ s.inv) ≫ s.hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hm := (isTraceBalancedIso_iff_comp_multifusionStdIso_inv k a ha ψ).1 hψ
  rw [← hs] at hm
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
        rw [hs, ← comp_multifusionStdIso_hom]
        simp only [Category.assoc]
    _ = s.hom ≫ (s.homᘁ)ᘁ := by rw [hmm, Category.id_comp]

/-- Suppose the given isomorphisms of the representatives are balanced.  An isomorphism
`ψ : V ≅ Vᘁᘁ` with the same composite `ψ ≫ ψᘁᘁ` as the assembled isomorphism of `V` is
balanced. -/
theorem isTraceBalancedIso_of_comp_doubleMate_eq
    (ha : ∀ c : SimpleClass C, unitEndTrace k C (quantumTraceB (a c).hom) =
      unitEndTrace k C (quantumTraceB ((a c).invᘁ))) {V : C}
    (ψ : V ≅ ((Vᘁ : C)ᘁ : C))
    (hψ : ψ.hom ≫ (ψ.homᘁ)ᘁ =
      (multifusionStdIso k a V).hom ≫ ((multifusionStdIso k a V).homᘁ)ᘁ) :
    IsTraceBalancedIso k ψ := by
  rw [isTraceBalancedIso_iff_comp_multifusionStdIso_inv k a ha]
  set s := multifusionStdIso k a V with hs
  -- `u = ψ ≫ s⁻¹` satisfies `u ≫ u = 𝟙`
  have hψs : ψ.hom = (ψ.hom ≫ s.inv) ≫ s.hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h1 : ψ.hom ≫ (ψ.homᘁ)ᘁ = ((ψ.hom ≫ s.inv) ≫ ψ.hom ≫ s.inv) ≫ s.hom ≫ (s.homᘁ)ᘁ := by
    calc ψ.hom ≫ (ψ.homᘁ)ᘁ
        = ((ψ.hom ≫ s.inv) ≫ s.hom) ≫ ((((ψ.hom ≫ s.inv) ≫ s.hom)ᘁ)ᘁ) := by rw [← hψs]
      _ = (ψ.hom ≫ s.inv) ≫ (s.hom ≫ ((ψ.hom ≫ s.inv)ᘁ)ᘁ) ≫ (s.homᘁ)ᘁ := by
          rw [doubleDual_comp]
          simp only [Category.assoc]
      _ = ((ψ.hom ≫ s.inv) ≫ ψ.hom ≫ s.inv) ≫ s.hom ≫ (s.homᘁ)ᘁ := by
          rw [hs, ← comp_multifusionStdIso_hom]
          simp only [Category.assoc]
  have hiso : IsIso (s.hom ≫ (s.homᘁ)ᘁ) := by
    have : IsIso ((s.homᘁ)ᘁ) := ⟨⟨(s.invᘁ)ᘁ, by
      rw [← doubleDual_comp, Iso.hom_inv_id, doubleDual_id], by
      rw [← doubleDual_comp, Iso.inv_hom_id, doubleDual_id]⟩⟩
    infer_instance
  have hmm : (ψ.hom ≫ s.inv) ≫ ψ.hom ≫ s.inv = 𝟙 V := by
    rw [← cancel_mono (s.hom ≫ (s.homᘁ)ᘁ), ← h1, hψ, Category.id_comp]
  calc ψ.hom ≫ s.inv = (ψ.hom ≫ s.inv) ≫ (ψ.hom ≫ s.inv) ≫ s.hom ≫ ψ.inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
    _ = s.hom ≫ ψ.inv := by rw [← Category.assoc, ← Category.assoc, hmm, Category.id_comp]

/-- The isomorphism `V ≅ Vᘁᘁᘁᘁ` of an object of a multifusion category assembled from
isomorphisms `a` of the representatives of the classes of simple objects with their double
duals: the assembled isomorphism `s : V ≅ Vᘁᘁ` followed by its double dual. -/
noncomputable def multifusionStdFourthIso (V : C) : V ≅ ((((Vᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C) where
  hom := (multifusionStdIso k a V).hom ≫ ((multifusionStdIso k a V).homᘁ)ᘁ
  inv := ((multifusionStdIso k a V).invᘁ)ᘁ ≫ (multifusionStdIso k a V).inv
  hom_inv_id := by
    have h : ((multifusionStdIso k a V).homᘁ)ᘁ ≫ ((multifusionStdIso k a V).invᘁ)ᘁ = 𝟙 _ := by
      rw [← doubleDual_comp, Iso.hom_inv_id, doubleDual_id]
    rw [Category.assoc, reassoc_of% h, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← doubleDual_comp, Iso.inv_hom_id, doubleDual_id]

/-- The isomorphisms `TensorCat.multifusionStdFourthIso` are natural. -/
theorem multifusionStdFourthIso_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (multifusionStdFourthIso k a Y).hom =
      (multifusionStdFourthIso k a X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ := by
  change f ≫ (multifusionStdIso k a Y).hom ≫ ((multifusionStdIso k a Y).homᘁ)ᘁ =
    ((multifusionStdIso k a X).hom ≫ ((multifusionStdIso k a X).homᘁ)ᘁ) ≫ (((fᘁ)ᘁ)ᘁ)ᘁ
  rw [← Category.assoc, comp_multifusionStdIso_hom, Category.assoc, Category.assoc,
    ← doubleDual_comp, ← doubleDual_comp, comp_multifusionStdIso_hom]

/-- If the given isomorphisms of the representatives are balanced, then on a simple object `X`
the isomorphism `TensorCat.multifusionStdFourthIso` is `b ≫ bᘁᘁ` for every isomorphism
`b : X ≅ Xᘁᘁ` whose quantum trace and the quantum trace of the dual of whose inverse have the
same scalar. -/
theorem multifusionStdFourthIso_hom_of_simple
    (ha : ∀ c : SimpleClass C, unitEndTrace k C (quantumTraceB (a c).hom) =
      unitEndTrace k C (quantumTraceB ((a c).invᘁ))) (X : C) [Simple X]
    (b : X ≅ ((Xᘁ : C)ᘁ : C))
    (hb : unitEndTrace k C (quantumTraceB b.hom) = unitEndTrace k C (quantumTraceB (b.invᘁ))) :
    (multifusionStdFourthIso k a X).hom = b.hom ≫ (b.homᘁ)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hbal : IsTraceBalancedIso k b := by
    intro f
    obtain ⟨t, rfl⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X) f
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id,
      rightAdjointMate_smul, quantumTrace_const_smul, quantumTrace_const_smul, map_smul,
      map_smul, hb]
  exact (hbal.comp_doubleMate_eq k a ha).symm

/-- If the given isomorphisms of the representatives are balanced, the isomorphisms
`TensorCat.multifusionStdFourthIso` are compatible with the tensor product, through the
canonical comparisons of double duals. -/
theorem multifusionStdFourthIso_tensor
    (ha : ∀ c : SimpleClass C, unitEndTrace k C (quantumTraceB (a c).hom) =
      unitEndTrace k C (quantumTraceB ((a c).invᘁ))) (X Y : C) :
    (multifusionStdFourthIso k a (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
        doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) =
      (multifusionStdFourthIso k a X).hom ⊗ₘ (multifusionStdFourthIso k a Y).hom := by
  change ((multifusionStdIso k a (X ⊗ Y)).hom ≫ ((multifusionStdIso k a (X ⊗ Y)).homᘁ)ᘁ) ≫
      ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
        doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) =
    ((multifusionStdIso k a X).hom ≫ ((multifusionStdIso k a X).homᘁ)ᘁ) ⊗ₘ
      ((multifusionStdIso k a Y).hom ≫ ((multifusionStdIso k a Y).homᘁ)ᘁ)
  let Ψ : X ⊗ Y ≅ (((X ⊗ Y)ᘁ : C)ᘁ : C) :=
    ((multifusionStdIso k a X) ⊗ᵢ (multifusionStdIso k a Y)) ≪≫
      (asIso (doubleDualTensorHom X Y)).symm
  have hΨ : Ψ.hom ≫ doubleDualTensorHom X Y =
      (multifusionStdIso k a X).hom ⊗ₘ (multifusionStdIso k a Y).hom := by
    change (((multifusionStdIso k a X).hom ⊗ₘ (multifusionStdIso k a Y).hom) ≫
      inv (doubleDualTensorHom X Y)) ≫ doubleDualTensorHom X Y = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hbal : IsTraceBalancedIso k Ψ :=
    (isTraceBalancedIso_multifusionStdIso k a ha X).tensor
      (isTraceBalancedIso_multifusionStdIso k a ha Y) hΨ
  rw [← hbal.comp_doubleMate_eq k a ha, Category.assoc, ← Category.assoc ((Ψ.homᘁ)ᘁ),
    ← doubleDual_comp, hΨ, doubleDualTensorHom_natural, reassoc_of% hΨ,
    MonoidalCategory.tensorHom_comp_tensorHom]

include k in
/-- **The fourth dual of a multifusion category is trivial.**  A multifusion category over an
algebraically closed field has isomorphisms `g X : X ≅ Xᘁᘁᘁᘁ` that are natural in `X`,
compatible with the tensor product through the canonical comparisons of double duals, and equal
to `a ≫ aᘁᘁ` on a simple object `X` for every isomorphism `a : X ≅ Xᘁᘁ` whose quantum trace and
the quantum trace of the dual of whose inverse have the same scalar.  The unit object need not
be simple. -/
theorem exists_natural_tensor_iso_fourthDual_of_isMultifusion :
    ∃ g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C),
      (∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ) ∧
      (∀ X Y : C, (g (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
          doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) = (g X).hom ⊗ₘ (g Y).hom) ∧
      ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
        unitEndTrace k C (quantumTraceB a.hom) = unitEndTrace k C (quantumTraceB (a.invᘁ)) →
          (g X).hom = a.hom ≫ (a.homᘁ)ᘁ := by
  choose a ha using fun c : SimpleClass C => exists_iso_unitEndTrace_quantumTraceB_eq k c.out
  exact ⟨multifusionStdFourthIso k a, fun f => multifusionStdFourthIso_naturality k a f,
    multifusionStdFourthIso_tensor k a ha,
    fun X _ b hb => multifusionStdFourthIso_hom_of_simple k a ha X b hb⟩

variable {g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}

include k in
/-- **Uniqueness.** Two natural families of isomorphisms `X ≅ Xᘁᘁᘁᘁ` of a multifusion category
over an algebraically closed field that are normalised on the simple objects, as in
`TensorCat.exists_natural_tensor_iso_fourthDual_of_isMultifusion`, are equal. -/
theorem hom_eq_of_natural_of_simple_of_isMultifusion
    {g' : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      unitEndTrace k C (quantumTraceB a.hom) = unitEndTrace k C (quantumTraceB (a.invᘁ)) →
        (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    (hnat' : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g' Y).hom = (g' X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple' : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      unitEndTrace k C (quantumTraceB a.hom) = unitEndTrace k C (quantumTraceB (a.invᘁ)) →
        (g' X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    (V : C) : (g V).hom = (g' V).hom := by
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨D⟩ := nonempty_decomposition_out k V
  have hS : ∀ j, (g (D.idx j).out).hom = (g' (D.idx j).out).hom := by
    intro j
    obtain ⟨a, ha⟩ := exists_iso_unitEndTrace_quantumTraceB_eq k (D.idx j).out
    rw [hsimple _ a ha, hsimple' _ a ha]
  rw [← D.total_comp (g V).hom, ← D.total_comp (g' V).hom]
  exact Finset.sum_congr rfl fun j _ => by rw [hnat, hnat', hS j]

include k in
/-- Let `g` be a natural family of isomorphisms `X ≅ Xᘁᘁᘁᘁ` of a multifusion category over an
algebraically closed field, normalised on the simple objects as in
`TensorCat.exists_natural_tensor_iso_fourthDual_of_isMultifusion`.  An isomorphism
`ψ : V ≅ Vᘁᘁ` satisfies `ψ ≫ ψᘁᘁ = g` exactly when it is balanced. -/
theorem isTraceBalancedIso_iff_comp_doubleMate_eq
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      unitEndTrace k C (quantumTraceB a.hom) = unitEndTrace k C (quantumTraceB (a.invᘁ)) →
        (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) :
    IsTraceBalancedIso k ψ ↔ ψ.hom ≫ (ψ.homᘁ)ᘁ = (g V).hom := by
  choose a ha using fun c : SimpleClass C => exists_iso_unitEndTrace_quantumTraceB_eq k c.out
  have hg : (g V).hom = (multifusionStdFourthIso k a V).hom :=
    hom_eq_of_natural_of_simple_of_isMultifusion k hnat hsimple
      (fun f => multifusionStdFourthIso_naturality k a f)
      (fun X _ b hb => multifusionStdFourthIso_hom_of_simple k a ha X b hb) V
  rw [hg]
  exact ⟨fun hψ => hψ.comp_doubleMate_eq k a ha,
    fun hψ => isTraceBalancedIso_of_comp_doubleMate_eq k a ha ψ hψ⟩

include k in
/-- Let `g` be as in `TensorCat.isTraceBalancedIso_iff_comp_doubleMate_eq`.  Every object `V`
has an isomorphism `ψ : V ≅ Vᘁᘁ` with `ψ ≫ ψᘁᘁ = g`. -/
theorem exists_iso_comp_doubleMate_eq_of_isMultifusion
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      unitEndTrace k C (quantumTraceB a.hom) = unitEndTrace k C (quantumTraceB (a.invᘁ)) →
        (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    (V : C) : ∃ ψ : V ≅ ((Vᘁ : C)ᘁ : C), ψ.hom ≫ (ψ.homᘁ)ᘁ = (g V).hom := by
  choose a ha using fun c : SimpleClass C => exists_iso_unitEndTrace_quantumTraceB_eq k c.out
  exact ⟨multifusionStdIso k a V, (isTraceBalancedIso_iff_comp_doubleMate_eq k hnat hsimple _).mp
    (isTraceBalancedIso_multifusionStdIso k a ha V)⟩

end Multifusion

end TensorCat
