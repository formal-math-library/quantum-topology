/-
The scalars of the two quantum traces of a simple object of a multifusion category are not zero.
-/
import Canon.Lemmas.TensorCat.UnitEndTrace.Idempotents
import Canon.Lemmas.TensorCat.UnitEndTrace.Multifusion
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.FourthDual

/-!
# The trace of composition on the unit object, on the quantum traces of a simple object

Let `C` be a multifusion category over an algebraically closed field `k`.  The unit object is a
direct sum of simple objects, and an endomorphism of the unit object is read as a scalar by the
trace of the composition with it, `TensorCat.unitEndTrace`; the unit object need not be simple.

* `TensorCat.exists_comp_ne_zero`: in a semisimple category, a nonzero morphism `f : A ⟶ B` has
  a morphism `g : B ⟶ A` with `f ≫ g ≠ 0`.
* `TensorCat.unitEndTrace_rightTrace_id_ne_zero`: for a simple object `X` with a two-sided dual,
  the scalar of the right trace of the identity of `X` is not zero.
* `TensorCat.unitEndTrace_quantumTraceB_hom_ne_zero`,
  `TensorCat.unitEndTrace_quantumTraceB_mate_inv_ne_zero`: for a simple object `X` and an
  isomorphism `ψ : X ≅ Xᘁᘁ`, the scalars of the quantum trace of `ψ` and of the quantum trace of
  the dual of `ψ⁻¹` are not zero.
* `TensorCat.exists_iso_unitEndTrace_quantumTraceB_eq`: a simple object `X` has an isomorphism
  `a : X ≅ Xᘁᘁ` for which the two scalars are equal.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

section Trace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

variable (C) in
/-- The trace of composition with an endomorphism of the unit object, as a linear form on the
endomorphisms of the unit object. -/
noncomputable def unitEndTrace : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k :=
  (LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)).comp (Linear.comp (𝟙_ C) (𝟙_ C) (𝟙_ C)).flip

/-- The value of `unitEndTrace k C` at `f` is the trace of the linear endomorphism `g ↦ g ≫ f` of
the space of endomorphisms of the unit object. -/
theorem unitEndTrace_apply (f : 𝟙_ C ⟶ 𝟙_ C) :
    unitEndTrace k C f = LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) f) :=
  rfl

end Trace

section Semisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C]

include k in
/-- In a semisimple category, a nonzero morphism `f : A ⟶ B` has a morphism `g : B ⟶ A` in
the other direction with `f ≫ g ≠ 0`. -/
theorem exists_comp_ne_zero {A B : C} (f : A ⟶ B) (hf : f ≠ 0) : ∃ g : B ⟶ A, f ≫ g ≠ 0 := by
  let _ := IsLocallyFinite.toAbelian k C
  obtain ⟨D⟩ := nonempty_decomposition_out k A
  obtain ⟨E⟩ := nonempty_decomposition_out k B
  have hex : ∃ j l, D.ι j ≫ f ≫ E.π l ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hf
    rw [← D.total_comp f]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← E.comp_total (D.ι j ≫ f)]
    simp only [Category.assoc]
    rw [Finset.sum_eq_zero fun l _ => by rw [reassoc_of% hcon j l, zero_comp], comp_zero]
  obtain ⟨j, l, hjl⟩ := hex
  have hiso : IsIso (D.ι j ≫ f ≫ E.π l) := isIso_of_hom_simple hjl
  refine ⟨E.π l ≫ inv (D.ι j ≫ f ≫ E.π l) ≫ D.ι j, fun h0 => ?_⟩
  have h1 : D.ι j ≫ f ≫ E.π l ≫ inv (D.ι j ≫ f ≫ E.π l) ≫ D.ι j = D.ι j := by
    have := IsIso.hom_inv_id (D.ι j ≫ f ≫ E.π l)
    simp only [Category.assoc] at this
    rw [reassoc_of% this]
  rw [h0, comp_zero] at h1
  have h2 := D.ι_π j
  rw [← h1, zero_comp] at h2
  exact id_nonzero _ h2.symm

end Semisimple

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Endomorphisms of the unit object commute. -/
private theorem unitEnd_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have hf : f = (ρ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by
    rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have hg : g = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ g ≫ (ρ_ (𝟙_ C)).hom := by
    rw [← unitors_equal, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
  have h1 : f ≫ g = (ρ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C ≫ 𝟙_ C ◁ g) ≫ (ρ_ (𝟙_ C)).hom := by
    conv_lhs => rw [hf, hg]
    simp
  have h2 : g ≫ f = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g ≫ f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
    conv_lhs => rw [hf, hg]
    simp
  rw [h1, h2, whisker_exchange]

end Unit

section Multifusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultifusion k C]

/-- Let `e` be the idempotent of a simple summand of the unit object of a multifusion category.
An endomorphism `t` of the unit object with `e ≫ t = t`, not zero, has a nonzero scalar. -/
theorem unitEndTrace_ne_zero_of_comp_eq
    (E : Decomposition (fun c : SimpleClass C => c.out) (𝟙_ C)) (m : Fin E.n)
    {t : 𝟙_ C ⟶ 𝟙_ C} (ht : (E.π m ≫ E.ι m) ≫ t = t) (ht0 : t ≠ 0) :
    unitEndTrace k C t ≠ 0 := by
  have hfin : Module.Finite k (𝟙_ C ⟶ 𝟙_ C) := IsLocallyFinite.finite_hom _ _
  set e : 𝟙_ C ⟶ 𝟙_ C := E.π m ≫ E.ι m with he
  have hidem : e ≫ e = e := by
    rw [he, Category.assoc, reassoc_of% E.ι_π m]
  have hcoord : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, g ≫ e = a • e := by
    intro g
    obtain ⟨a, ha⟩ := exists_smul_id_eq
      (IsLocallyFinite.bijective_algebraMap_end k (E.idx m).out) (E.ι m ≫ g ≫ E.π m)
    refine ⟨a, ?_⟩
    calc g ≫ e = g ≫ e ≫ e := by rw [hidem]
      _ = (g ≫ e) ≫ e := (Category.assoc _ _ _).symm
      _ = (e ≫ g) ≫ e := by rw [unitEnd_comm g e]
      _ = e ≫ g ≫ e := Category.assoc _ _ _
      _ = E.π m ≫ (E.ι m ≫ g ≫ E.π m) ≫ E.ι m := by simp only [he, Category.assoc]
      _ = a • e := by
        rw [← ha, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  obtain ⟨a, ha⟩ := hcoord t
  have hta : t = a • e := by rw [← ha, unitEnd_comm t e, ht]
  have he0 : e ≠ 0 := by
    intro h0
    apply ht0
    rw [hta, h0, smul_zero]
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply ht0
    rw [hta, zero_smul]
  rw [unitEndTrace_apply, hta, trace_rightComp_smul_of_idempotent hidem he0 hcoord a]
  exact ha0

/-- In a multifusion category over an algebraically closed field, the right trace of the
identity of a simple object `X`, for a two-sided dual `X'`, has a nonzero scalar.  The unit
object need not be simple. -/
theorem unitEndTrace_rightTrace_id_ne_zero (X X' : C) [Simple X] [ExactPairing X X']
    [ExactPairing X' X] : unitEndTrace k C (Pivotal.rightTrace X X' (𝟙 X)) ≠ 0 := by
  let _ := IsLocallyFinite.toAbelian k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  have hX' : Simple X' := IsMultitensor.simple_of_exactPairing k X X'
  -- the right trace is not zero
  have hη : η_ X X' ≠ 0 := Semisimple.coevaluation_ne_zero X X' (id_nonzero X)
  obtain ⟨g, hg⟩ := exists_comp_ne_zero k (η_ X X') hη
  have hε : ε_ X' X ≠ 0 := Semisimple.evaluation_ne_zero X' X (id_nonzero X')
  have hfin : Module.finrank k (X ⊗ X' ⟶ 𝟙_ C) = 1 := by
    rw [finrank_tensor_hom_unit (k := k) X' X]
    have := (LinearEquiv.ofBijective (Algebra.linearMap k (End X'))
      (IsLocallyFinite.bijective_algebraMap_end k X')).finrank_eq
    rw [Module.finrank_self] at this
    exact this.symm
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (ε_ X' X) hε).1 hfin g
  have ht0 : Pivotal.rightTrace X X' (𝟙 X) ≠ 0 := by
    intro h0
    apply hg
    have h1 : η_ X X' ≫ ε_ X' X = 0 := by
      simpa [Pivotal.rightTrace] using h0
    rw [← hc, Linear.comp_smul, h1, smul_zero]
  -- it is fixed by the idempotent of one simple summand of the unit object
  obtain ⟨E⟩ := nonempty_decomposition_out k (𝟙_ C)
  obtain ⟨m, hm, -⟩ := existsUnique_whiskerRight_eq_id (fun m => E.π m ≫ E.ι m)
    (fun i j hij => by
      rw [Category.assoc, reassoc_of% E.ι_π_ne i j hij, zero_comp, comp_zero])
    E.total X
  refine unitEndTrace_ne_zero_of_comp_eq k E m ?_ ht0
  unfold Pivotal.rightTrace
  rw [← Category.assoc, comp_eq_of_whiskerRight_eq_id hm]

variable [RightRigidCategory C]

/-- In a multifusion category over an algebraically closed field, the quantum trace of an
isomorphism of a simple object with its double dual has a nonzero scalar. -/
theorem unitEndTrace_quantumTraceB_hom_ne_zero {X : C} [Simple X] (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    unitEndTrace k C (quantumTraceB ψ.hom) ≠ 0 := by
  rw [quantumTrace_hom_eq_rightTrace]
  exact @unitEndTrace_rightTrace_id_ne_zero k _ _ C _ _ _ _ _ X (Xᘁ : C) _ _
    (exactPairingCongrRight ψ)

/-- In a multifusion category over an algebraically closed field, the quantum trace of the dual
of the inverse of an isomorphism of a simple object with its double dual has a nonzero
scalar. -/
theorem unitEndTrace_quantumTraceB_mate_inv_ne_zero {X : C} [Simple X]
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) : unitEndTrace k C (quantumTraceB (ψ.invᘁ)) ≠ 0 := by
  have hX' : Simple (Xᘁ : C) := IsMultitensor.simple_of_exactPairing k X (Xᘁ : C)
  have h : @Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψ) (𝟙 X) =
      @Pivotal.rightTrace C _ _ (Xᘁ : C) X (exactPairingCongrRight ψ) _ (𝟙 _) := by
    unfold Pivotal.leftTrace Pivotal.rightTrace
    rw [whiskerLeft_id, id_whiskerRight]
  rw [quantumTrace_mate_inv_eq_leftTrace, h]
  exact @unitEndTrace_rightTrace_id_ne_zero k _ _ C _ _ _ _ _ (Xᘁ : C) X _
    (exactPairingCongrRight ψ) _

/-- In a multifusion category over an algebraically closed field, a simple object `X` has an
isomorphism `a : X ≅ Xᘁᘁ` whose quantum trace and the quantum trace of the dual of whose
inverse have the same scalar. -/
theorem exists_iso_unitEndTrace_quantumTraceB_eq (X : C) [Simple X] :
    ∃ a : X ≅ ((Xᘁ : C)ᘁ : C),
      unitEndTrace k C (quantumTraceB a.hom) = unitEndTrace k C (quantumTraceB (a.invᘁ)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual_of_isMultifusion k X
  have hp0 := unitEndTrace_quantumTraceB_hom_ne_zero k ψ
  have hq0 := unitEndTrace_quantumTraceB_mate_inv_ne_zero k ψ
  set p := unitEndTrace k C (quantumTraceB ψ.hom) with hp
  set q := unitEndTrace k C (quantumTraceB (ψ.invᘁ)) with hq
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (q / p)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact div_ne_zero hq0 hp0 hc
  refine ⟨⟨c • ψ.hom, c⁻¹ • ψ.inv, ?_, ?_⟩, ?_⟩
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
      ψ.hom_inv_id]
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul,
      ψ.inv_hom_id]
  · change unitEndTrace k C (quantumTraceB (c • ψ.hom)) =
      unitEndTrace k C (quantumTraceB ((c⁻¹ • ψ.inv)ᘁ))
    rw [rightAdjointMate_smul, quantumTrace_const_smul, quantumTrace_const_smul, map_smul,
      map_smul, ← hp, ← hq, smul_eq_mul, smul_eq_mul]
    rw [div_eq_iff hp0] at hc
    rw [hc]
    field_simp

end Multifusion

end TensorCat
