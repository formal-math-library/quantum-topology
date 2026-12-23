/-
The generating object of the quotient of the category of interpolation data.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CrossingData
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Quotient
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Tangles
import Canon.Lemmas.TensorCat.QuotientExactPairing

/-!
# The generating object at the last point

* `StatementNotions.Interpolation.modelPairing`: the class of the object of degree one is its own
  dual, by the classes of the cup and the cap.
* `StatementNotions.Interpolation.crossingData`: its braiding has the parameters at the last point.
-/

namespace StatementNotions

open KazhdanWenzl TubaWenzl WordArray CategoryTheory MonoidalCategory SelfDual

namespace Interpolation

attribute [local instance] fintype decidableEq

variable (D : Interpolation)

/-- The generating object of the quotient. -/
noncomputable abbrev modelGen : D.Model := D.toModel.obj D.gen

/-- The generating object of the quotient is its own dual. -/
@[implicit_reducible]
noncomputable def modelPairing : ExactPairing D.modelGen D.modelGen :=
  (D.negligible.exists_exactPairing_quotientFunctor_obj D.genPairing).choose

/-- The coevaluation of the generating object is the class of the cup. -/
theorem modelPairing_coev :
    D.modelPairing.coevaluation' = D.toModel.map D.genPairing.coevaluation' :=
  (D.negligible.exists_exactPairing_quotientFunctor_obj D.genPairing).choose_spec.1

/-- The evaluation of the generating object is the class of the cap. -/
theorem modelPairing_ev : D.modelPairing.evaluation' = D.toModel.map D.genPairing.evaluation' :=
  (D.negligible.exists_exactPairing_quotientFunctor_obj D.genPairing).choose_spec.2

attribute [local instance] modelPairing

/-- **The parameters at the last point.** The braiding of the generating object of the quotient has
the parameters at the last point. -/
theorem crossingData : CrossingData D.modelGen ((D.par none).q : ℂ) (-((D.par none).q : ℂ)⁻¹)
    ((D.par none).r : ℂ)⁻¹ (D.par none).d := by
  have hq : ((D.par none).q : ℂ) ≠ 0 := (D.par none).q.ne_zero
  have hr : ((D.par none).r : ℂ) ≠ 0 := (D.par none).r.ne_zero
  have hs := (D.par none).skein
  have hab : ((D.par none).q : ℂ) * -((D.par none).q : ℂ)⁻¹ = -1 := by field_simp
  have hmap : ∀ {a b c : D.Cat} (f : a ⟶ b) (g : b ⟶ c) {t : Option D.I → ℂ},
      t ∈ D.functions → ∀ h : a ⟶ c, (∀ i, (f ≫ g).1 i = t (some i) • h.1 i) →
        D.toModel.map f ≫ D.toModel.map g = t none • D.toModel.map h :=
    fun f g t ht h e => by rw [← Functor.map_comp, map_eq_smul ht e]
  refine ⟨inv_ne_zero hr, by rw [hab]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · change D.modelPairing.coevaluation' ≫ D.modelPairing.evaluation' = _
    rw [modelPairing_coev, modelPairing_ev]
    exact hmap _ _ D.d_mem (𝟙 (𝟙_ D.Cat)) fun i => (D.datum i).loop
  · rw [hab]
    linear_combination ((D.par none).r : ℂ)⁻¹ * hs - inv_mul_cancel₀ hr + mul_inv_cancel₀ hq
  · change D.modelPairing.coevaluation' ≫ D.toModel.map (β_ D.gen D.gen).hom =
      _ • D.modelPairing.coevaluation'
    rw [modelPairing_coev]
    refine hmap _ _ D.r_inv_mem _ fun i => ?_
    change comp 2 (D.datum i).C ((β_ D.gen D.gen).hom.1 i) = _ • (D.datum i).C
    rw [braiding_gen_hom_val]
    exact (D.datum i).twist_C
  · change D.toModel.map (β_ D.gen D.gen).hom ≫ D.modelPairing.evaluation' =
      _ • D.modelPairing.evaluation'
    rw [modelPairing_ev]
    refine hmap _ _ D.r_inv_mem _ fun i => ?_
    change comp 2 ((β_ D.gen D.gen).hom.1 i) (D.datum i).D = _ • (D.datum i).D
    rw [braiding_gen_hom_val]
    exact (D.datum i).twist_D
  · set β := (β_ D.gen D.gen).hom with hβ
    set e := D.genPairing.evaluation' ≫ D.genPairing.coevaluation' with he
    have hs : D.toModel.map (homMk _ (smul_mem_hom D.eta_mem β.2)) =
        (D.par none).eta • D.toModel.map β := map_eq_smul D.eta_mem fun _ => rfl
    have ht : D.toModel.map (homMk _ (smul_mem_hom (mul_mem D.eta_mem D.r_inv_mem) e.2)) =
        ((D.par none).eta * ((D.par none).r : ℂ)⁻¹) • D.toModel.map e :=
      map_eq_smul (mul_mem D.eta_mem D.r_inv_mem) fun _ => rfl
    have h : β ≫ β = 𝟙 (D.gen ⊗ D.gen) + homMk _ (smul_mem_hom D.eta_mem β.2) -
        homMk _ (smul_mem_hom (mul_mem D.eta_mem D.r_inv_mem) e.2) :=
      Subtype.ext (funext fun i => by
        change comp 2 (β.1 i) (β.1 i) = one ℂ (D.ι i) 2 + (D.par (some i)).eta • β.1 i -
          ((D.par (some i)).eta * ((D.par (some i)).r : ℂ)⁻¹) •
            comp 0 (D.datum i).D (D.datum i).C
        rw [hβ, braiding_gen_hom_val, (D.datum i).quad])
    have h' := congrArg D.toModel.map h
    rw [Functor.map_sub, Functor.map_add, hs, ht, he, Functor.map_comp, Functor.map_comp,
      ← modelPairing_coev, ← modelPairing_ev, CategoryTheory.Functor.map_id] at h'
    have key : ∀ x y z : D.modelGen ⊗ D.modelGen ⟶ D.modelGen ⊗ D.modelGen,
        x + (D.par none).eta • y - ((D.par none).eta * ((D.par none).r : ℂ)⁻¹) • z =
          (((D.par none).q : ℂ) + -((D.par none).q : ℂ)⁻¹) • y - (-1 : ℂ) • x +
            (((D.par none).r : ℂ)⁻¹ * -1 * (((D.par none).q : ℂ) + -((D.par none).q : ℂ)⁻¹)) • z :=
      fun x y z => by
        rw [Param.eta]
        module
    rw [hab]
    exact h'.trans (key _ _ _)

end Interpolation

end StatementNotions
