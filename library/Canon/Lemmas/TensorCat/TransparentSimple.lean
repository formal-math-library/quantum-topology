/-
Modular categories have no transparent simple object but the unit.
-/
import Canon.Lemmas.HandleCalculus.Dichromatic.Dimensions
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.RibbonDimSum

/-!
# Modularity and the double braidings of simple objects

A pre-modular category over an algebraically closed field of characteristic zero is modular if and
only if each simple object other than the unit has with some simple object a trace of the double
braiding other than the product of the dimensions.

## Main result

* `TensorCat.IsPremodular.isModular_iff_exists_ne`
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **Modularity means that no simple object but the unit is transparent**, in terms of the traces
of the double braidings. -/
theorem IsPremodular.isModular_iff_exists_ne {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) :
    IsModular k θ ↔ ∀ X : C, Simple X → IsEmpty (X ≅ 𝟙_ C) → ∃ Y : C, Simple Y ∧
      endScalar k (sPairing θ Y X) ≠ ribbonScalarDim k θ Y * ribbonScalarDim k θ X := by
  classical
  have hF := h.1
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hend : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have h1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  constructor
  · intro hm X hX hX1
    by_contra! hc
    obtain ⟨eX⟩ := SimpleClass.nonempty_out_mk_iso X
    obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
    have hne : SimpleClass.mk X ≠ SimpleClass.mk (𝟙_ C) := fun h =>
      hX1.false (eX.symm ≪≫ eqToIso (congrArg SimpleClass.out h) ≪≫ e1)
    have hv := hm.2.2.separatingRight (Pi.single (SimpleClass.mk X) 1 -
      ribbonScalarDim k θ X • Pi.single (SimpleClass.mk (𝟙_ C)) 1) fun w => by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one,
          Matrix.mulVec_single_one]
        refine (dotProduct_comm _ _).trans (Finset.sum_eq_zero fun b _ => ?_)
        have e2 : sMatrix k θ b (SimpleClass.mk X) = ribbonScalarDim k θ b.out *
            ribbonScalarDim k θ X := by
          rw [← hc b.out inferInstance]
          exact congrArg _ (sPairing_congr θ (Iso.refl _) eX)
        have e3 : sMatrix k θ b (SimpleClass.mk (𝟙_ C)) = ribbonScalarDim k θ b.out :=
          congrArg _ ((sPairing_congr θ (Iso.refl _) e1).trans (sPairing_unit_right θ _))
        simp [Matrix.col_apply, e2, e3, mul_comm]
    have := congrFun hv (SimpleClass.mk X)
    simp [hne] at this
  · intro hc
    refine (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h
      fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).2
        ⟨HandleCalculus.premodularDim_ne_zero k h, ?_⟩
    refine (hasTrivialMugerCenter_iff_forall_simple k).2 fun X hX hT => ?_
    by_contra hX1
    obtain ⟨Y, hY, hne⟩ := hc X hX (not_nonempty_iff.1 hX1)
    refine hne ?_
    rw [sPairing_symm, mul_comm, ← h.2.1.ribbonScalarDim_tensor k hend]
    exact congrArg (fun f => endScalar k (ribbonTrace θ f)) (hT Y trivial)

end TensorCat
