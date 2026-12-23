/-
The vector object of the category of the quantum group of `𝔰𝔭₂ = 𝔰𝔩₂`.
-/
import Canon.Lemmas.Tilting.TypeA.VectorModule
import Canon.Lemmas.Tilting.TypeC.VectorObject

/-!
# The vector object in rank one

* `YangBaxter.vectorBraiding_two`: the braiding of the vector representation of `𝔰𝔭₂`.
* `Tilting.quantumGroupCategory.exists_crossingData_typeA_one`: for `𝔰𝔭₂ = 𝔰𝔩₂` the class of the
  vector module satisfies the Kauffman relations with `r = -q ^ 3`.
-/

open CategoryTheory MonoidalCategory TensorProduct

/-- The braiding of the vector representation of `𝔰𝔭₂` with parameter `q` is `q⁻¹` times that of
`𝔰𝔩₂` with parameter `q ^ 2`. -/
theorem YangBaxter.vectorBraiding_two {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (a b : Fin 2)
    (p : Fin 2 × Fin 2) : vectorBraiding (-1) 2 q p (a, b) =
      (if p = (b, a) then if a = b then q else q⁻¹ else 0) +
        if p = (a, b) then if a < b then q - q⁻¹ ^ 3 else 0 else 0 := by
  obtain ⟨c, d⟩ := p
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [vectorBraiding, vectorWeight, vectorRho]
  field_simp
  ring

namespace Tilting

open QuantumGroup

/-- **The vector object in rank one.** -/
theorem quantumGroupCategory.exists_crossingData_typeA_one (s : ℂˣ) (hz : (s : ℂ) ^ 2 - 1 ≠ 0)
    (hx : CartanDatum.typeAWeight 1 (Pi.single 0 1) ∈
      (CartanDatum.typeA 1).alcove (orderOf ((s ^ (CartanDatum.typeA 1).index) ^ 2)))
    [BraidedCategory (quantumGroupCategory (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index))]
    {θ : 𝟭 (quantumGroupCategory (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)) ≅
      𝟭 (quantumGroupCategory (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ) :
    ∃ V : quantumGroupCategory (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index),
      quantumGroupCategory.HasHighestWeight (CartanDatum.typeA 1)
        (s ^ (CartanDatum.typeA 1).index) (CartanDatum.typeAWeight 1 (Pi.single 0 1)) V ∧
      ∃ _ : ExactPairing V V, KazhdanWenzl.SelfDual.CrossingData V (s : ℂ) (-(s : ℂ)⁻¹)
        (-(s : ℂ) ^ 3)⁻¹ (1 + (-(s : ℂ) ^ 3 - (-(s : ℂ) ^ 3)⁻¹) / ((s : ℂ) - (s : ℂ)⁻¹)) := by
  obtain ⟨M, hM, e, -, -, he, hb⟩ := exists_vectorModule 1 s le_rfl hx
  let f : Module.Basis (Fin 2) ℂ M.V := e.reindex Fin.revPerm
  let d : BMW.Datum ℂ ℂ (Fin 2) := BMW.sympDatum ℂ (s : ℂ) (Units.ne_zero _) hz 1
  have hd : BMW.IsVector (-1) 2 (s : ℂ) d := BMW.sympDatum_isVector ℂ _ (Units.ne_zero _) hz 1
  have hf : ∀ a, f a = e (Fin.rev a) := fun a => Module.Basis.reindex_apply ..
  have h := quantumGroupCategory.exists_crossingData_of_braiding_eq hθ hM f d (fun w hw => ?_) ?_
  · have ha : d.a = -(s : ℂ) ^ 3 := by
      rw [hd.a_eq, ← zpow_natCast]
      simp
    rw [ha, hd.q_eq] at h
    exact h
  · have hs : (s : ℂ) ≠ 0 := s.ne_zero
    have hi : ((s ^ (CartanDatum.typeA 1).index : ℂˣ) : ℂ) = (s : ℂ) ^ 2 := by
      rw [CartanDatum.index_typeA_one, Units.val_zpow_eq_zpow_val]
      exact zpow_natCast _ 2
    rw [hb w hw, hi]
    refine (f.tensorProduct f).ext fun ⟨a, b⟩ => ?_
    rw [Matrix.toLin_self, Module.Basis.tensorProduct_apply, hf, hf,
      TypeAVector.vectorBraiding_apply]
    simp only [Matrix.of_apply, hd.X_eq, YangBaxter.vectorBraiding_two hs, add_smul,
      Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Module.Basis.tensorProduct_apply, hf, Fin.rev_inj, Fin.rev_lt_rev]
    have h1 : (s : ℂ)⁻¹ * (s : ℂ) ^ 2 = s := by field_simp
    have h2 : (s : ℂ)⁻¹ * ((s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹) = (s : ℂ) - (s : ℂ)⁻¹ ^ 3 := by field_simp
    rw [Units.val_inv_eq_inv_val, smul_add, smul_ite, smul_ite, smul_zero, smul_smul, smul_smul,
      smul_smul, h1, h2, mul_one]
  · refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [hd.C_eq]
    split_ifs with hij
    · have h := RestrictedUq.tmul_mem_weightSpace (he j) (he j.rev)
      rw [← map_add, show (Pi.single j 1 + Pi.single j.rev 1 : Fin 2 → ℤ) = fun _ => 1 by
        fin_cases j <;> decide, show CartanDatum.typeAWeight 1 (fun _ => 1) = 0 from
          funext fun i => sub_self _] at h
      rw [hf, hf, hij, Fin.rev_rev]
      exact Submodule.smul_mem _ _ h
    · rw [zero_smul]
      exact Submodule.zero_mem _

end Tilting
