/-
The modules `L(1, μ²/2) ⊗ L(1, ν²/2)` of two copies of the Virasoro algebra.
-/
import Canon.Lemmas.Virasoro.ChiralMultiplicity

/-!
# A module with both conformal weights nonzero

For real numbers `μ`, `ν` the module `L(1, μ²/2) ⊗ L(1, ν²/2)` of two copies of the Virasoro
algebra has the central charges `(1, 1)`, one primary state, of weights `(μ²/2, ν²/2)`, which
generates it and spans a complement of the images of the lowering modes.
-/

noncomputable section

namespace VirasoroAlgebra

namespace ProductPrimary

open ChiralMultiplicity (vacuumCoeff vacuumCoeff_vacuum vacuumCoeff_proper lie_L_neg_mem_proper)

variable (μ ν : ℝ)

/-- The state space `L(1, μ²/2) ⊗ L(1, ν²/2)`. -/
abbrev Space (μ ν : ℝ) : Type := OuterTensor (FockQuotient (μ : ℂ)) (FockQuotient (ν : ℂ))

/-- The primary state `|μ⟩ ⊗ |ν⟩`. -/
def state : Space μ ν :=
  OuterTensor.tmul (FockQuotient.vacuum (μ : ℂ)) (FockQuotient.vacuum (ν : ℂ))

/-- Induction on the pure tensors of the state space. -/
theorem space_induction {μ ν : ℝ} {motive : Space μ ν → Prop} (zero : motive 0)
    (tmul : ∀ (m : FockQuotient (μ : ℂ)) (w : FockQuotient (ν : ℂ)),
      motive (OuterTensor.tmul m w))
    (add : ∀ a b : Space μ ν, motive a → motive b → motive (a + b)) (v : Space μ ν) : motive v :=
  TensorProduct.induction_on (motive := motive) v zero tmul add

theorem tmul_smul_left (c : ℂ) (m : FockQuotient (μ : ℂ)) (w : FockQuotient (ν : ℂ)) :
    OuterTensor.tmul (c • m) w = c • OuterTensor.tmul m w :=
  (TensorProduct.smul_tmul' c m w).symm

theorem tmul_smul_right (c : ℂ) (m : FockQuotient (μ : ℂ)) (w : FockQuotient (ν : ℂ)) :
    OuterTensor.tmul m (c • w) = c • OuterTensor.tmul m w :=
  TensorProduct.tmul_smul c m w

theorem lie_left (x : VirasoroAlgebra) (m : FockQuotient (μ : ℂ)) (w : FockQuotient (ν : ℂ)) :
    ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra), OuterTensor.tmul m w⁆ =
      OuterTensor.tmul ⁅x, m⁆ w := by
  rw [OuterTensor.lie_tmul, zero_lie, OuterTensor.tmul_zero, add_zero]

theorem lie_right (x : VirasoroAlgebra) (m : FockQuotient (μ : ℂ)) (w : FockQuotient (ν : ℂ)) :
    ⁅((0, x) : VirasoroAlgebra × VirasoroAlgebra), OuterTensor.tmul m w⁆ =
      OuterTensor.tmul m ⁅x, w⁆ := by
  rw [OuterTensor.lie_tmul, zero_lie, OuterTensor.zero_tmul, zero_add]

/-- Both central elements act by one. -/
theorem lie_C (v : Space μ ν) :
    ⁅((C, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = (1 : ℂ) • v ∧
      ⁅((0, C) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = (1 : ℂ) • v := by
  induction v using space_induction with
  | zero => exact ⟨(lie_zero _).trans (smul_zero _).symm, (lie_zero _).trans (smul_zero _).symm⟩
  | tmul m w =>
    rw [lie_left, lie_right, FockQuotient.hasCentralCharge (μ : ℂ) m,
      FockQuotient.hasCentralCharge (ν : ℂ) w, one_smul, one_smul, one_smul]
    exact ⟨rfl, rfl⟩
  | add a b ha hb => simp [lie_add, ha, hb]

/-- The weights of the primary state. -/
theorem lie_zero_state :
    ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), state μ ν⁆ =
        ((μ ^ 2 / 2 : ℝ) : ℂ) • state μ ν ∧
      ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), state μ ν⁆ =
        ((ν ^ 2 / 2 : ℝ) : ℂ) • state μ ν := by
  rw [state, lie_left, lie_right, (FockQuotient.isHighestWeightVector_vacuum (μ : ℂ)).2.1,
    (FockQuotient.isHighestWeightVector_vacuum (ν : ℂ)).2.1, tmul_smul_left, tmul_smul_right]
  push_cast
  exact ⟨rfl, rfl⟩

/-- The raising modes kill the primary state. -/
theorem lie_pos_state (k : ℤ) (hk : 0 < k) :
    ⁅((L k, 0) : VirasoroAlgebra × VirasoroAlgebra), state μ ν⁆ = 0 ∧
      ⁅((0, L k) : VirasoroAlgebra × VirasoroAlgebra), state μ ν⁆ = 0 := by
  rw [state, lie_left, lie_right, (FockQuotient.isHighestWeightVector_vacuum (μ : ℂ)).2.2 k hk,
    (FockQuotient.isHighestWeightVector_vacuum (ν : ℂ)).2.2 k hk, OuterTensor.zero_tmul,
    OuterTensor.tmul_zero]
  exact ⟨rfl, rfl⟩

/-- The coefficient of the primary state. -/
def component : Space μ ν →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (vacuumCoeff μ) (vacuumCoeff ν))

theorem component_tmul (m : FockQuotient (μ : ℂ)) (w : FockQuotient (ν : ℂ)) :
    component μ ν (OuterTensor.tmul m w) = vacuumCoeff μ m * vacuumCoeff ν w :=
  TensorProduct.lift.tmul _ _

theorem component_state : component μ ν (state μ ν) = 1 := by
  rw [state, component_tmul, vacuumCoeff_vacuum, vacuumCoeff_vacuum, mul_one]

theorem component_smul_state (t : ℂ) : component μ ν (t • state μ ν) = t := by
  rw [map_smul, component_state, smul_eq_mul, mul_one]

/-- Images of the lowering modes have no coefficient along the primary state. -/
theorem component_eq_zero_of_mem_lowering {v : Space μ ν}
    (hv : v ∈ Submodule.span ℂ {x : Space μ ν | ∃ k : ℤ, 0 < k ∧ ∃ u : Space μ ν,
      x = ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), u⁆ ∨
        x = ⁅((0, L (-k)) : VirasoroAlgebra × VirasoroAlgebra), u⁆}) : component μ ν v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, hk, u, hu⟩ := hv
    induction u using space_induction generalizing v with
    | zero => rcases hu with rfl | rfl <;> rw [lie_zero, map_zero]
    | tmul m w =>
      rcases hu with rfl | rfl
      · rw [lie_left, component_tmul, vacuumCoeff_proper μ (lie_L_neg_mem_proper μ hk m),
          zero_mul]
      · rw [lie_right, component_tmul, vacuumCoeff_proper ν (lie_L_neg_mem_proper ν hk w),
          mul_zero]
    | add a b ha hb =>
      rcases hu with rfl | rfl
      · rw [lie_add, map_add, ha _ (Or.inl rfl), hb _ (Or.inl rfl), add_zero]
      · rw [lie_add, map_add, ha _ (Or.inr rfl), hb _ (Or.inr rfl), add_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul t a _ ha => rw [map_smul, ha, smul_zero]

/-- A subspace that contains the primary state and is stable under the lowering modes of both
copies is everything. -/
theorem mem_of_state_of_stable (P : Submodule ℂ (Space μ ν)) (hs : state μ ν ∈ P)
    (hl : ∀ (k : ℤ), 0 < k → ∀ v ∈ P,
      ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∈ P ∧
        ⁅((0, L (-k)) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∈ P) (v : Space μ ν) : v ∈ P := by
  induction v using space_induction with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul m w =>
    have hw : w ∈ vacuumModule (FockQuotient.vacuum (ν : ℂ)) :=
      (FockQuotient.vacuumModule_vacuum (ν : ℂ)).symm ▸ Submodule.mem_top
    have hm : m ∈ vacuumModule (FockQuotient.vacuum (μ : ℂ)) :=
      (FockQuotient.vacuumModule_vacuum (μ : ℂ)).symm ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨l, rfl⟩ := hm
      induction l with
      | nil =>
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨l, rfl⟩ := hw
          induction l with
          | nil => exact hs
          | cons k l ih =>
            rw [descendant_cons, ← lie_right]
            exact (hl _ (by omega) _ ih).2
        | zero => rw [OuterTensor.tmul_zero]; exact zero_mem _
        | add a b _ _ ha hb =>
          rw [show OuterTensor.tmul (descendant (FockQuotient.vacuum (μ : ℂ)) []) (a + b) =
            OuterTensor.tmul (descendant (FockQuotient.vacuum (μ : ℂ)) []) a +
              OuterTensor.tmul (descendant (FockQuotient.vacuum (μ : ℂ)) []) b from
            TensorProduct.tmul_add _ a b]
          exact add_mem ha hb
        | smul t a _ ha => rw [tmul_smul_right]; exact Submodule.smul_mem _ _ ha
      | cons k l ih =>
        rw [descendant_cons, ← lie_left]
        exact (hl _ (by omega) _ ih).1
    | zero => rw [OuterTensor.zero_tmul]; exact zero_mem _
    | add a b _ _ ha hb =>
      rw [show OuterTensor.tmul (a + b) w = OuterTensor.tmul a w + OuterTensor.tmul b w from
        TensorProduct.add_tmul a b w]
      exact add_mem ha hb
    | smul t a _ ha => rw [tmul_smul_left]; exact Submodule.smul_mem _ _ ha

/-- The primary state generates the state space. -/
theorem lieSpan_state :
    LieSubmodule.lieSpan ℂ (VirasoroAlgebra × VirasoroAlgebra)
      (Set.range fun _ : Fin 1 => state μ ν) = ⊤ :=
  eq_top_iff.2 fun v _ => mem_of_state_of_stable μ ν
    (LieSubmodule.lieSpan ℂ (VirasoroAlgebra × VirasoroAlgebra)
      (Set.range fun _ : Fin 1 => state μ ν)).toSubmodule
    (LieSubmodule.subset_lieSpan ⟨0, rfl⟩)
    (fun _ _ _ hw => ⟨LieSubmodule.lie_mem _ hw, LieSubmodule.lie_mem _ hw⟩) v

/-- The primary state is linearly independent. -/
theorem linearIndependent_state : LinearIndependent ℂ fun _ : Fin 1 => state μ ν := by
  refine LinearIndependent.of_subsingleton (0 : Fin 1) fun h => ?_
  have h1 := component_state μ ν
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The primary state spans a complement of the images of the lowering modes. -/
theorem isCompl_state :
    IsCompl (Submodule.span ℂ (Set.range fun _ : Fin 1 => state μ ν))
      (Submodule.span ℂ {x : Space μ ν | ∃ k : ℤ, 0 < k ∧ ∃ u : Space μ ν,
        x = ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), u⁆ ∨
          x = ⁅((0, L (-k)) : VirasoroAlgebra × VirasoroAlgebra), u⁆}) := by
  refine ⟨Submodule.disjoint_def.2 fun v hv hv' => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)⟩
  · rw [Set.range_const] at hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have h := component_eq_zero_of_mem_lowering μ ν hv'
    rw [component_smul_state] at h
    rw [h, zero_smul]
  · let D : Submodule ℂ (Space μ ν) := Submodule.span ℂ {x : Space μ ν |
      ∃ k : ℤ, 0 < k ∧ ∃ u : Space μ ν,
        x = ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), u⁆ ∨
          x = ⁅((0, L (-k)) : VirasoroAlgebra × VirasoroAlgebra), u⁆}
    exact mem_of_state_of_stable μ ν
      (Submodule.span ℂ (Set.range fun _ : Fin 1 => state μ ν) ⊔ D)
      (Submodule.mem_sup_left (Submodule.subset_span ⟨0, rfl⟩))
      (fun k hk w _ =>
        ⟨Submodule.mem_sup_right (show _ ∈ D from
            Submodule.subset_span ⟨k, hk, w, Or.inl rfl⟩),
          Submodule.mem_sup_right (show _ ∈ D from
            Submodule.subset_span ⟨k, hk, w, Or.inr rfl⟩)⟩) v

end ProductPrimary

end VirasoroAlgebra

end
