/-
The chiral modules `L(1, μ²/2) ⊗ ℂ^n` of two copies of the Virasoro algebra.
-/
import Canon.Algebra.Vertex.Virasoro.Basic
import Canon.Lemmas.Virasoro.Vacuum
import Canon.Lemmas.Virasoro.OuterTensor
import Canon.Lemmas.Virasoro.IrreducibleQuotient

/-!
# A chiral module with finitely many primary states

For a real number `μ` and a natural number `n` the module `L(1, μ²/2) ⊗ ℂ^n`, in which the second
copy of the Virasoro algebra acts by zero, has the primary states `|0⟩ ⊗ e_i`; every vector is in
exactly one way a combination of these plus images of lowering modes, and an endomorphism of
`ℂ^n` gives a primary field of weights zero.
-/

noncomputable section

namespace VirasoroAlgebra

namespace ChiralMultiplicity

variable (μ : ℝ) {n : ℕ}

/-- The state space `L(1, μ²/2) ⊗ ℂ^n`, of central charges `(1, 0)`. -/
abbrev Space (μ : ℝ) (n : ℕ) : Type :=
  OuterTensor (FockQuotient (μ : ℂ)) (ZeroAction (Fin n → ℂ))

/-- The identity between the second factor and `ℂ^n`. -/
def val : ZeroAction (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ _

/-- The `i`th basis vector of the second factor. -/
def unitVec (i : Fin n) : ZeroAction (Fin n → ℂ) := val.symm (Pi.single i 1)

/-- The proper descendants of the vacuum of `L(1, μ²/2)`. -/
def properDescendants : Submodule ℂ (FockQuotient (μ : ℂ)) :=
  Submodule.span ℂ (Set.range fun p : ℕ × List ℕ =>
    descendant (FockQuotient.vacuum (μ : ℂ)) (p.1 :: p.2))

theorem vacuum_notMem : FockQuotient.vacuum (μ : ℂ) ∉ properDescendants μ := by
  intro hmem
  have hv := FockQuotient.isHighestWeightVector_vacuum (μ : ℂ)
  have hle : properDescendants μ ≤ ⨆ (a : ℂ) (_ : a ≠ (μ : ℂ) ^ 2 / 2),
      (LieModule.toEnd ℂ VirasoroAlgebra (FockQuotient (μ : ℂ)) (L 0)).eigenspace a := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨k, l⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem
      ((μ : ℂ) ^ 2 / 2 + ((((k :: l).map (· + 1)).sum : ℕ) : ℂ))
      (Submodule.mem_iSup_of_mem ?_ ?_)
    · intro h0
      have h1 : ((((k :: l).map (· + 1)).sum : ℕ) : ℂ) = 0 := by linear_combination h0
      have h2 := Nat.cast_eq_zero.1 h1
      simp only [List.map_cons, List.sum_cons] at h2
      omega
    · rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply]
      exact lie_L_zero_descendant_eq_smul hv.2.1 (k :: l)
  exact hv.1 (Submodule.disjoint_def.1
    (Module.End.eigenspaces_iSupIndep _ ((μ : ℂ) ^ 2 / 2)) _
    (Module.End.mem_eigenspace_iff.2 hv.2.1) (hle hmem))

theorem exists_vacuumCoeff : ∃ ε : Module.Dual ℂ (FockQuotient (μ : ℂ)),
    ε (FockQuotient.vacuum (μ : ℂ)) = 1 ∧ ∀ x ∈ properDescendants μ, ε x = 0 := by
  obtain ⟨f, hf, hN⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (vacuum_notMem μ) inferInstance
  refine ⟨(f (FockQuotient.vacuum (μ : ℂ)))⁻¹ • f, inv_mul_cancel₀ hf, fun x hx => ?_⟩
  rw [LinearMap.smul_apply, show f x = 0 from LinearMap.le_ker_iff_map.2 hN hx, smul_zero]

/-- The functional that is one on the vacuum and zero on its proper descendants. -/
def vacuumCoeff : Module.Dual ℂ (FockQuotient (μ : ℂ)) :=
  (exists_vacuumCoeff μ).choose

theorem vacuumCoeff_vacuum : vacuumCoeff μ (FockQuotient.vacuum (μ : ℂ)) = 1 :=
  (exists_vacuumCoeff μ).choose_spec.1

theorem vacuumCoeff_proper {x : FockQuotient (μ : ℂ)} (hx : x ∈ properDescendants μ) :
    vacuumCoeff μ x = 0 :=
  (exists_vacuumCoeff μ).choose_spec.2 x hx

theorem lie_L_neg_mem_proper {k : ℤ} (hk : 0 < k) (m : FockQuotient (μ : ℂ)) :
    ⁅L (-k), m⁆ ∈ properDescendants μ := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  have hm : m ∈ vacuumModule (FockQuotient.vacuum (μ : ℂ)) :=
    (FockQuotient.vacuumModule_vacuum (μ : ℂ)).symm ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨l, rfl⟩ := hm
    exact Submodule.subset_span ⟨(j, l), rfl⟩
  | zero => rw [lie_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
  | smul t a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ _ ha

/-- Induction on the pure tensors of the state space. -/
theorem space_induction {μ : ℝ} {motive : Space μ n → Prop} (zero : motive 0)
    (tmul : ∀ (m : FockQuotient (μ : ℂ)) (w : ZeroAction (Fin n → ℂ)),
      motive (OuterTensor.tmul m w))
    (add : ∀ a b : Space μ n, motive a → motive b → motive (a + b)) (v : Space μ n) : motive v :=
  TensorProduct.induction_on (motive := motive) v zero tmul add

theorem tmul_smul_left (c : ℂ) (m : FockQuotient (μ : ℂ)) (w : ZeroAction (Fin n → ℂ)) :
    OuterTensor.tmul (c • m) w = c • OuterTensor.tmul m w :=
  (TensorProduct.smul_tmul' c m w).symm

theorem tmul_add_left (a b : FockQuotient (μ : ℂ)) (w : ZeroAction (Fin n → ℂ)) :
    OuterTensor.tmul (a + b) w = OuterTensor.tmul a w + OuterTensor.tmul b w :=
  TensorProduct.add_tmul a b w

/-- The component along the vacuum. -/
def component : Space μ n →ₗ[ℂ] (Fin n → ℂ) :=
  TensorProduct.lift ((LinearMap.lsmul ℂ (ZeroAction (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))).flip
    val.toLinearMap ∘ₗ vacuumCoeff μ)

theorem component_tmul (m : FockQuotient (μ : ℂ)) (w : ZeroAction (Fin n → ℂ)) :
    component μ (OuterTensor.tmul m w) = vacuumCoeff μ m • val w :=
  TensorProduct.lift.tmul _ _

theorem lie_left (x : VirasoroAlgebra) (m : FockQuotient (μ : ℂ))
    (w : ZeroAction (Fin n → ℂ)) :
    ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra), OuterTensor.tmul m w⁆ =
      OuterTensor.tmul ⁅x, m⁆ w := by
  rw [OuterTensor.lie_tmul, ZeroAction.lie_eq_zero, OuterTensor.tmul_zero, add_zero]

theorem lie_right (x : VirasoroAlgebra) (v : Space μ n) :
    ⁅((0, x) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = 0 := by
  induction v using space_induction with
  | zero => exact lie_zero _
  | tmul m w =>
    change ⁅((0, x) : VirasoroAlgebra × VirasoroAlgebra), OuterTensor.tmul m w⁆ = 0
    rw [OuterTensor.lie_tmul, zero_lie, OuterTensor.zero_tmul, ZeroAction.lie_eq_zero,
      OuterTensor.tmul_zero, add_zero]
  | add a b ha hb => rw [lie_add, ha, hb, add_zero]

theorem component_lie_neg {k : ℤ} (hk : 0 < k) (u : Space μ n) :
    component μ ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), u⁆ = 0 := by
  induction u using space_induction with
  | zero => rw [lie_zero, map_zero]
  | tmul m w =>
    rw [lie_left, component_tmul, vacuumCoeff_proper μ (lie_L_neg_mem_proper μ hk m)]
    exact zero_smul ℂ _
  | add a b ha hb => rw [lie_add, map_add, ha, hb, add_zero]

theorem lie_C_left (v : Space μ n) :
    ⁅((C, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = (1 : ℂ) • v := by
  induction v using space_induction with
  | zero => exact (lie_zero _).trans (smul_zero _).symm
  | tmul m w => rw [lie_left, FockQuotient.hasCentralCharge (μ : ℂ) m, one_smul, one_smul]
  | add a b ha hb => rw [lie_add, ha, hb, smul_add]

/-- The primary states `|0⟩ ⊗ e_i`. -/
def states (i : Fin n) : Space μ n := OuterTensor.tmul (FockQuotient.vacuum (μ : ℂ)) (unitVec i)

theorem component_states (i : Fin n) : component μ (states μ i) = Pi.single i 1 := by
  rw [states, component_tmul, vacuumCoeff_vacuum, one_smul]
  exact val.apply_symm_apply _

theorem component_combination (f : Fin n →₀ ℂ) :
    component μ (Finsupp.linearCombination ℂ (states μ) f) = (f : Fin n → ℂ) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]; rfl
  | single a b =>
    rw [Finsupp.linearCombination_single, map_smul, component_states]
    ext j
    by_cases hj : j = a
    · subst hj; simp
    · simp [hj]

theorem tmul_vacuum_mem (w : ZeroAction (Fin n → ℂ)) :
    OuterTensor.tmul (FockQuotient.vacuum (μ : ℂ)) w ∈
      Submodule.span ℂ (Set.range (states μ)) := by
  let T : (Fin n → ℂ) →ₗ[ℂ] Space μ n :=
    (TensorProduct.mk ℂ (FockQuotient (μ : ℂ)) (ZeroAction (Fin n → ℂ))
      (FockQuotient.vacuum (μ : ℂ))).comp val.symm.toLinearMap
  have h : T (val w) = OuterTensor.tmul (FockQuotient.vacuum (μ : ℂ)) w :=
    congrArg (OuterTensor.tmul _) (val.symm_apply_apply w)
  rw [← h, pi_eq_sum_univ' (val w), map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem lie_zero_states (i : Fin n) :
    ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), states μ i⁆ =
      ((μ ^ 2 / 2 : ℝ) : ℂ) • states μ i := by
  rw [states, lie_left, (FockQuotient.isHighestWeightVector_vacuum (μ : ℂ)).2.1, tmul_smul_left]
  push_cast
  rfl

theorem lie_pos_states (i : Fin n) (k : ℤ) (hk : 0 < k) :
    ⁅((L k, 0) : VirasoroAlgebra × VirasoroAlgebra), states μ i⁆ = 0 := by
  rw [states, lie_left, (FockQuotient.isHighestWeightVector_vacuum (μ : ℂ)).2.2 k hk,
    OuterTensor.zero_tmul]

theorem linearIndependent_states : LinearIndependent ℂ (states μ (n := n)) := by
  rw [linearIndependent_iff]
  intro f hf
  have h := component_combination μ f
  rw [hf, map_zero] at h
  exact DFunLike.coe_injective h.symm

theorem eq_zero_of_mem_span_states {v : Space μ n}
    (hv : v ∈ Submodule.span ℂ (Set.range (states μ))) (h0 : component μ v = 0) : v = 0 := by
  obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
  have h := component_combination μ f
  rw [← Finsupp.linearCombination_apply] at h0
  rw [h0] at h
  rw [show f = 0 from DFunLike.coe_injective h.symm, Finsupp.sum_zero_index]

/-- A subspace that contains the primary states and the images of the lowering modes is
everything. -/
theorem mem_of_states_of_lowering (P : Submodule ℂ (Space μ n)) (hs : ∀ i, states μ i ∈ P)
    (hl : ∀ (k : ℤ), 0 < k → ∀ v : Space μ n,
      ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∈ P) (v : Space μ n) : v ∈ P := by
  induction v using space_induction with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul m w =>
    have hm : m ∈ vacuumModule (FockQuotient.vacuum (μ : ℂ)) :=
      (FockQuotient.vacuumModule_vacuum (μ : ℂ)).symm ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨l, rfl⟩ := hm
      cases l with
      | nil =>
        exact Submodule.span_le.2 (Set.range_subset_iff.2 hs) (tmul_vacuum_mem μ w)
      | cons k l =>
        rw [descendant_cons, ← lie_left]
        exact hl _ (by omega) _
    | zero => rw [OuterTensor.zero_tmul]; exact zero_mem _
    | add a b _ _ ha hb => rw [tmul_add_left]; exact add_mem ha hb
    | smul t a _ ha => rw [tmul_smul_left]; exact Submodule.smul_mem _ _ ha

/-- A subspace that contains the primary states and is stable under the lowering modes is
everything. -/
theorem mem_of_states_of_stable (P : Submodule ℂ (Space μ n)) (hs : ∀ i, states μ i ∈ P)
    (hl : ∀ (k : ℤ), 0 < k → ∀ v ∈ P,
      ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∈ P) (v : Space μ n) : v ∈ P := by
  induction v using space_induction with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul m w =>
    have hm : m ∈ vacuumModule (FockQuotient.vacuum (μ : ℂ)) :=
      (FockQuotient.vacuumModule_vacuum (μ : ℂ)).symm ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨l, rfl⟩ := hm
      induction l with
      | nil => exact Submodule.span_le.2 (Set.range_subset_iff.2 hs) (tmul_vacuum_mem μ w)
      | cons k l ih =>
        rw [descendant_cons, ← lie_left]
        exact hl _ (by omega) _ ih
    | zero => rw [OuterTensor.zero_tmul]; exact zero_mem _
    | add a b _ _ ha hb => rw [tmul_add_left]; exact add_mem ha hb
    | smul t a _ ha => rw [tmul_smul_left]; exact Submodule.smul_mem _ _ ha

/-- The primary states generate the state space. -/
theorem lieSpan_states :
    LieSubmodule.lieSpan ℂ (VirasoroAlgebra × VirasoroAlgebra)
      (Set.range (states μ (n := n))) = ⊤ :=
  eq_top_iff.2 fun v _ => mem_of_states_of_stable μ
    (LieSubmodule.lieSpan ℂ (VirasoroAlgebra × VirasoroAlgebra)
      (Set.range (states μ (n := n)))).toSubmodule
    (fun i => LieSubmodule.subset_lieSpan (Set.mem_range_self i))
    (fun _ _ _ hw => LieSubmodule.lie_mem _ hw) v

/-- Images of the lowering modes have no component along the vacuum. -/
theorem component_eq_zero_of_mem_lowering {v : Space μ n}
    (hv : v ∈ Submodule.span ℂ {x : Space μ n | ∃ k : ℤ, 0 < k ∧ ∃ u : Space μ n,
      x = ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), u⁆ ∨
        x = ⁅((0, L (-k)) : VirasoroAlgebra × VirasoroAlgebra), u⁆}) : component μ v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, hk, u, rfl | rfl⟩ := hv
    · exact component_lie_neg μ hk u
    · rw [lie_right, map_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul t a _ ha => rw [map_smul, ha, smul_zero]

/-- The primary states span a complement of the span of the images of the lowering modes. -/
theorem isCompl_states :
    IsCompl (Submodule.span ℂ (Set.range (states μ (n := n))))
      (Submodule.span ℂ {x : Space μ n | ∃ k : ℤ, 0 < k ∧ ∃ u : Space μ n,
        x = ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), u⁆ ∨
          x = ⁅((0, L (-k)) : VirasoroAlgebra × VirasoroAlgebra), u⁆}) :=
  ⟨Submodule.disjoint_def.2 fun _ hv hv' =>
      eq_zero_of_mem_span_states μ hv (component_eq_zero_of_mem_lowering μ hv'),
    codisjoint_iff.2 (eq_top_iff.2 fun v _ => mem_of_states_of_lowering μ _
      (fun i => Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i)))
      (fun k hk w => Submodule.mem_sup_right
        (show ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), w⁆ ∈
            Submodule.span ℂ {x : Space μ n | ∃ k : ℤ, 0 < k ∧ ∃ u : Space μ n,
              x = ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), u⁆ ∨
                x = ⁅((0, L (-k)) : VirasoroAlgebra × VirasoroAlgebra), u⁆}
          from Submodule.subset_span ⟨k, hk, w, Or.inl rfl⟩)) v)⟩

/-- An endomorphism of the second factor, acting on the state space. -/
def onSecond (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) : Module.End ℂ (Space μ n) :=
  LinearMap.lTensor (FockQuotient (μ : ℂ)) (val.symm.toLinearMap ∘ₗ A ∘ₗ val.toLinearMap)

theorem onSecond_id : onSecond μ (n := n) LinearMap.id = 1 :=
  LinearMap.ext fun v => by
    induction v using space_induction with
    | zero => rw [map_zero, map_zero]
    | tmul m w => exact congrArg (OuterTensor.tmul m) (val.symm_apply_apply w)
    | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The field of weights zero of an endomorphism of the second factor. -/
def mixing (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (a b : ℝ) : Module.End ℂ (Space μ n) :=
  if a = 0 ∧ b = 0 then onSecond μ A else 0

theorem mixing_zero_tmul (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (m : FockQuotient (μ : ℂ))
    (w : ZeroAction (Fin n → ℂ)) :
    mixing μ A 0 0 (OuterTensor.tmul m w) = OuterTensor.tmul m (val.symm (A (val w))) := by
  rw [mixing, if_pos ⟨rfl, rfl⟩]
  exact LinearMap.lTensor_tmul _ _ _ _

theorem isPrimaryField_mixing (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    IsPrimaryField (mixing μ A) 0 0 := by
  intro m a b
  refine ⟨?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply, zero_mul, add_zero]
    by_cases h : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      have hcomm : ∀ v : Space μ n,
          ⁅((L m, 0) : VirasoroAlgebra × VirasoroAlgebra), mixing μ A 0 0 v⁆ =
            mixing μ A 0 0 ⁅((L m, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ := by
        intro v
        induction v using space_induction with
        | zero => rw [map_zero, lie_zero, map_zero]
        | tmul p w =>
          rw [mixing_zero_tmul, lie_left, lie_left, mixing_zero_tmul]
        | add p q hp hq => rw [map_add, lie_add, hp, hq, lie_add, map_add]
      rw [hcomm, sub_self]
      by_cases hm : m = 0
      · subst hm; simp
      · have h0 : mixing μ A (0 - (m : ℝ)) 0 = 0 := by
          rw [mixing, if_neg fun h => hm (by simpa using h.1)]
        rw [h0, LinearMap.zero_apply, smul_zero]
    · have h0 : mixing μ A a b = 0 := if_neg h
      rw [h0, LinearMap.zero_apply, lie_zero, LinearMap.zero_apply, sub_zero]
      by_cases h1 : a - m = 0 ∧ b = 0
      · rw [show ((a - m : ℝ) : ℂ) = 0 by rw [h1.1, Complex.ofReal_zero], zero_smul]
      · rw [mixing, if_neg h1, LinearMap.zero_apply, smul_zero]
  · refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply, zero_mul, add_zero, lie_right, map_zero, sub_zero]
    by_cases h1 : a = 0 ∧ b - m = 0
    · rw [show ((b - m : ℝ) : ℂ) = 0 by rw [h1.2, Complex.ofReal_zero], zero_smul]
    · rw [mixing, if_neg h1, LinearMap.zero_apply, smul_zero]

end ChiralMultiplicity

end VirasoroAlgebra
