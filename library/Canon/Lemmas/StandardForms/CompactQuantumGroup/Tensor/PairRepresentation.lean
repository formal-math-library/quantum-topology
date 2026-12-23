import Canon.Lemmas.Analysis.CStarAlgebra.StateSlice
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The representation of a minimal tensor product given by a pair of representations

A pair of representations `π` of `A` on `H` and `ρ` of `B` on `K` gives a representation of the
minimal tensor product on the completed tensor product of `H` and `K`.  Product states separate
the points of the minimal tensor product.

## Main definitions

* `StandardForms.CompactQuantumGroup.pairRep P`: the representation on the completed space.

## Main results

* `StandardForms.CompactQuantumGroup.eq_zero_of_forall_prodState`.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace
open CStarAlgebra CStarMinTensor UniformSpace

universe u

namespace StandardForms.CompactQuantumGroup

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (P : CStarRepPair A B)

/-- The completed tensor product of the spaces of a pair of representations. -/
abbrev pairSpace : Type u := Completion (P.H ⊗[ℂ] P.K)

/-- The action of the algebraic tensor product on the completed space, as an algebra map. -/
def pairAlgRep : A ⊗[ℂ] B →ₐ[ℂ] (pairSpace P →L[ℂ] pairSpace P) where
  toFun x := (P.tensorHom x).completion
  map_one' := ContinuousLinearMap.ext fun v => Completion.induction_on v
    (isClosed_eq (map_continuous _) continuous_id) fun w => by simp
  map_mul' x y := ContinuousLinearMap.ext fun v => Completion.induction_on v
    (isClosed_eq (map_continuous _) (map_continuous _)) fun w => by simp
  map_zero' := ContinuousLinearMap.ext fun v => Completion.induction_on v
    (isClosed_eq (map_continuous _) continuous_const) fun w => by simp
  map_add' x y := ContinuousLinearMap.ext fun v => Completion.induction_on v
    (isClosed_eq (map_continuous _) (map_continuous _)) fun w => by
      simpa using Completion.coe_add (P.tensorHom x w) (P.tensorHom y w)
  commutes' c := ContinuousLinearMap.ext fun v => Completion.induction_on v
    (isClosed_eq (map_continuous _) (map_continuous _)) fun w => by
      simp [Algebra.algebraMap_eq_smul_one]

/-- On the dense subspace the completed action is the algebraic one. -/
theorem pairAlgRep_apply_coe (x : A ⊗[ℂ] B) (v : P.H ⊗[ℂ] P.K) :
    pairAlgRep P x (v : pairSpace P) = ((P.tensorHom x v : P.H ⊗[ℂ] P.K) : pairSpace P) :=
  ContinuousLinearMap.completion_apply_coe _ _

/-- The action of the algebraic tensor product on the completed space respects the involution. -/
def pairStarRep : A ⊗[ℂ] B →⋆ₐ[ℂ] (pairSpace P →L[ℂ] pairSpace P) where
  __ := pairAlgRep P
  map_star' x := by
    change pairAlgRep P (star x) = star (pairAlgRep P x)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    refine fun v w => Completion.induction_on₂ v w (isClosed_eq
      (Completion.Continuous.inner ((map_continuous _).comp continuous_fst) continuous_snd)
      (Completion.Continuous.inner continuous_fst ((map_continuous _).comp continuous_snd)))
      fun a b => ?_
    rw [pairAlgRep_apply_coe, pairAlgRep_apply_coe, Completion.inner_coe, Completion.inner_coe]
    exact P.tensorHom_adjoint x a b

/-- The action of the algebraic tensor product is bounded by the spatial norm. -/
theorem norm_pairStarRep_le (x : A ⊗[ℂ] B) :
    ‖pairStarRep P x‖ ≤ CStarSeminorm.spatial A B x := by
  have h0 : 0 ≤ CStarSeminorm.spatial A B x := CStarRepPair.iSup_norm_tensorHom_nonneg x
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => Completion.induction_on v
    (isClosed_le (map_continuous _).norm (continuous_const.mul continuous_norm)) fun w => ?_
  change ‖pairAlgRep P x (w : pairSpace P)‖ ≤ _
  rw [pairAlgRep_apply_coe, Completion.norm_coe, Completion.norm_coe]
  exact ((P.tensorHom x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (P.norm_le_iSup x) (norm_nonneg w))

/-- The representation of the minimal tensor product on the completed space of a pair. -/
def pairRep : CStarMinTensor A B →⋆ₐ[ℂ] (pairSpace P →L[ℂ] pairSpace P) :=
  letI : CStarAlgebra (pairSpace P →L[ℂ] pairSpace P) := inferInstance
  (CStarSeminorm.spatial A B).extend (B := pairSpace P →L[ℂ] pairSpace P) (pairStarRep P)
    (norm_pairStarRep_le P)

/-- The representation extends the algebraic action. -/
theorem pairRep_ofAlgTensor_coe (x : A ⊗[ℂ] B) (v : P.H ⊗[ℂ] P.K) :
    pairRep P (ofAlgTensor A B x) (v : pairSpace P) =
      ((P.tensorHom x v : P.H ⊗[ℂ] P.K) : pairSpace P) :=
  (congrArg (fun T : pairSpace P →L[ℂ] pairSpace P => T (v : pairSpace P))
    ((CStarSeminorm.spatial A B).extend_toCompletion _ (norm_pairStarRep_le P) x)).trans
    (pairAlgRep_apply_coe P x v)

/-- The representation as a continuous linear map. -/
def pairRepCLM : CStarMinTensor A B →L[ℂ] (pairSpace P →L[ℂ] pairSpace P) :=
  ⟨{ toFun := pairRep P, map_add' := map_add _, map_smul' := map_smul _ },
    map_continuous (pairRep P)⟩

/-- The matrix coefficients of the representation at elementary vectors of an elementary tensor. -/
theorem inner_pairRep_tmul (a : A) (b : B) (h h' : P.H) (k k' : P.K) :
    ⟪((h ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P),
        pairRep P (tmul a b) ((h' ⊗ₜ k' : P.H ⊗[ℂ] P.K) : pairSpace P)⟫_ℂ =
      ⟪h, P.left a h'⟫_ℂ * ⟪k, P.right b k'⟫_ℂ := by
  rw [tmul, pairRep_ofAlgTensor_coe, Completion.inner_coe, P.tensorHom_tmul_apply,
    TensorProduct.inner_tmul]

/-- If all pairs send an element to zero, it is zero. -/
theorem eq_zero_of_forall_pairRep {z : CStarMinTensor A B}
    (hz : ∀ P : CStarRepPair A B, pairRep P z = 0) : z = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.1 (denseRange_ofAlgTensor (A := A) (B := B)) z
    (‖z‖ / 3) (by positivity)
  rw [dist_eq_norm] at hx
  have hb : CStarSeminorm.spatial A B x ≤ ‖z - ofAlgTensor A B x‖ := by
    refine ciSup_le fun Q => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    have h1 := ContinuousLinearMap.le_of_opNorm_le _
      (NonUnitalStarAlgHom.norm_apply_le (pairRep Q) (z - ofAlgTensor A B x)) (w : pairSpace Q)
    rw [map_sub, hz Q, zero_sub, neg_apply, norm_neg, pairRep_ofAlgTensor_coe,
      Completion.norm_coe, Completion.norm_coe] at h1
    exact h1
  rw [← norm_ofAlgTensor] at hb
  have h2 := norm_le_norm_add_norm_sub' z (ofAlgTensor A B x)
  linarith [norm_pos_iff.2 hne]

/-- An operator between completed spaces is zero when its diagonal values at elementary vectors
are. -/
theorem eq_zero_of_inner_tmul_self {T : pairSpace P →L[ℂ] pairSpace P}
    (hT : ∀ h k, ⟪((h ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P),
      T ((h ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P)⟫_ℂ = 0) : T = 0 := by
  set i : P.H ⊗[ℂ] P.K →L[ℂ] pairSpace P := Completion.toComplL
  have hh : ∀ (h h' : P.H) (k : P.K),
      ⟪i (h ⊗ₜ k), T (i (h' ⊗ₜ k))⟫_ℂ = 0 := by
    intro h h' k
    have e1 := hT (h + h') k
    have e2 := hT (h + Complex.I • h') k
    have e3 := hT h k
    have e4 := hT h' k
    simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', Completion.coe_add,
      Completion.coe_smul, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_I, e3, e4, add_zero, zero_add, mul_zero] at e1 e2
    change ⟪((h ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P),
      T ((h' ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P)⟫_ℂ = 0
    linear_combination (1 / 2 : ℂ) * e1 - (Complex.I / 2) * e2 +
      (⟪((h ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P),
        T ((h' ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P)⟫_ℂ -
       ⟪((h' ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P),
        T ((h ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P)⟫_ℂ) / 2 * Complex.I_mul_I
  have hk : ∀ (h h' : P.H) (k k' : P.K), ⟪i (h ⊗ₜ k), T (i (h' ⊗ₜ k'))⟫_ℂ = 0 := by
    intro h h' k k'
    have e1 := hh h h' (k + k')
    have e2 := hh h h' (k + Complex.I • k')
    have e3 := hh h h' k
    have e4 := hh h h' k'
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I, e3, e4, add_zero,
      zero_add, mul_zero] at e1 e2
    linear_combination (1 / 2 : ℂ) * e1 - (Complex.I / 2) * e2 +
      (⟪i (h ⊗ₜ k), T (i (h' ⊗ₜ k'))⟫_ℂ - ⟪i (h ⊗ₜ k'), T (i (h' ⊗ₜ k))⟫_ℂ) / 2 *
        Complex.I_mul_I
  have hvw : ∀ v w, ⟪i v, T (i w)⟫_ℂ = 0 := by
    intro v w
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, inner_add_left, hy, hz, add_zero]
    | tmul h k =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add, inner_add_right, hy, hz, add_zero]
      | tmul h' k' => exact hk h h' k k'
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [zero_apply, inner_zero_right]
  exact Completion.induction_on₂ y x (isClosed_eq
    (Completion.Continuous.inner continuous_fst (T.continuous.comp continuous_snd))
    continuous_const) fun a b => hvw a b

/-- A state can be rescaled from a vector functional of a unit vector. -/
theorem isState_vectorFunctional {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {Ω : H} (hΩ : ‖Ω‖ = 1) :
    IsState ((innerSL ℂ Ω).comp ((ContinuousLinearMap.apply ℂ H Ω).comp
      (⟨π.toAlgHom.toLinearMap, map_continuous π⟩ : A →L[ℂ] (H →L[ℂ] H)))).toLinearMap := by
  refine IsState.of_norm_le (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_) ?_
  · change ‖⟪Ω, π a Ω⟫_ℂ‖ ≤ 1 * ‖a‖
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hΩ, one_mul, one_mul]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (NonUnitalStarAlgHom.norm_apply_le π a) Ω).trans
      (by rw [hΩ, mul_one])
  · change ⟪Ω, π 1 Ω⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K, hΩ]

/-- Product states separate the points of the minimal tensor product. -/
theorem eq_zero_of_forall_prodState {z : CStarMinTensor A B}
    (hz : ∀ (φ : StrongDual ℂ A) (ψ : StrongDual ℂ B), IsState φ.toLinearMap →
      IsState ψ.toLinearMap → prodState φ ψ z = 0) : z = 0 := by
  refine eq_zero_of_forall_pairRep fun P => eq_zero_of_inner_tmul_self P fun h k => ?_
  rcases eq_or_ne h 0 with rfl | hh
  · simp [show (((0 : P.H ⊗[ℂ] P.K)) : pairSpace P) = 0 from Completion.coe_zero]
  have hh0 : ‖h‖ ≠ 0 := norm_ne_zero_iff.2 hh
  set Ω : P.H := (‖h‖⁻¹ : ℂ) • h
  have hΩ : ‖Ω‖ = 1 := by simp [Ω, norm_smul, hh0]
  obtain ⟨φ, hφ, hφa⟩ : ∃ φ : StrongDual ℂ A, IsState φ.toLinearMap ∧
      ∀ a, φ a = ⟪Ω, P.left a Ω⟫_ℂ := ⟨_, isState_vectorFunctional P.left hΩ, fun a => rfl⟩
  have hS : leftSlice φ z = 0 :=
    eq_zero_of_forall_state fun ψ hψ => hz φ ψ hφ hψ
  let ev : CStarMinTensor A B →L[ℂ] ℂ :=
    (innerSL ℂ ((h ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P)).comp
      ((ContinuousLinearMap.apply ℂ (pairSpace P)
        ((h ⊗ₜ k : P.H ⊗[ℂ] P.K) : pairSpace P)).comp (pairRepCLM P))
  let rhoCLM : B →L[ℂ] ℂ :=
    (innerSL ℂ k).comp ((ContinuousLinearMap.apply ℂ P.K k).comp
      (⟨P.right.toAlgHom.toLinearMap, map_continuous P.right⟩ : B →L[ℂ] (P.K →L[ℂ] P.K)))
  have hev : ev = ((‖h‖ : ℂ) * (‖h‖ : ℂ)) • rhoCLM.comp (leftSlice φ) :=
    clm_ext fun a b => by
      change ⟪_, pairRep P (tmul a b) _⟫_ℂ = (‖h‖ : ℂ) * (‖h‖ : ℂ) *
        ⟪k, P.right (leftSlice φ (tmul a b)) k⟫_ℂ
      rw [inner_pairRep_tmul, leftSlice_tmul hφ, hφa, map_smul, smul_apply, inner_smul_right]
      simp only [Ω, map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
      field_simp [Complex.ofReal_ne_zero.2 hh0]
  change ev z = 0
  rw [hev, smul_apply, ContinuousLinearMap.comp_apply, hS, map_zero, smul_zero]

end StandardForms.CompactQuantumGroup

end
