import Canon.Analysis.CStarAlgebra.CompactTensor
import Canon.Lemmas.Analysis.CStarAlgebra.StateSlice
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Entries of elements of `B(H) ⊗ A` and multipliers of `K(H) ⊗ A`

For a unit vector `e`, the entry of `Z` in `B(H) ⊗ A` at `ξ`, `η` is the element of `A` that
`(|e⟩⟨ξ| ⊗ 1) Z (|η⟩⟨e| ⊗ 1)` carries; entries separate the points of `K(H) ⊗ A`.  A double
centralizer of a C*-algebra is determined by its left action, which is a map of right modules.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra
open scoped InnerProductSpace

universe u

namespace DoubleCentralizer

variable {M : Type u} [NonUnitalCStarAlgebra M] (v : 𝓜(ℂ, M))

/-- Elements with equal products on the left are equal. -/
theorem eq_of_forall_mul_eq {a b : M} (h : ∀ z, z * a = z * b) : a = b :=
  sub_eq_zero.1 <| (CStarRing.star_mul_self_eq_zero_iff _).1 <| by
    rw [mul_sub, h, sub_self]

/-- Elements with equal products on the right are equal. -/
theorem eq_of_forall_mul_eq' {a b : M} (h : ∀ z, a * z = b * z) : a = b :=
  star_injective <| eq_of_forall_mul_eq fun z => by
    simpa using congrArg star (h (star z))

/-- The left action is a map of right modules. -/
theorem fst_mul_right (x y : M) : v.fst (x * y) = v.fst x * y :=
  eq_of_forall_mul_eq fun z => by rw [← v.central, ← mul_assoc, v.central, mul_assoc]

/-- The right action is a map of left modules. -/
theorem snd_mul_left (x y : M) : v.snd (x * y) = x * v.snd y :=
  eq_of_forall_mul_eq' fun z => by rw [v.central, mul_assoc, ← v.central, mul_assoc]

variable {v}

/-- Multipliers with equal left actions are equal. -/
theorem ext_fst {w : 𝓜(ℂ, M)} (h : ∀ x, v.fst x = w.fst x) : v = w := by
  refine DoubleCentralizer.ext ℂ M v w (Prod.ext (ContinuousLinearMap.ext h) ?_)
  exact ContinuousLinearMap.ext fun x => eq_of_forall_mul_eq' fun y => by
    rw [v.central, w.central, h]

/-- The left action of a unitary multiplier preserves `star x * y`. -/
theorem star_fst_mul_fst (hv : v ∈ unitary (𝓜(ℂ, M))) (x y : M) :
    star (v.fst x) * v.fst y = star x * y := by
  have h1 : star (v.fst x) = (star v).snd (star x) := by rw [star_snd, star_star]
  have h2 : (star v).fst (v.fst y) = y := by
    have := congrArg (fun w : 𝓜(ℂ, M) => w.fst y) (Unitary.star_mul_self_of_mem hv)
    simpa [mul_fst, one_fst] using this
  rw [h1, (star v).central, h2]

/-- The right action of a unitary multiplier preserves `x * star y`. -/
theorem snd_mul_star_snd (hv : v ∈ unitary (𝓜(ℂ, M))) (x y : M) :
    v.snd x * star (v.snd y) = x * star y := by
  have h1 : star (v.snd y) = (star v).fst (star y) := by rw [star_fst, star_star]
  have h2 : v.fst ((star v).fst (star y)) = star y := by
    have := congrArg (fun w : 𝓜(ℂ, M) => w.fst (star y)) (Unitary.mul_star_self_of_mem hv)
    simpa [mul_fst, one_fst] using this
  rw [h1, v.central, h2]

/-- An element orthogonal to the range of the left action of a unitary multiplier vanishes. -/
theorem eq_zero_of_star_fst_mul (hv : v ∈ unitary (𝓜(ℂ, M))) {d : M}
    (h : ∀ x, star (v.fst x) * d = 0) : d = 0 := by
  have h2 : v.fst ((star v).fst d) = d := by
    have := congrArg (fun w : 𝓜(ℂ, M) => w.fst d) (Unitary.mul_star_self_of_mem hv)
    simpa [mul_fst, one_fst] using this
  exact (CStarRing.star_mul_self_eq_zero_iff d).1 (by simpa only [h2] using h ((star v).fst d))

end DoubleCentralizer

namespace CStarMinTensor

variable {H A B : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [CStarAlgebra A] [CStarAlgebra B]

variable (A) in
/-- The map `S ↦ S ⊗ a` as a continuous linear map. -/
def tmulLeftCLM {C : Type u} [CStarAlgebra C] (a : A) : C →L[ℂ] CStarMinTensor C A :=
  LinearMap.mkContinuous
    { toFun := fun S => tmul S a
      map_add' := fun S T => by simp only [tmul, TensorProduct.add_tmul, map_add]
      map_smul' := fun c S => smul_tmul c S a } ‖a‖
    fun S => (norm_tmul_le S a).trans_eq (mul_comm _ _)

/-- The map `a ↦ S ⊗ a` as a continuous linear map. -/
def tmulRightCLM {C : Type u} [CStarAlgebra C] (S : C) : A →L[ℂ] CStarMinTensor C A :=
  LinearMap.mkContinuous
    { toFun := fun a => tmul S a
      map_add' := fun a b => by simp only [tmul, TensorProduct.tmul_add, map_add]
      map_smul' := fun c a => tmul_smul c S a } ‖S‖ fun a => norm_tmul_le S a

/-- The value of `tmulRightCLM`. -/
theorem tmulRightCLM_apply {C : Type u} [CStarAlgebra C] (S : C) (a : A) :
    tmulRightCLM S a = tmul S a := rfl

variable (e ξ η : H)

/-- The entry at `ξ`, `η`, computed with the auxiliary vector `e`. -/
def entry : CStarMinTensor (H →L[ℂ] H) A →L[ℂ] A :=
  (vectorSlice (StarAlgHom.id ℂ (H →L[ℂ] H)) e).comp
    (ContinuousLinearMap.mulLeftRight ℂ _ (tmul (rankOne ℂ e ξ) 1) (tmul (rankOne ℂ η e) 1))

variable {e}

/-- The entry of an elementary tensor. -/
theorem entry_tmul (he : ‖e‖ = 1) (S : H →L[ℂ] H) (a : A) :
    entry e ξ η (tmul S a) = ⟪ξ, S η⟫_ℂ • a := by
  rw [entry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    tmul_mul_tmul, tmul_mul_tmul, vectorSlice_tmul, one_mul, mul_one]
  simp [ContinuousLinearMap.mul_def, inner_smul_right, he]

/-- Sandwiching by rank-one operators gives the entry. -/
theorem rankOne_mul_mul_rankOne (he : ‖e‖ = 1) (x y z w : H)
    (Z : CStarMinTensor (H →L[ℂ] H) A) :
    tmul (rankOne ℂ x y) 1 * Z * tmul (rankOne ℂ z w) 1 =
      tmul (rankOne ℂ x w) (entry e y z Z) := by
  refine DFunLike.congr_fun (clm_ext (S := ContinuousLinearMap.mulLeftRight ℂ _
    (tmul (rankOne ℂ x y) (1 : A)) (tmul (rankOne ℂ z w) 1))
    (T := (tmulRightCLM (rankOne ℂ x w)).comp (entry e y z)) fun S a => ?_) Z
  rw [ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.comp_apply, entry_tmul y z he,
    map_smul, tmulRightCLM_apply, tmul_mul_tmul, tmul_mul_tmul, one_mul, mul_one, ← smul_tmul]
  congr 1
  ext t
  simp [ContinuousLinearMap.mul_def, smul_smul, mul_comm]

/-- The entries of a product with a rank-one tensor in the middle. -/
theorem entry_mul_rankOne_mul (he : ‖e‖ = 1) (x y : H) (b : A)
    (Z W : CStarMinTensor (H →L[ℂ] H) A) :
    entry e ξ η (Z * tmul (rankOne ℂ x y) b * W) = entry e ξ x Z * b * entry e y η W := by
  refine DFunLike.congr_fun (clm_ext (S := (entry e ξ η).comp
    (((ContinuousLinearMap.mul ℂ _).flip W).comp
      ((ContinuousLinearMap.mul ℂ _).flip (tmul (rankOne ℂ x y) b))))
    (T := ((ContinuousLinearMap.mul ℂ A).flip (entry e y η W)).comp
      (((ContinuousLinearMap.mul ℂ A).flip b).comp (entry e ξ x))) fun S a => ?_) Z
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', entry_tmul _ _ he]
  rw [tmul_mul_rankOne, smul_mul_assoc, smul_mul_assoc]
  refine DFunLike.congr_fun (clm_ext (S := (entry e ξ η).comp
    (ContinuousLinearMap.mul ℂ _ (tmul (rankOne ℂ (S x) y) (a * b))))
    (T := (⟪ξ, S x⟫_ℂ • ContinuousLinearMap.mul ℂ A (a * b)).comp (entry e y η)) fun R c => ?_) W
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', tmul_mul_tmul,
    smul_apply, entry_tmul _ _ he, mul_smul_comm, smul_smul]
  simp [ContinuousLinearMap.mul_def, inner_smul_right, mul_comm]

/-- A rank-one tensor on the left of an entry. -/
theorem entry_rankOne_mul (he : ‖e‖ = 1) (x y : H) (a : A)
    (Z : CStarMinTensor (H →L[ℂ] H) A) :
    entry e ξ η (tmul (rankOne ℂ x y) a * Z) = ⟪ξ, x⟫_ℂ • (a * entry e y η Z) := by
  have h := entry_mul_rankOne_mul ξ η he x y a 1 Z
  rw [one_mul, ← tmul_one_one, entry_tmul _ _ he] at h
  simpa [smul_mul_assoc] using h

/-- A rank-one tensor on the right of an entry. -/
theorem entry_mul_rankOne (he : ‖e‖ = 1) (x y : H) (a : A)
    (Z : CStarMinTensor (H →L[ℂ] H) A) :
    entry e ξ η (Z * tmul (rankOne ℂ x y) a) = ⟪y, η⟫_ℂ • (entry e ξ x Z * a) := by
  have h := entry_mul_rankOne_mul ξ η he x y a Z 1
  rw [mul_one, ← tmul_one_one, entry_tmul _ _ he] at h
  simpa [mul_smul_comm] using h

/-- An operator on the left moves to the first vector as its adjoint. -/
theorem entry_op_mul (he : ‖e‖ = 1) (S : H →L[ℂ] H) (Z : CStarMinTensor (H →L[ℂ] H) A) :
    entry e ξ η (tmul S 1 * Z) = entry e (ContinuousLinearMap.adjoint S ξ) η Z := by
  refine DFunLike.congr_fun (clm_ext (S := (entry e ξ η).comp
    (ContinuousLinearMap.mul ℂ _ (tmul S (1 : A))))
    (T := entry e (ContinuousLinearMap.adjoint S ξ) η) fun R a => ?_) Z
  simp [ContinuousLinearMap.mul_apply', tmul_mul_tmul, entry_tmul _ _ he,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_inner_left]

/-- The adjoint exchanges the two vectors. -/
theorem entry_star (he : ‖e‖ = 1) (Z : CStarMinTensor (H →L[ℂ] H) A) :
    entry e ξ η (star Z) = star (entry e η ξ Z) := by
  refine denseRange_ofAlgTensor.induction_on Z (isClosed_eq (by fun_prop) (by fun_prop))
    fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, star_add, hy, hz]
  | tmul S a =>
    rw [show ofAlgTensor (H →L[ℂ] H) A (S ⊗ₜ a) = tmul S a from rfl, star_tmul,
      entry_tmul _ _ he, entry_tmul _ _ he, star_smul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
    rfl

/-- Entries commute with `id ⊗ φ`. -/
theorem entry_mapRight (he : ‖e‖ = 1) (φ : A →⋆ₐ[ℂ] B)
    (Z : CStarMinTensor (H →L[ℂ] H) A) :
    entry e ξ η (mapRight (H →L[ℂ] H) φ Z) = φ (entry e ξ η Z) := by
  have hφ : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le φ a
  refine denseRange_ofAlgTensor.induction_on Z
    (isClosed_eq ((entry e ξ η).continuous.comp (continuous_mapRight _ φ))
      (hφ.comp (entry e ξ η).continuous)) fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul S a =>
    rw [show ofAlgTensor (H →L[ℂ] H) A (S ⊗ₜ a) = tmul S a from rfl, mapRight_tmul,
      entry_tmul _ _ he, entry_tmul _ _ he, map_smul]

/-- A slice of the entries is the matrix element of the slice. -/
theorem apply_entry (he : ‖e‖ = 1) {φ : StrongDual ℂ A}
    (hφ : CStarAlgebra.IsState φ.toLinearMap) (Z : CStarMinTensor (H →L[ℂ] H) A) :
    φ (entry e ξ η Z) = ⟪ξ, rightSlice φ Z η⟫_ℂ := by
  refine DFunLike.congr_fun (clm_ext (S := φ.comp (entry e ξ η))
    (T := ((innerSL ℂ ξ).comp (ContinuousLinearMap.apply ℂ H η)).comp (rightSlice φ))
    fun S a => ?_) Z
  simp [entry_tmul _ _ he, rightSlice_tmul hφ, mul_comm]

/-- Induction over `K(H) ⊗ A`: a closed condition stable under sums and scalars which holds on the
rank-one tensors holds everywhere. -/
theorem compactTensor_induction {P : CStarMinTensor (H →L[ℂ] H) A → Prop}
    (hc : IsClosed {z | P z}) (h0 : P 0) (hadd : ∀ z w, P z → P w → P (z + w))
    (hsmul : ∀ (c : ℂ) z, P z → P (c • z)) (h : ∀ x y a, P (tmul (rankOne ℂ x y) a))
    {z : CStarMinTensor (H →L[ℂ] H) A} (hz : z ∈ compactTensor H A) : P z :=
  mapsTo_compactSubmodule H A (ContinuousLinearMap.id ℂ _)
    { carrier := {z | P z}, add_mem' := fun {a b} => hadd a b, zero_mem' := h0,
      smul_mem' := hsmul } hc h hz

/-- Continuous linear maps on `K(H) ⊗ A` which agree on the rank-one tensors are equal. -/
theorem compactTensor_clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S T : compactTensor H A →L[ℂ] E}
    (h : ∀ x y a, S (rankOneTmul x y a) = T (rankOneTmul x y a)) : S = T := by
  refine ContinuousLinearMap.ext fun z => sub_eq_zero.1 ?_
  let G : compactSubmodule H A →L[ℂ] E := S - T
  let C : Submodule ℂ (CStarMinTensor (H →L[ℂ] H) A) := G.ker.map (compactSubmodule H A).subtype
  have hC : IsClosed (C : Set (CStarMinTensor (H →L[ℂ] H) A)) :=
    (isClosed_compactSubmodule H A).isClosedEmbedding_subtypeVal.isClosedMap _ G.isClosed_ker
  have hz : (z : CStarMinTensor (H →L[ℂ] H) A) ∈ C :=
    Submodule.topologicalClosure_minimal _ (t := C) (Submodule.span_le.2 ?_) hC z.2
  obtain ⟨w, hw, hwz⟩ := hz
  swap
  · rintro _ ⟨p, rfl⟩
    exact Submodule.mem_map.2 ⟨rankOneTmul p.1.1 p.1.2 p.2, sub_eq_zero.2 (h _ _ _), rfl⟩
  rw [← Subtype.ext (hwz : (w : CStarMinTensor (H →L[ℂ] H) A) = z)]
  exact hw

/-- Entries separate the points of `K(H) ⊗ A`. -/
theorem eq_zero_of_forall_entry (he : ‖e‖ = 1) {Z : CStarMinTensor (H →L[ℂ] H) A}
    (hZ : Z ∈ compactTensor H A) (h : ∀ x y, entry e x y Z = 0) : Z = 0 := by
  have hee : ∀ x y : H, ∀ a : A, tmul (rankOne ℂ x y) a =
      tmul (rankOne ℂ x e) a * tmul (rankOne ℂ e y) 1 := fun x y a => by
    rw [tmul_mul_rankOne, mul_one]; simp [he]
  have hee' : ∀ x y : H, ∀ a : A, tmul (rankOne ℂ x y) a =
      tmul (rankOne ℂ x e) 1 * tmul (rankOne ℂ e y) a := fun x y a => by
    rw [tmul_mul_rankOne, one_mul]; simp [he]
  have key : ∀ w ∈ compactTensor H A, ∀ w' ∈ compactTensor H A, w * Z * w' = 0 := by
    intro w hw
    refine compactTensor_induction (P := fun w => ∀ w' ∈ compactTensor H A, w * Z * w' = 0)
      ?_ (by simp) (fun a b ha hb w' hw' => by simp [add_mul, ha w' hw', hb w' hw'])
      (fun c a ha w' hw' => by simp [ha w' hw']) ?_ hw
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun w' => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
    intro x y a w' hw'
    refine compactTensor_induction (P := fun w' => tmul (rankOne ℂ x y) a * Z * w' = 0)
      (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
      (fun p q hp hq => by simp [mul_add, hp, hq])
      (fun c p hp => by simp [hp]) (fun z t b => ?_) hw'
    rw [hee x y a, hee' z t b, mul_assoc (tmul (rankOne ℂ x e) a), ← mul_assoc,
      mul_assoc (tmul (rankOne ℂ x e) a), rankOne_mul_mul_rankOne he, h]
    simp [tmul]
  have h1 : star (star Z * Z) * (star Z * Z) = 0 := by
    rw [star_mul, star_star]
    exact key (star Z) (star_mem hZ) (star Z * Z) (mul_mem (star_mem hZ) hZ)
  exact (CStarRing.star_mul_self_eq_zero_iff Z).1
    ((CStarRing.star_mul_self_eq_zero_iff _).1 h1)

end CStarMinTensor

end
