import Canon.Lemmas.QuantumGroup.Haar.Convolution
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.SliceInequality
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The regular corepresentation as a pairing

Let `h` be a left invariant state of `Δ` and `Λ : A → H` the map into its GNS space.  The regular
corepresentation is the isometry `Λ x ⊗ a ↦ (Λ ⊗ id) (Δ x (1 ⊗ a))`.  Instead of a multiplier we
keep its three pairings, all bounded by the Cauchy–Schwarz inequality for slices: the slices
`w ↦ (h ⊗ id) ((y* ⊗ 1) w)` and `w ↦ (h ⊗ id) (Δ x* w)`, and the coefficient
`(h ⊗ id) ((y* ⊗ 1) Δ x)`, extended from `Λ y`, `Λ x` to all of `H`.

## Main definitions

* `IsRegularGNS Δ h Λ`: the standing hypotheses on `Δ`, `h` and `Λ`.
* `rowPairing`, `colPairing`, `regCoeff`: the three pairings.

## Main results

* `exists_isRegularGNS`: every left invariant state has such a map.
-/

noncomputable section

open CStarAlgebra CStarMinTensor QuantumHaar
open scoped InnerProductSpace

universe u

namespace StandardForms.CompactQuantumGroup

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- The seminorm `w ↦ ‖(φ ⊗ id) (w* w)‖ ^ (1 / 2)` of the slice by `φ`. -/
def sliceNorm (φ : StrongDual ℂ A) (w : CStarMinTensor A B) : ℝ :=
  √‖leftSlice φ (star w * w)‖

/-- The slice seminorm of a state is at most the norm. -/
theorem sliceNorm_le {φ : StrongDual ℂ A} (hφ : IsState φ.toLinearMap) (w : CStarMinTensor A B) :
    sliceNorm φ w ≤ ‖w‖ := by
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg w, ?_⟩
  exact (norm_leftSlice_apply_le hφ _).trans_eq
    (by rw [CStarRing.norm_star_mul_self, sq])

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `Λ` is the map into the GNS space of the left invariant state `h` of `Δ`. -/
structure IsRegularGNS (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (h : StrongDual ℂ A) (Λ : A →L[ℂ] H) :
    Prop where
  isState : IsState h.toLinearMap
  left_inv : ∀ a, leftConv Δ h a = h a • 1
  inner_apply : ∀ a b, ⟪Λ a, Λ b⟫_ℂ = h (star a * b)
  denseRange : DenseRange Λ

/-- Every left invariant state has a map into a Hilbert space with dense range inducing it. -/
theorem exists_isRegularGNS {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : StrongDual ℂ A}
    (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Λ : A →L[ℂ] H), IsRegularGNS Δ h Λ := by
  obtain ⟨H, _, _, _, π, Ω, hΩ, hπ⟩ := hh.exists_gns
  simp only [ContinuousLinearMap.coe_coe] at hπ
  let Λ₀ : A →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun a => π a Ω
      map_add' := fun a b => by rw [map_add, add_apply]
      map_smul' := fun c a => by rw [map_smul]; rfl } 1 fun a => by
    refine ((π a).le_opNorm Ω).trans ?_
    rw [hΩ, mul_one, one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le π a
  let K := (LinearMap.range Λ₀.toLinearMap).topologicalClosure
  have : CompleteSpace K :=
    (LinearMap.range Λ₀.toLinearMap).isClosed_topologicalClosure.completeSpace_coe
  refine ⟨K, inferInstance, inferInstance, inferInstance,
    Λ₀.codRestrict K fun a => Submodule.le_topologicalClosure _ ⟨a, rfl⟩, hh, hl, fun a b => ?_, ?_⟩
  · change ⟪π a Ω, π b Ω⟫_ℂ = _
    rw [hπ, map_mul, StarHomClass.map_star π, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  · intro x
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
    exact x.2

variable {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : StrongDual ℂ A} {Λ : A →L[ℂ] H}

section Bounds

variable (hG : IsRegularGNS Δ h Λ)
include hG

/-- The state on `a* a` is the square of the norm of the vector of `a`. -/
theorem IsRegularGNS.apply_star_mul_self (a : A) : h (star a * a) = ((‖Λ a‖ ^ 2 : ℝ) : ℂ) := by
  rw [← hG.inner_apply, inner_self_eq_norm_sq_to_K]
  simp

/-- The multiple of the unit by `h (a* a)` has norm at most `‖Λ a‖ ^ 2`. -/
theorem IsRegularGNS.norm_apply_smul_one_le (a : A) :
    ‖h (star a * a) • (1 : A)‖ ≤ ‖Λ a‖ ^ 2 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (h (star a * a) • (1 : A)) 0, norm_zero]
    positivity
  · rw [norm_smul, hG.apply_star_mul_self, Complex.norm_real, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

/-- The slice seminorm of `a ⊗ 1`. -/
theorem IsRegularGNS.sliceNorm_inl (a : A) :
    sliceNorm h (tmul a (1 : A)) ≤ ‖Λ a‖ := by
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  rw [star_tmul, tmul_mul_tmul, star_one, one_mul, leftSlice_tmul hG.isState]
  exact hG.norm_apply_smul_one_le a

/-- The slice seminorm of `Δ a`. -/
theorem IsRegularGNS.sliceNorm_comul (a : A) : sliceNorm h (Δ a) ≤ ‖Λ a‖ := by
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  rw [← StarHomClass.map_star Δ, ← map_mul]
  exact (le_of_eq (congrArg norm (hG.left_inv _))).trans (hG.norm_apply_smul_one_le a)

/-- The Cauchy–Schwarz bound for slices against `a ⊗ 1`. -/
theorem IsRegularGNS.norm_slice_inl_mul_le (a : A) (w : CStarMinTensor A A) :
    ‖leftSlice h (star (tmul a (1 : A)) * w)‖ ≤ ‖Λ a‖ * sliceNorm h w :=
  (norm_leftSlice_star_mul_le hG.isState _ w).trans
    (mul_le_mul_of_nonneg_right (hG.sliceNorm_inl a) (Real.sqrt_nonneg _))

/-- The Cauchy–Schwarz bound for slices against `Δ a`. -/
theorem IsRegularGNS.norm_slice_comul_mul_le (a : A) (w : CStarMinTensor A A) :
    ‖leftSlice h (star (Δ a) * w)‖ ≤ ‖Λ a‖ * sliceNorm h w :=
  (norm_leftSlice_star_mul_le hG.isState _ w).trans
    (mul_le_mul_of_nonneg_right (hG.sliceNorm_comul a) (Real.sqrt_nonneg _))

end Bounds

variable (h) in
/-- The slices `w ↦ (h ⊗ id) ((θ y)* w)` along a linear map `θ`. -/
def sliceForm (θ : A →L[ℂ] CStarMinTensor A A) : A →ₗ⋆[ℂ] CStarMinTensor A A →L[ℂ] A where
  toFun y := (leftSlice h).comp (ContinuousLinearMap.mul ℂ _ (star (θ y)))
  map_add' x y := by
    rw [map_add, star_add, map_add, ContinuousLinearMap.comp_add]
  map_smul' c y := by
    rw [map_smul, star_smul, map_smul, ContinuousLinearMap.comp_smul]
    rfl

/-- The value of a slice form. -/
theorem sliceForm_apply (θ : A →L[ℂ] CStarMinTensor A A) (y : A) (w : CStarMinTensor A A) :
    sliceForm h θ y w = leftSlice h (star (θ y) * w) := rfl

variable (A) in
/-- The embedding of the first leg as a continuous linear map. -/
def inlCLM : A →L[ℂ] CStarMinTensor A A :=
  LinearMap.mkContinuous { toFun := inl A A, map_add' := map_add _, map_smul' := map_smul _ } 1
    fun x => (one_mul ‖x‖).symm ▸ NonUnitalStarAlgHom.norm_apply_le (inl A A) x

/-- The value of the embedding of the first leg. -/
theorem inlCLM_apply (a : A) : inlCLM A a = tmul a 1 := rfl

variable (h Λ) in
/-- The slices `w ↦ (h ⊗ id) ((y* ⊗ 1) w)`, extended from `Λ y` to the GNS space. -/
def rowPairing : H →L⋆[ℂ] CStarMinTensor A A →L[ℂ] A :=
  (sliceForm h (inlCLM A)).extendOfNorm Λ.toLinearMap

variable (Δ h Λ) in
/-- The slices `w ↦ (h ⊗ id) ((Δ x)* w)`, extended from `Λ x` to the GNS space. -/
def colPairing : H →L⋆[ℂ] CStarMinTensor A A →L[ℂ] A :=
  (sliceForm h (comulCLM Δ)).extendOfNorm Λ.toLinearMap

section Pairings

variable (hG : IsRegularGNS Δ h Λ)
include hG

/-- The bound of a slice form by the GNS norm. -/
theorem norm_sliceForm_le {θ : A →L[ℂ] CStarMinTensor A A}
    (hθ : ∀ a, sliceNorm h (θ a) ≤ ‖Λ a‖) (y : A) : ‖sliceForm h θ y‖ ≤ 1 * ‖Λ y‖ := by
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  rw [sliceForm_apply]
  exact (norm_leftSlice_star_mul_le hG.isState _ w).trans
    (mul_le_mul (hθ y) (sliceNorm_le hG.isState w) (Real.sqrt_nonneg _) (norm_nonneg _))

/-- The row pairing at a vector of the algebra. -/
theorem rowPairing_apply (y : A) (w : CStarMinTensor A A) :
    rowPairing h Λ (Λ y) w = leftSlice h (tmul (star y) 1 * w) := by
  have hb : ∀ a, sliceNorm h (inlCLM A a) ≤ ‖Λ a‖ := fun a => by
    rw [inlCLM_apply]
    exact hG.sliceNorm_inl a
  refine (DFunLike.congr_fun (LinearMap.extendOfNorm_eq (f := sliceForm h (inlCLM A))
    (e := Λ.toLinearMap) hG.denseRange ⟨1, norm_sliceForm_le hG hb⟩ y) w).trans ?_
  rw [sliceForm_apply, inlCLM_apply, star_tmul, star_one]

/-- The column pairing at a vector of the algebra. -/
theorem colPairing_apply (x : A) (w : CStarMinTensor A A) :
    colPairing Δ h Λ (Λ x) w = leftSlice h (star (Δ x) * w) := by
  have hb : ∀ a, sliceNorm h (comulCLM Δ a) ≤ ‖Λ a‖ := fun a => by
    rw [comulCLM_apply]
    exact hG.sliceNorm_comul a
  refine (DFunLike.congr_fun (LinearMap.extendOfNorm_eq (f := sliceForm h (comulCLM Δ))
    (e := Λ.toLinearMap) hG.denseRange ⟨1, norm_sliceForm_le hG hb⟩ x) w).trans ?_
  rw [sliceForm_apply, comulCLM_apply]

/-- The row pairing is bounded by the slice seminorm. -/
theorem norm_rowPairing_le (p : H) (w : CStarMinTensor A A) :
    ‖rowPairing h Λ p w‖ ≤ ‖p‖ * sliceNorm h w := by
  refine hG.denseRange.induction_on p (isClosed_le (by fun_prop) (by fun_prop)) fun y => ?_
  rw [rowPairing_apply hG, show tmul (star y) (1 : A) = star (tmul y 1) by rw [star_tmul, star_one]]
  exact hG.norm_slice_inl_mul_le y w

/-- The row pairing is linear over the second leg on the right. -/
theorem rowPairing_mul_inr (p : H) (w : CStarMinTensor A A) (a : A) :
    rowPairing h Λ p (w * tmul 1 a) = rowPairing h Λ p w * a := by
  refine hG.denseRange.induction_on p (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
  rw [rowPairing_apply hG, rowPairing_apply hG, ← mul_assoc, leftSlice_mul_inr hG.isState]

/-- The column pairing is linear over the second leg on the right. -/
theorem colPairing_mul_inr (q : H) (w : CStarMinTensor A A) (a : A) :
    colPairing Δ h Λ q (w * tmul 1 a) = colPairing Δ h Λ q w * a := by
  refine hG.denseRange.induction_on q (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
  rw [colPairing_apply hG, colPairing_apply hG, ← mul_assoc, leftSlice_mul_inr hG.isState]

/-- The row pairing of an elementary tensor. -/
theorem rowPairing_tmul (p : H) (z a : A) :
    rowPairing h Λ p (tmul z a) = ⟪p, Λ z⟫_ℂ • a := by
  refine hG.denseRange.induction_on p (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
  rw [rowPairing_apply hG, tmul_mul_tmul, one_mul, leftSlice_tmul hG.isState, hG.inner_apply]

/-- The column pairing of `Δ z` is an inner product, by left invariance. -/
theorem colPairing_comul (q : H) (z : A) :
    colPairing Δ h Λ q (Δ z) = ⟪q, Λ z⟫_ℂ • 1 := by
  refine hG.denseRange.induction_on q (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
  rw [colPairing_apply hG, ← StarHomClass.map_star Δ, ← map_mul, hG.inner_apply]
  exact hG.left_inv _

end Pairings

/-- The coefficient of the regular corepresentation at a vector of the algebra in the first
argument. -/
def rowCoeff (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (h : StrongDual ℂ A) (Λ : A →L[ℂ] H) (p : H) :
    H →L[ℂ] A :=
  ((rowPairing h Λ p).comp (comulCLM Δ)).toLinearMap.extendOfNorm Λ.toLinearMap

section Coefficient

variable (hG : IsRegularGNS Δ h Λ)
include hG

/-- The coefficient at a vector of the algebra in the second argument. -/
theorem rowCoeff_apply (p : H) (x : A) : rowCoeff Δ h Λ p (Λ x) = rowPairing h Λ p (Δ x) :=
  LinearMap.extendOfNorm_eq (e := Λ.toLinearMap) hG.denseRange ⟨‖p‖, fun x =>
    (norm_rowPairing_le hG p (Δ x)).trans
      (mul_le_mul_of_nonneg_left (hG.sliceNorm_comul x) (norm_nonneg p))⟩ x

/-- The coefficient is bounded by the norms of the vectors. -/
theorem norm_rowCoeff_le (p q : H) : ‖rowCoeff Δ h Λ p q‖ ≤ ‖p‖ * ‖q‖ := by
  refine hG.denseRange.induction_on q (isClosed_le (by fun_prop) (by fun_prop)) fun x => ?_
  rw [rowCoeff_apply hG]
  exact (norm_rowPairing_le hG p (Δ x)).trans
    (mul_le_mul_of_nonneg_left (hG.sliceNorm_comul x) (norm_nonneg p))

end Coefficient

/-- The coefficient map of the regular corepresentation: `(Λ y, Λ x) ↦ (h ⊗ id) ((y* ⊗ 1) Δ x)`. -/
def regCoeff (hG : IsRegularGNS Δ h Λ) : H →L⋆[ℂ] H →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := rowCoeff Δ h Λ
      map_add' := fun p p' => DFunLike.ext' <| hG.denseRange.equalizer (by fun_prop) (by fun_prop)
        (funext fun x => by
          simp only [Function.comp_apply, add_apply, rowCoeff_apply hG, map_add])
      map_smul' := fun r p => DFunLike.ext' <| hG.denseRange.equalizer (by fun_prop) (by fun_prop)
        (funext fun x => by
          simp only [Function.comp_apply, smul_apply, rowCoeff_apply hG, map_smulₛₗ]) }
    1 fun p => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) (norm_rowCoeff_le hG p)

section Values

variable (hG : IsRegularGNS Δ h Λ)
include hG

/-- The coefficient at a vector of the algebra in the second argument. -/
theorem regCoeff_apply (p : H) (x : A) : regCoeff hG p (Λ x) = rowPairing h Λ p (Δ x) :=
  rowCoeff_apply hG p x

/-- The coefficient at two vectors of the algebra. -/
theorem regCoeff_apply_apply (y x : A) :
    regCoeff hG (Λ y) (Λ x) = leftSlice h (tmul (star y) 1 * Δ x) := by
  rw [regCoeff_apply, rowPairing_apply hG]

/-- The column pairing of an elementary tensor is the adjoint of a coefficient. -/
theorem colPairing_tmul (q : H) (y a : A) :
    colPairing Δ h Λ q (tmul y a) = star (regCoeff hG (Λ y) q) * a := by
  refine hG.denseRange.induction_on q (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
  have hy : tmul y a = tmul y (1 : A) * tmul 1 a := by rw [tmul_mul_tmul, mul_one, one_mul]
  rw [colPairing_apply hG, regCoeff_apply_apply, ← leftSlice_star hG.isState, star_mul, star_tmul,
    star_star, star_one, hy, ← mul_assoc, leftSlice_mul_inr hG.isState]

end Values

end StandardForms.CompactQuantumGroup

end
