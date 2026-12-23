import Canon.Lemmas.VonNeumann.TracialGNS
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Tensor products of operators on the completed tensor product of two Hilbert spaces

The Hilbert space tensor product is the completion of the algebraic one. A pair of bounded
operators acts on it factorwise, and pairing with a fixed vector of one factor gives a bounded
map to the other factor, which intertwines the operators of that factor.

## Main definitions

* `SmallIndexSubfactors.TensorSpace`, `tensorVec`, `opTensor`: space, pure vectors, operators.
* `SmallIndexSubfactors.tensorAlg`: the span of the operators `a ⊠ b` with `a`, `b` in two
  star-subalgebras.
* `SmallIndexSubfactors.sliceFst`, `SmallIndexSubfactors.sliceSnd`: the slice maps.
-/

open scoped InnerProductSpace TensorProduct
open UniformSpace

namespace SmallIndexSubfactors

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The Hilbert space tensor product. -/
abbrev TensorSpace := Completion (E ⊗[ℂ] F)

variable {E F}

/-- The pure vectors, as a continuous bilinear map. -/
noncomputable def tensorVec : E →L[ℂ] F →L[ℂ] TensorSpace E F :=
  (ContinuousLinearMap.compL ℂ F (E ⊗[ℂ] F) (TensorSpace E F) Completion.toComplL) ∘L
    TensorProduct.mkL ℂ E F

/-- The value of a pure vector. -/
theorem tensorVec_apply (x : E) (y : F) :
    tensorVec x y = ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : TensorSpace E F) := rfl

/-- The inner product of two pure vectors. -/
theorem inner_tensorVec (x x' : E) (y y' : F) :
    ⟪tensorVec x y, tensorVec x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ := by
  rw [tensorVec_apply, tensorVec_apply, Completion.inner_coe, TensorProduct.inner_tmul]

/-- The span of the pure vectors is dense, in the form of an induction principle. -/
theorem tensorVec_induction {P : TensorSpace E F → Prop} (hP : IsClosed {ξ | P ξ}) (h0 : P 0)
    (hvec : ∀ x y, P (tensorVec x y)) (hadd : ∀ ξ η, P ξ → P η → P (ξ + η)) (ξ : TensorSpace E F) :
    P ξ := by
  refine Completion.induction_on ξ hP fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => rw [Completion.coe_zero]; exact h0
  | tmul x y => exact hvec x y
  | add a b ha hb => rw [Completion.coe_add]; exact hadd _ _ ha hb

/-- Maps out of the tensor product agreeing on pure vectors are equal. -/
theorem ext_tensorVec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {S T : TensorSpace E F →L[ℂ] G} (h : ∀ x y, S (tensorVec x y) = T (tensorVec x y)) : S = T := by
  ext ξ
  refine tensorVec_induction (isClosed_eq S.continuous T.continuous) (by simp) h
    (fun a b ha hb => ?_) ξ
  rw [map_add, map_add, ha, hb]

/-- The operator `a ⊠ b` on the tensor product. -/
noncomputable def opTensor (a : E →L[ℂ] E) (b : F →L[ℂ] F) :
    TensorSpace E F →L[ℂ] TensorSpace E F :=
  (TensorProduct.mapL a b).completion

/-- The action on pure vectors. -/
@[simp] theorem opTensor_apply (a : E →L[ℂ] E) (b : F →L[ℂ] F) (x : E) (y : F) :
    opTensor a b (tensorVec x y) = tensorVec (a x) (b y) := by
  rw [tensorVec_apply, opTensor, ContinuousLinearMap.completion_apply_coe,
    TensorProduct.mapL_tmul, tensorVec_apply]

/-- Multiplicativity. -/
theorem opTensor_mul (a a' : E →L[ℂ] E) (b b' : F →L[ℂ] F) :
    opTensor a b * opTensor a' b' = opTensor (a * a') (b * b') :=
  ext_tensorVec fun x y => by simp

/-- Unitality. -/
@[simp] theorem opTensor_one : opTensor (1 : E →L[ℂ] E) (1 : F →L[ℂ] F) = 1 :=
  ext_tensorVec fun x y => by simp

/-- Additivity in the first operator. -/
theorem opTensor_add_left (a a' : E →L[ℂ] E) (b : F →L[ℂ] F) :
    opTensor (a + a') b = opTensor a b + opTensor a' b :=
  ext_tensorVec fun x y => by simp

/-- Homogeneity in the first operator. -/
theorem opTensor_smul_left (c : ℂ) (a : E →L[ℂ] E) (b : F →L[ℂ] F) :
    opTensor (c • a) b = c • opTensor a b :=
  ext_tensorVec fun x y => by simp

variable [CompleteSpace E] [CompleteSpace F]

/-- Compatibility with adjoints. -/
theorem star_opTensor (a : E →L[ℂ] E) (b : F →L[ℂ] F) :
    star (opTensor a b) = opTensor (star a) (star b) := by
  simp only [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ξ η => ?_).symm
  refine tensorVec_induction (P := fun ξ => ⟪opTensor _ _ ξ, η⟫_ℂ = ⟪ξ, _⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) (fun x y => ?_)
    (fun u v hu hv => by simp only [map_add, inner_add_left, hu, hv]) ξ
  refine tensorVec_induction (P := fun η => ⟪_, η⟫_ℂ = ⟪_, opTensor a b η⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) (fun x' y' => ?_)
    (fun u v hu hv => by simp only [map_add, inner_add_right, hu, hv]) η
  simp [inner_tensorVec, ContinuousLinearMap.adjoint_inner_left]

/-- The span of the operators `a ⊠ b` with `a ∈ S` and `b ∈ T`. -/
noncomputable def tensorAlg (S : StarSubalgebra ℂ (E →L[ℂ] E)) (T : StarSubalgebra ℂ (F →L[ℂ] F)) :
    StarSubalgebra ℂ (TensorSpace E F →L[ℂ] TensorSpace E F) where
  toSubalgebra := (Submodule.span ℂ
      {z | ∃ a ∈ S, ∃ b ∈ T, z = opTensor a b}).toSubalgebra
    (Submodule.subset_span ⟨1, one_mem S, 1, one_mem T, opTensor_one.symm⟩)
    (fun x y hx hy => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨a', ha', b', hb', rfl⟩ := hy
          exact Submodule.subset_span
            ⟨a * a', mul_mem ha ha', b * b', mul_mem hb hb', opTensor_mul a a' b b'⟩
        | zero => rw [mul_zero]; exact zero_mem _
        | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
        | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
      | zero => rw [zero_mul]; exact zero_mem _
      | add _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
      | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h)
  star_mem' := fun {x} (hx : x ∈ Submodule.span ℂ _) => by
    show star x ∈ Submodule.span ℂ _
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact Submodule.subset_span ⟨_, star_mem ha, _, star_mem hb, star_opTensor a b⟩
    | zero => rw [star_zero (TensorSpace E F →L[ℂ] TensorSpace E F)]; exact zero_mem _
    | add _ _ _ _ h h' =>
      rw [star_add (R := TensorSpace E F →L[ℂ] TensorSpace E F)]; exact add_mem h h'
    | smul c _ _ h => rw [star_smul]; exact Submodule.smul_mem _ _ h

/-- Pure operators lie in `tensorAlg`. -/
theorem opTensor_mem {S : StarSubalgebra ℂ (E →L[ℂ] E)} {T : StarSubalgebra ℂ (F →L[ℂ] F)}
    {a : E →L[ℂ] E} {b : F →L[ℂ] F} (ha : a ∈ S) (hb : b ∈ T) :
    opTensor a b ∈ tensorAlg S T :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

/-- Monotonicity of `tensorAlg`. -/
theorem tensorAlg_mono {S S' : StarSubalgebra ℂ (E →L[ℂ] E)}
    {T T' : StarSubalgebra ℂ (F →L[ℂ] F)} (h : S ≤ S') (h' : T ≤ T') :
    tensorAlg S T ≤ tensorAlg S' T' :=
  fun _ hx => Submodule.span_mono
    (by rintro z ⟨a, ha, b, hb, he⟩; exact ⟨a, h ha, b, h' hb, he⟩) hx

/-- An additive property of `tensorAlg` holds once it holds on pure operators. -/
theorem tensorAlg_induction {S : StarSubalgebra ℂ (E →L[ℂ] E)} {T : StarSubalgebra ℂ (F →L[ℂ] F)}
    {P : (TensorSpace E F →L[ℂ] TensorSpace E F) → Prop}
    (hop : ∀ a ∈ S, ∀ b ∈ T, P (opTensor a b)) (hadd : ∀ x y, P x → P y → P (x + y))
    {z : TensorSpace E F →L[ℂ] TensorSpace E F} (hz : z ∈ tensorAlg S T) : P z := by
  have key : ∀ c : ℂ, P (c • z) := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact fun c => by rw [← opTensor_smul_left]; exact hop _ (S.smul_mem ha c) b hb
    | zero =>
      intro c
      rw [smul_zero]
      have h0 := hop _ (S.smul_mem (one_mem S) (0 : ℂ)) 1 (one_mem T)
      rwa [opTensor_smul_left, zero_smul] at h0
    | add x y _ _ hx hy => intro c; rw [smul_add]; exact hadd _ _ (hx c) (hy c)
    | smul d x _ hx => intro c; rw [smul_smul]; exact hx _
  simpa using key 1

/-- Pairing with a vector of the second factor. -/
noncomputable def sliceFst (y : F) : TensorSpace E F →L[ℂ] E :=
  ContinuousLinearMap.adjoint (tensorVec.flip y)

/-- Pairing with a vector of the first factor. -/
noncomputable def sliceSnd (x : E) : TensorSpace E F →L[ℂ] F :=
  ContinuousLinearMap.adjoint (tensorVec x)

omit [CompleteSpace F] in
/-- The defining property of `sliceFst`. -/
theorem inner_sliceFst (y : F) (ξ : TensorSpace E F) (x : E) :
    ⟪sliceFst y ξ, x⟫_ℂ = ⟪ξ, tensorVec x y⟫_ℂ := by
  rw [sliceFst, ContinuousLinearMap.adjoint_inner_left]; rfl

omit [CompleteSpace E] in
/-- The defining property of `sliceSnd`. -/
theorem inner_sliceSnd (x : E) (ξ : TensorSpace E F) (y : F) :
    ⟪sliceSnd x ξ, y⟫_ℂ = ⟪ξ, tensorVec x y⟫_ℂ := by
  rw [sliceSnd, ContinuousLinearMap.adjoint_inner_left]

end SmallIndexSubfactors
