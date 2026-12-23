import Canon.VonNeumann.SpatialTensor
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Hilbert tensor product

The pure tensors of the completed tensor product `HilbertTensor H K` of two complex inner product
spaces and the tensor product of bounded operators.

## Main results

* `VonNeumannAlgebra.HilbertTensor.ext`: bounded operators agree when they agree on pure tensors.
* `VonNeumannAlgebra.HilbertTensor.map`: the bounded operator `a ⊗ b`, with `map_comp` and
  `adjoint_map`.
* `VonNeumannAlgebra.HilbertTensor.exists_isometryEquiv`: a unitary from an inner product
  preserving bilinear map with dense span; `comm` is built with it.
-/

open UniformSpace
open scoped InnerProductSpace TensorProduct

noncomputable section

namespace VonNeumannAlgebra.HilbertTensor

variable {H H' H'' K K' K'' L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [NormedAddCommGroup K'']
  [InnerProductSpace ℂ K''] [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The inner product of pure tensors is the product of the inner products. -/
@[simp] theorem inner_tensorVector (x x' : H) (y y' : K) :
    ⟪tensorVector x y, tensorVector x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ := by
  simp [tensorVector]

/-- The norm of a pure tensor is the product of the norms. -/
@[simp] theorem norm_tensorVector (x : H) (y : K) : ‖tensorVector x y‖ = ‖x‖ * ‖y‖ := by
  simp [tensorVector]

/-- The pure tensor is additive on the left. -/
theorem add_tensorVector (x x' : H) (y : K) :
    tensorVector (x + x') y = tensorVector x y + tensorVector x' y := by
  simp [tensorVector, TensorProduct.add_tmul, Completion.coe_add]

/-- The pure tensor is additive on the right. -/
theorem tensorVector_add (x : H) (y y' : K) :
    tensorVector x (y + y') = tensorVector x y + tensorVector x y' := by
  simp [tensorVector, TensorProduct.tmul_add, Completion.coe_add]

/-- The pure tensor is homogeneous on the left. -/
theorem smul_tensorVector (c : ℂ) (x : H) (y : K) :
    tensorVector (c • x) y = c • tensorVector x y := by
  simp only [tensorVector, ← TensorProduct.smul_tmul', Completion.coe_smul]

/-- The pure tensor is homogeneous on the right. -/
theorem tensorVector_smul (c : ℂ) (x : H) (y : K) :
    tensorVector x (c • y) = c • tensorVector x y := by
  simp [tensorVector, Completion.coe_smul]

/-- The pure tensors as a continuous bilinear map. -/
def tensorCLM : H →L[ℂ] K →L[ℂ] HilbertTensor H K :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ tensorVector add_tensorVector smul_tensorVector
    tensorVector_add tensorVector_smul) 1
    fun x y => by simp

/-- The value of the bilinear map of pure tensors. -/
@[simp] theorem tensorCLM_apply (x : H) (y : K) : tensorCLM x y = tensorVector x y := rfl

/-- The pure tensors are total. -/
theorem dense_span : Dense (Submodule.span ℂ
    (Set.range fun p : H × K => tensorVector p.1 p.2) : Set (HilbertTensor H K)) := by
  refine Completion.denseRange_coe.mono ?_
  rintro _ ⟨z, rfl⟩
  refine z.induction_on ?_ (fun x y => Submodule.subset_span ⟨(x, y), rfl⟩) fun a b ha hb => ?_
  · rw [Completion.coe_zero]; exact zero_mem _
  · rw [Completion.coe_add]
    exact add_mem ha hb

/-- A bounded operator out of the completed tensor product is fixed by the pure tensors. -/
@[ext] theorem ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : HilbertTensor H K →L[ℂ] E} (h : ∀ x y, f (tensorVector x y) = g (tensorVector x y)) :
    f = g :=
  ContinuousLinearMap.ext_on dense_span (by rintro _ ⟨p, rfl⟩; exact h p.1 p.2)

/-- Pure tensors with members of total sets are total. -/
theorem dense_span_of_dense {s : Set H} {t : Set K} (hs : Dense (Submodule.span ℂ s : Set H))
    (ht : Dense (Submodule.span ℂ t : Set K)) :
    Dense (Submodule.span ℂ (Set.image2 tensorVector s t) : Set (HilbertTensor H K)) := by
  set W := (Submodule.span ℂ (Set.image2 tensorVector s t)).topologicalClosure with hW
  have hWc : IsClosed (W : Set (HilbertTensor H K)) := Submodule.isClosed_topologicalClosure _
  have h1 : ∀ x ∈ s, ∀ y, tensorVector x y ∈ W := fun x hx y => by
    refine ht.induction ?_ (hWc.preimage (tensorCLM x).continuous) y
    intro z hz
    refine Submodule.span_induction (p := fun z _ => tensorVector x z ∈ W) ?_ ?_ ?_ ?_ hz
    · exact fun z hz => Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨x, hx, z, hz, rfl⟩)
    · simp [tensorVector, Completion.coe_zero]
    · exact fun a b _ _ ha hb => by rw [tensorVector_add]; exact W.add_mem ha hb
    · exact fun c a _ ha => by rw [tensorVector_smul]; exact W.smul_mem c ha
  have h2 : ∀ x y, tensorVector x y ∈ W := fun x y => by
    refine hs.induction ?_ (hWc.preimage (tensorCLM.flip y).continuous) x
    intro z hz
    refine Submodule.span_induction (p := fun z _ => tensorVector z y ∈ W) ?_ ?_ ?_ ?_ hz
    · exact fun z hz => h1 z hz y
    · simp [tensorVector, Completion.coe_zero]
    · exact fun a b _ _ ha hb => by rw [add_tensorVector]; exact W.add_mem ha hb
    · exact fun c a _ ha => by rw [smul_tensorVector]; exact W.smul_mem c ha
  have htop : (Set.univ : Set (HilbertTensor H K)) ⊆ W := by
    rw [← dense_span.closure_eq]
    refine closure_minimal ?_ hWc
    exact Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact h2 p.1 p.2)
  exact fun z => htop (Set.mem_univ z)

/-- The tensor product of two bounded operators. -/
def map (a : H →L[ℂ] H') (b : K →L[ℂ] K') : HilbertTensor H K →L[ℂ] HilbertTensor H' K' :=
  (TensorProduct.mapL a b).completion

/-- The value of `map a b` on pure tensors. -/
@[simp] theorem map_tensorVector (a : H →L[ℂ] H') (b : K →L[ℂ] K') (x : H) (y : K) :
    map a b (tensorVector x y) = tensorVector (a x) (b y) := by
  simp [map, tensorVector, TensorProduct.mapL_apply]

/-- The tensor product of identities is the identity. -/
@[simp] protected theorem map_one : map (1 : H →L[ℂ] H) (1 : K →L[ℂ] K) = 1 := by
  ext x y; simp

/-- The tensor product of operators is compatible with composition. -/
protected theorem map_comp (a' : H' →L[ℂ] H'') (a : H →L[ℂ] H') (b' : K' →L[ℂ] K'')
    (b : K →L[ℂ] K') :
    map (a' ∘L a) (b' ∘L b) = map a' b' ∘L map a b := by
  ext x y; simp

/-- The tensor product of operators is multiplicative. -/
protected theorem map_mul (a a' : H →L[ℂ] H) (b b' : K →L[ℂ] K) :
    map (a * a') (b * b') = map a b * map a' b' :=
  HilbertTensor.map_comp a a' b b'

/-- The tensor product of operators is additive on the left. -/
theorem map_add_left (a a' : H →L[ℂ] H') (b : K →L[ℂ] K') :
    map (a + a') b = map a b + map a' b := by
  ext x y; simp [add_tensorVector]

/-- The tensor product of operators is additive on the right. -/
theorem map_add_right (a : H →L[ℂ] H') (b b' : K →L[ℂ] K') :
    map a (b + b') = map a b + map a b' := by
  ext x y; simp [tensorVector_add]

/-- The tensor product of operators is homogeneous on the left. -/
theorem map_smul_left (c : ℂ) (a : H →L[ℂ] H') (b : K →L[ℂ] K') :
    map (c • a) b = c • map a b := by
  ext x y; simp [smul_tensorVector]

/-- The tensor product of operators is homogeneous on the right. -/
theorem map_smul_right (c : ℂ) (a : H →L[ℂ] H') (b : K →L[ℂ] K') :
    map a (c • b) = c • map a b := by
  ext x y; simp [tensorVector_smul]

/-- The norm of a tensor product of operators. -/
theorem norm_map_le (a : H →L[ℂ] H') (b : K →L[ℂ] K') : ‖map a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  induction z using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih z =>
    rw [map, ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact ((TensorProduct.mapL a b).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le a b) (norm_nonneg _))

/-- The operator `x ⊗ 1` is a tensor product of operators. -/
theorem leftAmp_eq_map (x : H →L[ℂ] H) : (leftAmp x : HilbertTensor H K →L[ℂ] _) = map x 1 := by
  ext u v; simp

/-- The operator `1 ⊗ y` is a tensor product of operators. -/
theorem rightAmp_eq_map (y : K →L[ℂ] K) : (rightAmp y : HilbertTensor H K →L[ℂ] _) = map 1 y := by
  ext u v; simp

/-- A tensor product of operators is the product of its two amplifications. -/
theorem map_eq_mul (x : H →L[ℂ] H) (y : K →L[ℂ] K) : map x y = leftAmp x * rightAmp y := by
  rw [leftAmp_eq_map, rightAmp_eq_map, ← HilbertTensor.map_mul, mul_one, one_mul]

section adjoint

variable [CompleteSpace H] [CompleteSpace H'] [CompleteSpace K] [CompleteSpace K']

/-- The adjoint of a tensor product is the tensor product of the adjoints. -/
theorem adjoint_map (a : H →L[ℂ] H') (b : K →L[ℂ] K') :
    ContinuousLinearMap.adjoint (map a b) =
      map (ContinuousLinearMap.adjoint a) (ContinuousLinearMap.adjoint b) := by
  refine ext fun x y => ext_inner_right ℂ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, map_tensorVector]
  refine congrFun (Continuous.ext_on (f := fun z => ⟪tensorVector x y, map a b z⟫_ℂ)
    (g := fun z =>
      ⟪tensorVector (ContinuousLinearMap.adjoint a x) (ContinuousLinearMap.adjoint b y), z⟫_ℂ)
    dense_span (by fun_prop) (by fun_prop) fun w hw => ?_) z
  have := LinearMap.eqOn_span (f := (innerₛₗ ℂ (tensorVector x y)).comp (map a b).toLinearMap)
    (g := innerₛₗ ℂ
      (tensorVector (ContinuousLinearMap.adjoint a x) (ContinuousLinearMap.adjoint b y)))
    (s := Set.range fun p : H × K => tensorVector p.1 p.2) ?_ hw
  · exact this
  · rintro _ ⟨p, rfl⟩
    simp [ContinuousLinearMap.adjoint_inner_left]

/-- The star of a tensor product of operators. -/
theorem star_map (a : H →L[ℂ] H) (b : K →L[ℂ] K) : star (map a b) = map (star a) (star b) :=
  adjoint_map a b

end adjoint

/-- A bilinear map that multiplies inner products extends to an isometry. -/
theorem exists_isometry [CompleteSpace L] (f : H →ₗ[ℂ] K →ₗ[ℂ] L)
    (hf : ∀ x x' y y', ⟪f x y, f x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ) :
    ∃ e : HilbertTensor H K →ₗᵢ[ℂ] L, ∀ x y, e (tensorVector x y) = f x y := by
  set g := TensorProduct.lift f
  have hg : ∀ z w, ⟪g z, g w⟫_ℂ = ⟪z, w⟫_ℂ := by
    intro z w
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x' y' => simp [g, hf]
      | add a b ha hb => simp [map_add, inner_add_right, ha, hb]
    | add a b ha hb => simp [map_add, inner_add_left, ha, hb]
  let gi := g.isometryOfInner hg
  let F := gi.toContinuousLinearMap.extend
    (Completion.toComplₗᵢ : H ⊗[ℂ] K →ₗᵢ[ℂ] HilbertTensor H K).toContinuousLinearMap
  have hF : ∀ z : H ⊗[ℂ] K, F (z : HilbertTensor H K) = g z := fun z =>
    gi.toContinuousLinearMap.extend_eq Completion.denseRange_coe
      (Completion.toComplₗᵢ : H ⊗[ℂ] K →ₗᵢ[ℂ] HilbertTensor H K).isometry.isUniformInducing z
  have hn : ∀ z, ‖F z‖ = ‖z‖ := fun z => by
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih z => rw [hF, Completion.norm_coe]; exact gi.norm_map z
  let Fi : HilbertTensor H K →ₗᵢ[ℂ] L := ⟨F.toLinearMap, hn⟩
  have hFp : ∀ x y, Fi (tensorVector x y) = f x y := fun x y => by
    simp [Fi, tensorVector, hF, g]
  exact ⟨Fi, hFp⟩

/-- A bilinear map that multiplies inner products and has dense span gives a unitary. -/
theorem exists_isometryEquiv [CompleteSpace L] (f : H →ₗ[ℂ] K →ₗ[ℂ] L)
    (hf : ∀ x x' y y', ⟪f x y, f x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Set.range fun p : H × K => f p.1 p.2) : Set L)) :
    ∃ e : HilbertTensor H K ≃ₗᵢ[ℂ] L, ∀ x y, e (tensorVector x y) = f x y := by
  obtain ⟨Fi, hFp⟩ := exists_isometry f hf
  have hsurj : Function.Surjective Fi := by
    have hc : IsClosed (Set.range Fi) := Fi.isometry.isClosedEmbedding.isClosed_range
    intro v
    refine (closure_minimal ?_ hc : closure _ ⊆ _) (hd v)
    exact Submodule.span_le (p := LinearMap.range Fi.toLinearMap).2
      (by rintro _ ⟨p, rfl⟩; exact ⟨_, hFp p.1 p.2⟩)
  exact ⟨LinearIsometryEquiv.ofSurjective Fi hsurj, hFp⟩

variable (H K) in
/-- The unitary exchanging the two factors. -/
theorem exists_comm : ∃ e : HilbertTensor H K ≃ₗᵢ[ℂ] HilbertTensor K H,
    ∀ x y, e (tensorVector x y) = tensorVector y x :=
  exists_isometryEquiv (LinearMap.mk₂ ℂ (fun x y => tensorVector y x)
    (fun x x' y => tensorVector_add y x x')
    (fun c x y => tensorVector_smul c y x) (fun x y y' => add_tensorVector y y' x)
    (fun c x y => smul_tensorVector c y x))
    (fun x x' y y' => by simp [mul_comm]) (dense_span.mono (Submodule.span_mono (by
      rintro _ ⟨p, rfl⟩; exact ⟨(p.2, p.1), rfl⟩)))

/-- The unitary exchanging the two factors. -/
def comm (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] : HilbertTensor H K ≃ₗᵢ[ℂ] HilbertTensor K H :=
  (exists_comm H K).choose

/-- The value of `comm` on pure tensors. -/
@[simp] theorem comm_tensorVector (x : H) (y : K) :
    comm H K (tensorVector x y) = tensorVector y x :=
  (exists_comm H K).choose_spec x y

end VonNeumannAlgebra.HilbertTensor
