import Canon.Lemmas.SmallIndexSubfactors.Composite.CentralFunctional
import Canon.Lemmas.SmallIndexSubfactors.Composite.TensorSpace
import Canon.Lemmas.Subfactor.JonesTower
import Canon.Lemmas.VonNeumann.TracialVectorData

/-!
# Tracial data of the tensor product of two towers on the spaces of their traces

For two towers of von Neumann algebras with trace vectors the operators `a ⊠ b`, with `a` and
`b` in the levels, span an algebra with the trace vector `Ω ⊗ Ω'`. A vector of its closure that
is central over `L i ⊠ L' i` and lies in the closure of `(L j ⊠ L' j)` is a multiple of
`Ω ⊗ Ω'` when `L i` has trivial relative commutant in `L j`, and `L' i` in `L' j`.

## Main definitions

* `SmallIndexSubfactors.VectorTower`: a tower of von Neumann algebras whose trace is the vector
  functional of a unit vector, separating on the levels.
* `SmallIndexSubfactors.VectorTower.tensorData`, `VectorTower.tensorLevel`,
  `VectorTower.tensorProj`: the data of the tensor product.

## Main results

* `SmallIndexSubfactors.VectorTower.eq_smul_of_central`: the vectors above are scalars.
-/

open scoped InnerProductSpace TensorProduct
open UniformSpace VonNeumannAlgebra

namespace SmallIndexSubfactors

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A tower of von Neumann algebras with the laws of the iterated basic construction, whose
trace is the functional of a vector `Ω`. -/
structure VectorTower (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  /-- The levels. -/
  level : ℕ → VonNeumannAlgebra E
  /-- The Jones projections. -/
  proj : ℕ → E →L[ℂ] E
  /-- The trace. -/
  tr : (E →L[ℂ] E) →ₗ[ℂ] ℂ
  /-- The trace vector. -/
  vec : E
  /-- The laws of the iterated basic construction. -/
  algebraic : Subfactor.IsAlgebraicJonesTower (fun k => (level k).toStarSubalgebra) proj tr
  /-- The trace is the vector functional. -/
  tr_eq : ∀ x, tr x = ⟪vec, x vec⟫_ℂ

namespace VectorTower

variable (A : VectorTower E)

/-- The union of the levels. -/
noncomputable def union : StarSubalgebra ℂ (E →L[ℂ] E) := ⨆ k, (A.level k).toStarSubalgebra

/-- An element of the union lies in a level. -/
theorem exists_mem_level {x : E →L[ℂ] E} (hx : x ∈ A.union) : ∃ k, x ∈ A.level k :=
  A.algebraic.mem_iSup_iff.1 hx

/-- The levels lie in the union. -/
theorem mem_union {k : ℕ} {x : E →L[ℂ] E} (hx : x ∈ A.level k) : x ∈ A.union :=
  le_iSup (fun k => (A.level k).toStarSubalgebra) k hx

/-- The trace vector is a unit vector. -/
theorem norm_vec : ‖A.vec‖ = 1 := by
  have h := A.algebraic.tr_one
  rw [A.tr_eq, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖A.vec‖ ^ 2 = 1 := by
    have h' : ((‖A.vec‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, Complex.ofReal_one]; exact h
    exact Complex.ofReal_injective h'
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- The vector functional is tracial on the union. -/
theorem inner_mul_comm {x y : E →L[ℂ] E} (hx : x ∈ A.union) (hy : y ∈ A.union) :
    ⟪A.vec, (x * y) A.vec⟫_ℂ = ⟪A.vec, (y * x) A.vec⟫_ℂ := by
  obtain ⟨i, hi⟩ := A.exists_mem_level hx
  obtain ⟨j, hj⟩ := A.exists_mem_level hy
  rw [← A.tr_eq, ← A.tr_eq]
  exact A.algebraic.tr_mul_comm (max i j) _ (A.algebraic.mono_le (le_max_left i j) hi) _
    (A.algebraic.mono_le (le_max_right i j) hj)

/-- The vector is separating on the levels. -/
theorem eq_zero_of_apply_vec {k : ℕ} {x : E →L[ℂ] E} (hx : x ∈ A.level k) (h : x A.vec = 0) :
    x = 0 :=
  A.algebraic.eq_zero_of_tr_star_mul_self hx
    (by rw [A.tr_eq, mul_apply_eq_comp, h, map_zero, inner_zero_right])

/-- `L i ≤ L j` has the scalars as relative commutant. -/
def HasScalarCommutant (i j : ℕ) : Prop :=
  ∀ z ∈ A.level j, (∀ a ∈ A.level i, z * a = a * z) → ∃ s : ℂ, z = s • 1

/-- A level that is a factor has scalar relative commutant in itself. -/
theorem hasScalarCommutant_self {i : ℕ} (h : (A.level i).IsFactorB) :
    A.HasScalarCommutant i i :=
  fun z hz hc => h z hz (mem_commutant_iff.2 fun a ha => (hc a ha).symm)

/-- Central vectors over `L i` in `L j`, when the relative commutant is scalar. -/
theorem inner_eq_mul_of_central {i j : ℕ} (hij : i ≤ j) (hc : A.HasScalarCommutant i j) {η : E}
    (hη : ∀ a ∈ A.level i, ∀ b ∈ A.level j,
      ⟪η, (a * b) A.vec⟫_ℂ = ⟪η, (b * a) A.vec⟫_ℂ) {b : E →L[ℂ] E} (hb : b ∈ A.level j) :
    ⟪η, b A.vec⟫_ℂ = ⟪η, A.vec⟫_ℂ * ⟪A.vec, b A.vec⟫_ℂ :=
  inner_apply_eq_mul_of_central A.norm_vec
    (fun _ hx _ hy => A.inner_mul_comm (A.mem_union hx) (A.mem_union hy))
    (fun _ ha => A.eq_zero_of_apply_vec ha) (A.algebraic.mono_le hij) hc hη hb

variable (B : VectorTower F)

/-- The trace vector of the tensor product. -/
noncomputable def tensorVecTrace : TensorSpace E F := tensorVec A.vec B.vec

/-- The vector functional of the tensor product is tracial. -/
theorem inner_tensor_mul_comm {x y : TensorSpace E F →L[ℂ] TensorSpace E F}
    (hx : x ∈ tensorAlg A.union B.union) (hy : y ∈ tensorAlg A.union B.union) :
    ⟪A.tensorVecTrace B, (x * y) (A.tensorVecTrace B)⟫_ℂ =
      ⟪A.tensorVecTrace B, (y * x) (A.tensorVecTrace B)⟫_ℂ := by
  set Ω := A.tensorVecTrace B with hΩ
  refine tensorAlg_induction (P := fun x => ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ)
    (fun a ha b hb => ?_) (fun u v hu hv => ?_) hx
  · refine tensorAlg_induction (P := fun y => ⟪Ω, (opTensor a b * y) Ω⟫_ℂ =
      ⟪Ω, (y * opTensor a b) Ω⟫_ℂ) (fun a' ha' b' hb' => ?_) (fun u v hu hv => ?_) hy
    · rw [opTensor_mul, opTensor_mul, hΩ, tensorVecTrace, opTensor_apply, opTensor_apply,
        inner_tensorVec, inner_tensorVec, A.inner_mul_comm ha ha', B.inner_mul_comm hb hb']
    · rw [mul_add, add_mul, add_apply, add_apply, inner_add_right, inner_add_right, hu, hv]
  · rw [add_mul, mul_add, add_apply, add_apply, inner_add_right, inner_add_right, hu, hv]

/-- The trace vector of the tensor product is a unit vector. -/
theorem norm_tensorVecTrace : ‖A.tensorVecTrace B‖ = 1 := by
  rw [tensorVecTrace, tensorVec_apply, Completion.norm_coe, TensorProduct.norm_tmul, A.norm_vec,
    B.norm_vec, mul_one]

/-- The tracial data of the tensor product of two towers. -/
noncomputable def tensorData : TracialData (TensorSpace E F) :=
  TracialData.ofVector (tensorAlg A.union B.union) (A.tensorVecTrace B) (A.norm_tensorVecTrace B)
    fun _ hx _ hy => A.inner_tensor_mul_comm B hx hy

/-- The levels of the tensor product. -/
noncomputable def tensorLevel (k : ℕ) : StarSubalgebra ℂ (A.tensorData B).alg :=
  (tensorAlg (A.level k).toStarSubalgebra (B.level k).toStarSubalgebra).comap
    (A.tensorData B).alg.subtype

/-- Membership in a level of the tensor product. -/
theorem mem_tensorLevel {k : ℕ} {x : (A.tensorData B).alg} :
    x ∈ A.tensorLevel B k ↔ (x : TensorSpace E F →L[ℂ] TensorSpace E F) ∈
      tensorAlg (A.level k).toStarSubalgebra (B.level k).toStarSubalgebra :=
  Iff.rfl

/-- The operator `a ⊠ b` as an element of the algebra of the tensor product. -/
noncomputable def pure {a : E →L[ℂ] E} {b : F →L[ℂ] F} (ha : a ∈ A.union) (hb : b ∈ B.union) :
    (A.tensorData B).alg :=
  ⟨opTensor a b, opTensor_mem ha hb⟩

/-- The GNS space of the tensor product embeds into the tensor product of the spaces. -/
theorem exists_embedding :
    ∃ J : (A.tensorData B).Space →L[ℂ] TensorSpace E F,
      (∀ c : (A.tensorData B).alg, J ((A.tensorData B).vec c) =
        (c : TensorSpace E F →L[ℂ] TensorSpace E F) (A.tensorVecTrace B)) ∧
      ∀ ξ η, ⟪J ξ, J η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  set D := A.tensorData B with hD
  let f : D.Pre →ₗ[ℂ] TensorSpace E F :=
    { toFun := fun p => (D.ofPre p : TensorSpace E F →L[ℂ] TensorSpace E F) (A.tensorVecTrace B)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : ∀ p q : D.Pre, ⟪f p, f q⟫_ℂ = ⟪p, q⟫_ℂ := fun p q => by
    change _ = ⟪A.tensorVecTrace B,
      (star (D.ofPre p : TensorSpace E F →L[ℂ] TensorSpace E F) *
        (D.ofPre q : TensorSpace E F →L[ℂ] TensorSpace E F)) (A.tensorVecTrace B)⟫_ℂ
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hnorm : ∀ p : D.Pre, ‖f p‖ = ‖p‖ := fun p => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hf]
  refine ⟨(f.mkContinuous 1 fun p => by rw [hnorm, one_mul]).fromCompletion, fun c => ?_,
    fun ξ η => ?_⟩
  · exact ContinuousLinearMap.fromCompletion_apply_coe _ _
  · refine Completion.induction_on₂ ξ η (isClosed_eq (by fun_prop) (by fun_prop)) fun p q => ?_
    rw [ContinuousLinearMap.fromCompletion_apply_coe,
      ContinuousLinearMap.fromCompletion_apply_coe, Completion.inner_coe]
    exact hf p q

/-- **Central vectors of the tensor product are scalars.** -/
theorem eq_smul_of_central {i j : ℕ} (hij : i ≤ j) (hA : A.HasScalarCommutant i j)
    (hB : B.HasScalarCommutant i j) {ζ : (A.tensorData B).Space}
    (hζ : ζ ∈ closure ((A.tensorData B).vec '' (A.tensorLevel B j : Set (A.tensorData B).alg)))
    (hcentral : ∀ a ∈ A.tensorLevel B i, ∀ b ∈ A.tensorLevel B j,
      ⟪ζ, (A.tensorData B).vec (a * b)⟫_ℂ = ⟪ζ, (A.tensorData B).vec (b * a)⟫_ℂ) :
    ∃ κ : ℂ, ζ = κ • (A.tensorData B).Ω := by
  obtain ⟨J, hJvec, hJ⟩ := A.exists_embedding B
  set ξ := J ζ with hξ
  have hpair : ∀ c : (A.tensorData B).alg, ⟪ζ, (A.tensorData B).vec c⟫_ℂ =
      ⟪ξ, (c : TensorSpace E F →L[ℂ] TensorSpace E F) (A.tensorVecTrace B)⟫_ℂ := fun c => by
    rw [hξ, ← hJvec, hJ]
  have hop : ∀ a ∈ A.level j, ∀ b ∈ B.level j,
      ⟪ξ, tensorVec (a A.vec) (b B.vec)⟫_ℂ =
        ⟪ξ, tensorVec A.vec B.vec⟫_ℂ * (⟪A.vec, a A.vec⟫_ℂ * ⟪B.vec, b B.vec⟫_ℂ) := by
    intro a ha b hb
    have hcl : ∀ {p : E →L[ℂ] E} {q : F →L[ℂ] F} {p' : E →L[ℂ] E} {q' : F →L[ℂ] F},
        p ∈ A.level i → q ∈ B.level i → p' ∈ A.level j → q' ∈ B.level j →
        ⟪ξ, tensorVec ((p * p') A.vec) ((q * q') B.vec)⟫_ℂ =
          ⟪ξ, tensorVec ((p' * p) A.vec) ((q' * q) B.vec)⟫_ℂ := by
      intro p q p' q' hp hq hp' hq'
      have h := hcentral (A.pure B (A.mem_union hp) (B.mem_union hq))
        ((A.mem_tensorLevel B).2 (opTensor_mem hp hq))
        (A.pure B (A.mem_union hp') (B.mem_union hq'))
        ((A.mem_tensorLevel B).2 (opTensor_mem hp' hq'))
      rw [hpair, hpair] at h
      simpa [pure, opTensor_mul, tensorVecTrace] using h
    have h1 : ⟪sliceFst (b B.vec) ξ, a A.vec⟫_ℂ =
        ⟪sliceFst (b B.vec) ξ, A.vec⟫_ℂ * ⟪A.vec, a A.vec⟫_ℂ :=
      A.inner_eq_mul_of_central hij hA (fun p hp p' hp' => by
        rw [inner_sliceFst, inner_sliceFst]
        simpa using hcl hp (one_mem _) hp' hb) ha
    have h2 : ⟪sliceSnd A.vec ξ, b B.vec⟫_ℂ =
        ⟪sliceSnd A.vec ξ, B.vec⟫_ℂ * ⟪B.vec, b B.vec⟫_ℂ :=
      B.inner_eq_mul_of_central hij hB (fun q hq q' hq' => by
        rw [inner_sliceSnd, inner_sliceSnd]
        simpa using hcl (one_mem _) hq (one_mem _) hq') hb
    rw [inner_sliceFst, inner_sliceFst] at h1
    rw [inner_sliceSnd, inner_sliceSnd] at h2
    rw [h1, h2]; ring
  refine ⟨⟪(A.tensorData B).Ω, ζ⟫_ℂ, ?_⟩
  have hΩv : (A.tensorData B).vec 1 = (A.tensorData B).Ω := rfl
  have hkey : ∀ c ∈ A.tensorLevel B j,
      ⟪ζ, (A.tensorData B).vec c⟫_ℂ =
        ⟪ζ, (A.tensorData B).Ω⟫_ℂ * ⟪(A.tensorData B).Ω, (A.tensorData B).vec c⟫_ℂ := by
    intro c hc
    have htr : ⟪(A.tensorData B).Ω, (A.tensorData B).vec c⟫_ℂ = ⟪A.tensorVecTrace B,
        (c : TensorSpace E F →L[ℂ] TensorSpace E F) (A.tensorVecTrace B)⟫_ℂ := by
      rw [← (A.tensorData B).rep_Ω, (A.tensorData B).inner_Ω_rep]; rfl
    rw [htr, ← hΩv, hpair, hpair]
    refine tensorAlg_induction (P := fun z => ⟪ξ, z (A.tensorVecTrace B)⟫_ℂ =
      ⟪ξ, _⟫_ℂ * ⟪A.tensorVecTrace B, z (A.tensorVecTrace B)⟫_ℂ) (fun a ha b hb => ?_)
      (fun u v hu hv => by rw [add_apply, inner_add_right, inner_add_right, hu, hv, mul_add])
      ((A.mem_tensorLevel B).1 hc)
    simpa [tensorVecTrace, inner_tensorVec] using hop a ha b hb
  have horth : (A.tensorData B).vec '' (A.tensorLevel B j : Set (A.tensorData B).alg) ⊆
      {η | ⟪ζ - ⟪(A.tensorData B).Ω, ζ⟫_ℂ • (A.tensorData B).Ω, η⟫_ℂ = 0} := by
    rintro _ ⟨c, hc, rfl⟩
    show ⟪_, (A.tensorData B).vec c⟫_ℂ = 0
    rw [inner_sub_left, inner_smul_left, inner_conj_symm, hkey c hc, sub_self]
  have hclosed : IsClosed {η : (A.tensorData B).Space |
      ⟪ζ - ⟪(A.tensorData B).Ω, ζ⟫_ℂ • (A.tensorData B).Ω, η⟫_ℂ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have h2 : ⟪ζ - ⟪(A.tensorData B).Ω, ζ⟫_ℂ • (A.tensorData B).Ω, ζ⟫_ℂ = 0 :=
    closure_minimal horth hclosed hζ
  have h3 : ⟪ζ - ⟪(A.tensorData B).Ω, ζ⟫_ℂ • (A.tensorData B).Ω, (A.tensorData B).Ω⟫_ℂ = 0 :=
    horth ⟨1, one_mem _, rfl⟩
  refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℂ)).1 ?_)
  rw [inner_sub_right, inner_smul_right, h2, h3, mul_zero, sub_zero]

end VectorTower

end SmallIndexSubfactors
