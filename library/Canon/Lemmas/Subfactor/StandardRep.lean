import Canon.Lemmas.VonNeumann.BoundedVector
import Canon.Lemmas.Subfactor.TraceExpectation

/-!
# The standard representation of a von Neumann algebra with a normal trace

Let `M` be a von Neumann algebra on `H` and `ξ : ℓ²(ι, H)` a square-summable family whose
vector-sum functional `τ = vecSum ξ` is tracial and faithful on `M`. The closure
`gnsSpace M ξ` of `{(x ξ_i)_i | x ∈ M}` in `ℓ²(ι, H)` is a concrete model of `L²(M, τ)`: `M` acts on
it by `gnsRep M ξ` (restriction of the coordinatewise action), with cyclic and separating trace
vector `gnsVec M ξ`.

Main results:

* `VonNeumannAlgebra.gnsRep_add`, `gnsRep_mul`, `gnsRep_star`, `gnsRep_one`: the representation is
  a unital `*`-homomorphism on `M`; `inner_gnsRep_gnsVec`: `⟪x Ω, y Ω⟫ = τ (x⋆ y)`;
  `dense_gnsRep_gnsVec`: `Ω` is cyclic;
* `VonNeumannAlgebra.exists_gnsRightMul`: right multiplications `x Ω ↦ x h Ω` are bounded;
* `VonNeumannAlgebra.mem_gnsImage_self_iff`: the image of `M` is equal to its double commutant;
* `VonNeumannAlgebra.mem_gnsImage_iff`: so is the image of every von Neumann subalgebra `N ≤ M`.

The last two results rest on the Radon–Nikodym lemma `VonNeumannAlgebra.exists_radonNikodym`.
-/

open scoped InnerProductSpace ComplexOrder ENNReal

namespace VonNeumannAlgebra

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The amplification of an operator `x` on `H` to `ℓ²(ι, H)`, acting coordinatewise. -/
noncomputable def ampCLM (x : H →L[ℂ] H) : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2 :=
  lp.mapCLM 2 (fun _ => x) (norm_nonneg x) (fun _ => le_rfl)

omit [CompleteSpace H] in
/-- The amplification is multiplicative. -/
theorem ampCLM_mul (x y : H →L[ℂ] H) :
    (ampCLM (x * y) : lp (fun _ : ι => H) 2 →L[ℂ] _) = ampCLM x * ampCLM y := by
  ext v i; rfl

omit [CompleteSpace H] in
/-- The amplification does not increase the operator norm. -/
theorem norm_ampCLM_le (x : H →L[ℂ] H) : ‖(ampCLM x : lp (fun _ : ι => H) 2 →L[ℂ] _)‖ ≤ ‖x‖ :=
  lp.norm_mapCLM_le 2 _ (norm_nonneg x) (fun _ => le_rfl)

/-- The amplification of the adjoint is the adjoint of the amplification, in inner product form. -/
theorem inner_ampCLM_star (x : H →L[ℂ] H) (v w : lp (fun _ : ι => H) 2) :
    ⟪ampCLM (star x) v, w⟫_ℂ = ⟪v, ampCLM x w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext i
  change ⟪star x (v i), w i⟫_ℂ = ⟪v i, x (w i)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The map `x ↦ (x ξ_i)_i` as a linear map. -/
noncomputable def ampVec (ξ : lp (fun _ : ι => H) 2) : (H →L[ℂ] H) →ₗ[ℂ] lp (fun _ : ι => H) 2 where
  toFun x := ampApply ξ x
  map_add' := ampApply_add ξ
  map_smul' := ampApply_smul ξ

/-- The closure in `ℓ²(ι, H)` of the vectors `(x ξ_i)_i`, `x ∈ M`: a copy of `L²(M)`. -/
noncomputable def gnsSpace (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2) :
    Submodule ℂ (lp (fun _ : ι => H) 2) :=
  (M.toStarSubalgebra.toSubalgebra.toSubmodule.map (ampVec ξ)).topologicalClosure

/-- As a set, `gnsSpace M ξ` is the closure of the vectors `(x ξ_i)_i`, `x ∈ M`. -/
theorem coe_gnsSpace (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2) :
    (gnsSpace M ξ : Set (lp (fun _ : ι => H) 2)) = closure {v | ∃ x ∈ M, ampApply ξ x = v} := by
  rw [gnsSpace, Submodule.topologicalClosure_coe]
  rfl

/-- `gnsSpace M ξ` is closed. -/
theorem isClosed_gnsSpace (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2) :
    IsClosed (gnsSpace M ξ : Set (lp (fun _ : ι => H) 2)) :=
  Submodule.isClosed_topologicalClosure _

/-- `gnsSpace M ξ` is a Hilbert space. -/
instance (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2) : CompleteSpace (gnsSpace M ξ) :=
  (isClosed_gnsSpace M ξ).completeSpace_coe

/-- The vectors `(x ξ_i)_i`, `x ∈ M`, lie in `gnsSpace M ξ`. -/
theorem ampApply_mem_gnsSpace (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2)
    {x : H →L[ℂ] H} (hx : x ∈ M) : ampApply ξ x ∈ gnsSpace M ξ := by
  rw [← SetLike.mem_coe, coe_gnsSpace]
  exact subset_closure ⟨x, hx, rfl⟩

/-- `gnsSpace M ξ` is invariant under the amplifications of elements of `M`. -/
theorem ampCLM_mem_gnsSpace (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2)
    {x : H →L[ℂ] H} (hx : x ∈ M) {v : lp (fun _ : ι => H) 2} (hv : v ∈ gnsSpace M ξ) :
    ampCLM x v ∈ gnsSpace M ξ := by
  rw [← SetLike.mem_coe, coe_gnsSpace] at hv ⊢
  have h1 : Set.MapsTo (ampCLM x) {v : lp (fun _ : ι => H) 2 | ∃ y ∈ M, ampApply ξ y = v}
      {v | ∃ y ∈ M, ampApply ξ y = v} := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨x * y, mul_mem hx hy, rfl⟩
  exact h1.closure (ampCLM x).continuous hv

/-- The cyclic vector of `gnsSpace M ξ`: the family `ξ` itself. -/
noncomputable def gnsVec (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2) : gnsSpace M ξ :=
  ⟨ξ, by simpa using ampApply_mem_gnsSpace M ξ (one_mem M)⟩

/-- The representation of operators of `H` on `gnsSpace M ξ`: the compression of the
amplification. For `x ∈ M` it is the restriction of the amplification of `x`. -/
noncomputable def gnsRep (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2) (x : H →L[ℂ] H) :
    gnsSpace M ξ →L[ℂ] gnsSpace M ξ :=
  (gnsSpace M ξ).orthogonalProjectionOnto ∘L ampCLM x ∘L (gnsSpace M ξ).subtypeL

/-- For `x ∈ M` the representation is the restriction of the amplification of `x`. -/
theorem coe_gnsRep_apply (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2)
    {x : H →L[ℂ] H} (hx : x ∈ M) (v : gnsSpace M ξ) :
    ((gnsRep M ξ x v : gnsSpace M ξ) : lp (fun _ : ι => H) 2) = ampCLM x v := by
  have h := ampCLM_mem_gnsSpace M ξ hx v.2
  change (((gnsSpace M ξ).orthogonalProjectionOnto (ampCLM x v) : gnsSpace M ξ) :
    lp (fun _ : ι => H) 2) = _
  exact congrArg Subtype.val ((gnsSpace M ξ).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, h⟩)

/-- The vector `x Ω` of `gnsSpace M ξ` is the family `(x ξ_i)_i`. -/
theorem coe_gnsRep_gnsVec (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2)
    {x : H →L[ℂ] H} (hx : x ∈ M) :
    ((gnsRep M ξ x (gnsVec M ξ) : gnsSpace M ξ) : lp (fun _ : ι => H) 2) = ampApply ξ x :=
  coe_gnsRep_apply M ξ hx _

omit [CompleteSpace H] in
/-- The amplification is additive. -/
theorem ampCLM_add (x y : H →L[ℂ] H) :
    (ampCLM (x + y) : lp (fun _ : ι => H) 2 →L[ℂ] _) = ampCLM x + ampCLM y := by
  ext v i; rfl

omit [CompleteSpace H] in
/-- The amplification is homogeneous. -/
theorem ampCLM_smul (c : ℂ) (x : H →L[ℂ] H) :
    (ampCLM (c • x) : lp (fun _ : ι => H) 2 →L[ℂ] _) = c • ampCLM x := by
  ext v i; rfl

omit [CompleteSpace H] in
/-- The amplification of the identity is the identity. -/
theorem ampCLM_one : (ampCLM (1 : H →L[ℂ] H) : lp (fun _ : ι => H) 2 →L[ℂ] _) = 1 := by
  ext v i; rfl

section gnsRep

variable (M : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2)

/-- The representation is additive. -/
theorem gnsRep_add (x y : H →L[ℂ] H) : gnsRep M ξ (x + y) = gnsRep M ξ x + gnsRep M ξ y := by
  simp only [gnsRep, ampCLM_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- The representation is homogeneous. -/
theorem gnsRep_smul (c : ℂ) (x : H →L[ℂ] H) : gnsRep M ξ (c • x) = c • gnsRep M ξ x := by
  simp only [gnsRep, ampCLM_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

/-- The representation respects subtraction. -/
theorem gnsRep_sub (x y : H →L[ℂ] H) : gnsRep M ξ (x - y) = gnsRep M ξ x - gnsRep M ξ y := by
  have h := gnsRep_add M ξ (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- The representation is unital. -/
theorem gnsRep_one : gnsRep M ξ 1 = 1 := by
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  rw [coe_gnsRep_apply M ξ (one_mem M), ampCLM_one]
  rfl

/-- The representation is multiplicative when the right factor lies in `M`. -/
theorem gnsRep_mul (x : H →L[ℂ] H) {y : H →L[ℂ] H} (hy : y ∈ M) :
    gnsRep M ξ (x * y) = gnsRep M ξ x * gnsRep M ξ y := by
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  rw [mul_apply_eq_comp]
  change (((gnsSpace M ξ).orthogonalProjectionOnto (ampCLM (x * y) v) : gnsSpace M ξ) :
    lp (fun _ : ι => H) 2) = (((gnsSpace M ξ).orthogonalProjectionOnto
      (ampCLM x (gnsRep M ξ y v : gnsSpace M ξ)) : gnsSpace M ξ) : lp (fun _ : ι => H) 2)
  rw [coe_gnsRep_apply M ξ hy, ampCLM_mul]
  rfl

/-- The representation commutes with adjoints. -/
theorem gnsRep_star (x : H →L[ℂ] H) : gnsRep M ξ (star x) = star (gnsRep M ξ x) := by
  rw [ContinuousLinearMap.star_eq_adjoint (gnsRep M ξ x), ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  change ⟪(gnsSpace M ξ).orthogonalProjectionOnto (ampCLM (star x) v), w⟫_ℂ =
    ⟪v, (gnsSpace M ξ).orthogonalProjectionOnto (ampCLM x w)⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_ampCLM_star]

/-- The inner product of `x Ω` and `y Ω` is the vector-sum functional at `x⋆ y`. -/
theorem inner_gnsRep_gnsVec {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    ⟪gnsRep M ξ x (gnsVec M ξ), gnsRep M ξ y (gnsVec M ξ)⟫_ℂ = vecSum ξ (star x * y) := by
  rw [Submodule.coe_inner, coe_gnsRep_gnsVec M ξ hx, coe_gnsRep_gnsVec M ξ hy, inner_ampApply]

/-- The vector `Ω` is cyclic: the vectors `x Ω`, `x ∈ M`, are dense in `gnsSpace M ξ`. -/
theorem dense_gnsRep_gnsVec :
    Dense {v : gnsSpace M ξ | ∃ x ∈ M, gnsRep M ξ x (gnsVec M ξ) = v} := by
  rw [Subtype.dense_iff]
  intro v hv
  rw [SetLike.mem_coe, ← SetLike.mem_coe, coe_gnsSpace] at hv
  refine closure_mono ?_ hv
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨gnsRep M ξ x (gnsVec M ξ), ⟨x, hx, rfl⟩, coe_gnsRep_gnsVec M ξ hx⟩

/-- The vector `Ω` is separating when the vector-sum functional of `ξ` is faithful on `M`. -/
theorem eq_zero_of_gnsRep_gnsVec_eq_zero (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0)
    {x : H →L[ℂ] H} (hx : x ∈ M) (h : gnsRep M ξ x (gnsVec M ξ) = 0) : x = 0 := by
  apply hf x hx
  rw [← coe_gnsRep_gnsVec M ξ hx, h]
  rfl

end gnsRep

section Tracial

variable {M : VonNeumannAlgebra H} {ξ : lp (fun _ : ι => H) 2}

/-- Two bounded operators on `gnsSpace M ξ` that agree on the vectors `x Ω`, `x ∈ M`, are equal. -/
theorem gnsSpace_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : gnsSpace M ξ →L[ℂ] F}
    (h : ∀ x ∈ M, S (gnsRep M ξ x (gnsVec M ξ)) = T (gnsRep M ξ x (gnsVec M ξ))) : S = T := by
  have : (S : gnsSpace M ξ → F) = T := by
    refine Continuous.ext_on (dense_gnsRep_gnsVec M ξ) S.continuous T.continuous ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  exact DFunLike.coe_injective this

/-- A vector of `gnsSpace M ξ` orthogonal to all `x Ω`, `x ∈ M`, vanishes. -/
theorem eq_zero_of_forall_inner_gnsRep_gnsVec {v : gnsSpace M ξ}
    (h : ∀ x ∈ M, ⟪v, gnsRep M ξ x (gnsVec M ξ)⟫_ℂ = 0) : v = 0 := by
  have h1 : ∀ w : gnsSpace M ξ, ⟪v, w⟫_ℂ = 0 := by
    intro w
    refine Dense.induction (P := fun w => ⟪v, w⟫_ℂ = 0) (dense_gnsRep_gnsVec M ξ) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) w
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  exact inner_self_eq_zero.mp (h1 v)

/-- For a tracial vector-sum functional, `x` and `x⋆` have the same two-norm. -/
theorem norm_ampApply_star (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    {y : H →L[ℂ] H} (hy : y ∈ M) : ‖ampApply ξ (star y)‖ = ‖ampApply ξ y‖ := by
  have h1 : ((‖ampApply ξ (star y)‖ ^ 2 : ℝ) : ℂ) = ((‖ampApply ξ y‖ ^ 2 : ℝ) : ℂ) := by
    rw [← vecSum_star_mul_self, ← vecSum_star_mul_self, star_star, htr y hy _ (star_mem hy)]
  have h2 : ‖ampApply ξ (star y)‖ ^ 2 = ‖ampApply ξ y‖ ^ 2 := by exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- For a tracial vector-sum functional, right multiplication is bounded in two-norm by the
operator norm. -/
theorem norm_ampApply_mul_le (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    {x h : H →L[ℂ] H} (hx : x ∈ M) (hh : h ∈ M) :
    ‖ampApply ξ (x * h)‖ ≤ ‖h‖ * ‖ampApply ξ x‖ := by
  have h1 : x * h = star (star h * star x) := by rw [star_mul, star_star, star_star]
  rw [h1, norm_ampApply_star htr (mul_mem (star_mem hh) (star_mem hx)),
    ← norm_ampApply_star htr hx, ← norm_star h]
  calc ‖ampApply ξ (star h * star x)‖ = ‖ampCLM (star h) (ampApply ξ (star x))‖ := rfl
    _ ≤ ‖(ampCLM (star h) : lp (fun _ : ι => H) 2 →L[ℂ] _)‖ * ‖ampApply ξ (star x)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖star h‖ * ‖ampApply ξ (star x)‖ :=
        mul_le_mul_of_nonneg_right (norm_ampCLM_le _) (norm_nonneg _)

/-- **Right multiplications.** For a tracial vector-sum functional and `h ∈ M` there is a bounded
operator on `gnsSpace M ξ` sending `x Ω` to `x h Ω` for all `x ∈ M`. -/
theorem exists_gnsRightMul (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    {h : H →L[ℂ] H} (hh : h ∈ M) :
    ∃ R : gnsSpace M ξ →L[ℂ] gnsSpace M ξ, ∀ x ∈ M,
      R (gnsRep M ξ x (gnsVec M ξ)) = gnsRep M ξ (x * h) (gnsVec M ξ) := by
  let 𝒩 : Submodule ℂ (H →L[ℂ] H) := M.toStarSubalgebra.toSubalgebra.toSubmodule
  have h𝒩 : ∀ a : 𝒩, (a : H →L[ℂ] H) ∈ M := fun a => a.2
  let e : 𝒩 →ₗ[ℂ] gnsSpace M ξ :=
    LinearMap.codRestrict (gnsSpace M ξ) (ampVec ξ ∘ₗ 𝒩.subtype)
      (fun x => ampApply_mem_gnsSpace M ξ (h𝒩 x))
  let f : 𝒩 →ₗ[ℂ] gnsSpace M ξ :=
    LinearMap.codRestrict (gnsSpace M ξ) (ampVec ξ ∘ₗ LinearMap.mulRight ℂ h ∘ₗ 𝒩.subtype)
      (fun x => ampApply_mem_gnsSpace M ξ (mul_mem (h𝒩 x) hh))
  have he : ∀ x (hx : x ∈ M), e ⟨x, hx⟩ = gnsRep M ξ x (gnsVec M ξ) := fun x hx =>
    Subtype.ext (coe_gnsRep_gnsVec M ξ hx).symm
  have hf : ∀ x (hx : x ∈ M), f ⟨x, hx⟩ = gnsRep M ξ (x * h) (gnsVec M ξ) := fun x hx =>
    Subtype.ext (coe_gnsRep_gnsVec M ξ (mul_mem hx hh)).symm
  have hdense : DenseRange e := by
    refine (dense_gnsRep_gnsVec M ξ).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, he x hx⟩
  have hbound : ∀ x : 𝒩, ‖f x‖ ≤ ‖h‖ * ‖e x‖ := fun x =>
    norm_ampApply_mul_le htr (h𝒩 x) hh
  refine ⟨f.extendOfNorm e, fun x hx => ?_⟩
  rw [← he x hx, LinearMap.extendOfNorm_eq hdense ⟨‖h‖, hbound⟩, hf x hx]

/-- A right multiplication commutes with the representation of `M`. -/
theorem gnsRep_mul_comm_of_rightMul {h : H →L[ℂ] H} (hh : h ∈ M)
    {R : gnsSpace M ξ →L[ℂ] gnsSpace M ξ}
    (hR : ∀ x ∈ M, R (gnsRep M ξ x (gnsVec M ξ)) = gnsRep M ξ (x * h) (gnsVec M ξ))
    {y : H →L[ℂ] H} (hy : y ∈ M) : gnsRep M ξ y * R = R * gnsRep M ξ y := by
  refine gnsSpace_ext fun x hx => ?_
  have h1 : (gnsRep M ξ y * R) (gnsRep M ξ x (gnsVec M ξ)) =
      gnsRep M ξ (y * (x * h)) (gnsVec M ξ) := by
    rw [mul_apply_eq_comp, hR x hx, ← mul_apply_eq_comp, ← gnsRep_mul M ξ y (mul_mem hx hh)]
  have h2 : (R * gnsRep M ξ y) (gnsRep M ξ x (gnsVec M ξ)) =
      gnsRep M ξ (y * x * h) (gnsVec M ξ) := by
    rw [mul_apply_eq_comp, ← mul_apply_eq_comp (gnsRep M ξ y), ← gnsRep_mul M ξ y hx,
      hR _ (mul_mem hy hx)]
  rw [h1, h2, mul_assoc]

/-- The right multiplication by a self-adjoint element is symmetric. -/
theorem inner_rightMul_symm (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    {h : H →L[ℂ] H} (hh : h ∈ M) (hsa : star h = h) {R : gnsSpace M ξ →L[ℂ] gnsSpace M ξ}
    (hR : ∀ x ∈ M, R (gnsRep M ξ x (gnsVec M ξ)) = gnsRep M ξ (x * h) (gnsVec M ξ))
    (v w : gnsSpace M ξ) : ⟪R v, w⟫_ℂ = ⟪v, R w⟫_ℂ := by
  have key : ∀ x ∈ M, ∀ y ∈ M, ⟪R (gnsRep M ξ x (gnsVec M ξ)), gnsRep M ξ y (gnsVec M ξ)⟫_ℂ =
      ⟪gnsRep M ξ x (gnsVec M ξ), R (gnsRep M ξ y (gnsVec M ξ))⟫_ℂ := by
    intro x hx y hy
    rw [hR x hx, hR y hy, inner_gnsRep_gnsVec M ξ (mul_mem hx hh) hy,
      inner_gnsRep_gnsVec M ξ hx (mul_mem hy hh), star_mul, hsa, mul_assoc,
      htr h hh _ (mul_mem (star_mem hx) hy), mul_assoc]
  have step : ∀ x ∈ M, ∀ w : gnsSpace M ξ, ⟪R (gnsRep M ξ x (gnsVec M ξ)), w⟫_ℂ =
      ⟪gnsRep M ξ x (gnsVec M ξ), R w⟫_ℂ := by
    intro x hx w
    refine Dense.induction (P := fun w => ⟪R (gnsRep M ξ x (gnsVec M ξ)), w⟫_ℂ =
      ⟪gnsRep M ξ x (gnsVec M ξ), R w⟫_ℂ) (dense_gnsRep_gnsVec M ξ) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) w
    rintro _ ⟨y, hy, rfl⟩
    exact key x hx y hy
  refine Dense.induction (P := fun v => ⟪R v, w⟫_ℂ = ⟪v, R w⟫_ℂ) (dense_gnsRep_gnsVec M ξ) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) v
  rintro _ ⟨x, hx, rfl⟩
  exact step x hx w

variable (M ξ) in
/-- The von Neumann algebra on `gnsSpace M ξ` generated by the image of `N` under the
representation: the double commutant of `gnsRep M ξ '' N`. -/
noncomputable def gnsImage (N : VonNeumannAlgebra H) : VonNeumannAlgebra (gnsSpace M ξ) :=
  (ofCommutant (gnsRep M ξ '' (N : Set (H →L[ℂ] H)))).commutant

/-- The image of `N` under the representation is closed under adjoints. -/
theorem star_mem_gnsRep_image (N : VonNeumannAlgebra H) :
    ∀ g ∈ gnsRep M ξ '' (N : Set (H →L[ℂ] H)), star g ∈ gnsRep M ξ '' (N : Set (H →L[ℂ] H)) := by
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨star n, star_mem hn, gnsRep_star M ξ n⟩

/-- Membership in the commutant of the image of `N`. -/
theorem mem_ofCommutant_gnsRep_image {N : VonNeumannAlgebra H}
    {T : gnsSpace M ξ →L[ℂ] gnsSpace M ξ} :
    T ∈ ofCommutant (gnsRep M ξ '' (N : Set (H →L[ℂ] H))) ↔
      ∀ n ∈ N, gnsRep M ξ n * T = T * gnsRep M ξ n := by
  rw [mem_ofCommutant_of_star_mem (star_mem_gnsRep_image N)]
  constructor
  · intro h n hn
    exact h _ ⟨n, hn, rfl⟩
  · rintro h _ ⟨n, hn, rfl⟩
    exact h n hn

/-- The representation maps `N` into `gnsImage M ξ N`. -/
theorem gnsRep_mem_gnsImage {N : VonNeumannAlgebra H} {n : H →L[ℂ] H} (hn : n ∈ N) :
    gnsRep M ξ n ∈ gnsImage M ξ N := by
  rw [gnsImage, mem_commutant_iff]
  intro g hg
  exact ((mem_ofCommutant_gnsRep_image.mp hg) n hn).symm

/-- `gnsImage M ξ N` is monotone in `N`. -/
theorem gnsImage_mono {N₁ N₂ : VonNeumannAlgebra H} (h : N₁ ≤ N₂) :
    gnsImage M ξ N₁ ≤ gnsImage M ξ N₂ := by
  intro S hS
  rw [gnsImage, mem_commutant_iff] at hS ⊢
  intro g hg
  exact hS g (mem_ofCommutant_gnsRep_image.mpr fun n hn =>
    (mem_ofCommutant_gnsRep_image.mp hg) n (h hn))

/-- **The standard representation of `M` has a weakly closed image.** If the vector-sum
functional of `ξ` is tracial and faithful on `M`, every operator in the double commutant of the
image of `M` on `gnsSpace M ξ` is the image of an element of `M`. -/
theorem mem_gnsImage_self_iff (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0) {S : gnsSpace M ξ →L[ℂ] gnsSpace M ξ} :
    S ∈ gnsImage M ξ M ↔ ∃ m ∈ M, S = gnsRep M ξ m := by
  constructor
  swap
  · rintro ⟨m, hm, rfl⟩
    exact gnsRep_mem_gnsImage hm
  intro hS
  refine induction_of_nonneg_le_one (gnsImage M ξ M) (fun S => ∃ m ∈ M, S = gnsRep M ξ m)
    ?_ ?_ ?_ hS
  · rintro _ _ ⟨m₁, h₁, rfl⟩ ⟨m₂, h₂, rfl⟩
    exact ⟨m₁ - m₂, sub_mem h₁ h₂, (gnsRep_sub M ξ m₁ m₂).symm⟩
  · rintro c _ ⟨m, hm, rfl⟩
    exact ⟨c • m, M.smul_mem c hm, (gnsRep_smul M ξ c m).symm⟩
  intro S hS hS0 hS1
  -- `S` commutes with the right multiplications
  have hcomm : ∀ h ∈ M, ∀ R : gnsSpace M ξ →L[ℂ] gnsSpace M ξ,
      (∀ x ∈ M, R (gnsRep M ξ x (gnsVec M ξ)) = gnsRep M ξ (x * h) (gnsVec M ξ)) →
      ∀ v, S (R v) = R (S v) := by
    intro h hh R hR v
    have hRc : R ∈ ofCommutant (gnsRep M ξ '' (M : Set (H →L[ℂ] H))) :=
      mem_ofCommutant_gnsRep_image.mpr fun y hy => gnsRep_mul_comm_of_rightMul hh hR hy
    have := (mem_commutant_iff.mp hS) R hRc
    exact (congrArg (fun T : gnsSpace M ξ →L[ℂ] gnsSpace M ξ => T v) this).symm
  have hRΩ : ∀ h ∈ M, ∀ R : gnsSpace M ξ →L[ℂ] gnsSpace M ξ,
      (∀ x ∈ M, R (gnsRep M ξ x (gnsVec M ξ)) = gnsRep M ξ (x * h) (gnsVec M ξ)) →
      R (gnsVec M ξ) = gnsRep M ξ h (gnsVec M ξ) := by
    intro h hh R hR
    have := hR 1 (one_mem M)
    rwa [gnsRep_one, one_mul] at this
  -- Radon–Nikodym
  obtain ⟨h, hhM, hh0, hh1, hh⟩ := exists_radonNikodym M ξ
    ((S (gnsVec M ξ) : gnsSpace M ξ) : lp (fun _ : ι => H) 2) htr hf (by
      intro a ha ha0
      set r := CFC.sqrt a with hr
      have hrM : r ∈ M := M.sqrt_mem ha
      have hr0 : 0 ≤ r := CFC.sqrt_nonneg a
      have hrr : r * r = a := CFC.sqrt_mul_sqrt_self a ha0
      have hrs : star r = r := (IsSelfAdjoint.of_nonneg hr0).star_eq
      obtain ⟨R, hR⟩ := exists_gnsRightMul htr hrM
      have hRv := hRΩ r hrM R hR
      have e1 : ampApply ξ a = ((R (R (gnsVec M ξ)) : gnsSpace M ξ) : lp (fun _ : ι => H) 2) := by
        rw [hRv, hR r hrM, hrr, coe_gnsRep_gnsVec M ξ ha]
      have e2 : ⟪((S (gnsVec M ξ) : gnsSpace M ξ) : lp (fun _ : ι => H) 2), ampApply ξ a⟫_ℂ =
          ⟪S (R (gnsVec M ξ)), R (gnsVec M ξ)⟫_ℂ := by
        rw [e1, ← Submodule.coe_inner, ← inner_rightMul_symm htr hrM hrs hR, hcomm r hrM R hR]
      have e3 : vecSum ξ a = ⟪R (gnsVec M ξ), R (gnsVec M ξ)⟫_ℂ := by
        rw [hRv, inner_gnsRep_gnsVec M ξ hrM hrM, hrs, hrr]
      rw [e2, e3]
      refine ⟨inner_apply_self_nonneg hS0 _, ?_⟩
      have h := inner_apply_self_nonneg (sub_nonneg.mpr hS1) (R (gnsVec M ξ))
      rw [sub_apply, one_apply_eq_self, inner_sub_left] at h
      exact sub_nonneg.mp h)
  have hhs : star h = h := (IsSelfAdjoint.of_nonneg hh0).star_eq
  -- `S Ω = h Ω`
  have hSΩ : S (gnsVec M ξ) = gnsRep M ξ h (gnsVec M ξ) := by
    refine sub_eq_zero.mp (eq_zero_of_forall_inner_gnsRep_gnsVec fun a ha => ?_)
    rw [inner_sub_left, inner_gnsRep_gnsVec M ξ hhM ha, hhs, Submodule.coe_inner,
      coe_gnsRep_gnsVec M ξ ha, hh a ha, sub_self]
  refine ⟨h, hhM, gnsSpace_ext fun x hx => ?_⟩
  obtain ⟨R, hR⟩ := exists_gnsRightMul htr hx
  calc S (gnsRep M ξ x (gnsVec M ξ)) = S (R (gnsVec M ξ)) := by rw [hRΩ x hx R hR]
    _ = R (S (gnsVec M ξ)) := hcomm x hx R hR _
    _ = gnsRep M ξ (h * x) (gnsVec M ξ) := by rw [hSΩ, hR h hhM]
    _ = gnsRep M ξ h (gnsRep M ξ x (gnsVec M ξ)) := by
        rw [gnsRep_mul M ξ h hx, mul_apply_eq_comp]

/-- **The image of a von Neumann subalgebra is weakly closed.** If the vector-sum functional of
`ξ` is tracial and faithful on `M` and `N ≤ M`, every operator in the double commutant of the
image of `N` on `gnsSpace M ξ` is the image of an element of `N`. -/
theorem mem_gnsImage_iff (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0) {N : VonNeumannAlgebra H} (hNM : N ≤ M)
    {S : gnsSpace M ξ →L[ℂ] gnsSpace M ξ} :
    S ∈ gnsImage M ξ N ↔ ∃ n ∈ N, S = gnsRep M ξ n := by
  constructor
  swap
  · rintro ⟨n, hn, rfl⟩
    exact gnsRep_mem_gnsImage hn
  intro hS
  obtain ⟨x, hx, rfl⟩ := (mem_gnsImage_self_iff htr hf).mp (gnsImage_mono hNM hS)
  obtain ⟨x', hx'N, hx'⟩ := exists_mem_vecSum_mul_eq hNM ξ htr hf hx
  have hx'M : x' ∈ M := hNM hx'N
  have hdM : x - x' ∈ M := sub_mem hx hx'M
  suffices hd : x - x' = 0 by
    rw [sub_eq_zero.mp hd]
    exact ⟨x', hx'N, rfl⟩
  have hdS : gnsRep M ξ (x - x') ∈ gnsImage M ξ N := by
    rw [gnsRep_sub]
    exact sub_mem hS (gnsRep_mem_gnsImage hx'N)
  -- the Jones projection
  let L : Submodule ℂ (gnsSpace M ξ) := (gnsSpace N ξ).comap (gnsSpace M ξ).subtype
  have hLc : IsClosed (L : Set (gnsSpace M ξ)) :=
    (isClosed_gnsSpace N ξ).preimage continuous_subtype_val
  have : CompleteSpace L := hLc.completeSpace_coe
  have hLinv : ∀ n ∈ N, ∀ v ∈ L, gnsRep M ξ n v ∈ L := by
    intro n hn v hv
    change ((gnsRep M ξ n v : gnsSpace M ξ) : lp (fun _ : ι => H) 2) ∈ gnsSpace N ξ
    rw [coe_gnsRep_apply M ξ (hNM hn)]
    exact ampCLM_mem_gnsSpace N ξ hn hv
  have he : L.starProjection ∈ ofCommutant (gnsRep M ξ '' (N : Set (H →L[ℂ] H))) := by
    rw [mem_ofCommutant_gnsRep_image]
    intro n hn
    have h1 : L.starProjection.range ∈ Module.End.invtSubmodule (gnsRep M ξ n).toLinearMap := by
      rw [Submodule.range_starProjection]
      exact fun v hv => hLinv n hn v hv
    have h2 : L.starProjection.ker ∈ Module.End.invtSubmodule (gnsRep M ξ n).toLinearMap := by
      rw [Submodule.ker_starProjection]
      apply ContinuousLinearMap.orthogonal_mem_invtSubmodule
      rw [← ContinuousLinearMap.star_eq_adjoint, ← gnsRep_star]
      exact fun v hv => hLinv _ (star_mem hn) v hv
    exact ((ContinuousLinearMap.IsIdempotentElem.commute_iff
      L.isIdempotentElem_starProjection).mpr ⟨h1, h2⟩).eq.symm
  have hΩL : gnsVec M ξ ∈ L := by
    have h := ampApply_mem_gnsSpace N ξ (one_mem N)
    rw [ampApply_one] at h
    exact h
  have hdL : gnsRep M ξ (x - x') (gnsVec M ξ) ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.coe_inner, coe_gnsRep_gnsVec M ξ hdM]
    have hw' : ((w : gnsSpace M ξ) : lp (fun _ : ι => H) 2) ∈
        closure {v | ∃ a ∈ N, ampApply ξ a = v} := by
      rw [← coe_gnsSpace]; exact hw
    refine closure_minimal (s := {v | ∃ a ∈ N, ampApply ξ a = v})
      (t := {v : lp (fun _ : ι => H) 2 | ⟪v, ampApply ξ (x - x')⟫_ℂ = 0}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) hw'
    rintro _ ⟨a, ha, rfl⟩
    change ⟪ampApply ξ a, ampApply ξ (x - x')⟫_ℂ = 0
    rw [inner_ampApply, htr _ (star_mem (hNM ha)) _ hdM, sub_mul, vecSum_sub,
      hx' _ (star_mem ha), sub_self]
  have h1 : L.starProjection (gnsRep M ξ (x - x') (gnsVec M ξ)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff L).mpr hdL
  have h2 : L.starProjection (gnsRep M ξ (x - x') (gnsVec M ξ)) =
      gnsRep M ξ (x - x') (gnsVec M ξ) := by
    have hc := (mem_commutant_iff.mp hdS) _ he
    have hc' := congrArg (fun T : gnsSpace M ξ →L[ℂ] gnsSpace M ξ => T (gnsVec M ξ)) hc
    simp only [mul_apply_eq_comp] at hc'
    rw [hc', Submodule.starProjection_eq_self_iff.mpr hΩL]
  exact eq_zero_of_gnsRep_gnsVec_eq_zero M ξ hf hdM (h2.symm.trans h1)

end Tracial

end VonNeumannAlgebra
