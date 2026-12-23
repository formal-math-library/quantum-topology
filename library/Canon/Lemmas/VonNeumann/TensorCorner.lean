import Canon.Lemmas.VonNeumann.PolarPart
import Canon.Lemmas.VonNeumann.SpatialTensor.Hilbert

/-!
# The corner of an image of a tensor product

Let `v : L₁ ⊗ L₂ → U` intertwine an action `π ⊗ 1` of a star algebra with an action `Φ`, let
orthogonal elements `e k` act on `L₁` as the projections on unit vectors `s k`, and let orthogonal
operators `z k` with sum one on `L₂` be such that `v (s k ⊗ x)` only sees `z k x` and determines
it. If the corner of `∑ e k` in `U` is, up to closure, made of values of `v`, then it is unitarily
`L₂`, compatibly with everything that `v` carries from the second factor.

## Main results

* `VonNeumannAlgebra.exists_unitary_of_corner`: the unitary.
-/

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

/-- An operator with trivial kernel and dense range has a unitary part, which intertwines what the
operator intertwines together with the adjoints. -/
theorem exists_unitaryPart {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (c : H →L[ℂ] K) (hker : ∀ x, c x = 0 → x = 0) (hc : DenseRange c) :
    ∃ W : H ≃ₗᵢ[ℂ] K, ∀ (a : H →L[ℂ] H) (b : K →L[ℂ] K), c ∘L a = b ∘L c →
      c ∘L star a = star b ∘L c → ∀ x, W (a x) = b (W x) := by
  obtain ⟨v, hvv, hzero, -, -, hdense, hint⟩ := exists_polarPart c
  have hadj : ContinuousLinearMap.adjoint v ∘L v = 1 := ContinuousLinearMap.ext fun x => by
    refine sub_eq_zero.1 (hker _ ((hzero _).1 ?_))
    show v ((ContinuousLinearMap.adjoint v ∘L v) x - x) = 0
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun hvv x
  let W : H →ₗᵢ[ℂ] K :=
    ⟨v.toLinearMap, (ContinuousLinearMap.norm_map_iff_adjoint_comp_self v).2 hadj⟩
  exact ⟨LinearIsometryEquiv.ofSurjective W fun y =>
    ⟨ContinuousLinearMap.adjoint v y, DFunLike.congr_fun (hdense hc) y⟩,
    fun a b h h' x => DFunLike.congr_fun (hint a b h h') x⟩

variable {𝒜 : Type*} [Semiring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] {κ : Type*} [Fintype κ]
  {L₁ L₂ U E : Type*} [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] [CompleteSpace L₂]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- What `Φ (e k)` fixes among the values of `v` is a value on `s k ⊗ L₂`. -/
theorem exists_eq_apply_tensorVector (v : HilbertTensor L₁ L₂ →L[ℂ] U)
    (Φ : 𝒜 →⋆ₐ[ℂ] (U →L[ℂ] U)) (π : 𝒜 →⋆ₐ[ℂ] (L₁ →L[ℂ] L₁))
    (hv : ∀ m, Φ m ∘L v = v ∘L leftAmp (π m)) (e : 𝒜) (s : L₁)
    (he : ∀ x, π e x = ⟪s, x⟫_ℂ • s) {y : U} (hy : Φ e y = y) (hyv : y ∈ Set.range v) :
    ∃ w, v (tensorVector s w) = y := by
  obtain ⟨t, rfl⟩ := hyv
  -- the slice `⟨s| ⊗ 1`
  let sl : HilbertTensor L₁ L₂ →L[ℂ] L₂ :=
    ContinuousLinearMap.adjoint (tensorCLM (H := L₁) (K := L₂) s)
  have key : leftAmp (π e) = tensorCLM (H := L₁) (K := L₂) s ∘L sl := by
    refine HilbertTensor.ext fun x w => ?_
    have hsl : sl (tensorVector x w) = ⟪s, x⟫_ℂ • w := ext_inner_left ℂ fun u => by
      show ⟪u, ContinuousLinearMap.adjoint (tensorCLM (H := L₁) (K := L₂) s) _⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_right, tensorCLM_apply, inner_tensorVector,
        inner_smul_right]
    rw [leftAmp_tensorVector, ContinuousLinearMap.comp_apply, hsl, map_smul, tensorCLM_apply, he,
      smul_tensorVector]
  refine ⟨sl t, ?_⟩
  rw [← hy]
  refine Eq.trans ?_ (DFunLike.congr_fun (hv e) t).symm
  exact congrArg v (DFunLike.congr_fun key t).symm

/-- **The unitary of a corner.** -/
theorem exists_unitary_of_corner (v : HilbertTensor L₁ L₂ →L[ℂ] U) (Φ : 𝒜 →⋆ₐ[ℂ] (U →L[ℂ] U))
    (π : 𝒜 →⋆ₐ[ℂ] (L₁ →L[ℂ] L₁)) (hv : ∀ m, Φ m ∘L v = v ∘L leftAmp (π m)) (e : κ → 𝒜)
    (s : κ → L₁) (hs : ∀ k, ‖s k‖ = 1) (he : ∀ k x, π (e k) x = ⟪s k, x⟫_ℂ • s k)
    (horth : ∀ k l, k ≠ l → ⟪s k, s l⟫_ℂ = 0) (hidem : ∀ k, e k * e k = e k)
    (z : κ → L₂ →L[ℂ] L₂) (hz : ∀ x, ∑ k, z k x = x) (hz0 : ∀ k l, k ≠ l → ∀ x, z k (z l x) = 0)
    (hsee : ∀ k x, v (tensorVector (s k) (z k x)) = v (tensorVector (s k) x))
    (hdet : ∀ k x, v (tensorVector (s k) x) = 0 → z k x = 0)
    (J : E →ₗᵢ[ℂ] U) (hJ : ∀ y, Φ (∑ k, e k) y = y ↔ y ∈ Set.range J)
    (hdense : Dense (Submodule.span ℂ {x : E | ∀ k, Φ (e k) (J x) ∈ Set.range v} : Set E)) :
    ∃ W : L₂ ≃ₗᵢ[ℂ] E, ∀ (a : L₂ →L[ℂ] L₂) (b : U →L[ℂ] U) (b₀ : E →L[ℂ] E),
      v ∘L rightAmp a = b ∘L v → v ∘L rightAmp (star a) = star b ∘L v →
      (∀ x, J (b₀ x) = b (J x)) → (∀ x, J (star b₀ x) = star b (J x)) →
      ∀ x, W (a x) = b₀ (W x) := by
  classical
  let f : L₂ →L[ℂ] U := ∑ k, v ∘L tensorCLM (H := L₁) (K := L₂) (s k)
  have hf : ∀ x, f x = ∑ k, v (tensorVector (s k) x) := fun x => by
    simp only [f, sum_apply, ContinuousLinearMap.comp_apply, tensorCLM_apply]
  have hek : ∀ k l x, Φ (e k) (v (tensorVector (s l) x)) =
      if k = l then v (tensorVector (s l) x) else 0 := by
    intro k l x
    refine (DFunLike.congr_fun (hv (e k)) _).trans ?_
    show v (leftAmp (π (e k)) (tensorVector (s l) x)) = _
    rw [leftAmp_tensorVector, he]
    split_ifs with h
    · rw [h, inner_self_eq_norm_sq_to_K, hs]
      simp
    · rw [horth k l h, zero_smul, ← zero_smul ℂ (0 : L₁), smul_tensorVector, zero_smul, map_zero]
  have hfe : ∀ k x, Φ (e k) (f x) = v (tensorVector (s k) x) := fun k x => by
    rw [hf, map_sum, Finset.sum_congr rfl fun l _ => hek k l x, Finset.sum_ite_eq]
    simp
  have hfJ : ∀ x, f x ∈ Set.range J := fun x => (hJ _).1 <| by
    rw [map_sum, sum_apply, Finset.sum_congr rfl fun k _ => hfe k x, hf]
  let c : L₂ →L[ℂ] E := ContinuousLinearMap.adjoint J.toContinuousLinearMap ∘L f
  have hJadj : ∀ y : E, ContinuousLinearMap.adjoint J.toContinuousLinearMap (J y) = y := fun y =>
    DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self
      J.toContinuousLinearMap).1 J.norm_map) y
  have hJc : ∀ x, J (c x) = f x := fun x => by
    obtain ⟨y, hy⟩ := hfJ x
    show J (ContinuousLinearMap.adjoint J.toContinuousLinearMap (f x)) = f x
    rw [← hy, hJadj]
  have hker : ∀ x, c x = 0 → x = 0 := fun x hx => by
    have h0 : f x = 0 := by rw [← hJc, hx, map_zero]
    rw [← hz x]
    refine Finset.sum_eq_zero fun k _ => hdet k x ?_
    rw [← hfe, h0, map_zero]
  have hrange : DenseRange c := by
    refine Dense.mono ?_ hdense
    refine SetLike.coe_subset_coe.2 (show Submodule.span ℂ _ ≤ LinearMap.range c.toLinearMap from
      Submodule.span_le.2 fun x hx => ?_)
    have hfix : ∀ k, Φ (e k) (Φ (e k) (J x)) = Φ (e k) (J x) := fun k => by
      rw [← mul_apply_eq_comp, ← map_mul, hidem]
    have hex : ∀ k, ∃ w, v (tensorVector (s k) w) = Φ (e k) (J x) := fun k =>
      exists_eq_apply_tensorVector v Φ π hv (e k) (s k) (he k) (hfix k) (hx k)
    choose w hw using hex
    refine ⟨∑ k, z k (w k), J.injective ?_⟩
    show J (c (∑ k, z k (w k))) = J x
    rw [hJc, map_sum, ← (hJ (J x)).2 ⟨x, rfl⟩, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hw k, hf, Finset.sum_eq_single k (fun l _ hl => ?_) fun h => (h (Finset.mem_univ k)).elim,
      hsee]
    rw [← hsee, hz0 l k hl, ← smul_zero (0 : ℂ), tensorVector_smul, zero_smul, map_zero]
  obtain ⟨W, hW⟩ := exists_unitaryPart c hker hrange
  refine ⟨W, fun a b b₀ ha ha' hb hb' x => hW a b₀ ?_ ?_ x⟩
  · refine ContinuousLinearMap.ext fun y => J.injective ?_
    show J (c (a y)) = J (b₀ (c y))
    rw [hb, hJc, hJc, hf, hf, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← rightAmp_tensorVector]
    exact DFunLike.congr_fun ha _
  · refine ContinuousLinearMap.ext fun y => J.injective ?_
    show J (c (star a y)) = J (star b₀ (c y))
    rw [hb', hJc, hJc, hf, hf, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← rightAmp_tensorVector]
    exact DFunLike.congr_fun ha' _

end VonNeumannAlgebra
