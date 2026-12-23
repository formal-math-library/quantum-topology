/-
Excision of the parity of spectral flows.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Congruence
import Canon.Lemmas.SpectralFlow.CompactResolvent.Stabilization
import Canon.Lemmas.SpectralFlow.VaryingSymmetry
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Excision of parities

Two operators with compact resolvent are changed by `C₁` and `C₂`, and an isometry of the sum of
their spaces carries the change of the first to the change of the second, the unchanged pair to
itself up to a compact term, and complex structures which commute with the operators into each
other.  Then both changes have one parity of spectral flow: what lies away from the change is not
seen.

## Main definitions

* `SpectralFlow.CompactResolvent.pairOp`: the operator of a pair.

## Main results

* `SpectralFlow.CompactResolvent.segmentFlow_pairOp_left`: a pair with one constant member.
* `SpectralFlow.CompactResolvent.negOnePow_segmentFlow_eq_of_swap`: the excision.
-/

open Set AffineMap ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.CompactResolvent

variable {X₁ X₂ 𝓗₁ 𝓗₂ Y : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup 𝓗₁] [InnerProductSpace ℝ 𝓗₁]
  [NormedAddCommGroup 𝓗₂] [InnerProductSpace ℝ 𝓗₂] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The operator of a pair on the sum of the spaces. -/
def pairOp (T₁ : X₁ →L[ℝ] 𝓗₁) (T₂ : X₂ →L[ℝ] 𝓗₂) : X₁ × X₂ →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ 𝓗₁ 𝓗₂).symm : 𝓗₁ × 𝓗₂ →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂)) ∘L
    T₁.prodMap T₂

/-- The value of the operator of a pair. -/
theorem pairOp_apply (T₁ : X₁ →L[ℝ] 𝓗₁) (T₂ : X₂ →L[ℝ] 𝓗₂) (a : X₁ × X₂) :
    pairOp T₁ T₂ a = WithLp.toLp 2 (T₁ a.1, T₂ a.2) :=
  rfl

/-- The operator of a pair is additive in the pair. -/
theorem pairOp_add (T₁ C₁ : X₁ →L[ℝ] 𝓗₁) (T₂ C₂ : X₂ →L[ℝ] 𝓗₂) :
    pairOp (T₁ + C₁) (T₂ + C₂) = pairOp T₁ T₂ + pairOp C₁ C₂ :=
  ContinuousLinearMap.ext fun _ => rfl

/-- The operator of a pair is homogeneous in the pair. -/
theorem pairOp_smul (c : ℝ) (T₁ : X₁ →L[ℝ] 𝓗₁) (T₂ : X₂ →L[ℝ] 𝓗₂) :
    pairOp (c • T₁) (c • T₂) = c • pairOp T₁ T₂ :=
  ContinuousLinearMap.ext fun _ => rfl

variable {j₁ : X₁ →L[ℝ] 𝓗₁} {j₂ : X₂ →L[ℝ] 𝓗₂}
  [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace 𝓗₁] [CompleteSpace 𝓗₂]

/-- **A pair of operators with compact resolvent has one.** -/
theorem compactResolvent_pairOp {T₁ : X₁ →L[ℝ] 𝓗₁} {T₂ : X₂ →L[ℝ] 𝓗₂}
    (h₁ : CompactResolvent j₁ T₁) (h₂ : CompactResolvent j₂ T₂) :
    CompactResolvent (pairOp j₁ j₂) (pairOp T₁ T₂) := by
  obtain ⟨c, hcI, hc⟩ := (Set.Icc_infinite (zero_lt_one (α := ℝ))).exists_notMem_finite
    ((h₁.finite_eigenvalues 0 1).union (h₂.finite_eigenvalues 0 1))
  refine ⟨?_, fun a b h => ?_, fun a b => ?_, ?_⟩
  · set L := ((WithLp.prodContinuousLinearEquiv 2 ℝ 𝓗₁ 𝓗₂).symm :
      𝓗₁ × 𝓗₂ →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂))
    have hsum := (((h₁.isCompactOperator.comp_clm (ContinuousLinearMap.fst ℝ X₁ X₂)).clm_comp
      (L ∘L ContinuousLinearMap.inl ℝ 𝓗₁ 𝓗₂)).add
      ((h₂.isCompactOperator.comp_clm (ContinuousLinearMap.snd ℝ X₁ X₂)).clm_comp
      (L ∘L ContinuousLinearMap.inr ℝ 𝓗₁ 𝓗₂)))
    refine (congrArg IsCompactOperator (funext fun a => ?_)).mpr hsum
    show L (j₁ a.1, j₂ a.2) = L (j₁ a.1, 0) + L (0, j₂ a.2)
    rw [← map_add]
    simp
  · have h' := (WithLp.toLp_injective 2) h
    exact Prod.ext (h₁.injective (congrArg Prod.fst h')) (h₂.injective (congrArg Prod.snd h'))
  · simp only [pairOp_apply, WithLp.prod_inner_apply, h₁.symm, h₂.symm]
  · refine ⟨c, ?_⟩
    rw [← pairOp_smul, show pairOp T₁ T₂ - pairOp (c • j₁) (c • j₂) =
      pairOp (T₁ - c • j₁) (T₂ - c • j₂) from ContinuousLinearMap.ext fun _ => rfl]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ 𝓗₁ 𝓗₂).symm.bijective.comp
      (Function.Bijective.prodMap
        (h₁.bijective_of_injective (by_contra fun h => hc (Or.inl ⟨hcI, h⟩)))
        (h₂.bijective_of_injective (by_contra fun h => hc (Or.inr ⟨hcI, h⟩))))

omit [CompleteSpace X₂] in
/-- **A pair with one constant member has the flow of the other.** -/
theorem segmentFlow_pairOp_left {S : Y → X₁ →L[ℝ] 𝓗₁} {T : X₂ →L[ℝ] 𝓗₂} {C : Set Y}
    (hC : Convex ℝ C) (hS : ContinuousOn S C) (h₁ : ∀ p ∈ C, CompactResolvent j₁ (S p))
    (h₂ : CompactResolvent j₂ T) [CompleteSpace X₂] {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    segmentFlow (pairOp j₁ j₂) (fun p => pairOp (S p) T) x y = segmentFlow j₁ S x y := by
  let ι : 𝓗₁ →ₗᵢ[ℝ] WithLp 2 (𝓗₁ × 𝓗₂) :=
    { toFun := fun v => WithLp.toLp 2 (v, 0)
      map_add' := fun v w => (WithLp.ofLp_injective 2) (by simp)
      map_smul' := fun c v => (WithLp.ofLp_injective 2) (by simp)
      norm_map' := fun v => by simp }
  have hadj : ∀ w, adjoint ι.toContinuousLinearMap w = (WithLp.ofLp w).1 := fun w => by
    refine ext_inner_right ℝ fun v => ?_
    rw [adjoint_inner_left]
    show ⟪w, WithLp.toLp 2 (v, (0 : 𝓗₂))⟫ = _
    simp [WithLp.prod_inner_apply]
  refine segmentFlow_eq_of_blockDiagonal ι (ContinuousLinearMap.inl ℝ X₁ X₂)
    (ContinuousLinearMap.fst ℝ X₁ X₂) (fun σ => ?_) (fun a => ?_) hC
    (fun p hp => compactResolvent_pairOp (h₁ p hp) h₂) hS h₁ (pairOp 0 T) (fun p _ a => ?_)
    (fun b _ => ?_) hx hy
  · show pairOp j₁ j₂ (σ, 0) = WithLp.toLp 2 (j₁ σ, 0)
    simp [pairOp_apply]
  · rw [hadj]
    rfl
  · show pairOp (S p) T a = WithLp.toLp 2 (S p a.1, 0) + pairOp 0 T (a - (a.1, 0))
    refine (WithLp.ofLp_injective 2) ?_
    simp [pairOp_apply]
  · rw [hadj]
    rfl

omit [CompleteSpace X₁] in
/-- **A pair with one constant member has the flow of the other.** -/
theorem segmentFlow_pairOp_right {S : Y → X₂ →L[ℝ] 𝓗₂} {T : X₁ →L[ℝ] 𝓗₁} {C : Set Y}
    (hC : Convex ℝ C) (hS : ContinuousOn S C) (h₁ : CompactResolvent j₁ T)
    (h₂ : ∀ p ∈ C, CompactResolvent j₂ (S p)) [CompleteSpace X₁] {x y : Y} (hx : x ∈ C)
    (hy : y ∈ C) :
    segmentFlow (pairOp j₁ j₂) (fun p => pairOp T (S p)) x y = segmentFlow j₂ S x y := by
  let ι : 𝓗₂ →ₗᵢ[ℝ] WithLp 2 (𝓗₁ × 𝓗₂) :=
    { toFun := fun v => WithLp.toLp 2 (0, v)
      map_add' := fun v w => (WithLp.ofLp_injective 2) (by simp)
      map_smul' := fun c v => (WithLp.ofLp_injective 2) (by simp)
      norm_map' := fun v => by simp }
  have hadj : ∀ w, adjoint ι.toContinuousLinearMap w = (WithLp.ofLp w).2 := fun w => by
    refine ext_inner_right ℝ fun v => ?_
    rw [adjoint_inner_left]
    show ⟪w, WithLp.toLp 2 ((0 : 𝓗₁), v)⟫ = _
    simp [WithLp.prod_inner_apply]
  refine segmentFlow_eq_of_blockDiagonal ι (ContinuousLinearMap.inr ℝ X₁ X₂)
    (ContinuousLinearMap.snd ℝ X₁ X₂) (fun σ => ?_) (fun a => ?_) hC
    (fun p hp => compactResolvent_pairOp h₁ (h₂ p hp)) hS h₂ (pairOp T 0) (fun p _ a => ?_)
    (fun b _ => ?_) hx hy
  · show pairOp j₁ j₂ (0, σ) = WithLp.toLp 2 (0, j₂ σ)
    simp [pairOp_apply]
  · rw [hadj]
    rfl
  · show pairOp T (S p) a = WithLp.toLp 2 (0, S p a.2) + pairOp T 0 (a - (0, a.2))
    refine (WithLp.ofLp_injective 2) ?_
    simp [pairOp_apply]
  · rw [hadj]
    rfl

/-- **Excision**: an isometry of the sum of the spaces carries the change `C₁` of the first
operator to the change `C₂` of the second, the unchanged pair to itself up to a compact term, and
commuting complex structures into each other.  Then the two changes have one parity. -/
theorem negOnePow_segmentFlow_eq_of_swap {A₁ C₁ : X₁ →L[ℝ] 𝓗₁} {A₂ C₂ : X₂ →L[ℝ] 𝓗₂}
    (h₁ : ∀ t : ℝ, CompactResolvent j₁ (A₁ + t • C₁))
    (h₂ : ∀ t : ℝ, CompactResolvent j₂ (A₂ + t • C₂))
    (U : WithLp 2 (𝓗₁ × 𝓗₂) ≃ₗᵢ[ℝ] WithLp 2 (𝓗₁ × 𝓗₂)) (UX : (X₁ × X₂) ≃L[ℝ] (X₁ × X₂))
    (hU : ∀ a, pairOp j₁ j₂ (UX a) = U (pairOp j₁ j₂ a))
    (hK : IsCompactOperator (congruence (pairOp A₁ A₂)
      (U : WithLp 2 (𝓗₁ × 𝓗₂) →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂)) (UX : X₁ × X₂ →L[ℝ] X₁ × X₂) -
      pairOp A₁ A₂))
    (hswap : congruence (pairOp C₁ (0 : X₂ →L[ℝ] 𝓗₂))
      (U : WithLp 2 (𝓗₁ × 𝓗₂) →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂)) (UX : X₁ × X₂ →L[ℝ] X₁ × X₂) =
      pairOp (0 : X₁ →L[ℝ] 𝓗₁) C₂)
    (J₁ J₁' : 𝓗₁ →ₗ[ℝ] 𝓗₁) (J₂ J₂' : 𝓗₂ →ₗ[ℝ] 𝓗₂) (JX₁ JX₁' : X₁ → X₁) (JX₂ JX₂' : X₂ → X₂)
    (hJ₁ : ∀ v, J₁ (J₁ v) = -v) (hJ₂ : ∀ v, J₂ (J₂ v) = -v)
    (hJ₂' : ∀ v, J₂' (J₂' v) = -v) (hj₁ : ∀ a, j₁ (JX₁ a) = J₁ (j₁ a))
    (hj₁' : ∀ a, j₁ (JX₁' a) = J₁' (j₁ a)) (hj₂ : ∀ a, j₂ (JX₂ a) = J₂ (j₂ a))
    (hj₂' : ∀ a, j₂ (JX₂' a) = J₂' (j₂ a)) (hA₁ : ∀ a, A₁ (JX₁ a) = J₁ (A₁ a))
    (hA₁' : ∀ a, (A₁ + C₁) (JX₁' a) = J₁' ((A₁ + C₁) a)) (hA₂ : ∀ a, A₂ (JX₂ a) = J₂ (A₂ a))
    (hA₂' : ∀ a, (A₂ + C₂) (JX₂' a) = J₂' ((A₂ + C₂) a))
    (hUJ : ∀ v w, U (WithLp.toLp 2 (J₁ v, J₂ w)) =
      WithLp.toLp 2 (J₁ (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).1,
        J₂ (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).2))
    (hUJ' : ∀ v w, U (WithLp.toLp 2 (J₁ v, J₂' w)) =
      WithLp.toLp 2 (J₁' (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).1,
        J₂ (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).2)) :
    (segmentFlow j₁ (fun t : ℝ => A₁ + t • C₁) 0 1).negOnePow =
      (segmentFlow j₂ (fun t : ℝ => A₂ + t • C₂) 0 1).negOnePow := by
  set j := pairOp j₁ j₂
  set cU : (X₁ × X₂ →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂)) → X₁ × X₂ →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂) :=
    fun T => congruence T (U : WithLp 2 (𝓗₁ × 𝓗₂) →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂))
      (UX : X₁ × X₂ →L[ℝ] X₁ × X₂)
  have hc_add : ∀ T T', cU (T + T') = cU T + cU T' := fun T T' => by
    simp [cU, congruence, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have hc_smul : ∀ (c : ℝ) T, cU (c • T) = c • cU T := fun c T => by
    simp [cU, congruence]
  have hadj : ∀ v, adjoint (U : WithLp 2 (𝓗₁ × 𝓗₂) →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂)) v = U.symm v :=
    fun v => by
    refine ext_inner_right ℝ fun w => ?_
    rw [adjoint_inner_left]
    exact (congrArg (⟪·, U w⟫) (U.apply_symm_apply v).symm).trans (U.inner_map_map _ _)
  set D₀ := pairOp A₁ A₂
  set K := cU D₀ - D₀
  have hD : CompactResolvent j D₀ := compactResolvent_pairOp (by simpa using h₁ 0)
    (by simpa using h₂ 0)
  have hKs : ∀ a b, ⟪K a, j b⟫ = ⟪j a, K b⟫ := fun a b => by
    have h : ∀ a b, ⟪cU D₀ a, j b⟫ = ⟪j a, cU D₀ b⟫ := fun a b => by
      rw [real_inner_comm (cU D₀ b), inner_congruence_left, inner_congruence_left]
      show ⟪D₀ (UX a), U (j b)⟫ = ⟪D₀ (UX b), U (j a)⟫
      rw [← hU, ← hU, hD.symm, real_inner_comm]
    simp only [K, sub_apply, inner_sub_left, inner_sub_right, h, hD.symm]
  -- the family
  set G : ℝ × ℝ → X₁ × X₂ →L[ℝ] WithLp 2 (𝓗₁ × 𝓗₂) := fun p =>
    pairOp A₁ (A₂ + p.1 • C₂) + p.2 • K
  have hpair : ∀ t : ℝ, pairOp A₁ (A₂ + t • C₂) = D₀ + t • pairOp 0 C₂ := fun t => by
    rw [← pairOp_smul, ← pairOp_add, smul_zero, add_zero]
  have hG : ContinuousOn G univ := by
    simp only [G, hpair]
    fun_prop
  have hcr : ∀ p ∈ (univ : Set (ℝ × ℝ)), CompactResolvent j (G p) := fun p _ =>
    (compactResolvent_pairOp (by simpa using h₁ 0) (h₂ p.1)).add (hK.smul p.2) fun a b => by
      simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
      exact congrArg (p.2 * ·) (hKs a b)
  -- the congruence is the other edge
  have e₁ : segmentFlow j₁ (fun t : ℝ => A₁ + t • C₁) 0 1 = segmentFlow j G (0, 1) (1, 1) := by
    have hcont : ContinuousOn (fun t : ℝ => A₁ + t • C₁) univ := by fun_prop
    rw [← segmentFlow_pairOp_left (T := A₂) (j₂ := j₂) convex_univ hcont (fun t _ => h₁ t)
      (by simpa using h₂ 0) trivial trivial, ← segmentFlow_congruence_isometry convex_univ
        (S := fun t : ℝ => pairOp (A₁ + t • C₁) A₂) (by
          rw [show (fun t : ℝ => pairOp (A₁ + t • C₁) A₂) =
            fun t : ℝ => D₀ + t • pairOp C₁ (0 : X₂ →L[ℝ] 𝓗₂) from funext fun t => by
              rw [← pairOp_smul, ← pairOp_add, smul_zero, add_zero]]
          fun_prop)
        (fun t _ => compactResolvent_pairOp (h₁ t) (by simpa using h₂ 0)) U UX hU trivial trivial]
    refine segmentFlow_congr j fun t => ?_
    show cU (pairOp (A₁ + lineMap 0 1 t • C₁) A₂) = G (lineMap ((0 : ℝ), (1 : ℝ)) (1, 1) t)
    have hl : lineMap ((0 : ℝ), (1 : ℝ)) (1, 1) t = (t, 1) := by simp [lineMap_apply_module]
    simp only [G, hl, hpair, one_smul, lineMap_apply_module, smul_eq_mul, mul_zero, mul_one,
      zero_add]
    rw [show pairOp (A₁ + t • C₁) A₂ = D₀ + t • pairOp C₁ (0 : X₂ →L[ℝ] 𝓗₂) by
      rw [← pairOp_smul, ← pairOp_add, smul_zero, add_zero], hc_add, hc_smul,
      show cU (pairOp C₁ 0) = pairOp 0 C₂ from hswap]
    simp only [K]
    abel
  have e₂ : segmentFlow j₂ (fun t : ℝ => A₂ + t • C₂) 0 1 = segmentFlow j G (0, 0) (1, 0) := by
    have hcont : ContinuousOn (fun t : ℝ => A₂ + t • C₂) univ := by fun_prop
    rw [← segmentFlow_pairOp_right (T := A₁) (j₁ := j₁) convex_univ hcont (by simpa using h₁ 0)
      (fun t _ => h₂ t) trivial trivial]
    refine segmentFlow_congr j fun t => ?_
    simp [G, lineMap_apply_module]
  -- an edge where all operators commute with one complex structure is even
  have heven : ∀ (s : ℝ) (J : 𝓗₁ →ₗ[ℝ] 𝓗₁) (JX : X₁ → X₁) (J' : 𝓗₂ →ₗ[ℝ] 𝓗₂) (JX' : X₂ → X₂)
      (J'' : 𝓗₁ →ₗ[ℝ] 𝓗₁) (JX'' : X₁ → X₁) (B : X₁ →L[ℝ] 𝓗₁),
      (∀ v, J (J v) = -v) → (∀ v, J' (J' v) = -v) → (∀ a, j₁ (JX a) = J (j₁ a)) →
      (∀ a, j₂ (JX' a) = J' (j₂ a)) → (∀ a, j₁ (JX'' a) = J'' (j₁ a)) →
      (∀ a, A₁ (JX a) = J (A₁ a)) → (∀ a, (A₂ + s • C₂) (JX' a) = J' ((A₂ + s • C₂) a)) →
      (∀ a, B (JX'' a) = J'' (B a)) →
      cU (pairOp B A₂) = pairOp A₁ (A₂ + s • C₂) + K →
      (∀ v w, U (WithLp.toLp 2 (J v, J' w)) =
        WithLp.toLp 2 (J'' (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).1,
          J₂ (WithLp.ofLp (U (WithLp.toLp 2 (v, w)))).2)) →
      Even (segmentFlow j G (s, 0) (s, 1)) := by
    intro s J JX J' JX' J'' JX'' B hJ hJ' hj hj' hj'' hA hA' hB hcong hUs
    set L : WithLp 2 (𝓗₁ × 𝓗₂) →ₗ[ℝ] WithLp 2 (𝓗₁ × 𝓗₂) :=
      (WithLp.linearEquiv 2 ℝ (𝓗₁ × 𝓗₂)).symm.toLinearMap ∘ₗ J.prodMap J' ∘ₗ
        (WithLp.linearEquiv 2 ℝ (𝓗₁ × 𝓗₂)).toLinearMap
    have hL : ∀ v, L v = WithLp.toLp 2 (J (WithLp.ofLp v).1, J' (WithLp.ofLp v).2) := fun _ => rfl
    have hUL : ∀ v, U (L v) =
        WithLp.toLp 2 (J'' (WithLp.ofLp (U v)).1, J₂ (WithLp.ofLp (U v)).2) := fun v =>
      hUs (WithLp.ofLp v).1 (WithLp.ofLp v).2
    have hjL : ∀ a, j (JX a.1, JX' a.2) = L (j a) := fun a => by
      show WithLp.toLp 2 (j₁ (JX a.1), j₂ (JX' a.2)) = _
      rw [hj, hj']
      rfl
    have hUX : ∀ a, UX (JX a.1, JX' a.2) = (JX'' (UX a).1, JX₂ (UX a).2) := fun a => by
      refine hD.injective ?_
      rw [hU, hjL, hUL, ← hU]
      show _ = WithLp.toLp 2 (j₁ (JX'' (UX a).1), j₂ (JX₂ (UX a).2))
      rw [hj'', hj₂]
      rfl
    have h0 : ∀ a, pairOp A₁ (A₂ + s • C₂) (JX a.1, JX' a.2) =
        L (pairOp A₁ (A₂ + s • C₂) a) := fun a => by
      show WithLp.toLp 2 (A₁ (JX a.1), (A₂ + s • C₂) (JX' a.2)) = _
      rw [hA, hA']
      rfl
    have h1 : ∀ a, cU (pairOp B A₂) (JX a.1, JX' a.2) = L (cU (pairOp B A₂) a) := fun a => by
      show adjoint _ (pairOp B A₂ (UX (JX a.1, JX' a.2))) = L (adjoint _ (pairOp B A₂ (UX a)))
      rw [hadj, hadj, hUX]
      refine U.injective ?_
      rw [U.apply_symm_apply, hUL, U.apply_symm_apply]
      show WithLp.toLp 2 (B (JX'' (UX a).1), A₂ (JX₂ (UX a).2)) = _
      rw [hB, hA₂]
      rfl
    refine SpectralFlow.GapResolvent.even_segmentFlow_of_forall_exists convex_univ hG one_pos
      (fun p hp => (hcr p hp).gapResolvent 1) trivial trivial fun t _ => ?_
    refine ⟨L, fun a => (JX a.1, JX' a.2), fun v => ?_, hjL, fun a => ?_⟩
    · exact (WithLp.ofLp_injective 2) (Prod.ext (by simp [hL, hJ]) (by simp [hL, hJ']))
    · have hl : lineMap (s, (0 : ℝ)) (s, (1 : ℝ)) t = (s, t) := by
        simp [lineMap_apply_module, ← add_mul]
      have hline : G (s, t) = (1 - t) • pairOp A₁ (A₂ + s • C₂) + t • cU (pairOp B A₂) := by
        rw [hcong]
        simp only [G]
        module
      rw [hl, hline]
      simp only [add_apply, smul_apply, map_add, map_smul, h0, h1]
  have hadd := fun (x y z : ℝ × ℝ) => segmentFlow_add convex_univ hG hcr (x := x) trivial
    (y := y) trivial (z := z) trivial
  have ev₀ : Even (segmentFlow j G (0, 0) (0, 1)) := heven 0 J₁ JX₁ J₂ JX₂ J₁ JX₁ A₁ hJ₁ hJ₂
    hj₁ hj₂ hj₁ hA₁ (by simpa using hA₂) hA₁ (by simp only [zero_smul, add_zero, K]; abel) hUJ
  have ev₁ : Even (segmentFlow j G (1, 0) (1, 1)) := by
    refine heven 1 J₁ JX₁ J₂' JX₂' J₁' JX₁' (A₁ + C₁) hJ₁ hJ₂' hj₁ hj₂' hj₁' hA₁
      (by simpa using hA₂') hA₁' ?_ hUJ'
    rw [one_smul, show pairOp (A₁ + C₁) A₂ = D₀ + pairOp C₁ (0 : X₂ →L[ℝ] 𝓗₂) by
      rw [← pairOp_add, add_zero], hc_add, show cU (pairOp C₁ 0) = pairOp 0 C₂ from hswap,
      show pairOp A₁ (A₂ + C₂) = D₀ + pairOp 0 C₂ by rw [← pairOp_add, add_zero]]
    simp only [K]
    abel
  have hsum := (hadd (0, 0) (0, 1) (1, 1)).trans (hadd (0, 0) (1, 0) (1, 1)).symm
  have h := congrArg Int.negOnePow hsum
  rw [Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_even _ ev₀, Int.negOnePow_even _ ev₁,
    one_mul, mul_one] at h
  rw [e₁, e₂, h]

end SpectralFlow.CompactResolvent

end
