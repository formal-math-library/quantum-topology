/-
The borders that orient the trajectories that `U` counts.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.EndGap
import Canon.Lemmas.MonopoleFloer.SectionDeriv
import Canon.Lemmas.MonopoleFloer.Tower.Index
import Canon.Lemmas.MonopoleFloer.Tower.KernelElements
import Canon.Lemmas.MonopoleFloer.Tower.PathOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.IndexCount
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PositiveBorder

/-!
# The borders of the trajectories that `U` counts

The linearised equation with gauge fixing along the trajectories that a section cuts out between
positive eigenvalues is onto, and its solutions form a plane.

## Main result

* `MonopoleFloer.HasOneZero.exists_isPlaneBorder`: the border.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction spinorSMul contMDiff_direction)
open FurtherProofs FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a) (F : DiracBasis he u q a) {σ : BlownUp Y → ℂ}
  (hl : ∀ b r φ η, IsSmoothField (b, φ) → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η → ∀ z : ℂ,
    σ ⟨b, r, fun y => φ y + spinorSMul (direction he u y) z (η y)⟩ =
      σ ⟨b, r, φ⟩ + z * σ ⟨b, r, η⟩)
  (h0 : ∀ c, IsCriticalPoint he u q c → σ c ≠ 0)

include h

omit [ConnectedSpace Y] in
/-- The multiples of the eigenvectors by numbers of norm one are critical points. -/
private theorem HasOneZero.isCriticalPoint_line (n : ℤ) {w : ℂ} (hw : ‖w‖ = 1) :
    IsCriticalPoint he u q ⟨a, 0, F.line n w⟩ := by
  have h1 := (h.isCriticalPoint_vector F n).1.gauge h.contMDiff_field h.field_ne_zero h.isTame
    (const_mem_gaugeGroup hw)
  convert h1 using 1
  exact BlownUp.ext (funext fun y => funext fun k => by
    simp [BlownUp.gauge, gaugeField, FrameHodge.frameDeriv_constant]) rfl rfl

include h0

/-- The kernel and the cokernel of the linearised equation with gauge fixing. -/
private theorem HasOneZero.exists_kernel_cokernel {n : ℤ} (hn : 0 ≤ n) :
    let P := pathOperator he u q (F.path (F.cut σ n)) fun _ => 0
    (IsLinearMap ℝ fun v : slowPaths Y 0 => P v) ∧
      ∃ (k m : ℕ) (v : Fin k → slowPaths Y 0) (z : Fin m → slowPaths Y 0), (k : ℤ) - m = 2 ∧
        LinearIndependent ℝ v ∧ (∀ j, P (v j) = 0) ∧
        (∀ x : slowPaths Y 0, P x = 0 → x ∈ Submodule.span ℝ (range v)) ∧
        ∀ y : slowPaths Y 0, ∃! c : Fin m → ℝ, ∃ x : slowPaths Y 0,
          P x = (y - ∑ j, c j • z j : slowPaths Y 0) := by
  borelize Y
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have hd := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hd
  let D : SliceDatum :=
    ⟨Y, e.toFun, e.isFrame, u, hu, hu0, q, h.isTame, univ, fun _ _ _ _ => trivial⟩
  have h1 := h.support_cut F h0 n
  have h2 : (F.cut σ n).support.Nonempty := by simp [h1]
  have h3 : (F.cut σ n).support.max' h2 = n + 1 := by simp [h1]
  have h4 : (F.cut σ n).support.min' h2 = n := by simp [h1]
  obtain ⟨γ, hγ, hγ₀, hγ₁, K, ⟨K', hK⟩, hKγ⟩ := h.exists_extended_path (hT := hT) F h2
  rw [h3] at hγ₀
  rw [h4] at hγ₁
  have hw {k : ℤ} (hk : k ∈ (F.cut σ n).support) : ‖‖F.cut σ n k‖⁻¹ • F.cut σ n k‖ = 1 :=
    norm_smul_inv_norm (𝕜 := ℝ) (Finsupp.mem_support_iff.1 hk)
  have hw₀ := hw (k := n + 1) (by simp [h1])
  have hw₁ := hw (k := n) (by simp [h1])
  have hc₀ := h.isNondegenerate (h.isCriticalPoint_line F (n + 1) hw₀)
  have hc₁ := h.isNondegenerate (h.isCriticalPoint_line F n hw₁)
  obtain ⟨Q₀, hQ₀, hQ₀', -⟩ := exists_reducibleTerm hu hu0 hd h.isTame hT hc₀
  obtain ⟨Q₁, hQ₁, hQ₁', -⟩ := exists_reducibleTerm hu hu0 hd h.isTame hT hc₁
  obtain ⟨B, B₀, B₁, hB, hB₀, hB₁, hK₀, hK₁, hK₁'⟩ := hK.exists_isOrderZero
  have hKQ {b : EReal} {φ : Y → ℍ[ℝ]} (hφ : γ b = ⟨a, 0, φ⟩)
      {Q : Module.End ℝ (FrameFields e.isFrame SpinorPair)}
      (hQ : ∀ (w : Extended Y) (v : FrameFields e.isFrame SpinorPair), extendedSection w = ⇑v →
        extendedSection (extendedHessian e.isFrame u q ⟨a, 0, φ⟩ w) = ⇑(Q v - freeOperator hd v)) :
      K b = Q := LinearMap.ext fun v => by
    have h5 := hKγ b v
    rw [hφ] at h5
    exact sub_left_inj.1 (DFunLike.coe_injective (h5.symm.trans (Eq.trans
      (by simp [deformedHessian]) (hQ _ v (extendedSection.apply_symm_apply _)))))
  have hB' : IsGappedTerm hT 0 B₀ (fun t : ℝ => K t) B :=
    ⟨hB, hB₀, B₁, K ⊤, K' ⊤, hB₁, hK₁, fun v => ext_inner_left ℝ fun x => by
      rw [ContinuousLinearMap.adjoint_inner_right, hK₁'], fun τ x y =>
        eq_zero_of_isWeakEigenvector hu hu0 h.isTame hc₁ (fun v => hγ₁ ▸ hKγ ⊤ v) fun v w => by
          rw [← Completion.inner_coe, ← hK₁, hK₁', Completion.inner_coe]⟩
  obtain ⟨η₁, hη₁, h5⟩ := SliceDatum.exists_realises (D := D) hT B₀
  obtain ⟨η₂, hη₂, h6⟩ := HasOneZero.isFredholm_evolution (D := D) h F hn hw₀ hw₁ hQ₀ hQ₁
    (fun v => hQ₀' _ v (extendedSection.apply_symm_apply _))
    (fun v => hQ₁' _ v (extendedSection.apply_symm_apply _)) hB₀ hB₁ (hKQ hγ₀ hQ₀' ▸ hK₀)
      (hKQ hγ₁ hQ₁' ▸ hK₁)
  have hη := lt_min hη₁ hη₂
  have hφ := hasRates_weightExponent (min η₁ η₂) 0
  obtain ⟨hL, hi⟩ := h6 _ hη (min_le_right _ _) hφ
  have hKt (t : ℝ) (v : FrameFields e.isFrame SpinorPair) := hγ t ▸ hKγ t v
  have hlin := isLinearMap_pathOperator (δ := 0) hu hu0 hKt
  obtain ⟨k, m, v, z, hk, hv⟩ := (h5 0 _ B hB' _ hη (min_le_left _ _) hφ _ hlin
    (pathOperator_eq_iff hu hu0 hKt)).exists_kernel_cokernel hL
  exact ⟨hlin, k, m, v, z, hk.trans hi, hv⟩

include hl

/-- **The border that orients a trajectory between positive eigenvalues** by the section. -/
theorem HasOneZero.exists_isPlaneBorder {p : Y}
    (hσ : IsBasepointSection e (direction he u) p σ) {n : ℤ}
    (hn : 0 ≤ n) : ∃ b, IsPlaneBorder he u q σ (F.path (F.cut σ n)) b ∧ b.m = 0 := by
  obtain ⟨hlin, k, m, v, z, hkm, hv, hv0, hker, hcoker⟩ := h.exists_kernel_cokernel F h0 hn
  set γ := F.path (F.cut σ n)
  set P := pathOperator he u q γ fun _ => 0
  -- the derivative of the section
  have hγ : IsSmoothField ((γ 0).form, (γ 0).spinor) := ⟨h.contMDiff,
    ((_ : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      ((F.isSmoothFunctionFamily_flow h _).contMDiff 0)⟩
  have hsm (x : slowPaths Y 0) : IsSmoothField ((x : ExtendedPath Y) 0).2 :=
    isSmoothField_slice x.2.2.1 0
  let f (x : slowPaths Y 0) : ℂ :=
    sectionDeriv σ γ fun t => toTangent e (γ t) ((x : ExtendedPath Y) t).2
  have hf (r s : ℝ) (x y : slowPaths Y 0) : f (r • x + s • y) = r • f x + s • f y := by
    have h1 : toTangent e (γ 0) ((r • x + s • y : slowPaths Y 0).1 0).2 =
        r • toTangent e (γ 0) (x.1 0).2 + s • toTangent e (γ 0) (y.1 0).2 := by
      have h2 (x : slowPaths Y 0) : Integrable (fun z => ⟪(γ 0).spinor z, (x.1 0).2.2 z⟫)
          (frameVolume e) :=
        integrable_frameVolume he (hγ.2.continuous.inner (hsm x).2.continuous)
      have h3 : ∫ z, ⟪(γ 0).spinor z, (r • x + s • y : slowPaths Y 0).1 0 |>.2.2 z⟫ ∂frameVolume e =
          r * ∫ z, ⟪(γ 0).spinor z, (x.1 0).2.2 z⟫ ∂frameVolume e +
            s * ∫ z, ⟪(γ 0).spinor z, (y.1 0).2.2 z⟫ ∂frameVolume e := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((h2 x).const_mul r) ((h2 y).const_mul s)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp [inner_add_right, real_inner_smul_right]
      refine Prod.ext rfl (Prod.ext h3 (funext fun z => ?_))
      simp only [toTangent, h3]
      simp
      module
    have h2 (x : slowPaths Y 0) : IsSmoothField ((toTangent e (γ 0) (x.1 0).2).1,
        (toTangent e (γ 0) (x.1 0).2).2.2) := ⟨(hsm x).1, (hsm x).2.sub
      (((_ : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hγ.2)⟩
    exact (congrArg (fun v => deriv (fun s : ℝ => σ ((γ 0).move s v)) 0) h1).trans
      (hσ.deriv_move_add_smul he u hγ (h2 x) (h2 y) r s)
  let ℓ : slowPaths Y 0 →ₗ[ℝ] ℂ :=
    { toFun := f
      map_add' x y := by simpa using hf 1 1 x y
      map_smul' c x := by simpa using hf c 0 x x }
  have hℓ (x : slowPaths Y 0) (hx : P x = 0) (hx0 : ℓ x = 0) : x = 0 :=
    Subtype.ext (h.eq_zero_of_pathOperator_eq_zero F hl h0 hσ x.2 hx hx0)
  -- the dimensions
  have hinj : Function.Injective (ℓ ∘ₗ Fintype.linearCombination ℝ v) :=
    (injective_iff_map_eq_zero _).2 fun c hc => by
      have h1 : P (Fintype.linearCombination ℝ v c) = 0 := by
        refine (map_sum (hlin.mk' _) _ _).trans (Finset.sum_eq_zero fun j _ => ?_)
        rw [map_smul, IsLinearMap.mk'_apply, hv0, smul_zero]
      exact hv.fintypeLinearCombination_injective ((hℓ _ h1 hc).trans (map_zero _).symm)
  have hk : k ≤ 2 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  obtain rfl : m = 0 := by omega
  obtain rfl : k = 2 := by omega
  have hon (y) (hy : y ∈ slowPaths Y 0) : ∃ x ∈ slowPaths Y 0, P x = y := by
    obtain ⟨c, ⟨x, hx⟩, -⟩ := hcoker ⟨y, hy⟩
    exact ⟨x, x.2, by simpa using hx⟩
  -- the order of the basis
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin 2), 0 < (conj (ℓ (v (τ 0))) * ℓ (v (τ 1))).im := by
    have h1 (x y : ℝ) (hxy : x • ℓ (v 0) + y • ℓ (v 1) = 0) : x = 0 ∧ y = 0 := by
      have h2 := hinj (a₁ := ![x, y]) (a₂ := 0) (by
        rw [map_zero]
        simpa [Fintype.linearCombination_apply] using hxy)
      exact ⟨congrFun h2 0, congrFun h2 1⟩
    rcases lt_trichotomy 0 (conj (ℓ (v 0)) * ℓ (v 1)).im with h2 | h2 | h2
    · exact ⟨1, h2⟩
    · rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h2
      have h3 := h1 (ℓ (v 1)).re (-(ℓ (v 0)).re)
        (Complex.ext (by simp; ring) (by simp; linear_combination h2))
      have h4 := h1 (ℓ (v 1)).im (-(ℓ (v 0)).im)
        (Complex.ext (by simp; linear_combination -h2) (by simp; ring))
      have h5 : ℓ (v 0) = 0 := Complex.ext (neg_eq_zero.1 h3.2) (neg_eq_zero.1 h4.2)
      exact absurd (h1 1 0 (by simp [h5])).1 one_ne_zero
    · refine ⟨Equiv.swap 0 1, ?_⟩
      simp at h2 ⊢
      linarith
  have hmul (c : ℝ) (l) (hl : l ∈ evalForms Y) : c • l ∈ evalForms Y := by
    obtain ⟨p, a, w, z, rfl⟩ := hl
    refine ⟨p, c * a, c • w, c • z, funext fun x => ?_⟩
    simp [mul_add, Finset.mul_sum, mul_assoc, real_inner_smul_left]
  have hspan : Submodule.span ℝ (range v) ≤ LinearMap.ker (hlin.mk' _) :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hv0 j)
  obtain ⟨b, hb, hm, hpos⟩ := exists_isFraming_isPositiveOn (Q₀ := evalForms Y) hlin hon
    (fun l hl => ⟨fun x y => (isLinearMap_of_mem_evalForms hl).map_add x y,
      fun c x => (isLinearMap_of_mem_evalForms hl).map_smul c x⟩) hmul
    (fun x _ => eq_zero_of_evalForms) (hv.comp τ τ.injective) fun x => by
      rw [τ.surjective.range_comp]
      exact ⟨hker x, fun hx => hspan hx⟩
  exact ⟨b, ⟨hb, hpos.choose, fun j => v (τ j), fun j => ⟨(v (τ j)).2, hv0 _⟩, hpos.choose_spec,
    hτ⟩, hm⟩

end MonopoleFloer
