/-
The spectral flow of operators with gauge fixing reduces to the slice.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Stabilization

/-!
# Reduction of gauge fixed operators to a slice

A Hilbert space contains a slice `𝓗₁` and directions `Γ₀ w` orthogonal to it, and the domain of
`T₀` contains a copy `F` of the parameters `w`, with `T₀` pairing the exact directions only with
that copy.  For a perturbation `T₀ + K` with orbit directions `S w + Γ₀ w` of the same kind, the
path `T₀ + Z K Z`, with `Z` the maps equal to the identity on the slice and to `r` on its
complement, consists of injective operators at its end, so the flow of `T₀ + K` is that of its
compression to the slice.

## Main definitions and results

* `SpectralFlow.CompactResolvent.GaugeBlocks`: the hypotheses on `T₀`.
* `SpectralFlow.CompactResolvent.GaugeBlocks.injective_blend`: the operators at the end of the
  path are injective.
* `SpectralFlow.CompactResolvent.GaugeBlocks.segmentFlow_eq_compression`: the flows agree.
-/

open Module Filter Topology Set AffineMap ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.CompactResolvent

/-- The map `r + (1 - r) P`. -/
def blend {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (r : ℝ) (P : Z →L[ℝ] Z) :
    Z →L[ℝ] Z :=
  r • ContinuousLinearMap.id ℝ Z + (1 - r) • P

theorem blend_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (r : ℝ) (P : Z →L[ℝ] Z)
    (a : Z) : blend r P a = r • a + (1 - r) • P a := rfl

theorem blend_one {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (P : Z →L[ℝ] Z) :
    blend 1 P = ContinuousLinearMap.id ℝ Z := by
  simp [blend]

theorem blend_zero {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (P : Z →L[ℝ] Z) :
    blend 0 P = P := by
  simp [blend]

/-- The blend by a projection is inverted by the blend with the inverse parameter. -/
theorem blend_blend_inv {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {r : ℝ} (hr : r ≠ 0)
    {P : Z →L[ℝ] Z} (hP : ∀ a, P (P a) = P a) (a : Z) : blend r P (blend r⁻¹ P a) = a := by
  simp only [blend_apply, map_add, map_smul, hP]
  match_scalars <;> field_simp
  ring

variable {X X₁ 𝓗 𝓗₁ W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup 𝓗₁] [InnerProductSpace ℝ 𝓗₁] [CompleteSpace 𝓗₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The blocks of an operator with gauge fixing with respect to a slice. -/
structure GaugeBlocks (j : X →L[ℝ] 𝓗) (j₁ : X₁ →L[ℝ] 𝓗₁) (ι : 𝓗₁ →ₗᵢ[ℝ] 𝓗) (ιX : X₁ →L[ℝ] X)
    (π : X →L[ℝ] X₁) (F : W →L[ℝ] X) (q : X →L[ℝ] W) (T₀ : X →L[ℝ] 𝓗) (Γ₀ : W →L[ℝ] 𝓗) :
    Prop where
  compactResolvent : CompactResolvent j T₀
  compactResolvent_compression :
    CompactResolvent j₁ (adjoint ι.toContinuousLinearMap ∘L T₀ ∘L ιX)
  incl : ∀ σ, j (ιX σ) = ι (j₁ σ)
  proj : ∀ a, adjoint ι.toContinuousLinearMap (j a) = j₁ (π a)
  q_copy : ∀ w, q (F w) = w
  q_proj : ∀ a, F (q (ιX (π a))) = ιX (π (F (q a)))
  adjoint_exact : ∀ w, adjoint ι.toContinuousLinearMap (Γ₀ w) = 0
  gauge : ∀ a w, ⟪T₀ a, Γ₀ w⟫ = ⟪T₀ (F (q a)), Γ₀ w⟫
  const : ∀ w, T₀ (ιX (π (F w))) = 0
  nonneg : ∀ w, 0 ≤ ⟪T₀ (F w), Γ₀ w⟫
  exact_eq_zero : ∀ w, ⟪T₀ (F w), Γ₀ w⟫ = 0 → Γ₀ w = 0
  eq_zero : ∀ w, Γ₀ w = 0 → π (F w) = 0 → w = 0
  exists_exact : ∀ b, π b = 0 → q b = 0 → ∃ v, j b = Γ₀ v

namespace GaugeBlocks

variable {j : X →L[ℝ] 𝓗} {j₁ : X₁ →L[ℝ] 𝓗₁} {ι : 𝓗₁ →ₗᵢ[ℝ] 𝓗} {ιX : X₁ →L[ℝ] X}
  {π : X →L[ℝ] X₁} {F : W →L[ℝ] X} {q : X →L[ℝ] W} {T₀ : X →L[ℝ] 𝓗} {Γ₀ : W →L[ℝ] 𝓗}

theorem proj_apply_incl (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) (σ : X₁) : π (ιX σ) = σ :=
  proj_comp_incl ι ιX π h.compactResolvent_compression.injective h.incl h.proj σ

theorem incl_adjoint (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) (a : X) :
    ι (adjoint ι.toContinuousLinearMap (j a)) = j (ιX (π a)) := by
  rw [h.proj, h.incl]

theorem incl_proj_idem (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) (a : X) :
    (ιX ∘L π) ((ιX ∘L π) a) = (ιX ∘L π) a := by
  simp [h.proj_apply_incl]

theorem apply_copy_incl (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) (σ : X₁) :
    T₀ (F (q (ιX σ))) = 0 := by
  have h1 := h.q_proj (ιX σ)
  rw [h.proj_apply_incl] at h1
  rw [h1, h.const]

theorem inner_incl_exact (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) (σ : X₁) (w : W) :
    ⟪T₀ (ιX σ), Γ₀ w⟫ = 0 := by
  rw [h.gauge, h.apply_copy_incl, inner_zero_left]

theorem inner_incl (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) (w : 𝓗₁) (v : W) :
    ⟪ι w, Γ₀ v⟫ = 0 := by
  rw [← LinearIsometry.coe_toContinuousLinearMap, ← adjoint_inner_right, h.adjoint_exact,
    inner_zero_right]

theorem q_proj_eq_zero (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) {b : X} (hb : q b = 0) :
    q (ιX (π b)) = 0 := by
  have h1 := congrArg q (h.q_proj b)
  rw [h.q_copy, hb, map_zero F, map_zero π, map_zero ιX, map_zero q] at h1
  exact h1

theorem proj_copy_eq_zero (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) {b : X} (hb : π b = 0) :
    π (F (q b)) = 0 := by
  have h1 := congrArg π (h.q_proj b)
  rw [hb, map_zero ιX, map_zero q, map_zero F, map_zero π, h.proj_apply_incl] at h1
  exact h1.symm

theorem adjoint_apply_complement (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) {b : X} (hb : π b = 0)
    (hq : q b = 0) : adjoint ι.toContinuousLinearMap (T₀ b) = 0 := by
  obtain ⟨v, hv⟩ := h.exists_exact b hb hq
  refine h.compactResolvent_compression.eq_zero_of_forall_inner_incl fun σ => ?_
  rw [adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap, ← h.incl,
    h.compactResolvent.symm, hv, real_inner_comm]
  exact h.inner_incl_exact σ v

theorem copy_eq_zero_of_apply_eq (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) {σ : X₁} {b : X}
    {w : 𝓗₁} (hb : π b = 0) (he : T₀ (ιX σ + b) = ι w) : q b = 0 := by
  have h1 := congrArg (fun y => ⟪y, Γ₀ (q b)⟫) he
  simp only [map_add, inner_add_left, h.inner_incl_exact, zero_add, h.inner_incl] at h1
  rw [h.gauge] at h1
  exact h.eq_zero _ (h.exact_eq_zero _ h1) (h.proj_copy_eq_zero hb)

/-- The Schur complement is the compression. -/
theorem eq_compression (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) (σ : X₁) (b : X) (w : 𝓗₁)
    (hb : π b = 0) (he : T₀ (ιX σ + b) = ι w) :
    w = (adjoint ι.toContinuousLinearMap ∘L T₀ ∘L ιX) σ := by
  rw [← adjoint_isometry_apply ι w, ← he, map_add T₀, map_add,
    h.adjoint_apply_complement hb (h.copy_eq_zero_of_apply_eq hb he), add_zero]
  rfl

/-- The complementary block has no kernel. -/
theorem complement_eq_zero (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) (b : X) (w : 𝓗₁)
    (hb : π b = 0) (he : T₀ b = ι w) : b = 0 := by
  have he' : T₀ (ιX 0 + b) = ι w := by rwa [map_zero ιX, zero_add]
  have hw : w = 0 := (h.eq_compression 0 b w hb he').trans (map_zero _)
  obtain ⟨v, hv⟩ := h.exists_exact b hb (h.copy_eq_zero_of_apply_eq hb he')
  have h1 : ⟪T₀ (F v), Γ₀ v⟫ = 0 := by
    rw [← hv, h.compactResolvent.symm, he, hw, map_zero, inner_zero_right]
  refine h.compactResolvent.injective ?_
  rw [hv, h.exact_eq_zero _ h1, map_zero]

/-- The vectors without copy pair through the slice. -/
theorem inner_of_q_eq_zero (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) {a b : X} (ha : q a = 0)
    (hb : q b = 0) : ⟪T₀ a, j b⟫ = ⟪T₀ (ιX (π a)), j (ιX (π b))⟫ := by
  have hc : ∀ c, q c = 0 → π (c - ιX (π c)) = 0 ∧ q (c - ιX (π c)) = 0 := fun c hc =>
    ⟨by rw [map_sub, h.proj_apply_incl, sub_self], by
      rw [map_sub, hc, h.q_proj_eq_zero hc, sub_zero]⟩
  obtain ⟨v, hv⟩ := h.exists_exact _ (hc b hb).1 (hc b hb).2
  have h1 : ⟪T₀ a, j (b - ιX (π b))⟫ = 0 := by
    rw [hv, h.gauge, ha, map_zero, map_zero, inner_zero_left]
  have h2 : ⟪T₀ (a - ιX (π a)), j (ιX (π b))⟫ = 0 := by
    rw [h.incl, ← LinearIsometry.coe_toContinuousLinearMap, ← adjoint_inner_left,
      h.adjoint_apply_complement (hc a ha).1 (hc a ha).2, inner_zero_left]
  simp only [map_sub, inner_sub_left, inner_sub_right] at h1 h2
  linarith

/-- **The operators at the end of the path are injective.** -/
theorem injective_blend (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) {K : X →L[ℝ] 𝓗}
    (hsymm : ∀ a b, ⟪(T₀ + K) a, j b⟫ = ⟪j a, (T₀ + K) b⟫)
    (hinj : Function.Injective (adjoint ι.toContinuousLinearMap ∘L (T₀ + K) ∘L ιX))
    {S : W →L[ℝ] 𝓗} (hS : ∀ w, ι (adjoint ι.toContinuousLinearMap (S w)) = S w)
    (hspinor : ∀ u w, ⟪T₀ (F u), S w⟫ = 0)
    (hgauge : ∀ a w, ⟪(T₀ + K) a, S w + Γ₀ w⟫ = ⟪(T₀ + K) (F (q a)), S w + Γ₀ w⟫)
    (hpos : ∀ w, w ≠ 0 → 0 < ⟪(T₀ + K) (F w), S w + Γ₀ w⟫)
    (hker : ∀ a, q a = 0 → (∀ b, q b = 0 → ⟪(T₀ + K) a, j b⟫ = 0) →
      ∃ v, j a = S v + Γ₀ v)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Function.Injective (T₀ + blend r (ι.toContinuousLinearMap ∘L adjoint ι.toContinuousLinearMap)
      ∘L K ∘L blend r (ιX ∘L π)) := by
  set P : 𝓗 →L[ℝ] 𝓗 := ι.toContinuousLinearMap ∘L adjoint ι.toContinuousLinearMap with hP
  have hPapply : ∀ y, P y = ι (adjoint ι.toContinuousLinearMap y) := fun y => rfl
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp only [blend_zero, _root_.add_apply, ContinuousLinearMap.comp_apply, hPapply] at ha
    have hb : π (a - ιX (π a)) = 0 := by rw [map_sub, h.proj_apply_incl, sub_self]
    have he : T₀ (ιX (π a) + (a - ιX (π a))) =
        ι (-adjoint ι.toContinuousLinearMap (K (ιX (π a)))) := by
      rw [add_sub_cancel, map_neg]
      exact eq_neg_of_add_eq_zero_left ha
    have h1 := h.eq_compression _ _ _ hb he
    have hσ : π a = 0 := (injective_iff_map_eq_zero _).1 hinj _ (by
      simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, map_add] at h1 ⊢
      rw [← h1, neg_add_cancel])
    refine h.complement_eq_zero a 0 hσ ?_
    simpa [hσ] using ha
  set ZX := blend r (ιX ∘L π) with hZX
  set Z := blend r P with hZ
  set a' := ZX a with ha'
  have hT : ∀ c, K c = (T₀ + K) c - T₀ c := fun c => by simp
  have hZsymm : ∀ y z, ⟪Z y, z⟫ = ⟪y, Z z⟫ := fun y z => by
    simp only [hZ, blend_apply, hPapply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [← LinearIsometry.coe_toContinuousLinearMap, ← adjoint_inner_right, adjoint_inner_left]
  have hZj : ∀ c, Z (j c) = j (ZX c) := fun c => by
    simp [hZ, hZX, blend_apply, hPapply, h.incl_adjoint]
  have heq : ∀ z, ⟪T₀ a, z⟫ + ⟪(T₀ + K) a', Z z⟫ - ⟪T₀ a', Z z⟫ = 0 := fun z => by
    have h1 := congrArg (fun y => ⟪y, z⟫) ha
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ← ha', inner_add_left,
      inner_zero_left, hZsymm] at h1
    rw [hT a', inner_sub_left] at h1
    linarith
  have hπa' : π a' = π a := by
    simp [ha', hZX, blend_apply, h.proj_apply_incl, ← add_smul]
  have hqa' : q a' = r • q a + (1 - r) • q (ιX (π a)) := by
    simp [ha', hZX, blend_apply]
  have hcopy : T₀ (F (q a')) = r • T₀ (F (q a)) := by
    simp [hqa', h.apply_copy_incl]
  -- the copy of the parameters
  have hq : q a' = 0 := by
    by_contra hne
    set w := q a'
    have hzw : Z (S w + r⁻¹ • Γ₀ w) = S w + Γ₀ w := by
      simp only [hZ, blend_apply, map_add, map_smul, hPapply, hS, h.adjoint_exact, map_zero,
        smul_zero, add_zero]
      rw [smul_smul r⁻¹, inv_mul_cancel₀ hr0.ne']
      module
    have h1 := heq (S w + r⁻¹ • Γ₀ w)
    have hsp : ⟪T₀ a, S w⟫ = ⟪T₀ a', S w⟫ := by
      set b := a - ιX (π a)
      have hb : π b = 0 := by rw [map_sub, h.proj_apply_incl, sub_self]
      have hbb : π (b - F (q b)) = 0 ∧ q (b - F (q b)) = 0 :=
        ⟨by rw [map_sub, hb, h.proj_copy_eq_zero hb, sub_zero], by
          rw [map_sub, h.q_copy, sub_self]⟩
      have h2 : ⟪T₀ b, S w⟫ = 0 := by
        have h3 : ⟪T₀ (b - F (q b)), S w⟫ = 0 := by
          rw [← hS, ← LinearIsometry.coe_toContinuousLinearMap, ← adjoint_inner_left,
            h.adjoint_apply_complement hbb.1 hbb.2, inner_zero_left]
        rwa [map_sub, inner_sub_left, hspinor, sub_zero] at h3
      have h4 : a' = a - (1 - r) • b := by
        simp only [ha', hZX, blend_apply, ContinuousLinearMap.comp_apply, b]
        module
      rw [h4, map_sub, map_smul, inner_sub_left, real_inner_smul_left, h2, mul_zero, sub_zero]
    have he : ⟪T₀ a, Γ₀ w⟫ = r⁻¹ * ⟪T₀ (F w), Γ₀ w⟫ := by
      rw [hcopy, real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul, h.gauge]
    rw [hzw, hgauge] at h1
    simp only [inner_add_right, real_inner_smul_right, hsp, he, h.gauge a'] at h1
    have hm : 0 ≤ (r⁻¹ * r⁻¹ - 1) * ⟪T₀ (F w), Γ₀ w⟫ := mul_nonneg
      (sub_nonneg.2 (one_le_mul_of_one_le_of_one_le (one_le_inv₀ hr0 |>.2 hr.2)
        (one_le_inv₀ hr0 |>.2 hr.2))) (h.nonneg w)
    have hp := hpos w hne
    rw [inner_add_right] at hp
    linarith
  have hqa : q a = 0 := by
    have h0 : q (ιX (π a)) = 0 := hπa' ▸ h.q_proj_eq_zero hq
    rw [hq, h0, smul_zero, add_zero] at hqa'
    exact (smul_eq_zero.1 hqa'.symm).resolve_left hr0.ne'
  -- the pairs
  have hidem := h.incl_proj_idem
  have hpairs : ∀ b, q b = 0 → ⟪(T₀ + K) a', j b⟫ = 0 := fun b' hb' => by
    set b := blend r⁻¹ (ιX ∘L π) b'
    have hZb : ZX b = b' := blend_blend_inv hr0.ne' hidem b'
    have hb : q b = 0 := by
      simp [b, blend_apply, hb', h.q_proj_eq_zero hb']
    have hπb : π b = π b' := by
      simp [b, blend_apply, h.proj_apply_incl, ← add_smul]
    have h1 := heq (j b)
    rw [hZj, hZb, h.inner_of_q_eq_zero hqa hb, h.inner_of_q_eq_zero hq hb', hπa', hπb] at h1
    linarith
  obtain ⟨v, hv⟩ := hker a' hq hpairs
  -- the orbit directions
  have hv0 : v = 0 := by
    by_contra hne
    set b := blend r⁻¹ (ιX ∘L π) (F v)
    have hTb : T₀ b = r⁻¹ • T₀ (F v) := by
      simp [b, blend_apply, h.const]
    have hja : j a = S v + r⁻¹ • Γ₀ v := by
      have hPP : ∀ y, P (P y) = P y := fun y => by simp [hPapply, adjoint_isometry_apply]
      have h2 : blend r⁻¹ P (Z (j a)) = j a := by
        have := blend_blend_inv (inv_ne_zero hr0.ne') hPP (j a)
        rwa [inv_inv] at this
      rw [← h2, hZj, ← ha', hv, blend_apply, map_add, hPapply, hPapply, hS, h.adjoint_exact,
        map_zero, add_zero]
      module
    have h1 := heq (j b)
    rw [hZj, show ZX b = F v from blend_blend_inv hr0.ne' hidem _, h.compactResolvent.symm, hTb,
      hja, h.compactResolvent.symm, hsymm, hv] at h1
    have hs0 : ⟪S v, T₀ (F v)⟫ = 0 := by rw [real_inner_comm, hspinor]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hs0,
      real_inner_comm (T₀ (F v)) (Γ₀ v)] at h1
    have hm : 0 ≤ (r⁻¹ * r⁻¹ - 1) * ⟪T₀ (F v), Γ₀ v⟫ := mul_nonneg
      (sub_nonneg.2 (one_le_mul_of_one_le_of_one_le (one_le_inv₀ hr0 |>.2 hr.2)
        (one_le_inv₀ hr0 |>.2 hr.2))) (h.nonneg v)
    have hp := hpos v hne
    rw [real_inner_comm, inner_add_left] at hp
    linarith
  have ha0 : a' = 0 := h.compactResolvent.injective (by rw [hv, hv0]; simp)
  have h2 : blend r⁻¹ (ιX ∘L π) a' = a := by
    have := blend_blend_inv (inv_ne_zero hr0.ne') hidem a
    rwa [inv_inv] at this
  rw [← h2, ha0, map_zero]

variable [CompleteSpace X] [CompleteSpace X₁]

/-- **The flow of the gauge fixed operators is that of their compressions to the slice.** -/
theorem segmentFlow_eq_compression (h : GaugeBlocks j j₁ ι ιX π F q T₀ Γ₀) {C : Set Y}
    (hC : Convex ℝ C) {K : Y → X →L[ℝ] 𝓗} (hK : ContinuousOn K C)
    (hKc : ∀ p ∈ C, IsCompactOperator (K p))
    (hKs : ∀ p ∈ C, ∀ a b, ⟪K p a, j b⟫ = ⟪j a, K p b⟫) {x y : Y} (hx : x ∈ C) (hy : y ∈ C)
    (hKx : K x = 0)
    (hinj : Function.Injective (adjoint ι.toContinuousLinearMap ∘L (T₀ + K y) ∘L ιX))
    {S : W →L[ℝ] 𝓗} (hS : ∀ w, ι (adjoint ι.toContinuousLinearMap (S w)) = S w)
    (hspinor : ∀ u w, ⟪T₀ (F u), S w⟫ = 0)
    (hgauge : ∀ a w, ⟪(T₀ + K y) a, S w + Γ₀ w⟫ = ⟪(T₀ + K y) (F (q a)), S w + Γ₀ w⟫)
    (hpos : ∀ w, w ≠ 0 → 0 < ⟪(T₀ + K y) (F w), S w + Γ₀ w⟫)
    (hker : ∀ a, q a = 0 → (∀ b, q b = 0 → ⟪(T₀ + K y) a, j b⟫ = 0) →
      ∃ v, j a = S v + Γ₀ v) :
    segmentFlow j (fun p => T₀ + K p) x y =
      segmentFlow j₁ (fun p => adjoint ι.toContinuousLinearMap ∘L (T₀ + K p) ∘L ιX) x y := by
  set P : 𝓗 →L[ℝ] 𝓗 := ι.toContinuousLinearMap ∘L adjoint ι.toContinuousLinearMap with hP
  set G : ℝ × Y → X →L[ℝ] 𝓗 := fun z => T₀ + blend z.1 P ∘L K z.2 ∘L blend z.1 (ιX ∘L π) with hG
  have hblend : ContinuousOn (fun z : ℝ × Y => blend z.1 P) (Icc 0 1 ×ˢ C) :=
    ((continuous_fst.smul continuous_const).add
      ((continuous_const.sub continuous_fst).smul continuous_const)).continuousOn
  have hblendX : ContinuousOn (fun z : ℝ × Y => blend z.1 (ιX ∘L π)) (Icc 0 1 ×ˢ C) :=
    ((continuous_fst.smul continuous_const).add
      ((continuous_const.sub continuous_fst).smul continuous_const)).continuousOn
  have hcont : ContinuousOn G (Icc 0 1 ×ˢ C) :=
    continuousOn_const.add (hblend.clm_comp
      ((hK.comp continuousOn_snd fun z hz => hz.2).clm_comp hblendX))
  have hGcr : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ C, CompactResolvent j (G z) := fun z hz => by
    refine h.compactResolvent.add (((hKc _ hz.2).comp_clm (blend z.1 (ιX ∘L π))).clm_comp (blend z.1 P)) fun a b => ?_
    have hZ : ∀ u v, ⟪blend z.1 P u, v⟫ = ⟪u, blend z.1 P v⟫ := fun u v => by
      simp only [blend_apply, hP, ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      rw [← adjoint_inner_right, adjoint_inner_left]
    have hZj : ∀ c, blend z.1 P (j c) = j (blend z.1 (ιX ∘L π) c) := fun c => by
      simp [blend_apply, hP, h.incl_adjoint]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hZ, hZj, hKs _ hz.2, ← hZj, hZ]
  have hinjy : ∀ θ ∈ Icc (0 : ℝ) 1, Function.Injective (G (θ, y)) := fun θ hθ =>
    h.injective_blend (fun a b => by
      simp only [_root_.add_apply, inner_add_left, inner_add_right, h.compactResolvent.symm,
        hKs y hy]) hinj hS hspinor hgauge hpos hker hθ
  have hhom := segmentFlow_eq_of_homotopy hC hcont hGcr hx hy fun z hz θ hθ => by
    rcases hz with rfl | hz
    · simp [hG, hKx]
    · rw [Set.mem_singleton_iff] at hz
      subst z
      rw [eigenCount_singleton_zero h.compactResolvent.injective (hinjy θ hθ),
        eigenCount_singleton_zero h.compactResolvent.injective (hinjy 0 ⟨le_rfl, zero_le_one⟩)]
  have h1 : (fun p => T₀ + K p) = fun p => G (1, p) := funext fun p => by
    simp [hG, blend_one]
  have h0 : (fun p => G (0, p)) = fun p => T₀ + ι.toContinuousLinearMap ∘L
      (adjoint ι.toContinuousLinearMap ∘L K p ∘L ιX) ∘L π := funext fun p => by
    simp only [hG, blend_zero, hP]
    rfl
  rw [h1, ← hhom, h0, segmentFlow_eq_of_triangular ι ιX π h.incl h.proj h.compactResolvent
    h.compactResolvent_compression h.complement_eq_zero h.eq_compression hC
    (continuousOn_const.clm_comp (hK.clm_comp continuousOn_const))
    (fun p hp => ((hKc p hp).comp_clm ιX).clm_comp _) (fun p hp σ σ' => ?_) hx hy]
  · refine segmentFlow_congr j₁ fun t => ContinuousLinearMap.ext fun σ => ?_
    simp
  · simp only [ContinuousLinearMap.comp_apply, adjoint_inner_left,
      LinearIsometry.coe_toContinuousLinearMap, ← h.incl]
    rw [hKs p hp, real_inner_comm _ (j₁ σ), adjoint_inner_left,
      LinearIsometry.coe_toContinuousLinearMap, h.incl, real_inner_comm]

end GaugeBlocks

end SpectralFlow.CompactResolvent

end
