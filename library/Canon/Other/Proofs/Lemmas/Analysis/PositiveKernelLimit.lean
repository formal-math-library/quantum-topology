import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Positivity at the end of a family of kernels of constant dimension

Along a segment let matrices `A t` and `B t` vary continuously, the kernel of `A t` having constant
dimension and the sesquilinear form of `B t` being Hermitian on it. If the form is positive
definite on the kernel at the start and non-degenerate on it before the end, it is positive
semidefinite on the kernel at the end.

## Main results

* `Canon.exists_kernel_section`: a vector of the kernel is the value of a continuous family of
  vectors of the kernels.
* `Canon.re_form_nonneg_of_finrank_ker_eq`: semidefiniteness at the end.
-/

open Matrix Module Set Filter Topology ComplexConjugate
open scoped ComplexOrder

namespace Canon

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Where the kernels of a continuous family of matrices have constant dimension, a vector of one
kernel is the value of a family of vectors of the kernels that is continuous there. -/
theorem exists_kernel_section {X : Type*} [TopologicalSpace X] {s : Set X} {t₀ : X}
    (ht₀ : t₀ ∈ s) {A : X → Matrix m n ℂ} (hA : ContinuousWithinAt A s t₀) {d : ℕ}
    (hd : ∀ t ∈ s, finrank ℂ (LinearMap.ker (A t).mulVecLin) = d) {x₀ : n → ℂ}
    (hx₀ : A t₀ *ᵥ x₀ = 0) :
    ∃ x : X → n → ℂ, ContinuousWithinAt x s t₀ ∧ x t₀ = x₀ ∧
      ∀ᶠ t in 𝓝[s] t₀, A t *ᵥ x t = 0 := by
  classical
  let K := LinearMap.ker (A t₀).mulVecLin
  obtain ⟨g, hg⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let P : Matrix n n ℂ := LinearMap.toMatrix' (K.subtype ∘ₗ g)
  have hP : ∀ v, P *ᵥ v = K.subtype (g v) := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have hPmem : ∀ v, P *ᵥ v ∈ K := fun v => hP v ▸ (g v).2
  have hPfix : ∀ v ∈ K, P *ᵥ v = v := fun v hv => by
    rw [hP]
    exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨v, hv⟩)
  let M : X → Matrix n n ℂ := fun t => (A t)ᴴ * A t + P
  have hM : ContinuousWithinAt M s t₀ :=
    ((continuous_id.matrix_conjTranspose.matrix_mul
      continuous_id).continuousAt.comp_continuousWithinAt
      hA).add continuousWithinAt_const
  have hM0 : Function.Injective (M t₀).mulVec := by
    refine (injective_iff_map_eq_zero (M t₀).mulVecLin).2 fun v hv => ?_
    have hv' : (A t₀)ᴴ *ᵥ (A t₀ *ᵥ v) + P *ᵥ v = 0 := by
      simpa [M, Matrix.add_mulVec, Matrix.mulVec_mulVec] using! hv
    have horth : star (P *ᵥ v) ⬝ᵥ ((A t₀)ᴴ *ᵥ (A t₀ *ᵥ v)) = 0 := by
      rw [dotProduct_mulVec, ← star_mulVec, show A t₀ *ᵥ (P *ᵥ v) = 0 from hPmem v, star_zero,
        zero_dotProduct]
    have hPv : P *ᵥ v = 0 := by
      have h := congrArg (star (P *ᵥ v) ⬝ᵥ ·) hv'
      simp only [dotProduct_add, horth, zero_add, dotProduct_zero] at h
      exact dotProduct_star_self_eq_zero.1 h
    rw [hPv, add_zero] at hv'
    have hAv : A t₀ *ᵥ v = 0 := dotProduct_star_self_eq_zero.1 (by
      rw [star_mulVec, ← dotProduct_mulVec, hv', dotProduct_zero])
    rw [← hPfix v hAv, hPv]
  have hdet0 : IsUnit (M t₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hM0)
  have hinv : ContinuousWithinAt (fun t => (M t)⁻¹) s t₀ :=
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt hdet0.unit)).comp_continuousWithinAt
      hM
  refine ⟨fun t => (M t)⁻¹ *ᵥ x₀, by fun_prop, ?_, ?_⟩
  · have : M t₀ *ᵥ x₀ = x₀ := by
      simp [M, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx₀, hPfix x₀ hx₀]
    show (M t₀)⁻¹ *ᵥ x₀ = x₀
    nth_rewrite 1 [← this]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet0, Matrix.one_mulVec]
  · have hdet : ∀ᶠ t in 𝓝[s] t₀, (M t).det ≠ 0 :=
      (continuous_id.matrix_det.continuousAt.comp_continuousWithinAt hM).eventually_ne hdet0.ne_zero
    filter_upwards [hdet, self_mem_nhdsWithin] with t ht hts
    let f : LinearMap.ker (A t).mulVecLin →ₗ[ℂ] K :=
      (P.mulVecLin.comp (LinearMap.ker (A t).mulVecLin).subtype).codRestrict K fun v => hPmem _
    have hu : IsUnit (M t).det := isUnit_iff_ne_zero.2 ht
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv => by
      have h1 : P *ᵥ (v : n → ℂ) = 0 := congrArg Subtype.val hv
      have h2 : A t *ᵥ (v : n → ℂ) = 0 := v.2
      refine Subtype.ext ?_
      have : M t *ᵥ (v : n → ℂ) = 0 := by
        simp [M, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h1, h2]
      have h3 := congrArg ((M t)⁻¹ *ᵥ ·) this
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using! h3
    obtain ⟨y, hy⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((hd t hts).trans (hd t₀ ht₀).symm)).1 hf) ⟨x₀, hx₀⟩
    have h1 : P *ᵥ (y : n → ℂ) = x₀ := congrArg Subtype.val hy
    have h2 : A t *ᵥ (y : n → ℂ) = 0 := y.2
    have : M t *ᵥ (y : n → ℂ) = x₀ := by
      simp [M, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h1, h2]
    simp only [← this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    exact h2

/-- **Semidefiniteness at the end of a family of forms on kernels.** -/
theorem re_form_nonneg_of_finrank_ker_eq {a b : ℝ} (hab : a ≤ b) {A : ℝ → Matrix m n ℂ}
    {B : ℝ → Matrix n n ℂ} (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    {d : ℕ} (hd : ∀ t ∈ Icc a b, finrank ℂ (LinearMap.ker (A t).mulVecLin) = d)
    (hherm : ∀ t ∈ Icc a b, ∀ x y, A t *ᵥ x = 0 → A t *ᵥ y = 0 →
      star y ⬝ᵥ B t *ᵥ x = conj (star x ⬝ᵥ B t *ᵥ y))
    (hnd : ∀ t ∈ Ico a b, ∀ x, A t *ᵥ x = 0 →
      (∀ y, A t *ᵥ y = 0 → star y ⬝ᵥ B t *ᵥ x = 0) → x = 0)
    (hpos : ∀ x, A a *ᵥ x = 0 → x ≠ 0 → 0 < (star x ⬝ᵥ B a *ᵥ x).re)
    {x : n → ℂ} (hx : A b *ᵥ x = 0) : 0 ≤ (star x ⬝ᵥ B b *ᵥ x).re := by
  classical
  let q : ℝ → (n → ℂ) → ℝ := fun t v => (star v ⬝ᵥ B t *ᵥ v).re
  have hΦ : Continuous fun p : Matrix n n ℂ × (n → ℂ) => (star p.2 ⬝ᵥ p.1 *ᵥ p.2).re :=
    Complex.continuous_re.comp
      (continuous_snd.star.dotProduct (continuous_fst.matrix_mulVec continuous_snd))
  have hpsd : ∀ c ∈ Ioc a b, (∀ t ∈ Ico a c, ∀ v, A t *ᵥ v = 0 → 0 ≤ q t v) →
      ∀ v, A c *ᵥ v = 0 → 0 ≤ q c v := by
    intro c hc h v hv
    have hc' : c ∈ Icc a b := ⟨hc.1.le, hc.2⟩
    obtain ⟨y, hy, hy0, hyA⟩ := exists_kernel_section hc' (hA c hc') hd hv
    have hle : 𝓝[<] c ≤ 𝓝[Icc a b] c := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hc.1]
      exact nhdsWithin_mono _ fun t ht => ⟨ht.1.le, ht.2.le.trans hc.2⟩
    have hq : ContinuousWithinAt (fun t => q t (y t)) (Icc a b) c :=
      ContinuousAt.comp_continuousWithinAt
        (g := fun p : Matrix n n ℂ × (n → ℂ) => (star p.2 ⬝ᵥ p.1 *ᵥ p.2).re)
        (f := fun t => (B t, y t)) hΦ.continuousAt ((hB c hc').prodMk hy)
    rw [← hy0]
    refine ge_of_tendsto (hq.mono_left hle) ?_
    filter_upwards [Ioo_mem_nhdsLT hc.1, hle hyA] with t ht htA
    exact h t ⟨ht.1.le, ht.2⟩ _ htA
  let S : Set (ℝ × (n → ℂ)) :=
    {p ∈ Icc a b ×ˢ Metric.sphere (0 : n → ℂ) 1 | A p.1 *ᵥ p.2 = 0 ∧ q p.1 p.2 ≤ 0}
  have hS : IsCompact S := by
    have hK : IsCompact (Icc a b ×ˢ Metric.sphere (0 : n → ℂ) 1) :=
      isCompact_Icc.prod (isCompact_sphere _ _)
    refine hK.of_isClosed_subset ?_ (sep_subset _ _)
    have h1 : ContinuousOn (fun p : ℝ × (n → ℂ) => (A p.1 *ᵥ p.2, q p.1 p.2))
        (Icc a b ×ˢ Metric.sphere 0 1) := by
      have hA' : ContinuousOn (fun p : ℝ × (n → ℂ) => A p.1) (Icc a b ×ˢ Metric.sphere 0 1) :=
        hA.comp continuousOn_fst fun p hp => (mem_prod.1 hp).1
      have hB' : ContinuousOn (fun p : ℝ × (n → ℂ) => B p.1) (Icc a b ×ˢ Metric.sphere 0 1) :=
        hB.comp continuousOn_fst fun p hp => (mem_prod.1 hp).1
      have hmul : Continuous fun p : Matrix m n ℂ × (n → ℂ) => p.1 *ᵥ p.2 :=
        continuous_fst.matrix_mulVec continuous_snd
      exact ContinuousOn.prodMk
        (Continuous.comp_continuousOn (f := fun p : ℝ × (n → ℂ) => (A p.1, p.2)) hmul
          (hA'.prodMk continuousOn_snd))
        (Continuous.comp_continuousOn (f := fun p : ℝ × (n → ℂ) => (B p.1, p.2)) hΦ
          (hB'.prodMk continuousOn_snd))
    exact h1.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton.prod isClosed_Iic)
  have hgood : ∀ t ∈ Icc a b, t ∉ Prod.fst '' S → ∀ v, A t *ᵥ v = 0 → v ≠ 0 → 0 < q t v := by
    intro t ht hn v hv hv0
    by_contra hq
    refine hn ⟨(t, ((‖v‖⁻¹ : ℝ) : ℂ) • v), ⟨⟨ht, ?_⟩, ?_, ?_⟩, rfl⟩
    · simp [norm_smul, hv0]
    · rw [Matrix.mulVec_smul, hv, smul_zero]
    · simp only [q, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
        smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (not_lt.1 hq)
  have hnonneg : ∀ c ∈ Icc a b, (∀ t ∈ Ico a c, t ∉ Prod.fst '' S) →
      ∀ v, A c *ᵥ v = 0 → 0 ≤ q c v := by
    intro c hc h v hv
    rcases hc.1.eq_or_lt with rfl | hac
    · by_cases hv0 : v = 0
      · simp [q, hv0]
      · exact (hpos v hv hv0).le
    · refine hpsd c ⟨hac, hc.2⟩ (fun t ht w hw => ?_) v hv
      by_cases hw0 : w = 0
      · simp [q, hw0]
      · exact (hgood t ⟨ht.1, ht.2.le.trans hc.2⟩ (h t ht) w hw hw0).le
  suffices h : ∀ t ∈ Ico a b, t ∉ Prod.fst '' S from hnonneg b ⟨hab, le_rfl⟩ h x hx
  intro t ht htS
  obtain ⟨c, hcS, hcmin⟩ := (hS.image continuous_fst).exists_isLeast ⟨t, htS⟩
  obtain ⟨⟨c, v⟩, ⟨⟨hc, hv1⟩, hvA, hvq⟩, rfl⟩ := hcS
  have hv0 : v ≠ 0 := Metric.ne_of_mem_sphere hv1 one_ne_zero
  have hcb : c ∈ Ico a b := ⟨hc.1, (hcmin htS).trans_lt ht.2⟩
  have hsemi := hnonneg c hc fun s hs hsS => not_le.2 hs.2 (hcmin hsS)
  refine hv0 (hnd c hcb v hvA fun y hy => ?_)
  set w := star y ⬝ᵥ B c *ᵥ v
  have hvv : q c v = 0 := le_antisymm hvq (hsemi v hvA)
  by_contra hw
  have hw' : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
  set u : ℝ := (q c y + 1) / (2 * Complex.normSq w)
  have key := hsemi (y - ((u : ℂ) * conj w) • v) (by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hy, hvA, smul_zero, sub_zero])
  have e : q c (y - ((u : ℂ) * conj w) • v) =
      q c y + u ^ 2 * Complex.normSq w * q c v - 2 * u * Complex.normSq w := by
    have hsw : star v ⬝ᵥ B c *ᵥ y = conj w := hherm c hc y v hy hvA
    simp only [q, Matrix.mulVec_sub, Matrix.mulVec_smul, star_sub, star_smul, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, RCLike.star_def, map_mul,
      Complex.conj_conj, Complex.conj_ofReal, hsw]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, w]
    ring
  rw [e, hvv, mul_zero, add_zero, show 2 * u * Complex.normSq w = q c y + 1 by
    simp only [u]; field_simp] at key
  linarith

end Canon
