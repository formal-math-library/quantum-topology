/-
The root components of the raising element of a principal triple, with their weights at a label.
-/
import Canon.Gauge.NahmPole.Knot.Model
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Torus
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Root components

Commuting elements of the Lie algebra of a group of unitary matrices act by commutators as
commuting anti-Hermitian operators, so an element of the complex span is an orthogonal sum of
joint eigenvectors, all in that span.  For the torus of a principal triple and `t₁ - i t₂` the
eigenvalue at `t₀` is one and the eigenvalue at a label is a natural number.

## Main results

* `KapustinWitten.exists_eigenSum`: the joint eigenvectors.
* `KapustinWitten.exists_knotRoots`: those of `t₁ - i t₂` for a label.
-/

open Matrix Module
open scoped Matrix.Norms.Frobenius

universe u v

noncomputable section

namespace KapustinWitten

/-- A sum of joint eigenvectors with distinct eigenvalues lies in an invariant subspace only if
each of them does. -/
theorem mem_of_eigen_sum {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : Type*}
    (p : Submodule ℂ M) (T : ι → M →ₗ[ℂ] M) (hT : ∀ i, ∀ y ∈ p, T i y ∈ p)
    (s : Finset (ι → ℂ)) (Y : (ι → ℂ) → M) (hY : ∀ χ ∈ s, ∀ i, T i (Y χ) = χ i • Y χ)
    (hs : ∑ χ ∈ s, Y χ ∈ p) : ∀ χ ∈ s, Y χ ∈ p := by
  classical
  induction s using Finset.induction_on generalizing Y with
  | empty => simp
  | @insert c s hc ih =>
    have hrest : ∀ χ ∈ s, Y χ ∈ p := by
      intro χ hχ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show χ ≠ c from fun h => hc (h ▸ hχ))
      have key : ∑ χ ∈ s, (χ i - c i) • Y χ =
          T i (∑ χ ∈ insert c s, Y χ) - c i • ∑ χ ∈ insert c s, Y χ := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hc,
          hY c (Finset.mem_insert_self c s) i, sub_self, zero_add]
        exact Finset.sum_congr rfl fun χ h => by
          rw [hY χ (Finset.mem_insert_of_mem h) i, sub_smul]
      have h := ih (fun χ => (χ i - c i) • Y χ)
        (fun χ h j => by rw [map_smul, hY χ (Finset.mem_insert_of_mem h) j, smul_comm])
        (by rw [key]; exact sub_mem (hT i _ hs) (p.smul_mem _ hs)) χ hχ
      simpa [smul_smul, sub_ne_zero.2 hi] using p.smul_mem (χ i - c i)⁻¹ h
    intro χ hχ
    rcases Finset.mem_insert.1 hχ with rfl | hχ
    · rw [Finset.sum_insert hc] at hs
      simpa using sub_mem hs (p.sum_mem hrest)
    · exact hrest χ hχ

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}

/-- The commutator with an element of the Lie algebra preserves its complex span. -/
theorem commutator_mem_complexSpan (hG : Gauge.IsCompactSimpleUnitaryGroup G) {X Y : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hY : Y ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) :
    X * Y - Y * X ∈ Submodule.span ℂ (Gauge.lieAlgebra G) := by
  induction hY using Submodule.span_induction with
  | mem Z hZ =>
    exact Submodule.subset_span (Gauge.commutator_mem_lieAlgebra hG.isClosed
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX) hZ)
  | zero => simp
  | add Z W _ _ hZ hW => convert add_mem hZ hW using 1; noncomm_ring
  | smul c Z _ hZ =>
    convert Submodule.smul_mem _ c hZ using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

/-- **Joint eigenvectors.**  For commuting elements of the Lie algebra, an element of its complex
span is an orthogonal sum of joint eigenvectors of their commutators lying in the span. -/
theorem exists_eigenSum (hG : Gauge.IsCompactSimpleUnitaryGroup G) {ι : Type v}
    (X : ι → Matrix n n ℂ) (hX : ∀ i, X i ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hcomm : ∀ i j, X i * X j = X j * X i) {Y : Matrix n n ℂ}
    (hY : Y ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) :
    ∃ (s : Finset (ι → ℝ)) (e : (ι → ℝ) → Matrix n n ℂ),
      (∀ χ ∈ s, e χ ∈ Submodule.span ℂ (Gauge.lieAlgebra G) ∧ e χ ≠ 0 ∧
        ∀ i, X i * e χ - e χ * X i = ((χ i : ℂ) * Complex.I) • e χ) ∧
      (∀ χ ∈ s, ∀ χ' ∈ s, χ ≠ χ' → ((e χ)ᴴ * e χ').trace = 0) ∧ ∑ χ ∈ s, e χ = Y := by
  classical
  let _ : InnerProductSpace ℂ (Matrix n n ℂ) :=
    { inner := fun A B => (Aᴴ * B).trace
      norm_sq_eq_re_inner := fun A => by
        rw [UnitaryApprox.frobenius_norm_sq, ← UnitaryApprox.coe_sum_normSq_eq_trace]; simp
      conj_inner_symm := fun A B => by
        rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul,
          conjTranspose_conjTranspose]
      add_left := fun A B C => by simp [add_mul]
      smul_left := fun A B r => by simp }
  have hskew : ∀ i, (X i)ᴴ = -X i := fun i => Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra
    hG.mem_unitaryGroup ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 (hX i))
  let T : ι → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := fun i =>
    (-Complex.I) • (LinearMap.mulLeft ℂ (X i) - LinearMap.mulRight ℂ (X i))
  have hTX : ∀ i A, T i A = -Complex.I • (X i * A - A * X i) := fun _ _ => rfl
  have hsymm : ∀ i, (T i).IsSymmetric := fun i A B => by
    show ((T i A)ᴴ * B).trace = (Aᴴ * T i B).trace
    have hc : (Aᴴ * (B * X i)).trace = (X i * Aᴴ * B).trace := by
      rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
    simp [hTX, conjTranspose_mul, hskew, mul_sub, add_mul, mul_assoc] at hc ⊢
    linear_combination -Complex.I * hc
  have hpair : Pairwise (Function.onFun Commute T) := fun i j _ => by
    show T i * T j = T j * T i
    refine LinearMap.ext fun A => ?_
    simp only [Module.End.mul_apply, hTX, mul_smul_comm, smul_mul_assoc, smul_smul, ← smul_sub]
    congr 1
    simp only [mul_sub, sub_mul, mul_assoc, hcomm i j]
    rw [← mul_assoc (X i) (X j), hcomm i j, mul_assoc]
    abel
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hsymm hpair
  obtain ⟨f, hf, hsum⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp _ Y).1 (htop ▸ Submodule.mem_top : Y ∈ _)
  have heig : ∀ χ i, T i (f χ) = χ i • f χ := fun χ i =>
    Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 (hf χ) i)
  have hreal : ∀ χ ∈ f.support, ∀ i, ((χ i).re : ℂ) = χ i := fun χ hχ i =>
    Complex.conj_eq_iff_re.1 ((hsymm i).conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨(Submodule.mem_iInf _).1 (hf χ) i, Finsupp.mem_support_iff.1 hχ⟩))
  have hmem := mem_of_eigen_sum (Submodule.span ℂ (Gauge.lieAlgebra G)) T
    (fun i A hA => Submodule.smul_mem _ _ (commutator_mem_complexSpan hG (hX i) hA)) f.support f
    (fun χ _ => heig χ) (by rw [← hsum] at hY; exact hY)
  have hinj : Set.InjOn (fun χ : ι → ℂ => fun i => (χ i).re) (f.support : Set (ι → ℂ)) :=
    fun χ hχ χ' hχ' h => funext fun i => by
      rw [← hreal χ hχ i, ← hreal χ' hχ' i]; exact congrArg _ (congrFun h i)
  have hback : ∀ {χ}, χ ∈ f.support.image (fun χ : ι → ℂ => fun i => (χ i).re) →
      (fun i => (χ i : ℂ)) ∈ f.support := fun {χ} hχ => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hχ
    rwa [funext (hreal c hc)]
  refine ⟨f.support.image fun χ => fun i => (χ i).re, fun χ => f fun i => (χ i : ℂ),
    fun χ hχ => ⟨hmem _ (hback hχ), Finsupp.mem_support_iff.1 (hback hχ), fun i => ?_⟩,
    fun χ _ χ' _ hne => ?_, ?_⟩
  · have h := heig (fun i => (χ i : ℂ)) i
    rw [hTX] at h
    have := congrArg (Complex.I • ·) h
    rw [smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, mul_comm] at this
    exact this
  · have hne' : (fun i => (χ i : ℂ)) ≠ fun i => (χ' i : ℂ) := fun h =>
      hne (funext fun i => Complex.ofReal_injective (congrFun h i))
    exact LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hsymm hne'
      ⟨_, hf _⟩ ⟨_, hf _⟩
  · rw [Finset.sum_image hinj, ← hsum]
    exact Finset.sum_congr rfl fun χ hχ => by rw [funext (hreal χ hχ)]

/-- **The roots.**  For a principal triple and a label, `t₁ - i t₂` is an orthogonal sum of
joint eigenvectors of the centraliser of `t₀`, of degree one and of natural weight at the label. -/
theorem exists_knotRoots (hG : Gauge.IsCompactSimpleUnitaryGroup G) {t : Fin 3 → Matrix n n ℂ}
    (ht : Gauge.IsPrincipalTriple G t) {H : Matrix n n ℂ} (hH : IsKnotLabel G t H) :
    ∃ (ι : Type u) (_ : Fintype ι) (e : ι → Matrix n n ℂ) (Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ)
      (m : ι → ℕ), (∀ a, e a ∈ Submodule.span ℂ (Gauge.lieAlgebra G) ∧ e a ≠ 0) ∧
      (∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X * t 0 = t 0 * X →
        X * e a - e a * X = ((Λ a X : ℂ) * Complex.I) • e a) ∧
      (∀ a b, a ≠ b → ((e a)ᴴ * e b).trace = 0) ∧
      ∑ a, e a = t 1 - Complex.I • t 2 ∧ (∀ a, Λ a (t 0) = 1) ∧ ∀ a, Λ a H = m a := by
  classical
  obtain ⟨hH1, hH2, hexp, hdom⟩ := hH
  let V : Type u := {X : Matrix n n ℂ //
    X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧ X * t 0 = t 0 * X}
  have hE : t 1 - Complex.I • t 2 ∈ Submodule.span ℂ (Gauge.lieAlgebra G) :=
    sub_mem (Submodule.subset_span (ht.1 1))
      (Submodule.smul_mem _ _ (Submodule.subset_span (ht.1 2)))
  obtain ⟨s, e, hs, horth, hsum⟩ := exists_eigenSum hG (fun X : V => X.1) (fun X => X.2.1)
    (fun X Y => commute_of_commute_first hG ht X.2.1 Y.2.1 X.2.2 Y.2.2) hE
  let x0 : V := ⟨t 0, Submodule.subset_span (ht.1 0), rfl⟩
  let xH : V := ⟨H, hH1, hH2⟩
  have hdeg : ∀ χ ∈ s, χ x0 = 1 := by
    intro χ hχ
    obtain ⟨r0, r1, r2⟩ := ht.2.1
    have he : t 0 * (t 1 - Complex.I • t 2) - (t 1 - Complex.I • t 2) * t 0 =
        Complex.I • (t 1 - Complex.I • t 2) := by
      have h : t 0 * (t 1 - Complex.I • t 2) - (t 1 - Complex.I • t 2) * t 0 =
          (t 0 * t 1 - t 1 * t 0) + Complex.I • (t 2 * t 0 - t 0 * t 2) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      rw [h, r0, r2, smul_sub, smul_smul, Complex.I_mul_I]; module
    have h0 : ∑ c ∈ s, ((((c x0 - 1 : ℝ)) : ℂ) * Complex.I) • e c = 0 := by
      have h1 : ∑ c ∈ s, ((c x0 : ℂ) * Complex.I) • e c = Complex.I • ∑ c ∈ s, e c := by
        rw [← Finset.sum_congr rfl fun c hc => (hs c hc).2.2 x0, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, hsum, he]
      push_cast
      simp only [sub_mul, one_mul, sub_smul]
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, h1, sub_self]
    have h2 := congrArg (fun M => ((e χ)ᴴ * M).trace) h0
    simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, mul_zero, trace_zero] at h2
    rw [Finset.sum_eq_single_of_mem χ hχ fun c hc hne => by simp [horth χ hχ c hc hne.symm]] at h2
    have hne : ((e χ)ᴴ * e χ).trace ≠ 0 := fun h =>
      (hs χ hχ).2.1 <| norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by
      rw [UnitaryApprox.frobenius_norm_sq, ← Complex.ofReal_inj,
        UnitaryApprox.coe_sum_normSq_eq_trace]
      exact_mod_cast h
    have := (smul_eq_zero.1 h2).resolve_right hne
    simp only [mul_eq_zero, Complex.I_ne_zero, or_false, Complex.ofReal_eq_zero] at this
    linarith
  have hnat : ∀ χ : s, ∃ m : ℕ, (χ.1 xH) = m := by
    rintro ⟨χ, hχ⟩
    obtain ⟨hmem, hne, heig⟩ := hs χ hχ
    have hc : NormedSpace.exp ((2 * Real.pi) • H) * e χ =
        e χ * NormedSpace.exp ((2 * Real.pi) • H) := by rw [hexp, one_mul, mul_one]
    have h := exp_mul_mul_exp_neg (A := (2 * Real.pi) • H) (e := e χ)
      (c := ((2 * Real.pi * χ xH : ℝ) : ℂ) * Complex.I) (by
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, heig xH, ← Complex.coe_smul, smul_smul]
        push_cast; ring_nf)
    rw [hc, mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl ((2 * Real.pi) • H)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero, mul_one] at h
    have h1 : Complex.exp (((2 * Real.pi * χ xH : ℝ) : ℂ) * Complex.I) = 1 :=
      (smul_left_injective ℂ hne (show (1 : ℂ) • e χ = _ from (one_smul ℂ (e χ)).trans h)).symm
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h1
    have hj' := congrArg Complex.im hj
    simp at hj'
    have hχj : χ xH = j := by nlinarith [Real.pi_pos]
    have hx := heig x0
    rw [hdeg χ hχ, Complex.ofReal_one, one_mul] at hx
    have hpos := hdom _ hmem hne hx (χ xH) (heig xH)
    show ∃ m : ℕ, χ xH = m
    rw [hχj] at hpos ⊢
    exact ⟨j.toNat, by exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast hpos)).symm⟩
  choose m hm using hnat
  let Λ : s → Matrix n n ℂ →ₗ[ℝ] ℝ := fun χ =>
    (‖e χ.1‖ ^ 2)⁻¹ • (Complex.imLm.comp ((Matrix.traceLinearMap n ℝ ℂ).comp
      ((LinearMap.mulLeft ℝ (e χ.1)ᴴ).comp
        (LinearMap.mulRight ℝ (e χ.1) - LinearMap.mulLeft ℝ (e χ.1)))))
  have hΛ : ∀ (χ : s) (X : V), Λ χ X.1 = χ.1 X := fun χ X => by
    have hn : ((e χ.1)ᴴ * e χ.1).trace = ((‖e χ.1‖ ^ 2 : ℝ) : ℂ) := by
      rw [UnitaryApprox.frobenius_norm_sq, ← UnitaryApprox.coe_sum_normSq_eq_trace]
    simp only [Λ, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.traceLinearMap_apply,
      (hs χ.1 χ.2).2.2 X, mul_smul_comm, trace_smul, hn]
    have : ‖e χ.1‖ ≠ 0 := norm_ne_zero_iff.2 (hs χ.1 χ.2).2.1
    simp only [smul_eq_mul, Complex.imLm_coe, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero,
      zero_add]
    field_simp
  refine ⟨{c // c ∈ s}, inferInstance, fun χ => e χ.1, Λ, m,
    fun χ => ⟨(hs χ.1 χ.2).1, (hs χ.1 χ.2).2.1⟩, fun χ X hX hX0 => ?_,
    fun a b h => horth _ a.2 _ b.2 (Subtype.coe_injective.ne h), ?_,
    fun χ => (hΛ χ x0).trans (hdeg χ.1 χ.2), fun χ => (hΛ χ xH).trans (hm χ)⟩
  · rw [hΛ χ ⟨X, hX, hX0⟩]; exact (hs χ.1 χ.2).2.2 ⟨X, hX, hX0⟩
  · rw [Finset.univ_eq_attach, Finset.sum_attach s e, hsum]

end KapustinWitten

end
