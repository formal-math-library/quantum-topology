/-
The signature on the eigenspace of a pair of conjugate characters from a family of vectors.
-/
import Canon.Lemmas.CassonGordon.Signature.EigenSignature
import Canon.Lemmas.CassonGordon.Twisted.EigenRealification
import Canon.Lemmas.TopologicalTheories.CG.Locality.ComplexSignature

/-!
# Signatures on eigenspaces from families of vectors

Let a finite commutative group act by isometries of a real symmetric form, let `χ` be a character
with nontrivial square, and let some functionals, `n` of them, be such that an eigenvector of the
pair `χ`, `χ⁻¹` killed by all their translates is in the radical.  Then the eigenspace has, up to
the radical, at most `n` complex dimensions.  So `n` vectors with nonsingular twisted Gram matrix
give its signature, and `n / 2` independent isotropic vectors make it zero.

## Main definitions

* `FarTopology.CG.eigenCombination`: the eigenvector of complex coefficients of a family.

## Main results

* `FarTopology.CG.signatureOn_eigenPart_eq_gram`: the signature from a nonsingular Gram matrix.
* `FarTopology.CG.signatureOn_eigenPart_eq_zero`: half the rank of isotropic vectors.
-/

open Module Matrix MonoidAlgebra QuadraticMap
open Knot.IsCassonGordonSignature (hermitianSignature)
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.CG

variable {G : Type*} [CommGroup G] [Fintype G] {χ : G →* Circle} {g₀ : G}

/-- The mean product of the real parts of two multiples of a character with nontrivial square. -/
theorem sum_re_mul_re (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1) (a b : ℂ) :
    ∑ g, (a * χ g).re * (b * χ g).re = (Fintype.card G : ℝ) / 2 * (a * conj b).re := by
  have h : ∀ g, (a * χ g).re * (b * χ g).re =
      ((a * conj b).re + (a * b * (χ g : ℂ) ^ 2).re) / 2 := fun g => by
    have hn : Complex.normSq (χ g : ℂ) = 1 := Circle.normSq_coe _
    rw [Complex.normSq_apply] at hn
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination (a.re * b.re + a.im * b.im) / 2 * hn
  simp only [h, ← Finset.sum_div, Finset.sum_add_distrib, ← Complex.re_sum, ← Finset.mul_sum,
    sum_pow_eq_zero χ (fun hall => hχ (hall g₀)), mul_zero, Complex.zero_re, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- A character with nontrivial square is not alone. -/
theorem eigenMultiplicity_one (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1) :
    (eigenMultiplicity χ 1 : ℝ) = 2 := by
  rw [eigenMultiplicity, if_neg fun h => hχ (h g₀)]
  norm_num

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The idempotent of a power of the character as the weighted sum of the translates. -/
theorem asAlgebraHom_eigenIdempotent_apply (σ : Representation ℝ G V) (j : ℕ) (v : V) :
    σ.asAlgebraHom (eigenIdempotent χ j) v = ∑ g, ((eigenMultiplicity χ j : ℝ) /
      (Fintype.card G : ℝ) * ((χ g : ℂ) ^ j).re) • σ g v := by
  rw [eigenIdempotent, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
  refine congrArg₂ (· • ·) ?_ rfl
  ring

/-- The idempotent of the pair as the weighted sum of the translates. -/
theorem asAlgebraHom_eigenIdempotent (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1) (σ : Representation ℝ G V)
    (v : V) : σ.asAlgebraHom (eigenIdempotent χ 1) v =
      ∑ g, (2 / (Fintype.card G : ℝ) * (χ g : ℂ).re) • σ g v := by
  simp only [asAlgebraHom_eigenIdempotent_apply, eigenMultiplicity_one hχ, pow_one]

variable {n : ℕ}

/-- The eigenvector with complex coefficients `c` of the family `y`. -/
def eigenCombination (χ : G →* Circle) (σ : Representation ℝ G V) (y : Fin n → V) :
    (Fin n → ℂ) →ₗ[ℝ] V :=
  ∑ i : Fin n, ∑ g, (Complex.reLm ∘ₗ LinearMap.mulRight ℝ (χ g : ℂ) ∘ₗ
    (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℝ] ℂ)).smulRight (σ g (y i))

/-- The value of the combination. -/
theorem eigenCombination_apply (σ : Representation ℝ G V) (y : Fin n → V) (c : Fin n → ℂ) :
    eigenCombination χ σ y c = ∑ i, ∑ g, (c i * χ g).re • σ g (y i) := by
  simp [eigenCombination]

/-- The combinations lie in the eigenspace. -/
theorem asAlgebraHom_eigenCombination (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1) (σ : Representation ℝ G V)
    (y : Fin n → V) (c : Fin n → ℂ) :
    σ.asAlgebraHom (eigenIdempotent χ 1) (eigenCombination χ σ y c) =
      eigenCombination χ σ y c := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [eigenCombination_apply, map_sum, map_smul, asAlgebraHom_eigenIdempotent hχ,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ h, ∑ g, (2 / (Fintype.card G : ℝ) * (χ h : ℂ).re * (c i * χ g).re) • σ h (σ g (y i))
      = ∑ h, ∑ k, ((c i * χ (h⁻¹ * k)).re * (2 / (Fintype.card G : ℝ) * (χ h : ℂ).re)) •
          σ k (y i) := by
        refine Finset.sum_congr rfl fun h _ => Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
        rw [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul σ, Module.End.mul_apply, mul_comm]
    _ = ∑ k, (c i * χ k).re • σ k (y i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_smul]
        refine congrArg (· • _) ?_
        have h1 := sum_re_mul_re hχ 1 (conj (c i * χ k))
        rw [one_mul, Complex.conj_conj] at h1
        calc _ = 2 / (Fintype.card G : ℝ) *
              ∑ h, (1 * (χ h : ℂ)).re * (conj (c i * χ k) * χ h).re := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [one_mul, map_mul, Circle.coe_mul, map_inv, Circle.coe_inv_eq_conj]
              simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
              ring
          _ = _ := by rw [h1]; field_simp

/-- A vector of the eigenspace is fixed by the idempotent. -/
theorem asAlgebraHom_of_mem_eigenPart {σ : Representation ℝ G V} {v : V} {j : ℕ}
    (hv : v ∈ LinearMap.BilinForm.eigenPart χ σ j) :
    σ.asAlgebraHom (eigenIdempotent χ j) v = v := by
  obtain ⟨x, rfl⟩ := hv
  rw [← Module.End.mul_apply, ← map_mul, eigenIdempotent_mul_self]

/-- The combinations lie in the eigenspace. -/
theorem range_eigenCombination_le (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1) (σ : Representation ℝ G V)
    (y : Fin n → V) :
    LinearMap.range (eigenCombination χ σ y) ≤ LinearMap.BilinForm.eigenPart χ σ 1 := by
  rintro _ ⟨c, rfl⟩
  exact ⟨_, asAlgebraHom_eigenCombination hχ σ y c⟩

variable {C : LinearMap.BilinForm ℝ V} {σ : Representation ℝ G V}

/-- The form on two combinations. -/
theorem apply_eigenCombination (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1)
    (hσ : ∀ g x y, C (σ g x) (σ g y) = C x y) (y : Fin n → V) (c c' : Fin n → ℂ) :
    C (eigenCombination χ σ y c) (eigenCombination χ σ y c') =
      (Fintype.card G : ℝ) / 2 * (∑ i, ∑ j, c i *
        (∑ k, conj (χ k : ℂ) * (C (y i) (σ k (y j)) : ℂ)) * conj (c' j)).re := by
  have h1 : ∀ i j, ∑ g, ∑ h, (c i * χ g).re * ((c' j * χ h).re * C (σ g (y i)) (σ h (y j))) =
      (Fintype.card G : ℝ) / 2 *
        (c i * (∑ k, conj (χ k : ℂ) * (C (y i) (σ k (y j)) : ℂ)) * conj (c' j)).re := fun i j => by
    calc _ = ∑ k, ∑ g, (c i * χ g).re * (c' j * χ k * χ g).re * C (y i) (σ k (y j)) := by
          rw [Finset.sum_comm (γ := G) (f := fun k g =>
            (c i * χ g).re * (c' j * χ k * χ g).re * C (y i) (σ k (y j)))]
          refine Finset.sum_congr rfl fun g _ =>
            (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => ?_).symm
          rw [Equiv.coe_mulLeft, map_mul σ, Module.End.mul_apply, hσ, map_mul, Circle.coe_mul,
            mul_assoc (c' j), mul_comm (χ k : ℂ)]
          ring
      _ = ∑ k, (Fintype.card G : ℝ) / 2 *
          (c i * conj (c' j * χ k)).re * C (y i) (σ k (y j)) := by
          simp only [← Finset.sum_mul, sum_re_mul_re hχ]
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
  calc C (eigenCombination χ σ y c) (eigenCombination χ σ y c')
      = ∑ i, ∑ g, ∑ j, ∑ h, (c i * χ g).re * ((c' j * χ h).re * C (σ g (y i)) (σ h (y j))) := by
        simp only [eigenCombination_apply, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm_cycle]
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun h _ => by ring
    _ = ∑ i, ∑ j, (Fintype.card G : ℝ) / 2 *
        (c i * (∑ k, conj (χ k : ℂ) * (C (y i) (σ k (y j)) : ℂ)) * conj (c' j)).re := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => h1 i j
    _ = _ := by simp only [Complex.re_sum, Finset.mul_sum]

variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]

/-- Functionals whose translates detect the eigenspace bound its dimension up to the radical. -/
theorem finrank_eigenPart_le (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1) (L : ι → V →ₗ[ℝ] ℝ)
    (hgen : ∀ v ∈ LinearMap.BilinForm.eigenPart χ σ 1,
      (∀ l g, L l (σ g v) = 0) → v ∈ LinearMap.ker C) :
    finrank ℝ ↥(LinearMap.BilinForm.eigenPart χ σ 1) ≤
      finrank ℝ ↥(LinearMap.BilinForm.eigenPart χ σ 1 ⊓ LinearMap.ker C) +
        2 * Fintype.card ι := by
  set E := LinearMap.BilinForm.eigenPart χ σ 1
  let Λ : V →ₗ[ℝ] (ι → ℂ) :=
    LinearMap.pi fun l => ∑ g, (L l ∘ₗ σ g).smulRight (χ g : ℂ)
  have hΛ : ∀ v l, Λ v l = ∑ g, (L l (σ g v) : ℂ) * χ g := fun v l => by
    simp [Λ, Complex.real_smul]
  have hker : (LinearMap.ker (Λ.domRestrict E)).map E.subtype ≤ E ⊓ LinearMap.ker C := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v.2, hgen _ v.2 fun l h => ?_⟩
    have h0 : ∑ g, (L l (σ g (v : V)) : ℂ) * χ g = 0 := by
      rw [← hΛ]
      exact congrFun hv l
    have hv' : L l (σ h (σ.asAlgebraHom (eigenIdempotent χ 1) (v : V))) =
        2 / (Fintype.card G : ℝ) * (conj (χ h : ℂ) *
          ∑ g, (L l (σ g (v : V)) : ℂ) * χ g).re := by
      simp only [asAlgebraHom_eigenIdempotent hχ, map_sum, map_smul, Finset.mul_sum,
        Complex.re_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
      rw [Equiv.coe_mulLeft, map_mul σ, Module.End.mul_apply, map_mul, Circle.coe_mul,
        smul_eq_mul]
      have hn : Complex.normSq (χ h : ℂ) = 1 := Circle.normSq_coe _
      rw [Complex.normSq_apply] at hn
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      linear_combination -(2 / (Fintype.card G : ℝ) * (χ g : ℂ).re * L l (σ h (σ g (v : V)))) * hn
    rw [asAlgebraHom_of_mem_eigenPart v.2, h0, mul_zero, Complex.zero_re, mul_zero] at hv'
    exact hv'
  have h1 := LinearMap.finrank_range_add_finrank_ker (Λ.domRestrict E)
  have h2 := Submodule.finrank_mono hker
  rw [Submodule.finrank_map_subtype_eq] at h2
  have h3 := Submodule.finrank_le (LinearMap.range (Λ.domRestrict E))
  rw [Module.finrank_pi_fintype, Finset.sum_const, Complex.finrank_real_complex,
    Finset.card_univ, smul_eq_mul] at h3
  omega

omit [FiniteDimensional ℝ V] in
/-- An eigenvector orthogonal to the eigenspace is in the radical. -/
theorem mem_ker_of_forall_eigenPart (hσ : ∀ g x y, C (σ g x) (σ g y) = C x y)
    {v : V} (hv : v ∈ LinearMap.BilinForm.eigenPart χ σ 1)
    (h : ∀ w ∈ LinearMap.BilinForm.eigenPart χ σ 1, C v w = 0) : v ∈ LinearMap.ker C := by
  refine LinearMap.mem_ker.2 <| LinearMap.ext fun w => ?_
  rw [← asAlgebraHom_of_mem_eigenPart hv, ← LinearMap.BilinForm.apply_asAlgebraHom_real hσ
    (mapDomain_inv_eigenIdempotent χ 1)]
  exact h _ ⟨w, rfl⟩

/-- **The signature on the eigenspace from a nonsingular Gram matrix.** -/
theorem signatureOn_eigenPart_eq_gram (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1) (hC : C.IsSymm)
    (hσ : ∀ g x y, C (σ g x) (σ g y) = C x y) (L : ι → V →ₗ[ℝ] ℝ)
    (hgen : ∀ v ∈ LinearMap.BilinForm.eigenPart χ σ 1,
      (∀ l g, L l (σ g v) = 0) → v ∈ LinearMap.ker C)
    (y : Fin n → V) (hcard : Fintype.card ι ≤ n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, A i j = ∑ k, conj (χ k : ℂ) * (C (y i) (σ k (y j)) : ℂ)) (hdet : A.det ≠ 0) :
    C.signatureOn (LinearMap.BilinForm.eigenPart χ σ 1) = 2 * hermitianSignature A := by
  classical
  set E := LinearMap.BilinForm.eigenPart χ σ 1
  set T := eigenCombination χ σ y
  set R := E ⊓ LinearMap.ker C
  have hcard0 : (0 : ℝ) < (Fintype.card G : ℝ) / 2 :=
    half_pos (Nat.cast_pos.2 Fintype.card_pos)
  have hHerm : A.IsHermitian := by
    ext i j
    rw [conjTranspose_apply, hA, hA, star_sum]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun k => ?_
    rw [Equiv.inv_apply, map_inv, Circle.coe_inv_eq_conj, star_mul', RCLike.star_def,
      Complex.conj_conj, Complex.conj_ofReal, ← hσ k (y i) (σ k⁻¹ (y j)), σ.self_inv_apply,
      hC.eq]
  have hval : ∀ c c', C (T c) (T c') = (Fintype.card G : ℝ) / 2 *
      realForm Aᵀ (fun i => c' i) c := fun c c' => by
    rw [apply_eigenCombination hχ hσ, realForm_apply]
    simp only [← hA, dotProduct, mulVec, transpose_apply, Finset.mul_sum, Pi.star_apply,
      RCLike.star_def]
    rw [Finset.sum_comm]
    refine congrArg (fun z : ℂ => _ * z.re) (Finset.sum_congr rfl fun i _ => ?_)
    exact Finset.sum_congr rfl fun j _ => by ring
  have hinj : ∀ c, T c ∈ LinearMap.ker C → c = 0 := fun c hc => by
    have h0 : ∀ c', (star c' ⬝ᵥ Aᵀ *ᵥ c).re = 0 := fun c' => by
      have := hval c c'
      rw [LinearMap.mem_ker.1 hc, LinearMap.zero_apply, realForm_apply] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hcard0.ne'
    have h1 : Aᵀ *ᵥ c = 0 := by
      have h2 := h0 (Aᵀ *ᵥ c)
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
        ← Complex.ofReal_sum, Complex.ofReal_re] at h2
      funext i
      exact Complex.normSq_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1 h2 i
          (Finset.mem_univ i))
    exact Matrix.eq_zero_of_mulVec_eq_zero (by rwa [det_transpose]) h1
  have hTinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun c hc =>
    hinj c (by rw [hc]; exact Submodule.zero_mem _)
  have hdisj : Disjoint (LinearMap.range T) R := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨c, rfl⟩ hR
    rw [hinj c hR.2, map_zero]
  have hsup : LinearMap.range T ⊔ R = E := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le (range_eigenCombination_le hχ σ y) inf_le_left)
      ?_
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) R
    rw [hdisj.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hTinj,
      Module.finrank_pi_fintype, Finset.sum_const, Complex.finrank_real_complex, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    have : finrank ℝ E ≤ finrank ℝ R + 2 * Fintype.card ι := finrank_eigenPart_le hχ L hgen
    omega
  have hR0 : ∀ x ∈ R, ∀ w, C x w = 0 := fun x hx w => by
    rw [LinearMap.mem_ker.1 hx.2, LinearMap.zero_apply]
  rw [← hsup, LinearMap.BilinForm.signatureOn_sup hC fun x _ w hw => by
    rw [hC.eq]; exact hR0 w hw x]
  have hRsig : C.signatureOn R = 0 :=
    (LinearMap.BilinForm.signatureOn_eq_of_pullback C (0 : LinearMap.BilinForm ℝ V)
      (p := R.subtype) (p' := 0) (Submodule.range_subtype _) LinearMap.range_zero fun x => by
        simpa using hR0 x x.2 x).trans (LinearMap.BilinForm.signatureOn_bot _)
  rw [hRsig, add_zero, ← Knot.CassonGordon.signatureOn_realification (B := realForm Aᵀ) hHerm
    (realForm_isSymm hHerm.transpose) fun c => ?_]
  · refine LinearMap.BilinForm.signatureOn_eq_of_pullback C (realForm Aᵀ) (p := T)
      (p' := Real.sqrt ((Fintype.card G : ℝ) / 2) • LinearMap.id) rfl ?_ fun c => ?_
    · rw [LinearMap.range_smul _ _ (Real.sqrt_pos.2 hcard0).ne', LinearMap.range_id]
    · simp only [hval, LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul,
        ← mul_assoc, Real.mul_self_sqrt hcard0.le]
  · simp only [realForm_apply, dotProduct, mulVec, transpose_apply, Finset.mul_sum,
      Pi.star_apply, RCLike.star_def]
    rw [Finset.sum_comm]
    exact congrArg Complex.re (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      ring)

/-- **Half the rank of independent isotropic vectors makes the signature vanish.** -/
theorem signatureOn_eigenPart_eq_zero (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1) (hC : C.IsSymm)
    (hσ : ∀ g x y, C (σ g x) (σ g y) = C x y) (L : ι → V →ₗ[ℝ] ℝ)
    (hgen : ∀ v ∈ LinearMap.BilinForm.eigenPart χ σ 1,
      (∀ l g, L l (σ g v) = 0) → v ∈ LinearMap.ker C)
    (y : Fin n → V) (hcard : Fintype.card ι ≤ 2 * n)
    (hiso : ∀ i j k, C (y i) (σ k (y j)) = 0)
    (hinj : ∀ c, eigenCombination χ σ y c ∈ LinearMap.ker C → c = 0) :
    C.signatureOn (LinearMap.BilinForm.eigenPart χ σ 1) = 0 := by
  classical
  set E := LinearMap.BilinForm.eigenPart χ σ 1
  set T := eigenCombination χ σ y
  set R := E ⊓ LinearMap.ker C
  have hTinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun c hc =>
    hinj c (by rw [hc]; exact Submodule.zero_mem _)
  have hdisj : Disjoint (LinearMap.range T) R := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨c, rfl⟩ hR
    rw [hinj c hR.2, map_zero]
  set P := LinearMap.range T ⊔ R
  have hPE : P ≤ E := sup_le (range_eigenCombination_le hχ σ y) inf_le_left
  have hP : finrank ℝ P = 2 * n + finrank ℝ R := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) R
    rwa [hdisj.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hTinj,
      Module.finrank_pi_fintype, Finset.sum_const, Complex.finrank_real_complex, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm n] at h
  have hP0 : ∀ x ∈ P, C x x = 0 := by
    intro x hx
    obtain ⟨_, ⟨c, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
    have hr0 : ∀ w, C r w = 0 := fun w => by rw [LinearMap.mem_ker.1 hr.2, LinearMap.zero_apply]
    simp only [map_add, LinearMap.add_apply, hr0, hC.eq (T c) r, T,
      apply_eigenCombination hχ hσ, hiso, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero,
      zero_mul, Complex.zero_re, add_zero]
  have hPE' : finrank ℝ (P.comap E.subtype) = finrank ℝ P :=
    (Submodule.comapSubtypeEquivOfLe hPE).finrank_eq
  set Q := C.toQuadraticMap.restrict E
  have hup : ∀ Q' : QuadraticForm ℝ E, (∀ x ∈ P.comap E.subtype, Q' x ≤ 0) →
      sigPos Q' + finrank ℝ P ≤ finrank ℝ E := fun Q' h => by
    rw [← hPE']
    exact QuadraticForm.sigPos_add_finrank_le_of_nonpos h
  have h1 := hup Q fun x hx => (hP0 x hx).le
  have h2 := hup (-Q) fun x hx => (neg_eq_zero.2 (hP0 x hx)).le
  rw [sigPos_neg] at h2
  have hrad : Q.radical.map E.subtype ≤ R := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, mem_ker_of_forall_eigenPart hσ x.2 fun w hw => ?_⟩
    have h0 : C (x : V) x = 0 ∧ ∀ m : E,
        C ((x : V) + m) ((x : V) + m) = C (m : V) m :=
      QuadraticMap.mem_radical_iff'.1 hx
    have hw' := h0.2 ⟨w, hw⟩
    simp only [map_add, LinearMap.add_apply, h0.1, hC.eq w (x : V), zero_add] at hw'
    show C (x : V) w = 0
    linarith
  have h3 := Submodule.finrank_mono hrad
  rw [Submodule.finrank_map_subtype_eq] at h3
  have h4 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have h5 : finrank ℝ E ≤ finrank ℝ R + 2 * Fintype.card ι := finrank_eigenPart_le hχ L hgen
  rw [LinearMap.BilinForm.signatureOn]
  show (sigPos Q : ℤ) - sigNeg Q = 0
  have : sigPos Q = sigNeg Q := by
    omega
  rw [this, sub_self]

end FarTopology.CG
