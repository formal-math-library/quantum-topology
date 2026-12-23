/-
Triangular changes of variables of a polynomial ring.
-/
import Canon.Lemmas.RingTheory.MvPolynomial.MonicSequence
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Triangular changes of variables

If each `s i` involves only variables of index below `i`, then `X i ↦ X i - s i` is an
automorphism of the polynomial ring.  Hence the zero locus of some of the `X i - s i` is the affine
space on the other variables, and in any order these equations form a weakly regular sequence.

## Main results

* `MvPolynomial.exists_algEquiv_X_sub`: the automorphism.
* `MvPolynomial.exists_algEquiv_quotient_triangular`: the zero locus.
* `MvPolynomial.isWeaklyRegular_ofFn_triangular`: the equations are weakly regular.
-/

noncomputable section

namespace MvPolynomial

variable {R : Type*} [CommRing R] {σ : Type*} {A : Type*} [CommRing A] [Algebra R A]

/-- Evaluations which agree on a set of variables agree on the polynomials in them. -/
theorem aeval_eq_aeval_of_mem_supported {S : Set σ} {p : MvPolynomial σ R}
    (hp : p ∈ supported R S) {f g : σ → A} (h : ∀ i ∈ S, f i = g i) :
    aeval f p = aeval g p := by
  rw [supported_eq_range_rename] at hp
  obtain ⟨q, rfl⟩ := hp
  simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, aeval_rename]
  exact congrArg (fun v => aeval v q) (funext fun i => h i.1 i.2)

variable {n : ℕ}

/-- A triangular substitution is an automorphism. -/
theorem exists_algEquiv_X_sub (s : Fin n → MvPolynomial (Fin n) R)
    (hs : ∀ i, s i ∈ supported R {k | k < i}) :
    ∃ θ : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R, ∀ i, θ (X i) = X i - s i := by
  have hg (k : ℕ) : ∃ g : Fin n → MvPolynomial (Fin n) R,
      ∀ i : Fin n, (i : ℕ) < k → g i = X i + aeval g (s i) := by
    induction k with
    | zero => exact ⟨X, fun i h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨g, hg⟩ := ih
      let g' : Fin n → MvPolynomial (Fin n) R := fun i =>
        if (i : ℕ) = k then X i + aeval g (s i) else g i
      refine ⟨g', fun i hi => ?_⟩
      have he : aeval g' (s i) = aeval g (s i) :=
        aeval_eq_aeval_of_mem_supported (hs i) fun l hl =>
          if_neg (by have : (l : ℕ) < i := hl; omega)
      rw [he]
      simp only [g']
      split_ifs with h
      · rfl
      · exact hg i (by omega)
  obtain ⟨g, hg⟩ := hg n
  refine ⟨AlgEquiv.ofAlgHom (aeval fun i => X i - s i) (aeval g) ?_
    (algHom_ext fun i => ?_), fun i => aeval_X _ _⟩
  · refine algHom_ext fun i => ?_
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [AlgHom.comp_apply, aeval_X, hg i i.2, map_add, aeval_X, AlgHom.id_apply,
        ← AlgHom.comp_apply, comp_aeval,
        aeval_eq_aeval_of_mem_supported (hs i) (g := X) (fun l hl => by
          simpa using ih l hl), aeval_X_left_apply, sub_add_cancel]
  · rw [AlgHom.comp_apply, aeval_X, map_sub, aeval_X, AlgHom.id_apply, hg i i.2,
      add_sub_cancel_right]

variable (I : Set (Fin n)) (s : Fin n → MvPolynomial (Fin n) R)

/-- The zero locus of triangular equations is the affine space on the other variables. -/
theorem exists_algEquiv_quotient_triangular [DecidablePred (· ∈ I)]
    (hs : ∀ i ∈ I, s i ∈ supported R {k | k < i}) :
    ∃ e : (MvPolynomial (Fin n) R ⧸ Ideal.span ((fun i => X i - s i) '' I)) ≃ₐ[R]
        MvPolynomial {k // k ∉ I} R,
      ∀ k : {k // k ∉ I}, e (Ideal.Quotient.mk _ (X k.1)) = X k := by
  obtain ⟨θ, hθ⟩ := exists_algEquiv_X_sub (fun i => if i ∈ I then s i else 0) fun i => by
    split_ifs with h
    · exact hs i h
    · exact zero_mem _
  let π : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial {k // k ∉ I} R :=
    aeval fun k => if h : k ∈ I then 0 else X ⟨k, h⟩
  let φ := π.comp θ.symm.toAlgHom
  have hφ (k : Fin n) : φ (X k - if k ∈ I then s k else 0) = π (X k) := by
    rw [← hθ]
    exact congrArg π (θ.symm_apply_apply _)
  have hφI (i : Fin n) (hi : i ∈ I) : φ (X i - s i) = 0 := by
    simpa [π, hi] using hφ i
  have hφX (k : {k // k ∉ I}) : φ (X k.1) = X k := by
    simpa [π, k.2] using hφ k.1
  let J := Ideal.span ((fun i => X i - s i) '' I)
  let φ' : (MvPolynomial (Fin n) R ⧸ J) →ₐ[R] MvPolynomial {k // k ∉ I} R :=
    Ideal.Quotient.liftₐ J φ fun p hp => by
      have hle : J ≤ RingHom.ker φ.toRingHom := Ideal.span_le.2 <| by
        rintro _ ⟨i, hi, rfl⟩
        exact hφI i hi
      exact hle hp
  let ψ : MvPolynomial {k // k ∉ I} R →ₐ[R] MvPolynomial (Fin n) R ⧸ J :=
    (Ideal.Quotient.mkₐ R J).comp (rename Subtype.val)
  have hψ (k : {k // k ∉ I}) : ψ (X k) = Ideal.Quotient.mk J (X k.1) := by simp [ψ]
  have h1 : φ'.comp ψ = AlgHom.id R _ := algHom_ext fun k => by
    show φ' (ψ (X k)) = X k
    rw [hψ]
    exact hφX k
  have h2 : ψ.comp φ' = AlgHom.id R _ := by
    refine Ideal.Quotient.algHom_ext R (AlgHom.ext fun p => ?_)
    obtain ⟨p, rfl⟩ := θ.surjective p
    show ψ (φ (θ p)) = Ideal.Quotient.mk J (θ p)
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← algebraMap_eq, AlgEquiv.commutes, φ.commutes, ψ.commutes]
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul θ, map_mul φ, map_mul ψ, map_mul (Ideal.Quotient.mk J), hp, hθ]
      congr 1
      rcases em (k ∈ I) with hk | hk
      · rw [if_pos hk, hφI k hk, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span (Set.mem_image_of_mem _ hk))).symm
      · rw [if_neg hk, sub_zero, hφX ⟨k, hk⟩, hψ ⟨k, hk⟩]
  exact ⟨AlgEquiv.ofAlgHom φ' ψ h1 h2, hφX⟩

/-- Triangular equations in distinct variables, in any order, are weakly regular. -/
theorem isWeaklyRegular_ofFn_triangular {m : ℕ} (v : Fin m → Fin n) (hv : Function.Injective v)
    (t : Fin m → MvPolynomial (Fin n) R) (ht : ∀ a, t a ∈ supported R {k | k < v a}) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) R)
      (List.ofFn fun a => X (v a) - t a) := by
  classical
  let s (i : Fin n) : MvPolynomial (Fin n) R := if h : ∃ a, v a = i then t h.choose else 0
  have hsv (a : Fin m) : s (v a) = t a := by
    have h : ∃ b, v b = v a := ⟨a, rfl⟩
    simp only [s, dif_pos h]
    rw [hv h.choose_spec]
  obtain ⟨θ, hθ⟩ := exists_algEquiv_X_sub s fun i => by
    by_cases h : ∃ a, v a = i
    · obtain ⟨a, rfl⟩ := h
      exact hsv a ▸ ht a
    · simp [s, dif_neg h]
  have hF (a : Fin m) : θ.symm (X (v a) - t a) = X (v a) := by
    rw [← hsv, ← hθ, AlgEquiv.symm_apply_apply]
  refine isWeaklyRegular_ofFn_of_monic θ.symm _ v
    (fun a => ⟨1, 0, fun _ => zero_mem _, by simp [hF]⟩) fun a b hba => ?_
  rw [hF, supported]
  exact Algebra.subset_adjoin ⟨v b, fun h => hba.ne (hv h), rfl⟩

end MvPolynomial
