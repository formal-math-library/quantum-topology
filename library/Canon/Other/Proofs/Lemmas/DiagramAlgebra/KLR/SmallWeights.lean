import Canon.Other.Proofs.DiagramAlgebra.KLR.DividedPower
import Canon.Other.Proofs.DiagramAlgebra.KLR.Concat
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.PolynomialRepresentation
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# KLR algebras on at most one strand

`R(0)` is the ground ring in degree `0` and `R(i)` is a polynomial ring in the dot.
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ν : I →₀ ℕ}

/-- A non-zero element has at most one degree. -/
lemma degree_unique {r : KLRAlgebra P ν} {m n : ℤ} (hm : r ∈ degreePiece P ν m)
    (hn : r ∈ degreePiece P ν n) (hr : r ≠ 0) : m = n := by
  by_contra h
  rw [mem_degreePiece] at hm hn
  have := congrArg (fun z : AddMonoidAlgebra _ ℤ => z.coeff m) (hm.symm.trans hn)
  simp [Ne.symm h] at this
  exact hr this

/-- Two sequences of weight `0` are equal. -/
lemma Seq.eq_of_weight_zero (h : ν = 0) (s t : Seq ν) : s = t := by
  subst h
  have hs : size (0 : I →₀ ℕ) = 0 := by simp [size]
  exact Seq.ext <| by
    rw [List.length_eq_zero_iff.1 (s.length_eq.trans hs),
      List.length_eq_zero_iff.1 (t.length_eq.trans hs)]

/-- `R(0)` is the ground ring. -/
theorem algebraMap_bijective_of_weight_zero (h : ν = 0) :
    Function.Bijective (algebraMap k (KLRAlgebra P ν)) := by
  subst h
  let s₀ : Seq (0 : I →₀ ℕ) := ⟨[], by simp⟩
  refine ⟨fun a b h => ?_, fun r => ?_⟩
  · have h' := congrFun (LinearMap.congr_fun (congrArg (polynomialRepresentation P _) h)
      (Pi.single s₀ (1 : MvPolynomial ℕ k))) s₀
    simpa [AlgHom.commutes, MvPolynomial.smul_eq_C_mul] using h'
  · have hs : size (0 : I →₀ ℕ) = 0 := by simp [size]
    induction r using KLR.induction with
    | algebraMap r => exact ⟨r, rfl⟩
    | e s =>
      refine ⟨1, ?_⟩
      rw [map_one, ← sum_e P,
        Fintype.sum_eq_single s fun t ht => absurd (Seq.eq_of_weight_zero rfl t s) ht]
    | x a => exact ⟨0, by rw [map_zero, x_out P (by omega)]⟩
    | tau a => exact ⟨0, by rw [map_zero, tau_out P (by omega)]⟩
    | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩
    | mul a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' * b', map_mul _ _ _⟩

lemma mem_degreePiece_zero_of_weight_zero (h : ν = 0) (r : KLRAlgebra P ν) :
    r ∈ degreePiece P ν 0 := by
  obtain ⟨c, rfl⟩ := (algebraMap_bijective_of_weight_zero P h).2 r
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (SetLike.GradedOne.one_mem (A := degreePiece P ν))

/-- `R(0)` lives in degree zero. -/
lemma degreePiece_of_weight_zero (h : ν = 0) (n : ℤ) :
    degreePiece P ν n = if n = 0 then ⊤ else ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [if_true]
    exact eq_top_iff.2 fun r _ => mem_degreePiece_zero_of_weight_zero P h r
  · simp only [if_neg hn]
    refine (Submodule.eq_bot_iff _).2 fun r hr => ?_
    by_contra hr0
    exact hn (degree_unique P hr (mem_degreePiece_zero_of_weight_zero P h r) hr0)

section oneStrand

variable {i : I} (h : ν = Finsupp.single i 1)

include h

/-- On one strand the powers of the dot form a basis: `R(i) = k[x]`. -/
theorem aeval_x_bijective :
    Function.Bijective (Polynomial.aeval (R := k) (x P ν 0)) := by
  subst h
  refine ⟨fun p p' h => ?_, fun r => ?_⟩
  · let ev : KLRAlgebra P (Finsupp.single i 1) → MvPolynomial ℕ k := fun r =>
      polynomialRepresentation P _ r (Pi.single (Seq.const i 1) 1) (Seq.const i 1)
    have hev (q : Polynomial k) :
        ev (Polynomial.aeval (x P (Finsupp.single i 1) 0) q) = q.aeval (MvPolynomial.X 0) := by
      induction q using Polynomial.induction_on' with
      | add q q' hq hq' => simp only [ev, map_add] at *; simp [hq, hq']
      | monomial n c =>
        simp only [ev, Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes]
        have hn (m : ℕ) : (polynomialRepresentation P _ (x P (Finsupp.single i 1) 0) ^ m)
            (Pi.single (Seq.const i 1) (1 : MvPolynomial ℕ k)) =
              Pi.single (Seq.const i 1) (MvPolynomial.X 0 ^ m) := by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', Module.End.mul_apply, ih, polynomialRepresentation_x P (by simp),
              pow_succ']
        simp [hn, Algebra.smul_def]
    have h' := congrArg ev h
    rw [hev, hev] at h'
    have hinj : Function.LeftInverse
        (MvPolynomial.aeval (R := k) fun _ : ℕ => (Polynomial.X : Polynomial k))
        (fun q : Polynomial k => q.aeval (MvPolynomial.X 0 : MvPolynomial ℕ k)) := fun q => by
      induction q using Polynomial.induction_on' with
      | add q q' hq hq' => simp_all
      | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    exact hinj.injective h'
  · induction r using KLR.induction with
    | algebraMap r => exact ⟨Polynomial.C r, Polynomial.aeval_C _ _⟩
    | e s => exact ⟨1, by rw [map_one, Seq.eq_const s, e_const]⟩
    | x a =>
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
      · exact ⟨0, by rw [map_zero, x_out P (by rw [size_single]; omega)]⟩
    | tau a => exact ⟨0, by rw [map_zero, tau_out P (by simp)]⟩
    | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩
    | mul a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' * b', map_mul _ _ _⟩

lemma x_pow_mem_degreePiece (m : ℕ) : x P ν 0 ^ m ∈ degreePiece P ν ((m : ℤ) * D.dot i i) := by
  subst h
  simpa using SetLike.pow_mem_graded m (x_mem_degreePiece_single P (i := i) (m := 1) 0)

/-- The homogeneous parts of `R(i)`: one power of the dot in degree `m (i · i)`. -/
theorem degreePiece_oneStrand (n : ℤ) :
    degreePiece P ν n = Submodule.span k
      ((fun m : ℕ => x P ν 0 ^ m) '' {m | (m : ℤ) * D.dot i i = n}) := by
  refine le_antisymm (fun r hr => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨p, rfl⟩ := (aeval_x_bijective P h).2 r
    have key : ∀ q : Polynomial k,
        (degreeMap P ν (Polynomial.aeval (x P ν 0) q)).coeff n ∈ Submodule.span k
          ((fun m : ℕ => x P ν 0 ^ m) '' {m | (m : ℤ) * D.dot i i = n}) := fun q => by
      induction q using Polynomial.induction_on' with
      | add q q' hq hq' => simpa using add_mem hq hq'
      | monomial m c =>
        rw [Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul,
          (mem_degreePiece P ν).1 (x_pow_mem_degreePiece P h m)]
        rcases eq_or_ne ((m : ℤ) * D.dot i i) n with hm | hm
        · rw [hm]
          simpa [-CartanDatum.dot_self] using Submodule.smul_mem _ c (Submodule.subset_span
            (Set.mem_image_of_mem (fun m : ℕ => x P ν 0 ^ m) hm))
        · simp [hm, -CartanDatum.dot_self]
    have h' := key p
    rwa [(mem_degreePiece P ν).1 hr, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h'
  · rintro _ ⟨m, hm, rfl⟩
    exact hm ▸ x_pow_mem_degreePiece P h m

lemma x_pow_ne_zero [Nontrivial k] (m : ℕ) : x P ν 0 ^ m ≠ 0 := fun h0 => by
  have := (aeval_x_bijective P h).1 (show Polynomial.aeval (x P ν 0) (Polynomial.X ^ m) =
    Polynomial.aeval (x P ν 0) (0 : Polynomial k) by simpa using h0)
  simpa using congrArg (fun q : Polynomial k => q.coeff m) this

/-- The graded dimension of `R(i)` is `1 + q ^ (i · i) + q ^ (2 (i · i)) + ⋯`. -/
theorem finrank_degreePiece_oneStrand {k : Type v} [Field k] (P : KLRParameters D k) (n : ℤ) :
    Module.finrank k (degreePiece P ν n) = if 0 ≤ n ∧ D.dot i i ∣ n then 1 else 0 := by
  have hd : (0 : ℤ) < D.dot i i := by simp [D.d_pos i]
  split_ifs with hn
  · obtain ⟨⟨c, rfl⟩, hc⟩ := (⟨hn.2, hn.1⟩ : D.dot i i ∣ n ∧ 0 ≤ n)
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_mul_nonneg_right hc hd)
    have hS : {j : ℕ | (j : ℤ) * D.dot i i = D.dot i i * m} = {m} := by
      ext j
      rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, mul_comm (D.dot i i)]
      exact ⟨fun hj => by exact_mod_cast mul_right_cancel₀ hd.ne' hj, fun hj => hj ▸ rfl⟩
    rw [degreePiece_oneStrand P h, hS, Set.image_singleton]
    exact finrank_span_singleton (x_pow_ne_zero P h m)
  · have hS : {j : ℕ | (j : ℤ) * D.dot i i = n} = ∅ := Set.eq_empty_iff_forall_notMem.2
      fun j hj => hn ⟨hj ▸ mul_nonneg (Int.natCast_nonneg j) hd.le, hj ▸ dvd_mul_left _ _⟩
    rw [degreePiece_oneStrand P h, hS, Set.image_empty, Submodule.span_empty, finrank_bot]

end oneStrand

/-- Juxtaposition with no strands has the unit as its unit idempotent. -/
lemma concatUnit_zero_right (ν : I →₀ ℕ) : concatUnit P ν 0 = 1 := by
  rw [concatUnit, ← sum_e P]
  let t₀ : Seq (0 : I →₀ ℕ) := ⟨[], by simp⟩
  rw [Finset.sum_comm, Fintype.sum_eq_single t₀
    fun t ht => absurd (Seq.eq_of_weight_zero rfl t t₀) ht]
  refine Fintype.sum_bijective (fun s : Seq ν => s.append t₀) ⟨fun s s' hs =>
    (Seq.append_injective hs).1, fun u => ⟨⟨u.1, by rw [u.2, add_zero]⟩, Seq.ext ?_⟩⟩ _ _
    fun s => rfl
  simp [t₀]

end Canon.KLR
