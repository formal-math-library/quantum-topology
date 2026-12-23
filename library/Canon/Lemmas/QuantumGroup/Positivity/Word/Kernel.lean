/-
The classes of a word by a basis over the symmetric polynomials.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Word.Null
import Canon.Lemmas.QuantumGroup.Positivity.Word.Retraction

/-!
# The classes of a word as a quotient of copies of its module

In the ring of the configuration of a word a symmetric polynomial has one class in either set of
coordinates.  For a basis of the polynomials over the symmetric ones, placed at the second set,
every class of the word is the sum of the basis times polynomials in the line layer at the first
set, and such a sum vanishes exactly when all these polynomials lie in the null space of the
word.

## Main results

* `QuantumGroup.PositivityRoute.lineLift`, `QuantumGroup.PositivityRoute.wordClass_symmetric`
* `QuantumGroup.PositivityRoute.exists_wordClass_eq_sum`
* `QuantumGroup.PositivityRoute.wordClass_sum_eq_zero_iff`
-/

open Finset HodgeRiemann MvPolynomial

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ} (w : Word ν)
  {N : ℕ}

variable (ν) in
/-- A polynomial in the line layer, at the coordinates of the first chain. -/
noncomputable def lineLift :
    Polynomial (Pol ν) →ₐ[ℝ] Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ) :=
  Polynomial.mapAlgHom (rename Sum.inl)

omit [Fintype I] [LinearOrder I] in
theorem lineLift_C (a : Pol ν) : lineLift ν (Polynomial.C a) = Polynomial.C (rename Sum.inl a) := by
  simp [lineLift]

theorem wordTrace_lineLift_mul (m : Polynomial (Pol ν)) (v : Pol ν) :
    wordTrace C w N (lineLift ν m * Polynomial.C (rename Sum.inr v)) =
      ((cascadeSign ν : ℤ) : ℝ) *
        (lineTrace C w m * alternate ν v).coeff (topExponent ν N) := by
  rw [wordTrace, mul_comm (lineLift ν m), ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic,
    Polynomial.coeff_smul, smul_eq_mul, wordRelation, lineLift, Polynomial.coe_mapAlgHom,
    AlgHom.toRingHom_eq_coe, ← Polynomial.map_modByMonic _ (relation_monic_mem C w).1,
    Polynomial.coeff_map, mul_comm (rename Sum.inr v), RingHom.coe_coe,
    antisymmetrise_rename_mul, antisymmetrise_rename_inr, lineTrace_apply]

omit [Fintype I] [LinearOrder I] in
/-- Every polynomial in the line layer over both sets of coordinates is a sum of products of one
at the first set and one at the second. -/
theorem induction_lineLift {P : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ) → Prop}
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ g v, P (lineLift ν g * Polynomial.C (rename Sum.inr v)))
    (q : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) : P q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => exact hadd a b ha hb
  | monomial k a =>
    induction a using MvPolynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
    | monomial d r =>
      let e := Finsupp.sumFinsuppEquivProdFinsupp d
      have hd : Finsupp.mapDomain Sum.inl e.1 + Finsupp.mapDomain Sum.inr e.2 = d := by
        ext v
        rcases v with v | v <;>
          simp [e, Finsupp.mapDomain_apply Sum.inl_injective,
            Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
      convert hmul (Polynomial.C (monomial e.1 r) * Polynomial.X ^ k) (monomial e.2 1) using 1
      rw [map_mul, map_pow, lineLift_C, show lineLift ν Polynomial.X = Polynomial.X by
        simp [lineLift], mul_right_comm, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
        rename_monomial, rename_monomial, monomial_mul, mul_one, hd]

/-- A class of the word vanishes when it pairs to zero with the products of the two sets. -/
theorem wordClass_eq_zero_of_forall (hN : 0 < N)
    (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ))
    (h : ∀ g v, (wordLefschetz C w N).deg (wordClass C w N f *
      wordClass C w N (lineLift ν g * Polynomial.C (rename Sum.inr v))) = 0) :
    wordClass C w N f = 0 := by
  refine (wordClass_eq_zero_iff C w hN f).2 fun q => ?_
  rw [← deg_wordClass C w hN, map_mul]
  induction q using induction_lineLift with
  | hadd a b ha hb => rw [map_add, mul_add, map_add, ha, hb, add_zero]
  | hmul g v => exact h g v

theorem deg_wordClass_mul (hN : 0 < N) (m g : Polynomial (Pol ν)) (a v : Pol ν) :
    (wordLefschetz C w N).deg (wordClass C w N (Polynomial.C (rename Sum.inr a) * lineLift ν m) *
        wordClass C w N (lineLift ν g * Polynomial.C (rename Sum.inr v))) =
      ((cascadeSign ν : ℤ) : ℝ) *
        (lineTrace C w (m * g) * alternate ν (a * v)).coeff (topExponent ν N) := by
  have h : Polynomial.C (rename Sum.inr a) * lineLift ν m *
      (lineLift ν g * Polynomial.C (rename Sum.inr v)) =
        lineLift ν (m * g) * Polynomial.C (rename Sum.inr (a * v)) := by
    rw [map_mul (lineLift ν), map_mul (rename Sum.inr), map_mul Polynomial.C,
      mul_comm (Polynomial.C (rename Sum.inr a)), mul_mul_mul_comm]
  rw [← map_mul (wordClass C w N), h, deg_wordClass C w hN, wordTrace_lineLift_mul C w]

/-- A symmetric polynomial has one class at the first and at the second set of coordinates. -/
theorem wordClass_symmetric (hN : 0 < N) {s : Pol ν} (hs : s ∈ symmetricPart ν) :
    wordClass C w N (Polynomial.C (rename Sum.inr s)) =
      wordClass C w N (Polynomial.C (rename Sum.inl s)) := by
  rw [← sub_eq_zero, ← map_sub]
  refine wordClass_eq_zero_of_forall C w hN _ fun g v => ?_
  have h1 := deg_wordClass_mul C w hN 1 g s v
  have h2 := deg_wordClass_mul C w hN (Polynomial.C s) g 1 v
  rw [map_one (lineLift ν), mul_one, one_mul] at h1
  rw [map_one (rename _), Polynomial.C_1, one_mul, one_mul, lineLift_C,
    ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at h2
  rw [map_sub, sub_mul, map_sub, h1, h2, alternate_mul hs, mul_left_comm, mul_assoc, sub_self]

/-- The relation of the word has class zero. -/
theorem wordClass_relation (hN : 0 < N) :
    wordClass C w N (lineLift ν (relation C ν w)) = 0 := by
  refine wordClass_eq_zero_of_forall C w hN _ fun g v => ?_
  have h := deg_wordClass_mul C w hN (relation C ν w) g 1 v
  rw [map_one (rename _), Polynomial.C_1, one_mul, lineTrace_apply,
    (Polynomial.modByMonic_eq_zero_iff_dvd (relation_monic_mem C w).1).2 (dvd_mul_right _ _)] at h
  simpa using h

variable {ι : Type} [Fintype ι] {U : ι → Pol ν} {c : ι → Module.End ℝ (Pol ν)}

/-- The classes of the word are the sums of the basis times the polynomials in the line layer. -/
theorem exists_wordClass_eq_sum (hN : 0 < N) (h₁ : ∀ f, ∑ j, U j * c j f = f)
    (h₃ : ∀ j f, c j f ∈ symmetricPart ν) (f : Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ)) :
    ∃ m : ι → Polynomial (Pol ν), wordClass C w N f =
      wordClass C w N (∑ j, Polynomial.C (rename Sum.inr (U j)) * lineLift ν (m j)) := by
  induction f using induction_lineLift with
  | hadd a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨m', hm'⟩ := hb
    exact ⟨m + m', by simp [hm, hm', mul_add, sum_add_distrib]⟩
  | hmul g v =>
    refine ⟨fun j => g * Polynomial.C (c j v), ?_⟩
    conv_lhs => rw [← h₁ v]
    simp only [map_sum, map_mul, mul_sum, lineLift_C, wordClass_symmetric C w hN (h₃ _ v)]
    exact sum_congr rfl fun j _ => by ring

variable [DecidableEq ι]

/-- A sum of the basis times polynomials in the line layer has class zero exactly when all of
these lie in the null space. -/
theorem wordClass_sum_eq_zero_iff (hN : 0 < N) (h₂ : ∀ i j, c i (U j) = if i = j then 1 else 0)
    (h₃ : ∀ j f, c j f ∈ symmetricPart ν)
    (h₄ : ∀ j, ∀ p ∈ symmetricPart ν, ∀ f, c j (p * f) = p * c j f)
    (m : ι → Polynomial (Pol ν)) :
    wordClass C w N (∑ j, Polynomial.C (rename Sum.inr (U j)) * lineLift ν (m j)) = 0 ↔
      ∀ j, m j ∈ wordNull C w N := by
  constructor
  · intro h k
    obtain ⟨V, hV⟩ := exists_dual_family h₂ h₃ h₄
    refine (mem_wordNull C w).2 fun g => ?_
    have h0 : (wordLefschetz C w N).deg
        (wordClass C w N (∑ j, Polynomial.C (rename Sum.inr (U j)) * lineLift ν (m j)) *
          wordClass C w N (lineLift ν g * Polynomial.C (rename Sum.inr (V k)))) = 0 := by
      rw [h, zero_mul, map_zero]
    rw [map_sum, sum_mul, map_sum, sum_eq_single k
      (fun j _ hj => by rw [deg_wordClass_mul C w hN, hV, if_neg hj]; simp)
      (fun hk => absurd (mem_univ k) hk), deg_wordClass_mul C w hN, hV, if_pos rfl] at h0
    rw [mul_comm (levelVandermonde ν)]
    refine (mul_eq_zero.1 h0).resolve_left ?_
    simp
  · intro hm
    refine wordClass_eq_zero_of_forall C w hN _ fun g v => ?_
    rw [map_sum, sum_mul, map_sum]
    refine sum_eq_zero fun j _ => ?_
    obtain ⟨t, -, ht⟩ := exists_alternate_eq (U j * v)
    rw [deg_wordClass_mul C w hN, ht, mul_left_comm (lineTrace C w _),
      mem_coordNull.1 (lineTrace_mem_coordNull C w (hm j) g) t, mul_zero]

end QuantumGroup.PositivityRoute
