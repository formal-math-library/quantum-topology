import Canon.Other.Proofs.KnotPolynomial.RecurrencePolynomial
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.Interval.Set.Basic

/-!
# Division in the localised quantum torus

Inverting the nonzero polynomials in `M` makes the quantum torus Euclidean in `L`: modulo an
operator with invertible extreme coefficients in `L`-degrees `0` and `d` every operator reduces to
one supported in degrees `0, …, d - 1`. Hence an annihilator of least degree of a sequence
generates the extended recurrence ideal, and recurrence polynomials are unique up to factors in
`M`. In particular every left ideal of it is principal.
-/

noncomputable section

open Polynomial SkewMonoidAlgebra LaurentPolynomial

namespace Canon

variable {R : Type*} [CommRing R] [IsDomain R]

lemma ratFuncScale_injective (u : Rˣ) : Function.Injective (ratFuncScale u) :=
  (ratFuncScale u).injective

namespace QuantumTorus

lemma coeffToRatFunc_toLaurent (p : R[X]) :
    coeffToRatFunc (Polynomial.toLaurent p) = algebraMap R[X] (RatFunc R) p := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [coeffToRatFunc, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X]

lemma coeffToRatFunc_injective : Function.Injective (coeffToRatFunc (R := R)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨n, p', hp'⟩ := LaurentPolynomial.exists_T_pow p
  have h : algebraMap R[X] (RatFunc R) p' = 0 := by
    rw [← coeffToRatFunc_toLaurent, hp', map_mul, hp, zero_mul]
  have h' : p * T (n : ℤ) = 0 := by
    rw [← hp', (map_eq_zero_iff _ (RatFunc.algebraMap_injective R)).1 h, map_zero]
  exact (isUnit_T (n : ℤ)).mul_left_eq_zero.1 h'

variable (q : Rˣ)

lemma coeff_toLocalized (P : QuantumTorus R q) (g : QShift q ℤ) :
    (toLocalized q P).coeff g = coeffToRatFunc (P.coeff g) := by
  classical
  induction P using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single k a =>
    rw [show SkewMonoidAlgebra.single k a = term q a k.exp by rw [term, QShift.of_exp],
      toLocalized_term, term, coeff_single_apply, coeff_single_apply]
    split_ifs <;> simp
  | add P P' hP hP' => simp [hP, hP']

lemma toLocalized_injective : Function.Injective (toLocalized (R := R) q) := fun P P' h =>
  SkewMonoidAlgebra.ext fun g => coeffToRatFunc_injective (by
    rw [← coeff_toLocalized, ← coeff_toLocalized, h])

/-- A polynomial in `M` as an element of the localised quantum torus. -/
def polynomialInM (g : R[X]) : LocalizedQuantumTorus R q :=
  single 1 (algebraMap R[X] (RatFunc R) g)

lemma toLocalized_polynomial (g : R[X]) :
    toLocalized q (term q (Polynomial.toLaurent g) 0) = polynomialInM q g := by
  rw [toLocalized_term, coeffToRatFunc_toLaurent, QShift.of_zero]
  rfl

lemma polynomialInM_mul (g g' : R[X]) :
    polynomialInM q (g * g') = polynomialInM q g * polynomialInM q g' := by
  simp [polynomialInM]

lemma exists_polynomial_mul_mem_range (X : LocalizedQuantumTorus R q) :
    ∃ (g : R[X]) (P : QuantumTorus R q),
      g ≠ 0 ∧ toLocalized q P = polynomialInM q g * X := by
  induction X using SkewMonoidAlgebra.induction_on with
  | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
  | single k x =>
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R[X]) x
    refine ⟨b, term q (Polynomial.toLaurent a) k.exp, nonZeroDivisors.coe_ne_zero b, ?_⟩
    rw [toLocalized_term, coeffToRatFunc_toLaurent, QShift.of_exp, polynomialInM,
      single_mul_single, one_mul, one_smul, IsLocalization.mk'_spec']
  | add X X' hX hX' =>
    obtain ⟨g, P, hg, hP⟩ := hX
    obtain ⟨g', P', hg', hP'⟩ := hX'
    refine ⟨g' * g, term q (Polynomial.toLaurent g') 0 * P +
      term q (Polynomial.toLaurent g) 0 * P', mul_ne_zero hg' hg, ?_⟩
    rw [map_add, map_mul, map_mul, toLocalized_polynomial, toLocalized_polynomial, hP, hP',
      mul_add, ← mul_assoc, ← mul_assoc, polynomialInM_mul q g' g, ← polynomialInM_mul q g g',
      mul_comm g g', polynomialInM_mul]

/-- An element is supported in the `L`-degrees `0, …, d - 1`. -/
def InWindow {k : Type*} [Zero k] (d : ℕ) (X : SkewMonoidAlgebra k (QShift q ℤ)) : Prop :=
  ∀ g : QShift q ℤ, X.coeff g ≠ 0 → 0 ≤ g.exp ∧ g.exp < d

lemma single_one_mul_single (c : RatFunc R) (j : ℤ) (b : RatFunc R) :
    (single 1 c * single (QShift.of q j) b : LocalizedQuantumTorus R q) =
      single (QShift.of q j) (c * b) := by
  simp

/-- Division by an operator whose coefficients in degrees `0` and `d` are nonzero and whose other
degrees lie between them. -/
theorem exists_sub_mul_inWindow {A : LocalizedQuantumTorus R q} {d : ℕ}
    (hA : ∀ g : QShift q ℤ, A.coeff g ≠ 0 → 0 ≤ g.exp ∧ g.exp ≤ d)
    (h0 : A.coeff 1 ≠ 0) (hd : A.coeff (QShift.of q (d : ℤ)) ≠ 0)
    (X : LocalizedQuantumTorus R q) : ∃ Q, InWindow q d (X - Q * A) := by
  classical
  have window_add : ∀ {Y Y' : LocalizedQuantumTorus R q}, InWindow q d Y → InWindow q d Y' →
      InWindow q d (Y + Y') := fun {Y Y'} hY hY' g hg => by
    by_cases h : Y.coeff g = 0
    · exact hY' g (by simpa [h] using hg)
    · exact hY g h
  have window_smul : ∀ (c : RatFunc R) {Y : LocalizedQuantumTorus R q}, InWindow q d Y →
      InWindow q d (single 1 c * Y) := fun c {Y} hY g hg => hY g fun h => hg (by simp [h])
  have neg_exp : ∀ (j : ℤ) (g : QShift q ℤ), ((QShift.of q j)⁻¹ * g).exp = g.exp - j :=
    fun j g => by
      change (QShift.of q j)⁻¹.exp + g.exp = g.exp - j
      change -j + g.exp = g.exp - j
      ring
  have exp_inj : ∀ {g : QShift q ℤ} {j : ℤ}, g.exp = j → g = QShift.of q j := fun h => by
    rw [← h, QShift.of_exp]
  have h1 : ∃ Q, InWindow q d (1 - Q * A) := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · refine ⟨single 1 (A.coeff 1)⁻¹, fun g hg => absurd ?_ hg⟩
      by_cases h : A.coeff g = 0
      · by_cases hg1 : g = 1
        · exact absurd (hg1 ▸ h) h0
        · simp [h, SkewMonoidAlgebra.coeff_one, Ne.symm hg1]
      · have hg1 : g = 1 := exp_inj (j := 0) (by have := hA g h; lia)
        subst hg1
        simp [SkewMonoidAlgebra.coeff_one, h0]
    · refine ⟨0, fun g hg => ?_⟩
      have hg1 : g = 1 := by
        by_contra hne
        exact hg (by simp [SkewMonoidAlgebra.coeff_one, Ne.symm hne])
      subst hg1
      simp [hdpos]
  have hup : ∀ Y : LocalizedQuantumTorus R q, InWindow q d Y →
      ∃ Q, InWindow q d (single (QShift.of q 1) 1 * Y - Q * A) := by
    intro Y hY
    set c := (single (QShift.of q 1) 1 * Y).coeff (QShift.of q (d : ℤ)) *
      (A.coeff (QShift.of q (d : ℤ)))⁻¹ with hc
    refine ⟨single 1 c, fun g hg => ?_⟩
    by_cases hgd : g.exp = d
    · rw [exp_inj hgd] at hg
      exact absurd (by simp [hc, hd]) hg
    by_cases hY' : Y.coeff ((QShift.of q 1)⁻¹ * g) = 0
    · have hA' : A.coeff g ≠ 0 := fun h => hg (by simp [h, hY'])
      have := hA g hA'
      lia
    · have := hY _ hY'
      rw [neg_exp] at this
      lia
  have hdown : ∀ Y : LocalizedQuantumTorus R q, InWindow q d Y →
      ∃ Q, InWindow q d (single (QShift.of q (-1)) 1 * Y - Q * A) := by
    intro Y hY
    refine ⟨single (QShift.of q (-1))
      ((single (QShift.of q (-1)) 1 * Y).coeff (QShift.of q (-1)) *
        (ratFuncScale (q ^ (-1 : ℤ)) (A.coeff 1))⁻¹), fun g hg => ?_⟩
    by_cases hgd : g.exp = -1
    · rw [exp_inj hgd] at hg
      have h0' : ratFuncScale q⁻¹ (A.coeff 1) ≠ 0 :=
        (map_ne_zero_iff _ (ratFuncScale_injective _)).2 h0
      exact absurd (by simp [QShift.smul_ratFunc_def, h0']) hg
    by_cases hY' : Y.coeff ((QShift.of q (-1))⁻¹ * g) = 0
    · have hA' : A.coeff ((QShift.of q (-1))⁻¹ * g) ≠ 0 := fun h => hg (by simp [h, hY'])
      have := hA _ hA'
      rw [neg_exp] at this
      lia
    · have := hY _ hY'
      rw [neg_exp] at this
      lia
  have hk : ∀ k : ℤ, ∃ Q, InWindow q d (single (QShift.of q k) 1 - Q * A) := by
    intro k
    induction k using Int.induction_on with
    | zero => exact h1
    | succ k hk =>
      obtain ⟨Q, hQ⟩ := hk
      obtain ⟨Q', hQ'⟩ := hup _ hQ
      refine ⟨single (QShift.of q 1) 1 * Q + Q', ?_⟩
      rw [mul_sub, ← mul_assoc, single_mul_single, one_mul, smul_one, ← QShift.of_add,
        sub_sub, ← add_mul, add_comm (1 : ℤ)] at hQ'
      exact hQ'
    | pred k hk =>
      obtain ⟨Q, hQ⟩ := hk
      obtain ⟨Q', hQ'⟩ := hdown _ hQ
      refine ⟨single (QShift.of q (-1)) 1 * Q + Q', ?_⟩
      rw [mul_sub, ← mul_assoc, single_mul_single, one_mul, smul_one, ← QShift.of_add,
        sub_sub, ← add_mul, add_comm (-1 : ℤ), ← sub_eq_add_neg] at hQ'
      exact hQ'
  induction X using SkewMonoidAlgebra.induction_on with
  | zero => exact ⟨0, fun g hg => absurd (by simp) hg⟩
  | single g c =>
    obtain ⟨Q, hQ⟩ := hk g.exp
    refine ⟨single 1 c * Q, ?_⟩
    have h := window_smul c hQ
    rwa [mul_sub, single_one_mul_single, mul_one, QShift.of_exp, ← mul_assoc] at h
  | add Y Y' hY hY' =>
    obtain ⟨Q, hQ⟩ := hY
    obtain ⟨Q', hQ'⟩ := hY'
    exact ⟨Q + Q', by rw [add_mul, add_sub_add_comm]; exact window_add hQ hQ'⟩

/-- No nonzero left multiple of such an operator is supported in degrees `0, …, d - 1`. -/
theorem eq_zero_of_mul_inWindow {A : LocalizedQuantumTorus R q} {d : ℕ}
    (hA : ∀ g : QShift q ℤ, A.coeff g ≠ 0 → 0 ≤ g.exp ∧ g.exp ≤ d)
    (h0 : A.coeff 1 ≠ 0) (hd : A.coeff (QShift.of q (d : ℤ)) ≠ 0)
    {Q : LocalizedQuantumTorus R q} (hQ : InWindow q d (Q * A)) : Q = 0 := by
  classical
  by_contra hQ0
  have hne : Q.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, SkewMonoidAlgebra.support_eq_empty]
  obtain ⟨t, ht, ht'⟩ := Q.support.exists_max_image QShift.exp hne
  obtain ⟨b, hb, hb'⟩ := Q.support.exists_min_image QShift.exp hne
  have key : ∀ (x : QShift q ℤ) (j : ℤ) (hx : x ∈ Q.support),
      (∀ g ∈ Q.support, g ≠ x → A.coeff (g⁻¹ * (x * QShift.of q j)) = 0) →
      (Q * A).coeff (x * QShift.of q j) = Q.coeff x * ratFuncScale (q ^ x.exp)
        (A.coeff (QShift.of q j)) := by
    intro x j hx h
    rw [coeff_mul_left, sum_def', Finset.sum_eq_single x]
    · rw [inv_mul_cancel_left, QShift.smul_ratFunc_def]
    · intro g hg hgx
      rw [h g hg hgx, smul_zero, mul_zero]
    · exact fun hn => absurd hx hn
  have exp_eq : ∀ (g x : QShift q ℤ) (j : ℤ),
      (g⁻¹ * (x * QShift.of q j)).exp = x.exp + j - g.exp := fun g x j => by
    change -g.exp + (x.exp + j) = x.exp + j - g.exp
    ring
  have htop : (Q * A).coeff (t * QShift.of q (d : ℤ)) ≠ 0 := by
    rw [key t d ht fun g hg hgt => by_contra fun h => by
      have h2 := hA _ h
      rw [exp_eq] at h2
      have h3 := ht' g hg
      have h4 : g.exp ≠ t.exp := fun e => hgt (by rw [← QShift.of_exp g, e, QShift.of_exp])
      lia]
    exact mul_ne_zero (mem_support_iff.1 ht) ((map_ne_zero_iff _ (ratFuncScale_injective _)).2 hd)
  have hbot : (Q * A).coeff (b * QShift.of q 0) ≠ 0 := by
    rw [key b 0 hb fun g hg hgb => by_contra fun h => by
      have h2 := hA _ h
      rw [exp_eq] at h2
      have h3 := hb' g hg
      have h4 : g.exp ≠ b.exp := fun e => hgb (by rw [← QShift.of_exp g, e, QShift.of_exp])
      lia]
    exact mul_ne_zero (mem_support_iff.1 hb) ((map_ne_zero_iff _ (ratFuncScale_injective _)).2 h0)
  have e1 := hQ _ htop
  have e2 := hQ _ hbot
  simp only [QShift.exp_mul, QShift.exp_of] at e1 e2
  have := ht' b hb
  lia

omit [IsDomain R] in
lemma coeff_normalOrdered {S : Type*} [CommRing S] (ι : S →+* R) (α : S[X][X])
    (g : QShift q ℤ) :
    (normalOrdered q ι α).coeff g =
      if 0 ≤ g.exp then Polynomial.toLaurent ((α.coeff g.exp.toNat).map ι) else 0 := by
  classical
  rw [normalOrdered, Polynomial.sum_def, ← coeffAddEquiv_apply, _root_.map_sum,
    Finsupp.finsetSum_apply]
  simp only [coeffAddEquiv_apply, term, coeff_single_apply]
  by_cases hg : 0 ≤ g.exp
  · rw [if_pos hg, Finset.sum_eq_single g.exp.toNat]
    · rw [if_pos (by rw [Int.toNat_of_nonneg hg, QShift.of_exp])]
    · intro j _ hj
      rw [if_neg fun h => hj (by rw [← h, QShift.exp_of, Int.toNat_natCast])]
    · intro h
      simp [Polynomial.notMem_support_iff.1 h]
  · rw [if_neg hg]
    refine Finset.sum_eq_zero fun j _ => if_neg fun h => hg ?_
    rw [← h, QShift.exp_of]
    exact Int.natCast_nonneg j

lemma normalOrdered_bounds {S : Type*} [CommRing S] (ι : S →+* R) (α : S[X][X])
    (g : QShift q ℤ) (h : (toLocalized q (normalOrdered q ι α)).coeff g ≠ 0) :
    0 ≤ g.exp ∧ g.exp ≤ (α.map (Polynomial.mapRingHom ι)).natDegree := by
  rw [coeff_toLocalized, coeff_normalOrdered] at h
  split_ifs at h with hg
  · refine ⟨hg, ?_⟩
    by_contra hlt
    apply h
    rw [← Polynomial.coe_mapRingHom ι, ← Polynomial.coeff_map,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by lia), map_zero, map_zero]
  · simp at h

lemma normalOrdered_coeff_one_ne_zero {S : Type*} [CommRing S] (ι : S →+* R) {α : S[X][X]}
    (h : (α.coeff 0).map ι ≠ 0) : (toLocalized q (normalOrdered q ι α)).coeff 1 ≠ 0 := by
  rw [coeff_toLocalized, coeff_normalOrdered, map_ne_zero_iff _ coeffToRatFunc_injective]
  simpa using h

lemma normalOrdered_coeff_top_ne_zero {S : Type*} [CommRing S] (ι : S →+* R) {α : S[X][X]}
    (h : (α.coeff 0).map ι ≠ 0) :
    (toLocalized q (normalOrdered q ι α)).coeff
      (QShift.of q ((α.map (Polynomial.mapRingHom ι)).natDegree : ℤ)) ≠ 0 := by
  rw [coeff_toLocalized, coeff_normalOrdered, map_ne_zero_iff _ coeffToRatFunc_injective,
    QShift.exp_of, if_pos (Int.natCast_nonneg _), Int.toNat_natCast, Polynomial.toLaurent_ne_zero,
    ← Polynomial.coe_mapRingHom ι, ← Polynomial.coeff_map, Polynomial.coeff_natDegree,
    Polynomial.leadingCoeff_ne_zero]
  exact fun h' => h (by
    rw [← Polynomial.coe_mapRingHom ι, ← Polynomial.coeff_map, h', Polynomial.coeff_zero])

/-- Every left ideal of the localised quantum torus is principal. -/
theorem isPrincipal_ideal (I : Ideal (LocalizedQuantumTorus R q)) :
    Submodule.IsPrincipal I := by
  classical
  by_cases hI : I = ⊥
  · subst hI; exact bot_isPrincipal
  obtain ⟨A₀, hA₀, hA₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hne : ∃ (d : ℕ) (A : LocalizedQuantumTorus R q), A ∈ I ∧ A ≠ 0 ∧
      ∃ b : ℤ, ∀ g : QShift q ℤ, A.coeff g ≠ 0 → b ≤ g.exp ∧ g.exp ≤ b + d := by
    have hs : A₀.support.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, Ne, SkewMonoidAlgebra.support_eq_empty]
    obtain ⟨t, -, ht⟩ := A₀.support.exists_max_image QShift.exp hs
    obtain ⟨b, -, hb⟩ := A₀.support.exists_min_image QShift.exp hs
    refine ⟨(t.exp - b.exp).toNat, A₀, hA₀, hA₀0, b.exp, fun g hg => ?_⟩
    have h1 := ht g (mem_support_iff.2 hg)
    have h2 := hb g (mem_support_iff.2 hg)
    lia
  obtain ⟨A, hA, hA0, b, hbd⟩ := Nat.find_spec hne
  set d := Nat.find hne with hd
  have hmin : ∀ (m : ℕ) (Y : LocalizedQuantumTorus R q), Y ∈ I → Y ≠ 0 → (∃ c : ℤ,
      ∀ g : QShift q ℤ, Y.coeff g ≠ 0 → c ≤ g.exp ∧ g.exp ≤ c + m) → d ≤ m :=
    fun m Y h1 h2 h3 => Nat.find_min' hne ⟨Y, h1, h2, h3⟩
  set B := single (QShift.of q (-b)) 1 * A with hB
  have hmem : B ∈ I := I.mul_mem_left _ hA
  have hB0 : B ≠ 0 := fun h => hA0 <| by
    have h' := congrArg (single (QShift.of q b) (1 : RatFunc R) * ·) h
    simpa [hB, ← mul_assoc, ← QShift.of_add, QShift.of_zero, ← one_def] using h'
  have hsup : ∀ g : QShift q ℤ, B.coeff g ≠ 0 → 0 ≤ g.exp ∧ g.exp ≤ d := fun g hg => by
    have h1 := hbd ((QShift.of q (-b))⁻¹ * g) fun h => hg (by simp [hB, h])
    have e : ((QShift.of q (-b))⁻¹ * g).exp = g.exp + b := by
      change - -b + g.exp = g.exp + b
      ring
    rw [e] at h1
    lia
  have hex : ∀ {g : QShift q ℤ} {j : ℤ}, g.exp = j → g = QShift.of q j := fun h => by
    rw [← h, QShift.of_exp]
  have hend : ∀ j : ℤ, (j = 0 ∨ j = d) → B.coeff (QShift.of q j) ≠ 0 := by
    intro j hj hz
    have hlt : ∀ g : QShift q ℤ, B.coeff g ≠ 0 → g.exp ≠ j := fun g hg e => hg (hex e ▸ hz)
    have hdpos : d ≠ 0 := fun h0 => hB0 <| SkewMonoidAlgebra.ext fun g => by
      by_contra hg
      have := hsup g (by simpa using hg)
      exact hlt g (by simpa using hg) (by lia)
    have := hmin (d - 1) B hmem hB0 ⟨if j = 0 then 1 else 0, fun g hg => by
      have h1 := hsup g hg
      have h2 := hlt g hg
      split_ifs <;> lia⟩
    lia
  refine ⟨⟨B, le_antisymm (fun X hX => ?_) ?_⟩⟩
  · obtain ⟨Q, hQ⟩ := exists_sub_mul_inWindow q hsup
      (by simpa [QShift.of_zero] using hend 0 (.inl rfl)) (hend d (.inr rfl)) X
    refine Ideal.mem_span_singleton'.2 ⟨Q, (sub_eq_zero.1 ?_).symm⟩
    by_contra hne'
    have hdpos : d ≠ 0 := fun h0 => hne' <| SkewMonoidAlgebra.ext fun g => by
      by_contra hg
      have := hQ g (by simpa using hg)
      lia
    have := hmin (d - 1) _ (sub_mem hX (I.mul_mem_left Q hmem)) hne'
      ⟨0, fun g hg => by have := hQ g hg; lia⟩
    lia
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hmem

end QuantumTorus

open QuantumTorus

/-- Primitive polynomials that are proportional are associated. -/
theorem associated_of_C_mul_eq_C_mul {S : Type*} [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S]
    {α β : S[X]} (hα : α.IsPrimitive) (hβ : β.IsPrimitive) {a b : S} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Polynomial.C a * α = Polynomial.C b * β) : Associated α β := by
  classical
  have := Classical.arbitrary (NormalizedGCDMonoid S)
  have key : ∀ {γ : S[X]} {c : S}, γ.IsPrimitive → c ≠ 0 →
      Associated (Polynomial.C c * γ).primPart γ := fun {γ c} hγ hc => by
    have h1 := associated_primPart_mul (mul_ne_zero (Polynomial.C_ne_zero.2 hc) hγ.ne_zero)
    rw [hγ.primPart_eq] at h1
    exact h1.trans (associated_unit_mul_left _ _ (isUnit_primPart_C c))
  exact (key hα ha).symm.trans (h ▸ key hβ hb)



variable (q : Rˣ) (f : ℤ → R)

/-- An element lies in the extended recurrence ideal exactly when a nonzero polynomial in `M`
carries it into the recurrence ideal. -/
theorem mem_extendedRecurrenceIdeal_iff (X : LocalizedQuantumTorus R q) :
    X ∈ extendedRecurrenceIdeal q f ↔ ∃ (g : R[X]) (P : QuantumTorus R q),
      g ≠ 0 ∧ act q P f = 0 ∧ toLocalized q P = polynomialInM q g * X := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨P, hP, rfl⟩ := hx
      exact ⟨1, P, one_ne_zero, hP, by simp [polynomialInM]⟩
    | zero => exact ⟨1, 0, one_ne_zero, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨g, P, hg, hP, hPx⟩ := hx
      obtain ⟨g', P', hg', hP', hPy⟩ := hy
      refine ⟨g' * g, term q (Polynomial.toLaurent g') 0 * P +
        term q (Polynomial.toLaurent g) 0 * P', mul_ne_zero hg' hg, by simp [hP, hP'], ?_⟩
      rw [map_add, map_mul, map_mul, toLocalized_polynomial, toLocalized_polynomial, hPx, hPy,
        mul_add, ← mul_assoc, ← mul_assoc, polynomialInM_mul q g' g, ← polynomialInM_mul q g g',
        mul_comm g g', polynomialInM_mul]
    | smul c x _ hx =>
      obtain ⟨g, P, hg, hP, hPx⟩ := hx
      obtain ⟨g', C', hg', hC⟩ := exists_polynomial_mul_mem_range q
        (c * single 1 (algebraMap R[X] (RatFunc R) g)⁻¹)
      refine ⟨g', C' * P, hg', by simp [hP], ?_⟩
      rw [map_mul, hC, hPx, polynomialInM, polynomialInM, smul_eq_mul, mul_assoc, mul_assoc]
      congr 2
      rw [← mul_assoc (single (1 : QShift q ℤ) _), single_mul_single, one_mul, one_smul,
        inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero hg)]
      exact one_mul x
  · rintro ⟨g, P, hg, hP, hPX⟩
    have h : toLocalized q P ∈ extendedRecurrenceIdeal q f := Ideal.mem_map_of_mem _ hP
    rw [hPX] at h
    have h' := (extendedRecurrenceIdeal q f).mul_mem_left
      (single 1 (algebraMap R[X] (RatFunc R) g)⁻¹) h
    rwa [polynomialInM, ← mul_assoc, single_mul_single, one_mul, one_smul,
      inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero hg), ← one_def, one_mul] at h'

/-- An element of the extended recurrence ideal with coprime coefficients and nonvanishing lowest
coefficient, of a degree below which no operator annihilates `f`, is a recurrence polynomial of
`f`. -/
theorem isRecurrencePolynomial_of_mem_of_minimal {S : Type*} [CommRing S] (ι : S →+* R)
    {α : S[X][X]}
    (hprim : α.IsPrimitive) (h0 : (α.coeff 0).map ι ≠ 0)
    (hmem : toLocalized q (normalOrdered q ι α) ∈ extendedRecurrenceIdeal q f)
    (hmin : ∀ P : QuantumTorus R q, InWindow q (α.map (Polynomial.mapRingHom ι)).natDegree P →
      act q P f = 0 → P = 0) :
    IsRecurrencePolynomial ι q f α := by
  refine ⟨hprim, h0, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hmem
  intro X hX
  obtain ⟨Q, hQ⟩ := exists_sub_mul_inWindow q (normalOrdered_bounds q ι α)
    (normalOrdered_coeff_one_ne_zero q ι h0) (normalOrdered_coeff_top_ne_zero q ι h0) X
  rw [Ideal.mem_span_singleton']
  refine ⟨Q, ?_⟩
  have hRem : X - Q * toLocalized q (normalOrdered q ι α) ∈ extendedRecurrenceIdeal q f :=
    sub_mem hX ((extendedRecurrenceIdeal q f).mul_mem_left Q hmem)
  obtain ⟨g, P, hg, hP, hPR⟩ := (mem_extendedRecurrenceIdeal_iff q f _).1 hRem
  have hwin : InWindow q (α.map (Polynomial.mapRingHom ι)).natDegree P := fun x hx =>
    hQ x fun h => hx (coeffToRatFunc_injective (by
      rw [← coeff_toLocalized, hPR, polynomialInM, coeff_single_one_mul, h, mul_zero, map_zero]))
  rw [hmin P hwin hP, map_zero] at hPR
  have h2 : X - Q * toLocalized q (normalOrdered q ι α) = 0 := SkewMonoidAlgebra.ext fun x => by
    have h3 := congrArg (fun Y : LocalizedQuantumTorus R q => Y.coeff x) hPR
    simp only [polynomialInM, coeff_single_one_mul] at h3
    rcases mul_eq_zero.1 h3.symm with h4 | h4
    · exact absurd h4 (RatFunc.algebraMap_ne_zero hg)
    · simpa using h4
  exact (sub_eq_zero.1 h2).symm

/-- An annihilator with coprime coefficients and nonvanishing lowest coefficient, of a degree
below which no operator annihilates `f`, is a recurrence polynomial of `f`. -/
theorem isRecurrencePolynomial_of_minimal {S : Type*} [CommRing S] (ι : S →+* R) {α : S[X][X]}
    (hprim : α.IsPrimitive) (h0 : (α.coeff 0).map ι ≠ 0)
    (hann : act q (normalOrdered q ι α) f = 0)
    (hmin : ∀ P : QuantumTorus R q, InWindow q (α.map (Polynomial.mapRingHom ι)).natDegree P →
      act q P f = 0 → P = 0) :
    IsRecurrencePolynomial ι q f α :=
  isRecurrencePolynomial_of_mem_of_minimal q f ι hprim h0 (Ideal.mem_map_of_mem _ hann) hmin

variable {q f}

/-- No nonzero operator of smaller degree annihilates a sequence with a recurrence polynomial. -/
theorem IsRecurrencePolynomial.eq_zero_of_inWindow {S : Type*} [CommRing S] {ι : S →+* R}
    {α : S[X][X]} (h : IsRecurrencePolynomial ι q f α) {P : QuantumTorus R q}
    (hP : InWindow q (α.map (Polynomial.mapRingHom ι)).natDegree P) (hf : act q P f = 0) :
    P = 0 := by
  have hm : toLocalized q P ∈ extendedRecurrenceIdeal q f := Ideal.mem_map_of_mem _ hf
  rw [← h.span_eq, Ideal.mem_span_singleton'] at hm
  obtain ⟨Q, hQ⟩ := hm
  have hwin : InWindow q (α.map (Polynomial.mapRingHom ι)).natDegree
      (Q * toLocalized q (normalOrdered q ι α)) := fun x hx => hP x fun h' => hx (by
    rw [hQ, coeff_toLocalized, h', map_zero])
  rw [eq_zero_of_mul_inWindow q (normalOrdered_bounds q ι α)
    (normalOrdered_coeff_one_ne_zero q ι h.coeff_zero_ne_zero)
    (normalOrdered_coeff_top_ne_zero q ι h.coeff_zero_ne_zero) hwin, zero_mul] at hQ
  exact toLocalized_injective q (hQ.symm.trans (map_zero _).symm)

omit [IsDomain R] in
/-- The action of an operator on a sequence of finite support has finite support. -/
lemma finite_support_act (P : QuantumTorus R q) {d : ℤ → R} (hd : (Function.support d).Finite) :
    (Function.support (act q P d)).Finite := by
  induction P using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single k a =>
    refine (hd.image fun n => n - k.exp).subset fun n hn => ⟨n + k.exp, fun h => hn ?_, by simp⟩
    rw [show SkewMonoidAlgebra.single k a = term q a k.exp by rw [term, QShift.of_exp], act_term, h,
      smul_zero]
  | add P P' hP hP' =>
    rw [map_add, LinearMap.add_apply]
    exact (hP.union hP').subset (Function.support_add (act q P d) (act q P' d))

/-- Sequences that differ in finitely many places have the same extended recurrence ideal. -/
theorem extendedRecurrenceIdeal_congr {f' : ℤ → R} (h : {n | f n ≠ f' n}.Finite) :
    extendedRecurrenceIdeal q f = extendedRecurrenceIdeal q f' := by
  suffices H : ∀ f f' : ℤ → R, {n | f n ≠ f' n}.Finite →
      extendedRecurrenceIdeal q f ≤ extendedRecurrenceIdeal q f' from
    le_antisymm (H f f' h) (H f' f (by simpa only [ne_comm] using h))
  intro f f' h X hX
  obtain ⟨g, P, hg, hP, hPX⟩ := (mem_extendedRecurrenceIdeal_iff q f X).1 hX
  have hd : (Function.support (f' - f)).Finite := h.subset fun n hn e => hn (by
    simp only [Pi.sub_apply, e, sub_self])
  set S := (finite_support_act P hd).toFinset
  set c := ∏ n ∈ S, (Polynomial.X - Polynomial.C ((q ^ n : Rˣ) : R))
  refine (mem_extendedRecurrenceIdeal_iff q f' X).2
    ⟨c * g, term q (Polynomial.toLaurent c) 0 * P,
      mul_ne_zero (Polynomial.monic_prod_of_monic _ _ fun n _ => Polynomial.monic_X_sub_C _).ne_zero
        hg, ?_, ?_⟩
  · funext n
    rw [map_mul, Module.End.mul_apply, act_term, add_zero, LaurentPolynomial.eval₂_toLaurent,
      Pi.zero_apply, smul_eq_mul]
    by_cases hn : n ∈ S
    · rw [show Polynomial.eval₂ (RingHom.id R) ((q ^ n : Rˣ) : R) c = 0 from ?_, zero_mul]
      change c.eval ((q ^ n : Rˣ) : R) = 0
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hn (by simp)
    · have h2 : act q P (f' - f) n = 0 := by simpa [S] using hn
      rw [map_sub, hP, sub_zero] at h2
      rw [h2, mul_zero]
  · rw [map_mul, toLocalized_polynomial, hPX, polynomialInM_mul, mul_assoc]

omit [IsDomain R] in
/-- An operator in the `L`-degrees `0` and `1` has two terms. -/
lemma exists_eq_term_add_term {P : QuantumTorus R q} (hP : InWindow q 2 P) :
    ∃ a b : R[T;T⁻¹], P = term q a 1 + term q b 0 := by
  classical
  refine ⟨P.coeff (QShift.of q 1), P.coeff 1, SkewMonoidAlgebra.ext fun g => ?_⟩
  rw [SkewMonoidAlgebra.coeff_add, Finsupp.add_apply, term, term,
    SkewMonoidAlgebra.coeff_single_apply, SkewMonoidAlgebra.coeff_single_apply, QShift.of_zero]
  by_cases h1 : QShift.of q 1 = g
  · subst h1
    rw [if_pos rfl, if_neg, add_zero]
    intro h
    simpa using congrArg QShift.exp h.symm
  · rw [if_neg h1, zero_add]
    split_ifs with h0
    · rw [h0]
    · by_contra hne
      obtain ⟨hlo, hhi⟩ := hP g hne
      rcases (show g.exp = 0 ∨ g.exp = 1 by omega) with hg | hg
      · exact h0 (by rw [← QShift.of_exp g, hg, QShift.of_zero])
      · exact h1 (by rw [← QShift.of_exp g, hg])

end Canon
