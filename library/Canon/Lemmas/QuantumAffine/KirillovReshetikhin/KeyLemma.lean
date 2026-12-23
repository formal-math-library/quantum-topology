import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.ChainExponent
import Canon.Lemmas.QuantumAffine.ScreeningDominant

/-!
# The dominant part of a string character times a partner string

Let `χ` be killed by all screening operators and be the monomial of a string at node `i` plus
monomials below it by the last factor `A`. Times the monomial of a partner string it is the sum of
the chain of the string plus right-negative monomials: the elements killed by the screening
operators are determined by their monomials without negative exponents.

## Main statements

* `QuantumGroup.QuantumAffine.eq_zero_of_forall_exists_neg`.
* `QuantumGroup.QuantumAffine.IsStringCharacter.sub_chainSum_mem`.
-/

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- A sum of strictly right-negative exponent vectors is strictly right-negative. -/
theorem IsStrictlyRightNegative.add {m m' : I × ℂˣ →₀ ℤ} (hm : IsStrictlyRightNegative q m)
    (hm' : IsStrictlyRightNegative q m') : IsStrictlyRightNegative q (m + m') :=
  ⟨hm.1.add hm'.1, hm.1.add_ne_zero hm'.1 hm.2⟩

/-- A finite nonempty set of monomials has a highest element. -/
theorem exists_highest {S : Finset (I × ℂˣ →₀ ℤ)} (hS : S.Nonempty) :
    ∃ x ∈ S, ∀ x' ∈ S, ¬ IsStrictlyRightNegative q (x - x') := by
  classical
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image
    (fun x => (S.filter fun y => IsStrictlyRightNegative q (y - x)).card) hS
  refine ⟨x, hx, fun x' hx' h => (hmax x' hx').not_gt (Finset.card_lt_card ?_)⟩
  refine (Finset.ssubset_iff_of_subset fun y hy => ?_).mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩, fun hy => (Finset.mem_filter.mp hy).2.2 (sub_self x)⟩
  obtain ⟨hyS, hy⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyS, sub_add_sub_cancel y x x' ▸ hy.add h⟩

variable [Fintype I] [DecidableEq I]

/-- A nonempty product of factors `A⁻¹` is strictly right-negative. -/
theorem isStrictlyRightNegative_neg_of_mem_closure (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {i : I} {x : I × ℂˣ →₀ ℤ} (h : x ∈ AddSubsemigroup.closure (Set.range (aExponent C q i))) :
    IsStrictlyRightNegative q (-x) := by
  induction h using AddSubsemigroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    refine ⟨rightNegative_neg_rootExponent hq C.d_pos hC.shortStrings i c,
      neg_ne_zero.mpr fun h0 => ?_⟩
    have := rootExponent_apply_top (C := fun i j => C.cartan i j) hq (C.d_pos i) c
    rw [← aExponent, h0] at this
    exact zero_ne_one this
  | add x y _ _ hx hy => rw [neg_add]; exact hx.add hy

/-- An element killed by all screening operators all whose monomials have negative exponents is
zero. -/
theorem eq_zero_of_forall_exists_neg (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {P : QCharacterRing I} (hP : ∀ j, screeningOperator C q j P = 0)
    (hneg : ∀ x, P.coeff x ≠ 0 → ∃ y, x y < 0) : P = 0 := by
  by_contra hne
  obtain ⟨x, hx, hmax⟩ := exists_highest (q := q) (S := P.coeff.support)
    (Finsupp.support_nonempty_iff.mpr fun h => hne (AddMonoidAlgebra.ext h))
  obtain ⟨⟨j, a⟩, ha⟩ := hneg x (Finsupp.mem_support_iff.mp hx)
  obtain ⟨x', hx', hdiff⟩ := exists_higher_monomial_aExponent C q j hq (hP j)
    (Finsupp.mem_support_iff.mp hx) ha
  exact hmax x' (Finsupp.mem_support_iff.mpr hx')
    (by simpa only [neg_sub] using isStrictlyRightNegative_neg_of_mem_closure hC hq hdiff)

/-- A monomial without variables at a node is killed by its screening operator. -/
theorem screeningOperator_single_eq_zero {j : I} {m : I × ℂˣ →₀ ℤ} (hm : ∀ x, m (j, x) = 0)
    (c : ℤ) : screeningOperator C q j (single m c) = 0 := by
  rw [screeningOperator_single, show nodeExponent j m = 0 from Finsupp.ext fun ⟨(), x⟩ => hm x,
    map_zero, smul_zero, smul_zero]

/-- Products of elements killed by a screening operator are killed. -/
theorem screeningOperator_mul_eq_zero {j : I} {P Q : QCharacterRing I}
    (hP : screeningOperator C q j P = 0) (hQ : screeningOperator C q j Q = 0) :
    screeningOperator C q j (P * Q) = 0 := by
  rw [screeningOperator_mul, hP, hQ, smul_zero, smul_zero, add_zero]

/-- Products over lists of elements killed by a screening operator are killed. -/
theorem screeningOperator_list_prod {j : I} {l : List (QCharacterRing I)}
    (h : ∀ P ∈ l, screeningOperator C q j P = 0) : screeningOperator C q j l.prod = 0 := by
  induction l with
  | nil => exact screeningOperator_single_eq_zero (fun _ => rfl) 1
  | cons P l ih =>
    rw [List.prod_cons]
    exact screeningOperator_mul_eq_zero (h P List.mem_cons_self)
      (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

variable (C q) in
/-- The factor `A` by which the monomials other than a string first differ from it: none for the
empty string, and `A_{i,b r^{2n-1}}` for `n > 0`, where `r = q_i`. -/
def lastRoot (i : I) (n : ℕ) (b : ℂˣ) : Set (I × ℂˣ →₀ ℤ) :=
  {x | n ≠ 0 ∧ x = aExponent C q i (b * qPow C q i ^ (2 * n) * (qPow C q i)⁻¹)}

/-- The inverse of a last root is in the cone. -/
theorem neg_mem_lowerCone_of_mem_lastRoot {i : I} {n : ℕ} {b : ℂˣ} {x : I × ℂˣ →₀ ℤ}
    (hx : x ∈ lastRoot C q i n b) : -x ∈ lowerCone C q :=
  hx.2 ▸ neg_aExponent_mem_lowerCone C q i _

variable (C q) in
/-- `χ` is killed by all screening operators and is the monomial of a string plus monomials below
it by its last root. -/
structure IsStringCharacter (i : I) (n : ℕ) (b : ℂˣ) (χ : QCharacterRing I) : Prop where
  /-- The screening operators kill it. -/
  screening : ∀ j, screeningOperator C q j χ = 0
  /-- The monomials other than the string are below its last root. -/
  below : χ - single (stringExponent (qPow C q i) i n b) 1 ∈
    supported ℤ ℤ (belowSet C q (stringExponent (qPow C q i) i n b) (lastRoot C q i n b))

/-- The monomials `y` with `y + N` strictly right-negative. -/
def negativeWith (q : ℂˣ) (N : I × ℂˣ →₀ ℤ) : Set (I × ℂˣ →₀ ℤ) :=
  {y | IsStrictlyRightNegative q (y + N)}

/-- Subtracting a root beyond a point from exponents left of it, and then any roots. -/
theorem isStrictlyRightNegative_sub_add (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {M y : I × ℂˣ →₀ ℤ} {B : ℂˣ} (hM : M ∈ leftExponents q B) (hy : y ∈ lowerCone C q) {j : I}
    {c : ℂˣ} (h : ∃ e : ℕ, 0 < e ∧ c * qPow C q j = B * q ^ e) :
    IsStrictlyRightNegative q (M - aExponent C q j c + y) := by
  obtain ⟨e, he, hc⟩ := h
  exact IsStrictlyRightNegative.add_cone hC hq
    (rightNegative_sub_rootExponent hq C.d_pos hC.shortStrings hM he hc) hy

/-- The monomials of a string character other than the string are strictly right-negative. -/
theorem isStrictlyRightNegative_of_mem_belowSet (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {i : I} {n : ℕ} {b : ℂˣ} {x : I × ℂˣ →₀ ℤ}
    (h : x ∈ belowSet C q (stringExponent (qPow C q i) i n b) (lastRoot C q i n b)) :
    IsStrictlyRightNegative q x := by
  obtain ⟨_, ⟨hn, rfl⟩, y, hy, rfl⟩ := h
  refine isStrictlyRightNegative_sub_add hC hq (B := b * qPow C q i ^ (2 * (n - 1)))
    (stringExponent_mem_leftExponents n b fun t ht => ⟨C.d i * (2 * (n - 1 - t)), ?_⟩) hy
    ⟨C.d i * 2, by have := C.d_pos i; omega, ?_⟩
  · rw [pow_mul q (C.d i), ← show qPow C q i = q ^ C.d i from rfl, mul_assoc, ← pow_add]
    congr 2
    omega
  · rw [inv_mul_cancel_right, pow_mul q (C.d i), ← show qPow C q i = q ^ C.d i from rfl, mul_assoc,
      ← pow_add]
    congr 2
    omega

variable {i : I} {n : ℕ} {b : ℂˣ}

/-- A chain monomial lifts at another node to an element killed by its screening operator, up to
monomials that the partner makes right-negative. -/
theorem exists_chain_lift (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {N : I × ℂˣ →₀ ℤ}
    (hN : N ∈ leftExponents q (b * qPow C q i ^ (2 * n))) {j : I} (hj : j ≠ i) {m : ℕ}
    (hm : m ≤ n) :
    ∃ G : QCharacterRing I, screeningOperator C q j G = 0 ∧
      G - single (chainExponent C q i n b m) 1 ∈ supported ℤ ℤ (negativeWith q N) := by
  set l := tSystemParameters C q i j (n - m) (b * qPow C q i ^ (2 * m)) with hl
  set str : ℕ × ℂˣ → (I × ℂˣ →₀ ℤ) := fun p => stringExponent (qPow C q j) j p.1 p.2 with hstr
  set rest := chainExponent C q i n b m - (l.map str).sum with hrest
  refine ⟨single rest 1 * (l.map fun p => chainSum C q j p.1 p.2).prod,
    screeningOperator_mul_eq_zero (screeningOperator_single_eq_zero (fun x => ?_) 1)
      (screeningOperator_list_prod fun P hP => ?_), ?_⟩
  · rw [hrest, Finsupp.sub_apply, chainExponent_apply_of_ne hC hj b hm, sub_self]
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hP
    exact screeningOperator_chainSum C q j p.1 p.2
  rw [show (single (chainExponent C q i n b m) 1 : QCharacterRing I) =
    single rest 1 * single (l.map str).sum 1 by
      rw [single_mul_single, one_mul, hrest, sub_add_cancel], ← mul_sub]
  refine mul_mem_supported (S := {rest})
    (fun _ hx => Finset.mem_singleton.mp (Finsupp.support_single_subset hx))
    (list_prod_sub_single_mem l (fun p => chainSum C q j p.1 p.2) str
      (fun p => lastRoot C q j p.1 p.2) (fun p x hx => neg_mem_lowerCone_of_mem_lastRoot hx)
      fun p _ => chainSum_sub_single_mem C q j p.1 p.2) ?_
  rintro _ rfl _ ⟨x, ⟨p, hp, hp0, rfl⟩, y, hy, rfl⟩
  obtain ⟨e, he, hpe⟩ := tSystemParameters_top q hC hj (n - m) _ hp hp0
  show IsStrictlyRightNegative q _
  rw [show ∀ A : I × ℂˣ →₀ ℤ, rest + ((l.map str).sum - A + y) + N =
      chainExponent C q i n b m + N - A + y from fun A => by rw [hrest]; abel]
  refine isStrictlyRightNegative_sub_add hC hq
    (add_mem (chainExponent_mem_leftExponents hC b hm) hN) hy ⟨e, he, ?_⟩
  rw [inv_mul_cancel_right, hpe, mul_assoc b, ← pow_add, ← mul_add, Nat.add_sub_cancel' hm]

/-- **The key lemma.** A string character is the chain of the string up to monomials that the
partner string makes right-negative. -/
theorem IsStringCharacter.sub_chainSum_mem (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {χ : QCharacterRing I} (hχ : IsStringCharacter C q i n b χ) {E : I × ℂˣ →₀ ℤ}
    (hE : E ∈ leftExponents q (b * qPow C q i ^ (2 * n))) :
    χ - chainSum C q i n b ∈ supported ℤ ℤ
      (negativeWith q (stringExponent (qPow C q i) i n (b * qPow C q i ^ 2) + E)) := by
  classical
  set N := stringExponent (qPow C q i) i n (b * qPow C q i ^ 2) + E with hNdef
  have hN : N ∈ leftExponents q (b * qPow C q i ^ (2 * n)) := by
    refine add_mem (stringExponent_mem_leftExponents n _ fun t ht =>
      ⟨C.d i * (2 * (n - t - 1)), ?_⟩) hE
    rw [pow_mul q (C.d i), ← show qPow C q i = q ^ C.d i from rfl, mul_assoc, mul_assoc, ← pow_add,
      ← pow_add]
    congr 2
    omega
  set P := χ - chainSum C q i n b with hPdef
  have hlift : ∀ j, ∃ G : QCharacterRing I, screeningOperator C q j G = 0 ∧
      G - chainSum C q i n b ∈ supported ℤ ℤ (negativeWith q N) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · exact ⟨chainSum C q j n b, screeningOperator_chainSum C q j n b, by
        rw [sub_self]; exact zero_mem _⟩
    · choose G hG hGmem using fun m : Finset.range (n + 1) =>
        exists_chain_lift hC hq hN hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2))
      refine ⟨∑ m : Finset.range (n + 1), G m,
        by rw [map_sum]; exact Finset.sum_eq_zero fun m _ => hG m, ?_⟩
      rw [chainSum, ← Finset.sum_coe_sort (Finset.range (n + 1)), ← Finset.sum_sub_distrib]
      exact sum_mem fun m _ => hGmem m
  refine mem_supported'.mpr fun x hxN => ?_
  by_contra hx
  obtain ⟨x, hxS, hmax⟩ := exists_highest (q := q)
    (S := P.coeff.support.filter fun y => y ∉ negativeWith q N)
    ⟨x, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hx, hxN⟩⟩
  obtain ⟨hxP, hxN⟩ := Finset.mem_filter.mp hxS
  have hbelow : x ∈ belowSet C q (stringExponent (qPow C q i) i n b) (lastRoot C q i n b) := by
    have h : P ∈ supported ℤ ℤ
        (belowSet C q (stringExponent (qPow C q i) i n b) (lastRoot C q i n b)) := by
      rw [hPdef, ← sub_sub_sub_cancel_right χ (chainSum C q i n b)
        (single (stringExponent (qPow C q i) i n b) 1)]
      exact sub_mem hχ.below (chainSum_sub_single_mem C q i n b)
    exact h hxP
  obtain ⟨⟨j, a⟩, ha⟩ := (isStrictlyRightNegative_of_mem_belowSet hC hq hbelow).exists_neg
  obtain ⟨G, hG, hGmem⟩ := hlift j
  have hagree : ∀ y ∉ negativeWith q N, (χ - G).coeff y = P.coeff y := fun y hy => by
    have h := mem_supported'.mp hGmem y hy
    simp only [hPdef, coeff_sub, Finsupp.sub_apply] at h ⊢
    omega
  obtain ⟨x', hx', hdiff⟩ := exists_higher_monomial_aExponent C q j hq (P := χ - G)
    (by rw [map_sub, hχ.screening, hG, sub_zero]) (m := x)
    (by rw [hagree x hxN]; exact Finsupp.mem_support_iff.mp hxP) ha
  have hlower : IsStrictlyRightNegative q (x - x') := by
    simpa only [neg_sub] using isStrictlyRightNegative_neg_of_mem_closure hC hq hdiff
  by_cases hx'N : x' ∈ negativeWith q N
  · refine hxN ?_
    show IsStrictlyRightNegative q (x + N)
    rw [show x + N = x - x' + (x' + N) by abel]
    exact hlower.add hx'N
  · exact hmax x' (Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (hagree x' hx'N ▸ hx'), hx'N⟩) hlower

end QuantumGroup.QuantumAffine
