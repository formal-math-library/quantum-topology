import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Mixed
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div

/-!
# Passing a strand by a strand in a cyclotomic quotient

Let `μ` be a weight of `n + 1` strands and `i`, `j` colours. For `i ≠ j` the diagrams on `n + 2`
strands with `μ` below, `i` and `j` on the last strand at the two ends, are the mixed tensors. For
`i = j`, with `d = loopDegree D a i μ`, they and `(-d)₊` elements of `A` correspond to a mixed
tensor and `d₊` elements of `A`, as the series of the loops have degree `d + p` and unit top
coefficient.

## Main statements

* `Canon.KLR.SizeAlgebra.existsUnique_mixedMap_eq`: two different colours pass each other.
* `Canon.KLR.SizeAlgebra.existsUnique_mixedMap_add_eq`: the relation for one colour.

## See more

* Kang–Kashiwara, Invent. Math. 190 (2012).
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped Classical
open Polynomial

section triangular

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {e : A} {c : k} {M : ℕ → ℕ → A}

/-- A triangular system with unit diagonal has only the zero solution. -/
lemma eq_zero_of_triangular (he : ∀ r, Commute e r) (hc : IsUnit c)
    (hM : ∀ p q, p ≤ q → M p q * e = if p = q then c • e else 0) {g : ℕ →₀ A}
    (hg : ∀ p, g p * e = g p) (h : ∀ q, (g.sum fun p r => r * M p q) = 0) : g = 0 := by
  by_contra hne
  obtain ⟨q, hq, hmax⟩ := g.support.exists_max_image id (Finsupp.support_nonempty_iff.2 hne)
  have key (p : ℕ) (hp : p ≤ q) : g p * M p q = if p = q then c • g p else 0 := by
    rw [← hg p, mul_assoc, (he _).eq, hM p q hp]
    split_ifs <;> simp [hg]
  refine Finsupp.mem_support_iff.1 hq (hc.smul_eq_zero.1 ?_)
  rw [← h q, Finsupp.sum, Finset.sum_eq_single q
    (fun p hp hne => by rw [key p (hmax p hp), if_neg hne]) (absurd hq), key q le_rfl, if_pos rfl]

/-- A triangular system with unit diagonal and finitely supported right side has a solution. -/
lemma exists_triangular (he : ∀ r, Commute e r) (hc : IsUnit c)
    (hM : ∀ p q, p ≤ q → M p q * e = if p = q then c • e else 0) {h : ℕ → A}
    (hh : ∀ q, h q * e = h q) {b : ℕ} (hb : ∀ q, b ≤ q → h q = 0) :
    ∃ g : ℕ →₀ A, (∀ p, g p * e = g p) ∧ ∀ q, (g.sum fun p r => r * M p q) = h q := by
  induction b generalizing h with
  | zero => exact ⟨0, by simp, fun q => by rw [Finsupp.sum_zero_index, hb q q.zero_le]⟩
  | succ b ih =>
    obtain ⟨u, rfl⟩ := hc
    set r := (↑u⁻¹ : k) • h b
    have hr : r * e = r := by rw [smul_mul_assoc, hh]
    have hrM (q : ℕ) : r * M b q * e = r * M b q := by
      rw [mul_assoc, ← (he _).eq, ← mul_assoc, hr]
    have hrM' (q : ℕ) (hq : b ≤ q) : r * M b q = if b = q then h b else 0 := by
      rw [← hrM, mul_assoc, hM b q hq]
      split_ifs with hbq
      · rw [mul_smul_comm, hr, smul_smul, Units.mul_inv, one_smul]
      · rw [mul_zero]
    obtain ⟨g, hg, hs⟩ := ih (h := fun q => h q - r * M b q)
      (fun q => by rw [sub_mul, hh, hrM]) (fun q hq => by
        rw [hrM' q hq]
        split_ifs with hbq
        · rw [hbq, sub_self]
        · rw [hb q (by omega), sub_zero])
    refine ⟨g + Finsupp.single b r, fun p => ?_, fun q => ?_⟩
    · rw [Finsupp.add_apply, add_mul, hg, Finsupp.single_apply]
      split_ifs <;> simp [hr]
    · rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]),
        Finsupp.sum_single_index (zero_mul _), hs, sub_add_cancel]

end triangular

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k}

namespace SizeAlgebra

variable {n : ℕ} {a : I → Polynomial k}

/-- A diagram of fewer strands commutes with a colour of the last strand, in the quotient. -/
lemma commute_addStrandQuot_colour (b : CyclotomicAlgebra P n a) (i : I) :
    Commute (addStrandQuot P n a b) (cyclotomicMk P (n + 1) a (colour P n i)) := by
  simpa using commute_addStrandQuot_X_colour b 0 i

/-- The idempotent of a weight is central in the quotient. -/
lemma commute_cyclotomicMk_weightIdem (μ : SizeWeight I n) (r : CyclotomicAlgebra P n a) :
    Commute (cyclotomicMk P n a (weightIdem P n μ)) r := by
  obtain ⟨r, rfl⟩ := cyclotomicMk_surjective r
  exact (commute_weightIdem μ r).map (cyclotomicMk P n a)

/-- The idempotent of a weight, in the quotient. -/
lemma cyclotomicMk_weightIdem_mul_self (μ : SizeWeight I n) :
    cyclotomicMk P n a (weightIdem P n μ) * cyclotomicMk P n a (weightIdem P n μ) =
      cyclotomicMk P n a (weightIdem P n μ) := by
  rw [← map_mul, weightIdem_mul_self]

/-- A polynomial in the dot is the unmixed part of its diagram. -/
lemma unmixedPart_topColour (c : I → Polynomial (SizeAlgebra P n)) (i : I) :
    unmixedPart P n a (topColour P n c) i = (c i).map (cyclotomicMk P n a).toRingHom := by
  rw [unmixedPart_apply, topProj_topColour]

variable (P n a) in
/-- The diagrams of colour `i` of the last strand in which it does not mix. -/
def unmixedMap (i : I) :
    Polynomial (CyclotomicAlgebra P n a) →ₗ[k] CyclotomicAlgebra P (n + 1) a :=
  Polynomial.lsum fun l =>
    LinearMap.mulRight k (cyclotomicMk P (n + 1) a (X P n ^ l * colour P n i)) ∘ₗ
      (addStrandQuot P n a).toLinearMap

/-- The diagram of a monomial. -/
lemma unmixedMap_monomial (i : I) (l : ℕ) (r : CyclotomicAlgebra P n a) :
    unmixedMap P n a i (monomial l r) =
      addStrandQuot P n a r * cyclotomicMk P (n + 1) a (X P n ^ l * colour P n i) := by
  rw [unmixedMap, Polynomial.lsum_apply, sum_monomial_index _ _ (by simp)]
  rfl

/-- A diagram without mixing, colour by colour. -/
lemma cyclotomicMk_topColour (c : I → Polynomial (SizeAlgebra P n)) :
    cyclotomicMk P (n + 1) a (topColour P n c) =
      ∑ i, unmixedMap P n a i ((c i).map (cyclotomicMk P n a).toRingHom) := by
  rw [topColour_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction c i using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, Polynomial.map_add, hp, hq]
  | monomial l r =>
    rw [topHom_monomial, mul_assoc, map_mul, map_monomial, unmixedMap_monomial]
    rfl

/-- A loop of the cyclotomic polynomials lies in the cyclotomic ideal. -/
lemma cyclotomicMk_loop (f : I → Polynomial k) :
    cyclotomicMk P (n + 1) a (loop P n (a * f)) = 0 :=
  cyclotomicMk_eq_zero.2
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (bottom_mul_mem_cyclotomicIdeal f)))

/-- Loops are linear in their polynomials. -/
lemma loop_add (f g : I → Polynomial k) : loop P n (f + g) = loop P n f + loop P n g := by
  simp only [loop, bottom_add, mul_add, add_mul]

/-- Loops are linear in their polynomials. -/
lemma loop_smul (t : k) (f : I → Polynomial k) : loop P n (t • f) = t • loop P n f := by
  simp only [loop, bottom_smul, mul_smul_comm, smul_mul_assoc]

/-- A loop around no polynomial is zero. -/
lemma loop_zero : loop P n (0 : I → Polynomial k) = 0 := by
  simp [loop, bottom]

/-- A diagram is the sum of its mixed part and of its unmixed parts. -/
lemma cyclotomicMk_eq_mixedMap_add_sum (y : SizeAlgebra P (n + 2)) :
    cyclotomicMk P (n + 2) a y = mixedMap P n a (mixedPart P n a y) +
      ∑ i, unmixedMap P (n + 1) a i (unmixedPart P (n + 1) a y i) := by
  rw [cyclotomicMk_eq_mixedMap_add, cyclotomicMk_topColour]
  simp only [unmixedPart_apply]

/-! ### Fixing the weight and the colours -/

variable (P n) in
/-- The diagrams with weight `μ` below and colours `i`, `j` of the last strand at the two ends. -/
def sandwich (μ : SizeWeight I (n + 1)) (i j : I) :
    SizeAlgebra P (n + 2) →ₗ[k] SizeAlgebra P (n + 2) :=
  LinearMap.mulLeft k (addStrand P (n + 1) (weightIdem P (n + 1) μ)) ∘ₗ
    LinearMap.mulLeft k (colour P (n + 1) i) ∘ₗ LinearMap.mulRight k (colour P (n + 1) j)

lemma sandwich_apply (μ : SizeWeight I (n + 1)) (i j : I) (y : SizeAlgebra P (n + 2)) :
    sandwich P n μ i j y = addStrand P (n + 1) (weightIdem P (n + 1) μ) *
      (colour P (n + 1) i * (y * colour P (n + 1) j)) := rfl

variable (P n a) in
/-- `sandwich` on the quotient. -/
def sandwichQuot (μ : SizeWeight I (n + 1)) (i j : I) :
    CyclotomicAlgebra P (n + 2) a →ₗ[k] CyclotomicAlgebra P (n + 2) a :=
  LinearMap.mulLeft k
      (addStrandQuot P (n + 1) a (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ))) ∘ₗ
    LinearMap.mulLeft k (cyclotomicMk P (n + 2) a (colour P (n + 1) i)) ∘ₗ
      LinearMap.mulRight k (cyclotomicMk P (n + 2) a (colour P (n + 1) j))

lemma sandwichQuot_mk (μ : SizeWeight I (n + 1)) (i j : I) (y : SizeAlgebra P (n + 2)) :
    sandwichQuot P n a μ i j (cyclotomicMk P (n + 2) a y) =
      cyclotomicMk P (n + 2) a (sandwich P n μ i j y) := rfl

/-- `sandwich` is linear over the old diagrams. -/
lemma sandwich_addStrand_mul (μ : SizeWeight I (n + 1)) (i j : I) (r : SizeAlgebra P (n + 1))
    (y : SizeAlgebra P (n + 2)) :
    sandwich P n μ i j (addStrand P (n + 1) r * y) =
      addStrand P (n + 1) r * sandwich P n μ i j y := by
  rw [sandwich_apply, sandwich_apply, mul_assoc (addStrand P (n + 1) r),
    ← mul_assoc (colour P (n + 1) i), ← (commute_addStrand_colour r i).eq, mul_assoc,
    ← mul_assoc, ← map_mul, (commute_weightIdem μ r).eq, map_mul, mul_assoc]

variable (P n a) in
/-- `sandwich` on the mixed tensors. -/
def mixedProj (μ : SizeWeight I (n + 1)) (i j : I) : MixedTensor P n a →ₗ[k] MixedTensor P n a :=
  BalancedTensor.lift
    ((mixedTmul P n a).compl₁₂
      (LinearMap.mulLeft k (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)) ∘ₗ
        LinearMap.mulRight k (cyclotomicMk P (n + 1) a (colour P n j)))
      (LinearMap.mulLeft k (cyclotomicMk P (n + 1) a (colour P n i))))
    fun u b v => by
      simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply]
      rw [show oldAction P n a b v = addStrandQuot P n a b * v from rfl]
      rw [mul_assoc u, (commute_addStrandQuot_colour b j).eq, ← mul_assoc u, ← mul_assoc,
        mixedTmul_mul, ← mul_assoc (addStrandQuot P n a b), (commute_addStrandQuot_colour b i).eq,
        mul_assoc]

lemma mixedProj_tmul (μ : SizeWeight I (n + 1)) (i j : I)
    (u v : CyclotomicAlgebra P (n + 1) a) :
    mixedProj P n a μ i j (mixedTmul P n a u v) =
      mixedTmul P n a (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) *
        (u * cyclotomicMk P (n + 1) a (colour P n j)))
        (cyclotomicMk P (n + 1) a (colour P n i) * v) := rfl

/-- The tensors fixed by `mixedProj` have weight `μ`. -/
lemma mixedMulLeft_mixedProj (μ : SizeWeight I (n + 1)) (i j : I) (t : MixedTensor P n a) :
    mixedMulLeft (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)) (mixedProj P n a μ i j t) =
      mixedProj P n a μ i j t := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    change mixedMulLeft _ (mixedProj P n a μ i j (mixedTmul P n a u v)) =
      mixedProj P n a μ i j (mixedTmul P n a u v)
    rw [mixedProj_tmul, mixedMulLeft_tmul, ← mul_assoc, cyclotomicMk_weightIdem_mul_self]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- `mixedProj` is idempotent. -/
lemma mixedProj_mixedProj (μ : SizeWeight I (n + 1)) (i j : I) (t : MixedTensor P n a) :
    mixedProj P n a μ i j (mixedProj P n a μ i j t) = mixedProj P n a μ i j t := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    change mixedProj P n a μ i j (mixedProj P n a μ i j (mixedTmul P n a u v)) =
      mixedProj P n a μ i j (mixedTmul P n a u v)
    rw [mixedProj_tmul, mixedProj_tmul, ← mul_assoc (cyclotomicMk P (n + 1) a (colour P n i)),
      ← map_mul, colour_mul_self, mul_assoc (_ : CyclotomicAlgebra P (n + 1) a) (u * _),
      mul_assoc u, ← map_mul, colour_mul_self, ← mul_assoc, cyclotomicMk_weightIdem_mul_self]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- `mixedProj` is linear on the left. -/
lemma mixedProj_mixedMulLeft (μ : SizeWeight I (n + 1)) (i j : I)
    (r : CyclotomicAlgebra P (n + 1) a) (t : MixedTensor P n a) :
    mixedProj P n a μ i j (mixedMulLeft r t) = mixedMulLeft r (mixedProj P n a μ i j t) := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    change mixedProj P n a μ i j (mixedMulLeft r (mixedTmul P n a u v)) =
      mixedMulLeft r (mixedProj P n a μ i j (mixedTmul P n a u v))
    rw [mixedProj_tmul, mixedMulLeft_tmul, mixedMulLeft_tmul, mixedProj_tmul, mul_assoc r u,
      ← mul_assoc _ r, (commute_cyclotomicMk_weightIdem μ r).eq, mul_assoc]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Colours of the last strand at the two ends of a mixed diagram. -/
lemma colour_mul_T_mul (i j : I) (u v : SizeAlgebra P (n + 1)) :
    colour P (n + 1) i *
        (addStrand P (n + 1) u * T P n * addStrand P (n + 1) v * colour P (n + 1) j) =
      addStrand P (n + 1) (u * colour P n j) * T P n * addStrand P (n + 1) (colour P n i * v) := by
  have hi : T (n := n + 2) P n * colour P n i = colour P (n + 1) i * T P n := by
    rw [T_mul_colour (by omega), Equiv.swap_apply_left]
  have hj : T (n := n + 2) P n * colour P (n + 1) j = colour P n j * T P n := by
    rw [T_mul_colour (by omega), Equiv.swap_apply_right]
  rw [map_mul, map_mul, addStrand_colour (Nat.lt_succ_self n),
    addStrand_colour (Nat.lt_succ_self n)]
  simp only [mul_assoc]
  rw [(commute_addStrand_colour v j).eq, ← mul_assoc (T P n), hj,
    mul_assoc (colour P n j), ← mul_assoc (colour P (n + 1) i),
    ← (commute_addStrand_colour u i).eq, mul_assoc,
    ← mul_assoc (colour P (n + 1) i), (commute_colour (n + 1) n i j).eq,
    mul_assoc (colour P n j), ← mul_assoc (colour P (n + 1) i), ← hi, mul_assoc]

/-- A mixed diagram stays mixed. -/
lemma sandwich_mul_T_mul (μ : SizeWeight I (n + 1)) (i j : I) (u v : SizeAlgebra P (n + 1)) :
    sandwich P n μ i j (addStrand P (n + 1) u * T P n * addStrand P (n + 1) v) =
      addStrand P (n + 1) (weightIdem P (n + 1) μ * (u * colour P n j)) * T P n *
        addStrand P (n + 1) (colour P n i * v) := by
  rw [sandwich_apply, colour_mul_T_mul, map_mul (addStrand P (n + 1)) (weightIdem P (n + 1) μ)]
  simp only [mul_assoc]

/-- An unmixed diagram stays unmixed. -/
lemma sandwich_topColour (μ : SizeWeight I (n + 1)) (i j : I)
    (c : I → Polynomial (SizeAlgebra P (n + 1))) :
    sandwich P n μ i j (topColour P (n + 1) c) = topColour P (n + 1)
      ((fun _ => C (weightIdem P (n + 1) μ)) * (Pi.single i 1 * (c * Pi.single j 1))) := by
  have hc (l : I) : colour P (n + 1) l = topColour P (n + 1) (Pi.single l 1) := by
    rw [topColour_single, map_one, one_mul]
  rw [sandwich_apply, map_mul, map_mul, map_mul, topColour_C, hc i, hc j]

/-- The mixed part of `sandwich`. -/
lemma mixedPart_sandwich (μ : SizeWeight I (n + 1)) (i j : I) (y : SizeAlgebra P (n + 2)) :
    mixedPart P n a (sandwich P n μ i j y) = mixedProj P n a μ i j (mixedPart P n a y) := by
  have hm : ∀ w ∈ mixed P (n + 1),
      mixedPart P n a (sandwich P n μ i j w) = mixedProj P n a μ i j (mixedPart P n a w) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨u, v⟩, rfl⟩ := hw
      show mixedPart P n a (sandwich P n μ i j (addStrand P (n + 1) u * T P n *
        addStrand P (n + 1) v)) = mixedProj P n a μ i j (mixedPart P n a
          (addStrand P (n + 1) u * T P n * addStrand P (n + 1) v))
      rw [sandwich_mul_T_mul, mixedPart_mul_T_mul, mixedPart_mul_T_mul, mixedProj_tmul]
      simp only [map_mul]
    | zero => simp
    | add s t _ _ hs ht => simp only [map_add, hs, ht]
    | smul c s _ hs => simp only [map_smul, hs]
  rw [← sub_add_cancel y (topColour P (n + 1) (topProj P (n + 1) y)), map_add, map_add, map_add,
    map_add, hm _ (sub_topColour_topProj_mem y), sandwich_topColour, mixedPart_topColour,
    mixedPart_topColour, map_zero]

/-- The unmixed parts between two colours of the last strand. -/
lemma unmixedPart_colour_mul_colour (i j l : I) (y : SizeAlgebra P (n + 2)) :
    unmixedPart P (n + 1) a (colour P (n + 1) i * (y * colour P (n + 1) j)) l =
      if i = j ∧ l = i then unmixedPart P (n + 1) a y i else 0 := by
  have h0 : ∀ z ∈ mixed P (n + 1), unmixedPart P (n + 1) a z = 0 := fun z hz => by
    funext l
    rw [unmixedPart_apply, topProj_eq_zero_of_mem_mixed hz, Pi.zero_apply, Polynomial.map_zero,
      Pi.zero_apply]
  have hm : ∀ w ∈ mixed P (n + 1),
      colour P (n + 1) i * (w * colour P (n + 1) j) ∈ mixed P (n + 1) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨u, v⟩, rfl⟩ := hw
      exact Submodule.subset_span ⟨(_, _), (colour_mul_T_mul i j u v).symm⟩
    | zero => simp
    | add s t _ _ hs ht => rw [add_mul, mul_add]; exact add_mem hs ht
    | smul c s _ hs => rw [smul_mul_assoc, mul_smul_comm]; exact Submodule.smul_mem _ c hs
  have hc (m : I) : colour P (n + 1) m = topColour P (n + 1) (Pi.single m 1) := by
    rw [topColour_single, map_one, one_mul]
  have h1 := h0 _ (sub_topColour_topProj_mem y)
  have h2 := h0 _ (hm _ (sub_topColour_topProj_mem y))
  rw [sub_mul, mul_sub, map_sub, sub_eq_zero] at h2
  rw [map_sub, sub_eq_zero] at h1
  rw [h1, h2, hc i, hc j, ← map_mul, ← map_mul, unmixedPart_topColour, unmixedPart_topColour]
  simp only [Pi.mul_apply, Polynomial.map_mul]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rcases eq_or_ne l i with rfl | hl
    · simp [Pi.single_eq_of_ne (show l ≠ j from fun e => h ⟨e, rfl⟩)]
    · simp [Pi.single_eq_of_ne hl]

/-- The unmixed parts of `sandwich`. -/
lemma unmixedPart_sandwich (μ : SizeWeight I (n + 1)) (i j l : I) (y : SizeAlgebra P (n + 2)) :
    unmixedPart P (n + 1) a (sandwich P n μ i j y) l =
      if i = j ∧ l = i then
        C (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)) * unmixedPart P (n + 1) a y i
      else 0 := by
  rw [sandwich_apply, unmixedPart_addStrand_mul, unmixedPart_colour_mul_colour]
  split_ifs <;> simp

/-- `sandwich` of a loop is the loop of the colour `i`, or zero. -/
lemma sandwich_loop (μ : SizeWeight I (n + 1)) (i j : I) (f : I → Polynomial k) :
    sandwich P n μ i j (loop P (n + 1) (a * f)) = if i = j then
      addStrand P (n + 1) (weightIdem P (n + 1) μ) *
        loop P (n + 1) (a * Pi.single i (f i)) else 0 := by
  rw [sandwich_apply, loop_mul_colour, colour_mul_loop]
  split_ifs with h
  · subst h
    congr 2
    funext l
    rcases eq_or_ne l i with rfl | hl <;> simp [*]
  · rw [show Pi.single i (1 : Polynomial k) * (Pi.single j 1 * (a * f)) = 0 from funext fun l => by
      rcases eq_or_ne l i with rfl | hl <;> simp [*], loop_zero, mul_zero]

/-! ### The combinations of loops -/

variable (P n a) in
/-- The two parts of a combination of the loops of colour `i`. -/
def loopCombination (i : I) : (ℕ →₀ CyclotomicAlgebra P (n + 1) a) →ₗ[k]
    MixedTensor P n a × Polynomial (CyclotomicAlgebra P (n + 1) a) :=
  Finsupp.lsum k fun p =>
    (LinearMap.flip mixedMulLeft.toLinearMap
        (mixedPart P n a (loop P (n + 1) (a * Pi.single i (Polynomial.X ^ p))))).prod
      (LinearMap.mulRight k (loopSeries P (n + 1) a i (Polynomial.X ^ p)) ∘ₗ
        (monomial (R := CyclotomicAlgebra P (n + 1) a) 0).restrictScalars k)

lemma loopCombination_single (i : I) (p : ℕ) (r : CyclotomicAlgebra P (n + 1) a) :
    loopCombination P n a i (Finsupp.single p r) =
      (mixedMulLeft r (mixedPart P n a (loop P (n + 1) (a * Pi.single i (Polynomial.X ^ p)))),
        C r * loopSeries P (n + 1) a i (Polynomial.X ^ p)) := by
  rw [loopCombination, Finsupp.lsum_single]
  rfl

/-- A combination of loops is zero in the quotient. -/
lemma mixedMap_loopCombination (i : I) (g : ℕ →₀ CyclotomicAlgebra P (n + 1) a) :
    mixedMap P n a (loopCombination P n a i g).1 +
      unmixedMap P (n + 1) a i (loopCombination P n a i g).2 = 0 := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' =>
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    rw [add_add_add_comm, hg, hg', add_zero]
  | single p r =>
    obtain ⟨r, rfl⟩ := cyclotomicMk_surjective r
    set y := loop P (n + 1) (a * Pi.single i (Polynomial.X ^ p))
    have h : cyclotomicMk P (n + 2) a (addStrand P (n + 1) r * y) = 0 := by
      rw [map_mul, cyclotomicMk_loop, mul_zero]
    rw [cyclotomicMk_eq_mixedMap_add_sum, mixedPart_addStrand_mul,
      Finset.sum_eq_single i] at h
    · rw [loopCombination_single, ← h, unmixedPart_addStrand_mul, loopSeries]
    · intro l _ hl
      have hy : colour P (n + 1) i * (y * colour P (n + 1) i) = y := by
        rw [loop_mul_colour, colour_mul_loop]
        congr 1
        funext m
        rcases eq_or_ne m i with rfl | hm <;> simp [*]
      rw [unmixedPart_addStrand_mul, ← hy, unmixedPart_colour_mul_colour,
        if_neg fun h => hl h.2, mul_zero, map_zero]
    · simp

variable (P n a) in
/-- The two parts of a diagram of weight `μ` and colour `i` at both ends. -/
def colourParts (μ : SizeWeight I (n + 1)) (i : I) : SizeAlgebra P (n + 2) →ₗ[k]
    MixedTensor P n a × Polynomial (CyclotomicAlgebra P (n + 1) a) :=
  ((mixedPart P n a).prod (LinearMap.proj i ∘ₗ unmixedPart P (n + 1) a)) ∘ₗ sandwich P n μ i i

lemma colourParts_apply (μ : SizeWeight I (n + 1)) (i : I) (y : SizeAlgebra P (n + 2)) :
    colourParts P n a μ i y = (mixedProj P n a μ i i (mixedPart P n a y),
      C (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)) * unmixedPart P (n + 1) a y i) := by
  show (mixedPart P n a _, unmixedPart P (n + 1) a _ i) = _
  rw [mixedPart_sandwich, unmixedPart_sandwich, if_pos ⟨rfl, rfl⟩]

/-- The parts of an element of the ideal are a combination of loops. -/
lemma exists_loopCombination_eq (μ : SizeWeight I (n + 1)) (i : I) {y : SizeAlgebra P (n + 2)}
    (hy : y ∈ cyclotomicIdeal P (n + 2) a) :
    ∃ g : ℕ →₀ CyclotomicAlgebra P (n + 1) a,
      (∀ p, g p * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) = g p) ∧
        loopCombination P n a i g = colourParts P n a μ i y := by
  set e := cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)
  let K := LinearMap.range (loopCombination P n a i ∘ₗ
    Finsupp.mapRange.linearMap (α := ℕ) (LinearMap.mulRight k e))
  suffices h : colourParts P n a μ i y ∈ K by
    obtain ⟨g, hg⟩ := h
    exact ⟨_, fun p => by simp [mul_assoc, e, cyclotomicMk_weightIdem_mul_self], hg⟩
  suffices h : killed P (n + 1) a ⊔ loopSpan P (n + 1) a ≤ K.comap (colourParts P n a μ i) from
    h (cyclotomicIdeal_le hy)
  refine sup_le (fun z hz => ?_) (Submodule.span_le.2 ?_)
  · rw [Submodule.mem_comap, colourParts_apply, mixedPart_eq_zero_of_mem_killed hz,
      unmixedPart_eq_zero_of_mem_killed hz]
    simp only [map_zero, Pi.zero_apply, mul_zero]
    exact zero_mem K
  rintro _ ⟨⟨r, f⟩, rfl⟩
  show colourParts P n a μ i (addStrand P (n + 1) r * loop P (n + 1) (a * f)) ∈ K
  have hrw : colourParts P n a μ i (addStrand P (n + 1) r * loop P (n + 1) (a * f)) =
      (mixedPart P n a (addStrand P (n + 1) (r * weightIdem P (n + 1) μ) *
        loop P (n + 1) (a * Pi.single i (f i))),
      unmixedPart P (n + 1) a (addStrand P (n + 1) (r * weightIdem P (n + 1) μ) *
        loop P (n + 1) (a * Pi.single i (f i))) i) := by
    show (mixedPart P n a _, unmixedPart P (n + 1) a _ i) = _
    rw [sandwich_addStrand_mul, sandwich_loop, if_pos rfl, ← mul_assoc, ← map_mul]
  rw [hrw]
  induction f i using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Pi.single_add, mul_add, loop_add, mul_add, map_add, map_add, Pi.add_apply,
      ← Prod.mk_add_mk]
    exact add_mem hp hq
  | monomial p c =>
    rw [← smul_X_eq_monomial, Pi.single_smul, mul_smul_comm, loop_smul, mul_smul_comm,
      map_smul, map_smul, Pi.smul_apply, ← Prod.smul_mk]
    refine Submodule.smul_mem _ c ⟨Finsupp.single p (cyclotomicMk P (n + 1) a r), ?_⟩
    rw [LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      loopCombination_single, mixedPart_addStrand_mul, unmixedPart_addStrand_mul]
    simp only [map_mul, LinearMap.mulRight_apply, loopSeries, e]

/-! ### The triangular system -/

variable (P n a) in
/-- The `q`-th equation on the parts of a diagram: a coefficient, or a dotted counit. -/
def window (i : I) (d : ℤ) (q : ℕ) :
    MixedTensor P n a × Polynomial (CyclotomicAlgebra P (n + 1) a) →ₗ[k]
      CyclotomicAlgebra P (n + 1) a :=
  if 0 ≤ q + d then (lcoeff (CyclotomicAlgebra P (n + 1) a) (q + d).toNat).restrictScalars k ∘ₗ
      LinearMap.snd k _ _
  else -(dottedCounit P n a i (-(q + d) - 1).toNat ∘ₗ LinearMap.fst k _ _)

lemma window_of_nonneg {i : I} {d : ℤ} {q : ℕ} (h : 0 ≤ q + d)
    (x : MixedTensor P n a × Polynomial (CyclotomicAlgebra P (n + 1) a)) :
    window P n a i d q x = x.2.coeff (q + d).toNat := by
  rw [window, if_pos h]; rfl

lemma window_of_neg {i : I} {d : ℤ} {q : ℕ} (h : (q : ℤ) + d < 0)
    (x : MixedTensor P n a × Polynomial (CyclotomicAlgebra P (n + 1) a)) :
    window P n a i d q x = -dottedCounit P n a i (-(q + d) - 1).toNat x.1 := by
  rw [window, if_neg (by omega)]; rfl

/-- The counits are linear on the left. -/
lemma dottedCounit_mixedMulLeft (i : I) (l : ℕ) (r : CyclotomicAlgebra P (n + 1) a)
    (t : MixedTensor P n a) :
    dottedCounit P n a i l (mixedMulLeft r t) = r * dottedCounit P n a i l t := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    change dottedCounit P n a i l (mixedMulLeft r (mixedTmul P n a u v)) =
      r * dottedCounit P n a i l (mixedTmul P n a u v)
    rw [mixedMulLeft_tmul, dottedCounit_tmul, dottedCounit_tmul]
    simp only [mul_assoc]
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]

lemma window_mul (i : I) (d : ℤ) (q : ℕ) (r : CyclotomicAlgebra P (n + 1) a)
    (t : MixedTensor P n a) (u : Polynomial (CyclotomicAlgebra P (n + 1) a)) :
    window P n a i d q (mixedMulLeft r t, C r * u) = r * window P n a i d q (t, u) := by
  rcases le_or_gt 0 ((q : ℤ) + d) with h | h
  · rw [window_of_nonneg h, window_of_nonneg h, coeff_C_mul]
  · rw [window_of_neg h, window_of_neg h, dottedCounit_mixedMulLeft, mul_neg]

/-- The parts of a diagram give a coefficient of the unmixed part of its dotted diagrams. -/
lemma window_parts (i : I) (d : ℤ) (q : ℕ) (y : SizeAlgebra P (n + 2)) :
    window P n a i d q (mixedPart P n a y, unmixedPart P (n + 1) a y i) =
      (unmixedPart P (n + 1) a (X P (n + 1) ^ (-(q + d)).toNat * y) i).coeff (q + d).toNat := by
  rcases le_or_gt 0 ((q : ℤ) + d) with h | h
  · rw [window_of_nonneg h, show (-((q : ℤ) + d)).toNat = 0 by omega, pow_zero, one_mul]
  · rw [window_of_neg h, show ((q : ℤ) + d).toNat = 0 by omega,
      show (-((q : ℤ) + d)).toNat = (-((q : ℤ) + d) - 1).toNat + 1 by omega,
      coeff_zero_unmixedPart_X_pow_mul]

lemma window_loopCombination (i : I) (d : ℤ) (q : ℕ)
    (g : ℕ →₀ CyclotomicAlgebra P (n + 1) a) :
    window P n a i d q (loopCombination P n a i g) = g.sum fun p r => r *
      window P n a i d q
        (mixedPart P n a (loop P (n + 1) (a * Pi.single i (Polynomial.X ^ p))),
          loopSeries P (n + 1) a i (Polynomial.X ^ p)) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' =>
    rw [map_add, map_add, hg, hg', Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
  | single p r => rw [loopCombination_single, window_mul, Finsupp.sum_single_index (zero_mul _)]

/-- The equations are triangular on the loops. -/
lemma window_loop {i : I} (hmonic : (a i).Monic) (μ : SizeWeight I (n + 1)) (p q : ℕ)
    (hpq : p ≤ q) :
    window P n a i (loopDegree D a i μ.1) q
        (mixedPart P n a (loop P (n + 1) (a * Pi.single i (Polynomial.X ^ p))),
          loopSeries P (n + 1) a i (Polynomial.X ^ p)) *
        cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) =
      if p = q then loopLead P i μ.1 • cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)
      else 0 := by
  set d := loopDegree D a i μ.1
  rw [show loopSeries P (n + 1) a i (Polynomial.X ^ p) =
      unmixedPart P (n + 1) a (loop P (n + 1) (a * Pi.single i (Polynomial.X ^ p))) i from rfl,
    window_parts, unmixedPart_eq_of_sub_mem_killed (X_pow_mul_loop_sub_mem _ i _), ← pow_add,
    ← loopSeries, coeff_loopSeries hmonic μ _ _ (by push_cast; omega)]
  congr 1
  exact propext ⟨fun h => by push_cast at h; omega, fun h => by push_cast; omega⟩

/-- A polynomial of degree below `D` from its coefficients. -/
lemma sum_monomial_fin {A : Type*} [Semiring A] {b : ℕ} (u : Polynomial A)
    (h : ∀ l, b ≤ l → u.coeff l = 0) : ∑ l : Fin b, monomial (l : ℕ) (u.coeff l) = u := by
  ext l
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rcases lt_or_ge l b with hl | hl
  · rw [Finset.sum_eq_single ⟨l, hl⟩]
    · simp
    · intro m _ hm
      rw [if_neg fun e => hm (Fin.ext e)]
    · simp
  · rw [h l hl]
    exact Finset.sum_eq_zero fun m _ => if_neg (by omega)

/-! ### The relations -/

/-- `mixedMap` commutes with fixing the weight and the colours. -/
lemma mixedMap_mixedProj (μ : SizeWeight I (n + 1)) (i j : I) (t : MixedTensor P n a) :
    mixedMap P n a (mixedProj P n a μ i j t) = sandwichQuot P n a μ i j (mixedMap P n a t) := by
  obtain ⟨y, rfl, hy⟩ := exists_mixedPart_eq t
  have h1 := cyclotomicMk_eq_mixedMap_add_sum (a := a) y
  have h2 := cyclotomicMk_eq_mixedMap_add_sum (a := a) (sandwich P n μ i j y)
  simp only [unmixedPart_sandwich, hy, Pi.zero_apply, mul_zero, ite_self, map_zero,
    Finset.sum_const_zero, add_zero, mixedPart_sandwich] at h1 h2
  rw [← h1, sandwichQuot_mk, h2]

/-- The parts of a combination of loops of weight `μ` have weight `μ` and colour `i`. -/
lemma loopCombination_fixed (μ : SizeWeight I (n + 1)) (i : I)
    {g : ℕ →₀ CyclotomicAlgebra P (n + 1) a}
    (hg : ∀ p, g p * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) = g p) :
    mixedProj P n a μ i i (loopCombination P n a i g).1 = (loopCombination P n a i g).1 ∧
      C (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)) * (loopCombination P n a i g).2 =
        (loopCombination P n a i g).2 := by
  rw [← g.sum_single, Finsupp.sum, map_sum, Prod.fst_sum, Prod.snd_sum, map_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_congr rfl fun p _ => ?_ <;> rw [loopCombination_single]
  · rw [mixedProj_mixedMulLeft, ← mixedPart_sandwich, sandwich_loop, if_pos rfl, Pi.single_eq_same,
      mixedPart_addStrand_mul, ← Module.End.mul_apply, ← map_mul, hg]
  · rw [← mul_assoc, ← map_mul, (commute_cyclotomicMk_weightIdem μ _).eq, hg]

/-- The equations on the parts of a diagram of weight `μ` have weight `μ`. -/
lemma window_colourParts_mul (μ : SizeWeight I (n + 1)) (i : I) (d : ℤ) (q : ℕ)
    (y : SizeAlgebra P (n + 2)) :
    window P n a i d q (colourParts P n a μ i y) *
        cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) =
      window P n a i d q (colourParts P n a μ i y) := by
  rw [← (commute_cyclotomicMk_weightIdem μ _).eq, colourParts_apply, ← window_mul,
    mixedMulLeft_mixedProj, ← mul_assoc, ← map_mul, cyclotomicMk_weightIdem_mul_self]

/-- Strands of two different colours pass each other: the diagrams of weight `μ` with colours `i`,
`j` of the last strand at the two ends are the mixed tensors. -/
theorem existsUnique_mixedMap_eq (μ : SizeWeight I (n + 1)) {i j : I} (hij : i ≠ j)
    {Y : CyclotomicAlgebra P (n + 2) a} (hY : sandwichQuot P n a μ i j Y = Y) :
    ∃! t, mixedProj P n a μ i j t = t ∧ mixedMap P n a t = Y := by
  have hker : ∀ y ∈ cyclotomicIdeal P (n + 2) a,
      mixedProj P n a μ i j (mixedPart P n a y) = 0 := by
    intro y hy
    suffices h : killed P (n + 1) a ⊔ loopSpan P (n + 1) a ≤
        LinearMap.ker (mixedProj P n a μ i j ∘ₗ mixedPart P n a) from h (cyclotomicIdeal_le hy)
    refine sup_le (fun z hz => ?_) (Submodule.span_le.2 ?_)
    · simp [mixedPart_eq_zero_of_mem_killed hz]
    rintro _ ⟨⟨r, f⟩, rfl⟩
    show mixedProj P n a μ i j (mixedPart P n a _) = 0
    rw [← mixedPart_sandwich, sandwich_addStrand_mul, sandwich_loop, if_neg hij, mul_zero,
      map_zero]
  obtain ⟨y, rfl⟩ := cyclotomicMk_surjective Y
  refine ⟨mixedProj P n a μ i j (mixedPart P n a y), ⟨mixedProj_mixedProj μ i j _, ?_⟩, ?_⟩
  · have h := cyclotomicMk_eq_mixedMap_add_sum (a := a) (sandwich P n μ i j y)
    simp only [mixedPart_sandwich, unmixedPart_sandwich, hij, false_and, if_false, map_zero,
      Finset.sum_const_zero, add_zero] at h
    rw [← h, ← sandwichQuot_mk, hY]
  · rintro t ⟨ht, htY⟩
    obtain ⟨w, hw, hw'⟩ := exists_mixedPart_eq t
    have hmem : w - y ∈ cyclotomicIdeal P (n + 2) a := by
      rw [← cyclotomicMk_eq_zero, map_sub, sub_eq_zero, cyclotomicMk_eq_mixedMap_add_sum, hw, hw']
      simpa using htY
    have h := hker _ hmem
    rwa [map_sub, map_sub, hw, ht, sub_eq_zero] at h

/-- A diagram and prescribed counits come from a mixed tensor and elements on dots. -/
lemma exists_mixedMap_add_eq {i : I} (hmonic : (a i).Monic) (μ : SizeWeight I (n + 1))
    {Y : CyclotomicAlgebra P (n + 2) a} (hY : sandwichQuot P n a μ i i Y = Y)
    {v : Fin (-loopDegree D a i μ.1).toNat → CyclotomicAlgebra P (n + 1) a}
    (hv : ∀ l, v l * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) = v l) :
    ∃ tc : MixedTensor P n a ×
        (Fin (loopDegree D a i μ.1).toNat → CyclotomicAlgebra P (n + 1) a),
      mixedProj P n a μ i i tc.1 = tc.1 ∧
      (∀ l, tc.2 l * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) = tc.2 l) ∧
      mixedMap P n a tc.1 + (∑ l, addStrandQuot P (n + 1) a (tc.2 l) *
        cyclotomicMk P (n + 2) a (X P (n + 1) ^ (l : ℕ) * colour P (n + 1) i)) = Y ∧
      ∀ l : Fin (-loopDegree D a i μ.1).toNat, dottedCounit P n a i l tc.1 = v l := by
  have hM := window_loop (P := P) (n := n) (a := a) hmonic μ
  generalize hd : loopDegree D a i μ.1 = d at v hv hM ⊢
  clear hd
  set e := cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) with he
  have hc : ∀ r, Commute e r := commute_cyclotomicMk_weightIdem μ
  have hee : e * e = e := cyclotomicMk_weightIdem_mul_self μ
  have hsum (c : Fin d.toNat → CyclotomicAlgebra P (n + 1) a) :
      unmixedMap P (n + 1) a i (∑ l : Fin d.toNat, monomial (l : ℕ) (c l)) =
        ∑ l, addStrandQuot P (n + 1) a (c l) *
          cyclotomicMk P (n + 2) a (X P (n + 1) ^ (l : ℕ) * colour P (n + 1) i) := by
    simp only [map_sum, unmixedMap_monomial]
  obtain ⟨y, rfl⟩ := cyclotomicMk_surjective Y
  set x₀ := colourParts P n a μ i y with hx₀
  have hx₀Y : mixedMap P n a x₀.1 + unmixedMap P (n + 1) a i x₀.2 =
      cyclotomicMk P (n + 2) a y := by
    rw [← hY, sandwichQuot_mk, cyclotomicMk_eq_mixedMap_add_sum, Finset.sum_eq_single i]
    · rfl
    · intro l _ hl
      rw [unmixedPart_sandwich, if_neg (fun h => hl h.2), map_zero]
    · simp
  let h : ℕ → CyclotomicAlgebra P (n + 1) a := fun q => window P n a i d q x₀ +
    if hq : (q : ℤ) + d < 0 then v ⟨(-(q + d) - 1).toNat, by omega⟩ else 0
  obtain ⟨g, hge, hg⟩ := exists_triangular hc (isUnit_loopLead i μ.1) hM
    (h := h) (fun q => by
      simp only [h, add_mul, window_colourParts_mul, hx₀, e]
      split_ifs
      · exact congrArg _ (hv _)
      · simp)
    (b := x₀.2.natDegree + d.natAbs + 1) (fun q hq => by
      simp only [h]
      rw [dif_neg (by omega), add_zero, window_of_nonneg (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)])
  set x := x₀ - loopCombination P n a i g with hx
  have hwin (q : ℕ) : window P n a i d q x =
      if hq : (q : ℤ) + d < 0 then -v ⟨(-(q + d) - 1).toNat, by omega⟩ else 0 := by
    rw [hx, map_sub, window_loopCombination, hg]
    simp only [h]
    split_ifs <;> simp
  have hhigh (l : ℕ) (hl : d.toNat ≤ l) : x.2.coeff l = 0 := by
    have hq := hwin ((l : ℤ) - d).toNat
    rwa [window_of_nonneg (by omega), dif_neg (by omega),
      show ((((l : ℤ) - d).toNat : ℤ) + d).toNat = l by omega] at hq
  have hfix : mixedProj P n a μ i i x.1 = x.1 ∧ C e * x.2 = x.2 := by
    have hG := loopCombination_fixed μ i hge
    rw [hx, Prod.fst_sub, Prod.snd_sub, map_sub, mul_sub, hG.1, hG.2, hx₀, colourParts_apply,
      mixedProj_mixedProj, ← mul_assoc, ← map_mul, hee]
    exact ⟨rfl, rfl⟩
  refine ⟨(x.1, fun l => x.2.coeff l), hfix.1, fun l => ?_, ?_, fun l => ?_⟩
  · rw [← (hc _).eq, ← coeff_C_mul, hfix.2]
  · rw [← hsum, sum_monomial_fin _ hhigh, hx, Prod.fst_sub, Prod.snd_sub, map_sub, map_sub,
      sub_add_sub_comm, mixedMap_loopCombination, sub_zero, hx₀Y]
  · have hq := hwin ((-d).toNat - 1 - l)
    have hl := l.2
    rw [window_of_neg (q := (-d).toNat - 1 - l) (d := d) (by omega), dif_pos (by omega),
      neg_inj] at hq
    convert hq using 3
    · omega
    · omega

/-- A mixed tensor and elements on dots are zero when their diagram and the counits vanish. -/
lemma eq_zero_of_mixedMap_add_eq_zero {i : I} (hmonic : (a i).Monic) (μ : SizeWeight I (n + 1))
    {t : MixedTensor P n a} (ht : mixedProj P n a μ i i t = t)
    {c : Fin (loopDegree D a i μ.1).toNat → CyclotomicAlgebra P (n + 1) a}
    (hcf : ∀ l, c l * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) = c l)
    (h0 : mixedMap P n a t + (∑ l, addStrandQuot P (n + 1) a (c l) *
      cyclotomicMk P (n + 2) a (X P (n + 1) ^ (l : ℕ) * colour P (n + 1) i)) = 0)
    (hv : ∀ l : Fin (-loopDegree D a i μ.1).toNat, dottedCounit P n a i l t = 0) :
    t = 0 ∧ c = 0 := by
  have hM := window_loop (P := P) (n := n) (a := a) hmonic μ
  generalize hd : loopDegree D a i μ.1 = d at c hcf h0 hv hM ⊢
  clear hd
  obtain ⟨w, hw, hw'⟩ := exists_mixedPart_eq t
  choose r hr using fun l => cyclotomicMk_surjective (c l)
  set y := w + topColour P (n + 1) (Pi.single i (∑ l : Fin d.toNat, monomial (l : ℕ) (r l))) with hy
  have hm : mixedPart P n a y = t := by rw [hy, map_add, hw, mixedPart_topColour, add_zero]
  have hu (j : I) : unmixedPart P (n + 1) a y j =
      if j = i then ∑ l : Fin d.toNat, monomial (l : ℕ) (c l) else 0 := by
    rw [hy, map_add, hw', zero_add, unmixedPart_topColour]
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, if_pos rfl, Polynomial.map_sum]
      simp only [map_monomial]
      exact Finset.sum_congr rfl fun l _ => congrArg (monomial (l : ℕ)) (hr l)
    · rw [Pi.single_eq_of_ne hj, if_neg hj, Polynomial.map_zero]
  have hmem : y ∈ cyclotomicIdeal P (n + 2) a := by
    rw [← cyclotomicMk_eq_zero, cyclotomicMk_eq_mixedMap_add_sum, hm,
      Finset.sum_eq_single i (fun j _ hj => by rw [hu, if_neg hj, map_zero]) (by simp), hu,
      if_pos rfl]
    simpa only [map_sum, unmixedMap_monomial] using h0
  obtain ⟨g, hge, hg⟩ := exists_loopCombination_eq μ i hmem
  have hparts : colourParts P n a μ i y = (t, ∑ l : Fin d.toNat, monomial (l : ℕ) (c l)) := by
    rw [colourParts_apply, hm, ht, hu, if_pos rfl, Finset.mul_sum]
    refine congrArg (Prod.mk t) (Finset.sum_congr rfl fun l _ => ?_)
    rw [C_mul_monomial, (commute_cyclotomicMk_weightIdem μ _).eq, hcf]
  rw [hparts] at hg
  have hzero : g = 0 := by
    refine eq_zero_of_triangular (commute_cyclotomicMk_weightIdem μ) (isUnit_loopLead i μ.1) hM
      hge fun q => ?_
    rw [← window_loopCombination, hg]
    rcases le_or_gt 0 ((q : ℤ) + d) with hq | hq
    · rw [window_of_nonneg hq, finsetSum_coeff]
      exact Finset.sum_eq_zero fun l _ => by rw [coeff_monomial, if_neg (by omega)]
    · rw [window_of_neg hq, hv ⟨_, by omega⟩, neg_zero]
  rw [hzero, map_zero] at hg
  refine ⟨(congrArg Prod.fst hg).symm, funext fun l => ?_⟩
  have hl := congrArg (fun q : Polynomial (CyclotomicAlgebra P (n + 1) a) => q.coeff l)
    (congrArg Prod.snd hg)
  simp only [Prod.snd_zero, coeff_zero, finsetSum_coeff, coeff_monomial] at hl
  rw [Finset.sum_eq_single l (fun m _ hm => if_neg fun e => hm (Fin.ext e)) (by simp),
    if_pos rfl] at hl
  exact hl.symm

/-- The relation for one colour: with `d = loopDegree D a i μ`, a diagram of weight `μ` and colour
`i` at both ends and `(-d)₊` elements of weight `μ` are, uniquely, a mixed tensor and `d₊`
elements: the diagram is the tensor's plus the elements on dots, the other elements its counits. -/
theorem existsUnique_mixedMap_add_eq {i : I} (hmonic : (a i).Monic) (μ : SizeWeight I (n + 1))
    {Y : CyclotomicAlgebra P (n + 2) a} (hY : sandwichQuot P n a μ i i Y = Y)
    {v : Fin (-loopDegree D a i μ.1).toNat → CyclotomicAlgebra P (n + 1) a}
    (hv : ∀ l, v l * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) = v l) :
    ∃! tc : MixedTensor P n a ×
        (Fin (loopDegree D a i μ.1).toNat → CyclotomicAlgebra P (n + 1) a),
      mixedProj P n a μ i i tc.1 = tc.1 ∧
      (∀ l, tc.2 l * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) = tc.2 l) ∧
      mixedMap P n a tc.1 + (∑ l, addStrandQuot P (n + 1) a (tc.2 l) *
        cyclotomicMk P (n + 2) a (X P (n + 1) ^ (l : ℕ) * colour P (n + 1) i)) = Y ∧
      ∀ l : Fin (-loopDegree D a i μ.1).toNat, dottedCounit P n a i l tc.1 = v l := by
  obtain ⟨tc, h1, h2, h3, h4⟩ := exists_mixedMap_add_eq hmonic μ hY hv
  refine ⟨tc, ⟨h1, h2, h3, h4⟩, ?_⟩
  rintro tc' ⟨g1, g2, g3, g4⟩
  obtain ⟨ht, hc⟩ := eq_zero_of_mixedMap_add_eq_zero (t := tc'.1 - tc.1) (c := tc'.2 - tc.2)
    hmonic μ (by rw [map_sub, g1, h1]) (fun l => by rw [Pi.sub_apply, sub_mul, g2, h2])
    (by simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sub_add_sub_comm, g3,
      h3, sub_self])
    (fun l => by rw [map_sub, g4, h4, sub_self])
  exact Prod.ext (sub_eq_zero.1 ht) (sub_eq_zero.1 hc)

/-! ### One strand -/

/-- On one strand nothing mixes. -/
lemma topColour_topProj_zero (y : SizeAlgebra P 1) : topColour P 0 (topProj P 0 y) = y := by
  have h : y - topColour P 0 (topProj P 0 y) = 0 := by
    have hle : mixed P 0 ≤ ⊥ := Submodule.span_le.2 <| by
      rintro _ ⟨⟨r, s⟩, rfl⟩
      show addStrand P 0 r * T P (0 - 1) * addStrand P 0 s = 0
      rw [T_out (by omega), mul_zero, zero_mul]
    exact hle (sub_topColour_topProj_mem y)
  exact (sub_eq_zero.1 h).symm

/-- A polynomial with scalar coefficients commutes with the constants. -/
lemma commute_map_C {A : Type*} [Semiring A] [Algebra k A] (q : Polynomial k) (r : A) :
    Commute (q.map (algebraMap k A)) (C r) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add]; exact hp.add_left hq
  | monomial p c =>
    rw [map_monomial, commute_iff_eq, monomial_mul_C, C_mul_monomial, Algebra.commutes]

/-- The multiples of `a i` vanish in the quotient of one strand. -/
lemma unmixedMap_zero_mul (i : I) (g : Polynomial (CyclotomicAlgebra P 0 a)) :
    unmixedMap P 0 a i ((a i).map (algebraMap k _) * g) = 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial l r =>
    obtain ⟨r, rfl⟩ := cyclotomicMk_surjective r
    have h : cyclotomicMk P 1 a (addStrand P 0 r * loop P 0
        (a * Pi.single i (Polynomial.X ^ l))) = 0 := by
      rw [map_mul, cyclotomicMk_loop, mul_zero]
    rw [← topColour_topProj_zero (_ * _), cyclotomicMk_topColour, Finset.sum_eq_single i] at h
    · rw [← h, ← unmixedPart_apply, unmixedPart_addStrand_mul, ← loopSeries, loopSeries_zero,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, ← mul_assoc,
        ← (commute_map_C (a i) _).eq, mul_assoc, C_mul_X_pow_eq_monomial]
    · intro j _ hj
      have hy : loop P 0 (a * Pi.single i (Polynomial.X ^ l)) * colour P 0 i =
          loop P 0 (a * Pi.single i (Polynomial.X ^ l)) := by
        rw [loop_mul_colour]
        congr 1
        funext m
        rcases eq_or_ne m i with rfl | hm <;> simp [*]
      rw [← hy, ← mul_assoc, ← topColour_topProj_zero (addStrand P 0 r * _),
        show colour P 0 i = topColour P 0 (Pi.single i 1) by rw [topColour_single, map_one, one_mul],
        ← map_mul, topProj_topColour, Pi.mul_apply, Pi.single_eq_of_ne hj, mul_zero,
        Polynomial.map_zero, map_zero]
    · simp

/-- The quotient of one strand is free over that of none on the dots below the degree of `a i`,
colour by colour. -/
theorem existsUnique_sum_dots_eq {i : I} (hmonic : (a i).Monic) {Y : CyclotomicAlgebra P 1 a}
    (hY : Y * cyclotomicMk P 1 a (colour P 0 i) = Y) :
    ∃! c : Fin (a i).natDegree → CyclotomicAlgebra P 0 a,
      ∑ l, addStrandQuot P 0 a (c l) * cyclotomicMk P 1 a (X P 0 ^ (l : ℕ) * colour P 0 i) = Y := by
  set A := CyclotomicAlgebra P 0 a
  set p := (a i).map (algebraMap k A)
  have hp : p.Monic := hmonic.map _
  have hsum (c : Fin (a i).natDegree → A) :
      ∑ l, addStrandQuot P 0 a (c l) * cyclotomicMk P 1 a (X P 0 ^ (l : ℕ) * colour P 0 i) =
        unmixedMap P 0 a i (∑ l : Fin (a i).natDegree, monomial (l : ℕ) (c l)) := by
    simp only [map_sum, unmixedMap_monomial]
  have hdeg : (a i).natDegree = 0 ∨ Subsingleton A ∨ p.natDegree = (a i).natDegree := by
    rcases subsingleton_or_nontrivial A with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (hmonic.natDegree_map _))
  have huniq (c : Fin (a i).natDegree → A)
      (hc : ∑ l, addStrandQuot P 0 a (c l) *
        cyclotomicMk P 1 a (X P 0 ^ (l : ℕ) * colour P 0 i) = 0) : c = 0 := by
    choose r hr using fun l => cyclotomicMk_surjective (c l)
    set u := ∑ l : Fin (a i).natDegree, monomial (l : ℕ) (c l)
    set y := topColour P 0 (Pi.single i (∑ l : Fin (a i).natDegree, monomial (l : ℕ) (r l))) with hy
    have hu : unmixedPart P 0 a y i = u := by
      rw [hy, unmixedPart_topColour, Pi.single_eq_same, Polynomial.map_sum]
      simp only [map_monomial]
      exact Finset.sum_congr rfl fun l _ => congrArg (monomial (l : ℕ)) (hr l)
    have hmem : y ∈ cyclotomicIdeal P 1 a := by
      rw [← cyclotomicMk_eq_zero, hy, cyclotomicMk_topColour, Finset.sum_eq_single i
        (fun j _ hj => by rw [Pi.single_eq_of_ne hj, Polynomial.map_zero, map_zero]) (by simp),
        ← unmixedPart_topColour, ← hy, hu, ← hsum, hc]
    obtain ⟨g, hg⟩ : u ∈ LinearMap.range (LinearMap.mulLeft k p) := by
      rw [← hu]
      suffices h : killed P 0 a ⊔ loopSpan P 0 a ≤ (LinearMap.range (LinearMap.mulLeft k p)).comap
          (LinearMap.proj i ∘ₗ unmixedPart P 0 a) from h (cyclotomicIdeal_le hmem)
      refine sup_le (fun z hz => ?_) (Submodule.span_le.2 ?_)
      · exact ⟨0, by simp [unmixedPart_eq_zero_of_mem_killed hz]⟩
      rintro _ ⟨⟨s, f⟩, rfl⟩
      refine ⟨C (cyclotomicMk P 0 a s) * (f i).map (algebraMap k A), ?_⟩
      show p * _ = unmixedPart P 0 a (addStrand P 0 s * loop P 0 (a * f)) i
      have hf : colour P 0 i * loop P 0 (a * f) = loop P 0 (a * Pi.single i (f i)) := by
        rw [colour_mul_loop]
        congr 1
        funext m
        rcases eq_or_ne m i with rfl | hm <;> simp [*]
      rw [unmixedPart_addStrand_mul, ← mul_assoc, (commute_map_C (a i) _).eq, mul_assoc,
        ← Polynomial.map_mul, ← loopSeries_zero, loopSeries, ← hf]
      congr 1
      rw [show colour P 0 i = topColour P 0 (Pi.single i 1) by rw [topColour_single, map_one, one_mul],
        ← topColour_topProj_zero (loop P 0 (a * f)), ← map_mul, unmixedPart_topColour,
        unmixedPart_topColour]
      simp
    funext l
    have hl : u.coeff l = c l := by
      rw [finsetSum_coeff, Finset.sum_eq_single l
        (fun m _ hm => by rw [coeff_monomial, if_neg fun e => hm (Fin.ext e)]) (by simp),
        coeff_monomial, if_pos rfl]
    rcases hdeg with h | h | h
    · exact absurd l.2 (by omega)
    · exact Subsingleton.elim _ _
    · suffices g = 0 by rw [← hl, ← hg, this]; simp
      by_contra hne
      have hlt : u.natDegree < (a i).natDegree :=
        lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := (a i).natDegree - 1) _ _ fun m _ =>
          (natDegree_monomial_le _).trans (by have := m.2; omega)) (by have := l.2; omega)
      rw [← hg, LinearMap.mulLeft_apply, hp.natDegree_mul' hne, h] at hlt
      omega
  obtain ⟨y, rfl⟩ := cyclotomicMk_surjective Y
  set q := unmixedPart P 0 a y i
  have hy : unmixedMap P 0 a i q = cyclotomicMk P 1 a y := by
    rw [← hY, ← map_mul, ← topColour_topProj_zero y,
      show colour P 0 i = topColour P 0 (Pi.single i 1) by rw [topColour_single, map_one, one_mul],
      ← map_mul, cyclotomicMk_topColour, Finset.sum_eq_single i
      (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp [q, unmixedPart_apply]
  have hlow (l : ℕ) (hl : (a i).natDegree ≤ l) : (q %ₘ p).coeff l = 0 := by
    rcases subsingleton_or_nontrivial A with h | h
    · exact Subsingleton.elim _ _
    · refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt q hp).trans_le ?_)
      exact (degree_le_natDegree.trans (by rw [hmonic.natDegree_map]; exact le_rfl)).trans
        (WithBot.coe_le_coe.2 hl)
  have hex : ∑ l : Fin (a i).natDegree, addStrandQuot P 0 a ((q %ₘ p).coeff l) *
      cyclotomicMk P 1 a (X P 0 ^ (l : ℕ) * colour P 0 i) = cyclotomicMk P 1 a y := by
    rw [hsum, sum_monomial_fin _ hlow, ← hy]
    conv_rhs => rw [← modByMonic_add_div q p, map_add, unmixedMap_zero_mul, add_zero]
  refine ⟨_, hex, fun c hc => sub_eq_zero.1 (huniq _ ?_)⟩
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hc, hex, sub_self]

end SizeAlgebra

end Canon.KLR

end
