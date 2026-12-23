import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.KnotCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.BraidStateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The symmetry principle for coloured Jones polynomials of knots

At a primitive `2r`-th root of unity `a` the reduced coloured Jones polynomial of a knot takes the
same value in the colours `n` and `r - n`. In the cut state sum of a closed braid the weights
depend on the colour only through `a ^ (2n)`, so the colour `r + j` gives the value of the colour
`j`; cut at the label `j` its non-zero labellings stay in `[j, r)`, where they are those of the
colour `r - j` moved up by `j`.

## Main results

* `Canon.LinkDiagram.exists_coloredJones_eq_mul_symmetric`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

namespace MelvinMorton

variable {R : Type*} [CommRing R] (A Z : Rˣ)

/-- The difference `A ^ (2x) - A ^ (-2x)`. -/
def powGap (x : ℤ) : R := ((A ^ (2 * x) : Rˣ) : R) - ((A ^ (-(2 * x)) : Rˣ) : R)

/-- The gap at zero vanishes. -/
theorem powGap_zero : powGap A 0 = 0 := by simp [powGap]

/-- The gap is odd. -/
theorem powGap_neg (x : ℤ) : powGap A (-x) = -powGap A x := by simp [powGap]

variable {A} in
/-- The gap has every period `r` with `A ^ (2r) = 1`. -/
theorem powGap_add_period {r : ℕ} (hA : A ^ (2 * (r : ℤ)) = 1) (x : ℤ) :
    powGap A ((r : ℤ) + x) = powGap A x := by
  simp [powGap, mul_add, zpow_add, zpow_neg, hA]

/-- A lowering factor is a signed gap. -/
theorem loweringFactor_eq_powGap (pos : Bool) (n a i : ℕ) :
    loweringFactor A (A ^ (n : ℤ)) pos a i =
      (if pos then 1 else -1) * powGap A ((n : ℤ) + i - a) := by
  simp only [loweringFactor, powGap, ← zpow_mul, ← zpow_add]
  ring_nf

/-- The Gaussian binomial in `A²` cleared of its denominator. -/
theorem qBinom_mul_prod_powGap :
    ∀ n k : ℕ, qBinom (A ^ 2) n k * ∏ t ∈ range k, powGap A ((t : ℤ) + 1) =
      ∏ t ∈ range k, powGap A ((n : ℤ) - t)
  | n, 0 => by simp
  | 0, k + 1 => by
    rw [qBinom_zero_succ, zero_mul, prod_eq_zero (mem_range.2 (Nat.succ_pos k))]
    simp [powGap_zero]
  | n + 1, k + 1 => by
    have h₁ := qBinom_mul_prod_powGap n (k + 1)
    rw [prod_range_succ, prod_range_succ] at h₁
    have h₀ := qBinom_mul_prod_powGap n k
    have hq : ∀ e : ℤ, ((A ^ 2) ^ e : Rˣ) = A ^ (2 * e) := fun e => by
      rw [zpow_mul]; rfl
    have hs : ∏ t ∈ range (k + 1), powGap A (((n + 1 : ℕ) : ℤ) - t) =
        powGap A ((n : ℤ) + 1) * ∏ t ∈ range k, powGap A ((n : ℤ) - t) := by
      rw [prod_range_succ', mul_comm]
      congr 1
      simp
    have key : ((A ^ (2 * ((k : ℤ) + 1)) : Rˣ) : R) * powGap A ((n : ℤ) - k) +
        ((A ^ (2 * ((k : ℤ) - n)) : Rˣ) : R) * powGap A ((k : ℤ) + 1) =
          powGap A ((n : ℤ) + 1) := by
      simp only [powGap, mul_sub, ← Units.val_mul, ← zpow_add]
      ring_nf
    rw [hs, qBinom_succ_succ, hq, hq, prod_range_succ]
    linear_combination ((A ^ (2 * ((k : ℤ) + 1)) : Rˣ) : R) * h₁ +
      ((A ^ (2 * ((k : ℤ) - n)) : Rˣ) : R) * powGap A ((k : ℤ) + 1) * h₀ +
      (∏ t ∈ range k, powGap A ((n : ℤ) - t)) * key

variable {A Z}

/-- The weights of a variable colour depend on it only through the square of its unit. -/
theorem colourStateWeight_congr_sq (D : LinkDiagram) {Z' : Rˣ} (hZ : Z ^ 2 = Z' ^ 2)
    (s : Fin D.numCrossings × Bool → ℤ) (v₀ : Fin D.numCrossings × Bool)
    (l : Fin D.numCrossings × Bool → ℕ) :
    colourStateWeight D A Z s v₀ l = colourStateWeight D A Z' s v₀ l := by
  have h : ∀ e : ℤ, Z ^ (2 * e) = Z' ^ (2 * e) := fun e => by
    simp only [zpow_mul, zpow_ofNat, hZ]
  have h2 : Z ^ (2 : ℤ) = Z' ^ (2 : ℤ) := by simpa using h 1
  have h2' : Z ^ (-2 : ℤ) = Z' ^ (-2 : ℤ) := by simpa using h (-1)
  have hw : colourWeight A Z = colourWeight A Z' := by
    funext pos u l u' l'
    simp only [colourWeight, colourEntry, leadingUnit, loweringFactor]
    cases pos <;> simp [h2, h2']
  have he : edgeWeight A Z = edgeWeight A Z' := by
    funext t b
    rw [edgeWeight, edgeWeight, show -(2 * t) = 2 * -t by ring, h]
  rw [colourStateWeight, colourStateWeight, hw, he]

section Root

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ} (hA : IsPrimitiveRoot A (2 * r))
include hA

/-- An integer power form of `A ^ (2r) = 1`. -/
theorem zpow_two_mul_root : A ^ (2 * (r : ℤ)) = 1 := by
  rw [show (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hA.pow_eq_one]

/-- Powers with exponents congruent modulo `2r` agree. -/
theorem zpow_eq_of_dvd {e e' : ℤ} (h : 2 * (r : ℤ) ∣ e - e') : A ^ e = A ^ e' := by
  obtain ⟨c, hc⟩ := h
  rw [show e = e' + 2 * r * c by omega, zpow_add, zpow_mul, zpow_two_mul_root hA, one_zpow,
    mul_one]

/-- The gap vanishes at `r`. -/
theorem powGap_period_self : powGap A (r : ℤ) = 0 := by
  simpa [powGap_zero] using powGap_add_period (zpow_two_mul_root hA) 0

variable (hr : Odd r)
include hr

/-- The gap does not vanish strictly between `0` and `r`. -/
theorem powGap_ne_zero {x : ℤ} (h0 : 0 < x) (hx : x < r) : powGap A x ≠ 0 := by
  intro h
  rw [powGap, sub_eq_zero] at h
  have h4 : A ^ (4 * x) = 1 := by
    rw [show 4 * x = 2 * x - -(2 * x) by ring, zpow_sub, Units.ext h, mul_inv_cancel]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
  rw [show 4 * (n : ℤ) = ((4 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    hA.pow_eq_one_iff_dvd, show 4 * n = 2 * (2 * n) by ring] at h4
  have hd := Nat.Coprime.dvd_of_dvd_mul_left (hr.coprime_two_right)
    (Nat.dvd_of_mul_dvd_mul_left two_pos h4)
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- A product of fewer than `r` consecutive gaps from `1` is not zero. -/
theorem prod_powGap_succ_ne_zero {k : ℕ} (hk : k < r) :
    ∏ t ∈ range k, powGap A ((t : ℤ) + 1) ≠ 0 :=
  prod_ne_zero_iff.2 fun t ht => powGap_ne_zero hA hr (by omega) (by
    have := mem_range.1 ht
    omega)

omit hr in
/-- In colour `r + j` the lower strand does not step down through `j`. -/
theorem colourEntry_eq_zero_through_colour {j a k : ℕ} (pos : Bool) (b : ℕ) (ha : j ≤ a)
    (hk : a - j < k) : colourEntry A (A ^ ((r + j : ℕ) : ℤ)) pos a b k = 0 := by
  rw [colourEntry, prod_eq_zero (mem_range.2 hk), mul_zero]
  rw [loweringFactor_eq_powGap, show ((r + j : ℕ) : ℤ) + (a - j : ℕ) - a = r by omega,
    powGap_period_self hA, mul_zero]

/-- In every colour the lower strand does not step down through `r`. -/
theorem colourEntry_eq_zero_through_root {a k : ℕ} (n : ℕ) (pos : Bool) (b : ℕ) (ha : r ≤ a)
    (hk : a - r < k) : colourEntry A (A ^ (n : ℤ)) pos a b k = 0 := by
  rcases lt_or_ge k r with hkr | hkr
  · have h : qBinom (A ^ 2) a k = 0 := by
      refine (mul_eq_zero.1 ((qBinom_mul_prod_powGap A a k).trans
        (prod_eq_zero (mem_range.2 hk) ?_))).resolve_right (prod_powGap_succ_ne_zero hA hr hkr)
      rw [show (a : ℤ) - (a - r : ℕ) = r by omega, powGap_period_self hA]
    rw [colourEntry, h, mul_zero, zero_mul]
  · have hr0 : (0 : ℤ) < r := by exact_mod_cast hr.pos
    set i := (((a : ℤ) - n) % r).toNat with hi
    have hi' : (i : ℤ) = ((a : ℤ) - n) % r := by
      rw [hi, Int.toNat_of_nonneg (Int.emod_nonneg _ hr0.ne')]
    have hik : i < k := by
      have := Int.emod_lt_of_pos ((a : ℤ) - n) hr0
      omega
    rw [colourEntry, prod_eq_zero (mem_range.2 hik), mul_zero]
    rw [loweringFactor_eq_powGap, hi']
    have hd := Int.emod_add_mul_ediv ((a : ℤ) - n) r
    set c := ((a : ℤ) - n) / r
    rw [show (n : ℤ) + ((a : ℤ) - n) % r - a = -(r * c) by omega, powGap_neg, powGap,
      show 2 * ((r : ℤ) * c) = 2 * r * c by ring, zpow_neg, zpow_mul, zpow_two_mul_root hA]
    simp

/-- Moved up by `j`, an entry in colour `r + j` is the entry in colour `r - j`. -/
theorem colourEntry_add_colour {j a k : ℕ} (hj : j ≤ r) (pos : Bool) (b : ℕ) (hk : k < r) :
    colourEntry A (A ^ ((r + j : ℕ) : ℤ)) pos (a + j) (b + j) k =
      colourEntry A (A ^ ((r - j : ℕ) : ℤ)) pos a b k := by
  have hu : leadingUnit (A ^ ((r + j : ℕ) : ℤ)) pos ^ (((a + j : ℕ) : ℤ) + (b + j : ℕ) + 1) *
      A ^ entryShift pos (a + j) (b + j) k =
        leadingUnit (A ^ ((r - j : ℕ) : ℤ)) pos ^ ((a : ℤ) + b + 1) * A ^ entryShift pos a b k := by
    simp only [leadingUnit, ← zpow_mul, ← zpow_add]
    refine zpow_eq_of_dvd hA ?_
    cases pos <;> simp only [entryShift, Bool.false_eq_true, if_false, if_true]
    · exact ⟨2 * j, by push_cast [Nat.cast_sub hj]; ring⟩
    · exact ⟨-2 * j, by push_cast [Nat.cast_sub hj]; ring⟩
  rw [colourEntry, colourEntry, hu, mul_assoc, mul_assoc]
  congr 1
  refine mul_right_cancel₀ (prod_powGap_succ_ne_zero hA hr hk) ?_
  rw [mul_right_comm, qBinom_mul_prod_powGap, mul_right_comm (qBinom (A ^ 2) a k),
    qBinom_mul_prod_powGap, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hp := powGap_add_period (zpow_two_mul_root hA)
  rw [loweringFactor_eq_powGap, loweringFactor_eq_powGap,
    show ((r + j : ℕ) : ℤ) + i - (a + j : ℕ) = r + -((a : ℤ) - i) by push_cast; ring, hp,
    show ((r - j : ℕ) : ℤ) + i - (a : ℕ) = r + -(((a + j : ℕ) : ℤ) - i) by omega, hp,
    powGap_neg, powGap_neg]
  ring

variable (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ) {v₀ : Fin D.numCrossings × Bool}

/-- Moved up by `j`, the weight of a labelling in colour `r + j` is that in colour `r - j`. -/
theorem colourStateWeight_add_colour {j : ℕ} (hj : j ≤ r) {l : Fin D.numCrossings × Bool → ℕ}
    (hl : ∀ v, l v < r) :
    colourStateWeight D A (A ^ ((r + j : ℕ) : ℤ)) s v₀ (fun v => l v + j) =
      colourStateWeight D A (A ^ ((r - j : ℕ) : ℤ)) s v₀ l := by
  rw [colourStateWeight, colourStateWeight, LinkDiagram.stateWeight, LinkDiagram.stateWeight]
  refine congrArg₂ _ (prod_congr rfl fun c _ => ?_) (prod_congr rfl fun v _ => ?_)
  · set x := l (c, false)
    set x' := l (D.nextVisit (c, false))
    unfold colourWeight
    by_cases h : x' ≤ x ∧
        x' + l (D.nextVisit (c, true)) = x + l (c, true)
    · rw [if_pos (by omega), if_pos h, show x + j - (x' + j) = x - x' by omega,
        colourEntry_add_colour hA hr hj _ _ ((Nat.sub_le _ _).trans_lt (hl _))]
    · rw [if_neg (by omega), if_neg h]
  · rcases eq_or_ne v v₀ with rfl | hv
    · simp
    · simp only [Function.update_of_ne hv, edgeWeight]
      congr 1
      simp only [← zpow_mul, ← zpow_add]
      exact zpow_eq_of_dvd hA ⟨0, by push_cast [Nat.cast_sub hj]; ring⟩

variable (hcyc : ∀ w v, ∃ k, (⇑D.nextVisit)^[k] w = v)
include hcyc

/-- Cut at the label `j`, the labellings in colour `r + j` that count lie between `j` and `r`. -/
theorem mem_Ico_of_colourStateWeight_ne_zero {j : ℕ} (hj : j < r)
    {l : Fin D.numCrossings × Bool → ℕ} (h₀ : l v₀ = j)
    (h : colourStateWeight D A (A ^ ((r + j : ℕ) : ℤ)) s v₀ l ≠ 0)
    (v : Fin D.numCrossings × Bool) : j ≤ l v ∧ l v < r := by
  have hflow : IsFlow D l :=
    by_contra fun hl => h (colourStateWeight_eq_zero (v₀ := v₀) _ _ s hl)
  have hzero : ∀ t : ℕ, (∀ pos a b k, t ≤ a → a - t < k →
      colourEntry A (A ^ ((r + j : ℕ) : ℤ)) pos a b k = 0) →
      ∀ u w, l u < t → t ≤ l w → False := by
    intro t ht u w hu hw
    obtain ⟨⟨c, b⟩, h₁, h₂⟩ := exists_step_down (hcyc u) hu hw
    obtain rfl : b = false := hflow.eq_lower_of_step_down (h₂.trans_le h₁)
    refine h ?_
    rw [colourStateWeight, LinkDiagram.stateWeight, prod_eq_zero (mem_univ c), zero_mul]
    unfold colourWeight
    rw [if_pos (hflow c), ht _ _ _ _ h₁ (by omega)]
  exact ⟨not_lt.1 fun hv => hzero j
      (fun pos a b k ha hk => colourEntry_eq_zero_through_colour hA pos b ha hk) v v₀ hv h₀.ge,
    not_le.1 fun hv => hzero r
      (fun pos a b k ha hk => colourEntry_eq_zero_through_root hA hr _ pos b ha hk) v₀ v
      (by omega) hv⟩

/-- Cut at the label `j`, the sum in colour `r + j` is that in colour `r - j`. -/
theorem sum_labelBox_add_colour {j : ℕ} (hj : j < r) :
    ∑ l ∈ labelBox D v₀ j (r + j), colourStateWeight D A (A ^ ((r + j : ℕ) : ℤ)) s v₀ l =
      ∑ l ∈ labelBox D v₀ 0 (r - j), colourStateWeight D A (A ^ ((r - j : ℕ) : ℤ)) s v₀ l := by
  rw [← sum_filter_of_ne (p := fun l => ∀ v, j ≤ l v ∧ l v < r) fun l hl h v =>
    mem_Ico_of_colourStateWeight_ne_zero hA hr D s hcyc hj (mem_labelBox.1 hl).2 h v]
  refine (sum_nbij' (fun l v => l v + j) (fun l v => l v - j) (fun l hl => ?_) (fun l hl => ?_)
    (fun l _ => funext fun v => Nat.add_sub_cancel _ _)
    (fun l hl => funext fun v => Nat.sub_add_cancel ((mem_filter.1 hl).2 v).1) fun l hl => ?_).symm
  · obtain ⟨hb, h₀⟩ := mem_labelBox.1 hl
    simp only [mem_filter, mem_labelBox, h₀, zero_add]
    exact ⟨⟨fun v => by have := hb v; omega, trivial⟩, fun v => by have := hb v; omega⟩
  · obtain ⟨hl, hI⟩ := mem_filter.1 hl
    simp only [mem_labelBox, (mem_labelBox.1 hl).2, Nat.sub_self]
    exact ⟨fun v => by have := hI v; omega, trivial⟩
  · exact (colourStateWeight_add_colour hA hr D s hj.le fun v => by
      have := (mem_labelBox.1 hl).1 v
      omega).symm

omit hr in
/-- The sum cut at zero has period `r` in the colour. -/
theorem sum_cutBox_add_root {j : ℕ} (hj : 1 ≤ j) :
    ∑ l ∈ cutBox D v₀ (r + j), colourStateWeight D A (A ^ ((r + j : ℕ) : ℤ)) s v₀ l =
      ∑ l ∈ cutBox D v₀ j, colourStateWeight D A (A ^ (j : ℤ)) s v₀ l := by
  have hZ : (A ^ ((r + j : ℕ) : ℤ)) ^ 2 = (A ^ (j : ℤ)) ^ 2 := by
    simp only [← zpow_natCast, ← zpow_mul]
    exact zpow_eq_of_dvd hA ⟨1, by push_cast; ring⟩
  rw [sum_congr rfl fun l _ => colourStateWeight_congr_sq D hZ s v₀ l]
  refine (sum_subset (fun l hl => ?_) fun l hl hl' => ?_).symm
  · simp only [mem_cutBox] at hl ⊢
    exact ⟨fun v => (hl.1 v).trans_le (Nat.le_add_left _ _), hl.2⟩
  · simp only [mem_cutBox] at hl hl'
    obtain ⟨v, hv⟩ : ∃ v, j ≤ l v := by
      by_contra hne
      exact hl' ⟨fun v => not_le.1 fun hv => hne ⟨v, hv⟩, hl.2⟩
    exact colourStateWeight_eq_zero_of_le A s (hcyc v₀) hj hl.2 hv

end Root

end MelvinMorton

namespace LinkDiagram

open MelvinMorton QHolonomicity

/-- The coloured Jones polynomials of a knot diagram are the quantum integers times Laurent
polynomials, whose values at a primitive `2r`-th root of unity, `r` odd, agree in the colours `n`
and `r - n`. -/
theorem exists_coloredJones_eq_mul_symmetric {D : LinkDiagram} {L : Link} (hD : D.Represents L)
    (hK : D.IsKnotDiagram) :
    ∃ P : ℕ → ℤ[T;T⁻¹], (∀ n : ℕ, 1 ≤ n → D.coloredJones n = bracketQInt n * P n) ∧
      ∀ (r : ℕ) (a : ℂˣ), Odd r → IsPrimitiveRoot (a : ℂ) (2 * r) →
        ∀ n : ℕ, 1 ≤ n → n < r → bracketEval a (P (r - n)) = bracketEval a (P n) := by
  obtain ⟨m, w, hm, hasc, hw⟩ :=
    exists_isAscending_represents ⟨L, hD.isKnotDiagram_iff.1 hK⟩
  have hKw : w.closureDiagram.IsKnotDiagram := hw.isKnotDiagram_iff.2 (hD.isKnotDiagram_iff.1 hK)
  set E := w.closureDiagram with hE
  set v₀ : Fin E.numCrossings × Bool := edgeAt (isTouched_of_isKnotDiagram hm hKw) 0 ⟨0, by omega⟩
  set s : Fin E.numCrossings × Bool → ℤ := axisTurning w
  let S : ℕ → ℕ → ℤ[T;T⁻¹] := fun c n => ∑ l ∈ labelBox E v₀ c n,
    colourStateWeight E laurentVariable (laurentVariable ^ (n : ℤ)) s v₀ l
  have hS : ∀ (n : ℕ) (c : Fin n), D.coloredJones n = bracketQInt n * S c n := fun n c =>
    (coloredJones_eq_of_isIsotopic hD hw (Link.isIsotopic_refl _) hK n).trans
      (coloredJones_closureDiagram hm hKw (kauffmanBracket_cable_closureDiagram
        (isTouched_of_isKnotDiagram hm hKw) (by omega) hasc) c)
  refine ⟨S 0, fun n hn => hS n ⟨0, hn⟩, fun r a hr ha n hn hnr => ?_⟩
  have hq : bracketQInt ((r + n : ℕ) : ℤ) ≠ 0 := by
    intro h
    have h' := congrArg intLaurentToRatFunc h
    rw [map_zero, intLaurentToRatFunc_bracketQInt, qInt_natCast] at h'
    have h'' := sub_inv_mul_qNat (QHolonomicity.bracketUnit ^ 2) (r + n)
    rw [h', mul_zero, eq_comm, sub_eq_zero] at h''
    have h₁ : ((QHolonomicity.bracketUnit ^ 2) ^ (2 * ((r + n : ℕ) : ℤ))) = 1 := by
      rw [two_mul, zpow_add]
      nth_rw 2 [Units.ext h'']
      rw [← zpow_add, add_neg_cancel, zpow_zero]
    rw [← zpow_natCast, ← zpow_mul] at h₁
    have := bracketUnit_zpow_inj _ h₁
    omega
  have hswap : S n (r + n) = S 0 (r + n) := mul_left_cancel₀ hq
    (((hS (r + n) ⟨n, by omega⟩).symm).trans (hS (r + n) ⟨0, by omega⟩))
  have hu : Units.map (bracketEval a).toMonoidHom laurentVariable = a := Units.ext <| by
    show bracketEval a (laurentVariable : ℤ[T;T⁻¹]) = (a : ℂ)
    rw [laurentVariable, IsUnit.unit_spec, bracketEval_T, zpow_one]
  have hmap : ∀ c N, bracketEval a (S c N) = ∑ l ∈ labelBox E v₀ c N,
      colourStateWeight E a (a ^ (N : ℤ)) s v₀ l := fun c N => by
    rw [show S c N = _ from rfl, map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_colourStateWeight, map_zpow, hu]
  have hA : IsPrimitiveRoot a (2 * r) := IsPrimitiveRoot.coe_units_iff.1 ha
  have hcyc := exists_iterate_nextVisit_eq hKw
  have h := congrArg (bracketEval a) hswap
  rw [hmap, hmap] at h
  rw [hmap, hmap]
  exact (sum_labelBox_add_colour hA hr E s hcyc hnr).symm.trans
    (h.trans (sum_cutBox_add_root hA E s hcyc hn))

end LinkDiagram

end Canon

end
