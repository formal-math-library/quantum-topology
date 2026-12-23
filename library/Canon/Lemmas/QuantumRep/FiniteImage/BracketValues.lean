/-
The Kauffman bracket of framed links of Euclidean 3-space at roots of unity of small order.
-/
import Canon.Lemmas.QuantumRep.FiniteImage.Criterion
import Canon.Lemmas.Skein.Bracket.LinkingValue
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.LinkPoly.JonesFourthRootLink
import Canon.Lemmas.LinkPoly.JonesSixthRootLink
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.Burau.KernelCount

/-!
# The Kauffman bracket at roots of unity of order `12`, `16` and `24`

Let `A` be a complex root of unity.  The Kauffman bracket of a framed link of `ℝ³` at `A` is the
value at `A` of a polynomial with integer coefficients, the same for all the `n`-th roots of
unity, since it is a unit `(-A ^ 3) ^ k` times the state sum of a code of the link.  Its absolute
value is `|δ|` times the absolute value of the Jones polynomial of the link at
`t ^ (1 / 2) = A⁻¹ ^ 2`, where `δ = -A ^ 2 - A⁻¹ ^ 2`.  At the primitive roots of unity of order
`4r` for `r = 3`, `4`, `6`, where `|δ|² = 1`, `2`, `3`, the known values of the Jones polynomial
give the absolute value of the bracket:

* `r = 3`: the bracket has absolute value `1` (it is the linking value);
* `r = 4`: the bracket of a link with `c` components is zero or has square modulus `2 ^ c`
  (the Jones polynomial at `t = i`);
* `r = 6`: the square modulus of the bracket is a power of `3`, the number of vectors over `ℤ/3`
  fixed by a Burau matrix (the Jones polynomial at `t = exp (π i / 3)`).

The values of the Jones polynomial are known at one root of unity of each order; they pass to
the others because the square modulus is an integer
(`QuantumRep.norm_sq_eval₂_eq_of_isPrimitiveRoot`).

## Main statements

* `QuantumRep.exists_polynomial_bracket_eq`
* `QuantumRep.norm_bracket_of_isPrimitiveRoot_twelve`
* `QuantumRep.normSq_bracket_of_isPrimitiveRoot_sixteen`
* `QuantumRep.exists_normSq_bracket_eq_three_pow`
* `Skein.FramedLink.numComponentsB_le_card`: a framed link that is a union of `c` connected sets
  has at most `c` components.
-/

open scoped Manifold ContDiff

open Polynomial Diagram LinkPoly LinkPoly.KauffmanDescent Skein.KauffmanSphere

noncomputable section

namespace Burau

/-- For a prime `p`, the number of vectors over `ℤ/p` fixed by the Burau matrix of a braid at
`t = -1` is a power of `p`: the fixed vectors form a vector space over `ℤ/p`. -/
theorem exists_numFixed_eq_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (β : Braid.BraidGroup n) :
    ∃ k : ℕ, numFixed p β = p ^ k := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod p)
    (V := LinearMap.ker (Matrix.mulVecLin ((rep (-1 : (ZMod p)ˣ) 1 n β).val - 1)))
  rw [Nat.card_zmod] at h
  refine ⟨Module.finrank (ZMod p)
    (LinearMap.ker (Matrix.mulVecLin ((rep (-1 : (ZMod p)ˣ) 1 n β).val - 1))), ?_⟩
  rw [numFixed_eq_natCard_sub_one_mulVec, ← h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply])

end Burau

namespace Skein

namespace FramedLink

section ComponentCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A framed link whose underlying set is the union of finitely many connected sets `C i` has at
most as many components as there are sets `C i`. -/
theorem numComponentsB_le_card {ι : Type*} [Finite ι] {L : FramedLink I M} {C : ι → Set M}
    (hC : ∀ i, IsPreconnected (C i)) (hL : (L : Set M) = ⋃ i, C i) :
    L.numComponentsB ≤ Nat.card ι := by
  have hsub : ∀ i, C i ⊆ (L : Set M) := fun i => by
    rw [hL]
    exact Set.subset_iUnion C i
  choose pt hpt using fun i : {i : ι // (C i).Nonempty} => i.2
  have hsurj : Function.Surjective fun i : {i : ι // (C i).Nonempty} =>
      (ConnectedComponents.mk (⟨pt i, hsub i (hpt i)⟩ : (L : Set M)) :
        ConnectedComponents (L : Set M)) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hx : (x : M) ∈ ⋃ i, C i := hL ▸ x.2
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    refine ⟨⟨i, ⟨x, hi⟩⟩, ?_⟩
    have hpre : IsPreconnected ((Subtype.val : ↥(L : Set M) → M) ⁻¹' C i) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        Set.inter_eq_right.2 (hsub i)]
      exact hC i
    exact ConnectedComponents.coe_eq_coe'.2
      (hpre.subset_connectedComponent (x := x) hi (hpt ⟨i, ⟨x, hi⟩⟩))
  calc L.numComponentsB ≤ Nat.card {i : ι // (C i).Nonempty} :=
        Nat.card_le_card_of_surjective _ hsurj
    _ ≤ Nat.card ι := Finite.card_subtype_le _

end ComponentCount

end FramedLink

end Skein

namespace QuantumRep

/-- The Kauffman bracket of a framed link of `ℝ³` at the complex `n`-th roots of unity `A` is
the value at `A` of one polynomial with integer coefficients. -/
theorem exists_polynomial_bracket_eq (L : Skein.FramedLink 𝓘(ℝ, E3) E3) {n : ℕ} (hn : 0 < n) :
    ∃ q : ℤ[X], ∀ A : ℂˣ, (A : ℂ) ^ n = 1 → Skein.FramedLink.bracket A L = aeval (A : ℂ) q := by
  -- the polynomial `Y` stands for `A⁻¹`
  set Y : ℤ[X] := X ^ (n - 1) with hY
  have hYA : ∀ A : ℂˣ, (A : ℂ) ^ n = 1 → aeval (A : ℂ) Y = ((A⁻¹ : ℂˣ) : ℂ) := by
    intro A hA
    rw [hY, map_pow, aeval_X, Units.val_inv_eq_inv_val]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel hn, hA]
  obtain ⟨u, hu⟩ : ∃ u : ℤ[X], ∀ A : ℂˣ, (A : ℂ) ^ n = 1 →
      (((-A ^ 3) ^ (L.framing - selfWrithe L.coreCode) : ℂˣ) : ℂ) = aeval (A : ℂ) u := by
    obtain ⟨m, hm | hm⟩ := (L.framing - selfWrithe L.coreCode).eq_nat_or_neg
    · refine ⟨(-X ^ 3) ^ m, fun A _ => ?_⟩
      rw [hm, zpow_natCast, map_pow, map_neg, map_pow, aeval_X, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_pow_eq_pow_val]
    · refine ⟨(-Y ^ 3) ^ m, fun A hA => ?_⟩
      rw [hm, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, ← inv_pow, map_pow, map_neg, map_pow,
        hYA A hA, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_pow_eq_pow_val]
  refine ⟨u * ∑ s : L.coreCode.State, X ^ (Finset.univ.filter fun c => s c = false).card *
    Y ^ (Finset.univ.filter fun c => s c = true).card *
    (-X ^ 2 - Y ^ 2) ^ L.coreCode.numCircles s, fun A hA => ?_⟩
  rw [map_mul, ← hu A hA, map_sum, Skein.FramedLink.bracket, bracketAt]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_mul, map_pow, map_sub, map_neg, aeval_X, hYA A hA]

/-- For a complex number `A` of absolute value `1`, the square of the absolute value of
`δ = -A ^ 2 - A⁻¹ ^ 2` is `2 + A ^ 4 + A⁻¹ ^ 4`. -/
theorem norm_sq_delta_eq {A : ℂˣ} (hA : ‖(A : ℂ)‖ = 1) :
    ((‖-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) =
      2 + (A : ℂ) ^ 4 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4 := by
  have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj hA]
  have hc' : starRingEnd ℂ ((A⁻¹ : ℂˣ) : ℂ) = (A : ℂ) := by
    rw [← hc, Complex.conj_conj]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_neg, map_pow, map_pow, hc, hc']
  linear_combination (2 * (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 2) * h1

/-- At a primitive twelfth root of unity `A`, the scalar `δ = -A ^ 2 - A⁻¹ ^ 2` has absolute
value `1`. -/
theorem norm_sq_delta_of_isPrimitiveRoot_twelve {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) 12) :
    ‖-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 = 1 := by
  have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have h12 : (A : ℂ) ^ 12 = 1 := hA.pow_eq_one
  have h4 : (A : ℂ) ^ 4 - 1 ≠ 0 := fun h => by
    have := hA.dvd_of_pow_eq_one 4 (sub_eq_zero.1 h)
    omega
  have h8 : (A : ℂ) ^ 8 + (A : ℂ) ^ 4 + 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left h4
    linear_combination h12
  have h := norm_sq_delta_eq (hA.norm'_eq_one (by norm_num))
  have hp : ((A⁻¹ : ℂˣ) : ℂ) ^ 4 * (A : ℂ) ^ 4 = 1 := by
    rw [← mul_pow, mul_comm, h1, one_pow]
  have h' : ((‖-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [h]
    linear_combination ((A⁻¹ : ℂˣ) : ℂ) ^ 4 * h8 - ((A : ℂ) ^ 4 + 1) * hp
  exact_mod_cast h'

/-- At a primitive sixteenth root of unity `A`, the scalar `δ = -A ^ 2 - A⁻¹ ^ 2` has absolute
value `√2`. -/
theorem norm_sq_delta_of_isPrimitiveRoot_sixteen {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) 16) :
    ‖-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 = 2 := by
  have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have h8 : (A : ℂ) ^ 8 = -1 :=
    (hA.pow (by norm_num) (show 16 = 8 * 2 by norm_num)).eq_neg_one_of_two_right
  have h := norm_sq_delta_eq (hA.norm'_eq_one (by norm_num))
  have hp : ((A⁻¹ : ℂˣ) : ℂ) ^ 4 * (A : ℂ) ^ 4 = 1 := by
    rw [← mul_pow, mul_comm, h1, one_pow]
  have h' : ((‖-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) = 2 := by
    rw [h]
    linear_combination ((A⁻¹ : ℂˣ) : ℂ) ^ 4 * h8 - (A : ℂ) ^ 4 * hp
  exact_mod_cast h'

/-- At a primitive twenty-fourth root of unity `A`, the scalar `δ = -A ^ 2 - A⁻¹ ^ 2` has
absolute value `√3`. -/
theorem norm_sq_delta_of_isPrimitiveRoot_twentyFour {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) 24) :
    ‖-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 = 3 := by
  have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have h12 : (A : ℂ) ^ 12 = -1 :=
    (hA.pow (by norm_num) (show 24 = 12 * 2 by norm_num)).eq_neg_one_of_two_right
  have h4 : (A : ℂ) ^ 4 + 1 ≠ 0 := fun h => by
    have h8 : (A : ℂ) ^ 8 = 1 := by linear_combination ((A : ℂ) ^ 4 - 1) * h
    have := hA.dvd_of_pow_eq_one 8 h8
    omega
  have h8 : (A : ℂ) ^ 8 - (A : ℂ) ^ 4 + 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left h4
    linear_combination h12
  have h := norm_sq_delta_eq (hA.norm'_eq_one (by norm_num))
  have hp : ((A⁻¹ : ℂˣ) : ℂ) ^ 4 * (A : ℂ) ^ 4 = 1 := by
    rw [← mul_pow, mul_comm, h1, one_pow]
  have h' : ((‖-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) = 3 := by
    rw [h]
    linear_combination ((A⁻¹ : ℂˣ) : ℂ) ^ 4 * h8 - ((A : ℂ) ^ 4 - 1) * hp
  exact_mod_cast h'

/-- For a complex number `A` of absolute value `1`, the absolute value of the Kauffman bracket of
a nonempty framed link of `ℝ³` is `|δ|` times the absolute value of the Jones state sum of any
code of the link at `t ^ (1 / 2) = A⁻¹ ^ 2`, where `δ = -A ^ 2 - A⁻¹ ^ 2`. -/
theorem norm_bracket_eq_of_isCode {A : ℂˣ} (hA : ‖(A : ℂ)‖ = 1) {L : Skein.FramedLink 𝓘(ℝ, E3) E3}
    {P : PD} (h : IsCode L P) (hL : L ≠ ∅) (o : P.Orientation) :
    ‖(L.bracket A : ℂ)‖ =
      ‖-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ * ‖jonesAt (A⁻¹ ^ 2) P o‖ := by
  have hunit : ∀ k : ℤ, ‖(((-A ^ 3) ^ k : ℂˣ) : ℂ)‖ = 1 := by
    intro k
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_neg, Units.val_pow_eq_pow_val, norm_neg,
      norm_pow, hA, one_pow, one_zpow]
  have hp : 0 < P.numCrossings ∨ 0 < P.loops := by
    have := h.pos hL
    omega
  rw [Skein.FramedLink.bracket_eq_of_isCode A h, ← delta_mul_normBracket A P hp,
    jonesAt_eq_zpow_mul_normBracket, norm_mul, norm_mul, norm_mul, hunit, hunit, one_mul, one_mul]

/-- At a primitive twelfth root of unity, the Kauffman bracket of a framed link of `ℝ³` has
absolute value `1`. -/
theorem norm_bracket_of_isPrimitiveRoot_twelve (A : ℂˣ) (hA : IsPrimitiveRoot (A : ℂ) 12)
    (L : Skein.FramedLink 𝓘(ℝ, E3) E3) : ‖(Skein.FramedLink.bracket A L : ℂ)‖ = 1 := by
  have hA1 : ‖(A : ℂ)‖ = 1 := hA.norm'_eq_one (by norm_num)
  have hA12 : A ^ 12 = 1 := Units.ext (by simpa using hA.pow_eq_one)
  have hκ : ‖((Skein.linkingUnit ℂ A 1 : ℂˣ) : ℂ)‖ = 1 := by
    rw [Skein.linkingUnit, Units.val_neg, norm_neg, Units.val_zpow_eq_zpow_val, norm_zpow, hA1,
      one_zpow]
  have hδ : ‖-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (norm_sq_delta_of_isPrimitiveRoot_twelve hA)
  rw [Skein.FramedLink.bracket_eq_linkingValue hA12, Skein.linkingValue, norm_mul, norm_pow,
    norm_pow, hκ, hδ, one_pow, one_pow, mul_one]

/-- At a primitive sixteenth root of unity, the Kauffman bracket of a framed link of `ℝ³` with
`c` components is zero or has `2 ^ c` as the square of its absolute value. -/
theorem normSq_bracket_of_isPrimitiveRoot_sixteen (A : ℂˣ) (hA : IsPrimitiveRoot (A : ℂ) 16)
    (L : Skein.FramedLink 𝓘(ℝ, E3) E3) :
    Complex.normSq (Skein.FramedLink.bracket A L) = 0 ∨
      Complex.normSq (Skein.FramedLink.bracket A L) = 2 ^ L.numComponentsB := by
  rw [Complex.normSq_eq_norm_sq]
  by_cases hL : L = ∅
  · subst hL
    right
    rw [Skein.FramedLink.bracket_empty, Skein.FramedLink.numComponents_empty]
    simp
  obtain ⟨n, b, hb, o, hLb, hP⟩ := L.isCode_coreCode
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn =>
    hL ((Skein.FramedLink.eq_empty_iff L).2 (hLb.trans ((Skein.bandSet_eq_empty_iff b).2 hn)))
  have hnum : L.numComponentsB = n := Skein.FramedLink.numComponents_eq hb hLb
  set x₀ : ℂˣ := Units.mk0 (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I))
    (Complex.exp_ne_zero _) with hx₀
  have hx₀' : IsPrimitiveRoot (x₀ : ℂ) 8 := by
    have h8 := Complex.isPrimitiveRoot_exp 8 (by norm_num)
    have he : (x₀ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
      rw [hx₀, Units.val_mk0]
      congr 1
      push_cast
      ring
    rw [he]
    exact h8
  have hx' : IsPrimitiveRoot (((A⁻¹ ^ 2 : ℂˣ)) : ℂ) 8 := by
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    exact hA.inv.pow (by norm_num) (by norm_num)
  have key : ∀ c : ℤ, Complex.normSq (jonesAt x₀ L.coreCode o) = c →
      ‖jonesAt (A⁻¹ ^ 2) L.coreCode o‖ ^ 2 = c := by
    intro c hc
    rw [← eval₂_jones_eq_jonesAt] at hc ⊢
    rw [Complex.normSq_eq_norm_sq] at hc
    exact QuantumRep.norm_sq_eval₂_eq_of_isPrimitiveRoot hx₀' hx' hc
  rw [norm_bracket_eq_of_isCode (hA.norm'_eq_one (by norm_num)) L.isCode_coreCode hL o, mul_pow,
    norm_sq_delta_of_isPrimitiveRoot_sixteen hA, hnum]
  rcases normSq_jonesAt_exp_quarter_eq_zero_or hn hP x₀ rfl with h0 | h1
  · left
    rw [key 0 (by rw [h0]; simp)]
    simp
  · right
    rw [key (2 ^ (n - 1)) (by rw [h1]; push_cast; rfl)]
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hn]

/-- At a primitive twenty-fourth root of unity, the square of the absolute value of the Kauffman
bracket of a framed link of `ℝ³` is a power of `3`. -/
theorem exists_normSq_bracket_eq_three_pow (A : ℂˣ) (hA : IsPrimitiveRoot (A : ℂ) 24)
    (L : Skein.FramedLink 𝓘(ℝ, E3) E3) :
    ∃ a : ℕ, Complex.normSq (Skein.FramedLink.bracket A L) = 3 ^ a := by
  simp only [Complex.normSq_eq_norm_sq]
  by_cases hL : L = ∅
  · subst hL
    refine ⟨0, ?_⟩
    rw [Skein.FramedLink.bracket_empty]
    simp
  obtain ⟨n, b, hb, o, hLb, hP⟩ := L.isCode_coreCode
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn =>
    hL ((Skein.FramedLink.eq_empty_iff L).2 (hLb.trans ((Skein.bandSet_eq_empty_iff b).2 hn)))
  obtain ⟨n', w, hQ⟩ := Braid.exists_closureDiagram_isDiagramOf hn (coreLink b hb)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk⟩ := Burau.exists_numFixed_eq_pow 3 (Braid.BraidGroup.mk (n' + 1) (FreeGroup.mk w))
  set x₀ : ℂˣ := Units.mk0 (Complex.exp ((Real.pi / 6 : ℝ) * Complex.I))
    (Complex.exp_ne_zero _) with hx₀
  have hx₀' : IsPrimitiveRoot (x₀ : ℂ) 12 := by
    have h12 := Complex.isPrimitiveRoot_exp 12 (by norm_num)
    have he : (x₀ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (12 : ℕ)) := by
      rw [hx₀, Units.val_mk0]
      congr 1
      push_cast
      ring
    rw [he]
    exact h12
  have hx' : IsPrimitiveRoot (((A⁻¹ ^ 2 : ℂˣ)) : ℂ) 12 := by
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    exact hA.inv.pow (by norm_num) (by norm_num)
  have h3 := three_mul_normSq_jonesAt_of_isDiagramOf hP hQ x₀ rfl
  rw [hk, Complex.normSq_eq_norm_sq, ← eval₂_jones_eq_jonesAt] at h3
  have hn3 : ‖(3 : ℂ)‖ ^ 2 = 9 := by norm_num
  -- the Jones polynomial times `3` has an integer as the square of its absolute value
  have h9 : ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x₀ (3 * jones L.coreCode o)‖ ^ 2 =
      ((3 ^ (k + 1) : ℤ) : ℝ) := by
    rw [map_mul, map_ofNat, norm_mul, mul_pow, hn3]
    push_cast at h3 ⊢
    rw [pow_succ' (3 : ℝ) k]
    linarith
  have h9' := QuantumRep.norm_sq_eval₂_eq_of_isPrimitiveRoot hx₀' hx' h9
  rw [map_mul, map_ofNat, norm_mul, mul_pow, eval₂_jones_eq_jonesAt, hn3] at h9'
  push_cast at h9'
  rw [pow_succ' (3 : ℝ) k] at h9'
  refine ⟨k, ?_⟩
  rw [norm_bracket_eq_of_isCode (hA.norm'_eq_one (by norm_num)) L.isCode_coreCode hL o, mul_pow,
    norm_sq_delta_of_isPrimitiveRoot_twentyFour hA]
  linarith

end QuantumRep
