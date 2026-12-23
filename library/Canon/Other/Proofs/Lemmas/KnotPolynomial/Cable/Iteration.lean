import Canon.Other.Proofs.KnotPolynomial.JonesSlopes
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Degree
import Canon.Other.Proofs.Lemmas.KnotPolynomial.FigureEight.ColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QuasiPolynomial
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnotAsymptotics
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# The extreme degrees along iterated cabling

Starting from the quantum integers, the values of the unknot, and repeating the cabling formula,
the extreme degrees keep branches with an integral slope and a linear coefficient of non-positive
sign. A cabling with parameters `(±1, q)` of the unknot gives the unknot back, since the sum
telescopes.

## Main results

* `Canon.CableDegree.cableSum_bracketQInt`: the cables of the unknot that are unknotted
* `Canon.CableDegree.HasIntegralBranches.cable`: one more cabling
* `Canon.CableDegree.hasIntegralBranches_torus`: the first cabling that is knotted
* `Canon.CableDegree.HasIntegralBranches.branchesRealized_max`,
  `Canon.CableDegree.HasIntegralBranches.branchesRealized_min`
* `Canon.CableDegree.IsBranched.cable`, `Canon.CableDegree.IsBranched.branchesRealized`: the
  induction step of iterated torus knots and what it gives
-/

noncomputable section

namespace Canon.CableDegree

open LaurentPolynomial Filter Finset

/-- Over the unknot the cabling sum times `A² - A⁻²` is Morton's sum. -/
theorem qSub_mul_cableSum_bracketQInt (P : ℤ) (q n : ℕ) :
    Trefoil.qSub 1 *
        (T (-(P * q * ((n : ℤ) ^ 2 - 1))) * cableSum P q bracketQInt (fun _ => 1) n) =
      TorusKnotJones.mortonSum P q n := by
  have hint : ∀ m : ℤ, Trefoil.qSub 1 * bracketQInt m = T (2 * m) - T (-(2 * m)) := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [FigureEight.bracketQInt_mul, Trefoil.qSub, neg_mul]
    · rw [bracketQInt, qInt_neg, mul_neg, ← bracketQInt, FigureEight.bracketQInt_mul,
        Trefoil.qSub, neg_sub]
      ring_nf
  rw [mul_left_comm, TorusKnotJones.mortonSum, cableSum, mul_sum]
  refine congrArg _ ?_
  rw [sum_sub_distrib]
  nth_rewrite 3 [← sum_range_reflect]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [cableTerm, map_one, one_mul, mul_left_comm, hint, mul_sub, ← T_add, ← T_add,
    TorusKnotJones.weightAt_reflect (mem_range.1 hi), TorusKnotJones.weightAt]
  congr 2 <;> ring

/-- A cable of the unknot with `P = ±1` has the values of the unknot. -/
theorem cableSum_bracketQInt {P : ℤ} (hP : P = 1 ∨ P = -1) (q n : ℕ) :
    T (-(P * q * ((n : ℤ) ^ 2 - 1))) * cableSum P q bracketQInt (fun _ => 1) n =
      bracketQInt n := by
  have hne : (Trefoil.qSub 1 : ℤ[T;T⁻¹]) ≠ 0 :=
    TorusKnotAsymptotics.T_sub_T_ne_zero (m := 2) two_pos
  refine mul_left_cancel₀ hne ?_
  rw [qSub_mul_cableSum_bracketQInt, FigureEight.bracketQInt_mul, Trefoil.qSub]
  rcases hP with rfl | rfl
  · rw [← TorusKnotJones.mortonSum_comm, TorusKnotJones.mortonSum_one, neg_mul]
  · rw [← TorusKnotJones.mortonSum_comm, TorusKnotJones.mortonSum_neg_right,
      TorusKnotJones.mortonSum_one, map_sub, invert_T, invert_T, neg_sub, neg_neg, neg_mul]

/-- The degree of `G m` is eventually a quadratic quasi-polynomial of period two with integral
quadratic and non-positive linear coefficient, and each branch is in the relation `R`. -/
def HasIntegralBranches (R : ℤ → ℚ → Prop) (G : ℕ → ℤ[T;T⁻¹]) : Prop :=
  ∃ (α : ℕ → ℤ) (β γ : ℕ → ℚ),
    (Function.Periodic α 2 ∧ Function.Periodic β 2 ∧ Function.Periodic γ 2) ∧
    (∀ n, β n ≤ 0 ∧ R (α n) (β n)) ∧
    ∀ᶠ m : ℕ in atTop, G m ≠ 0 ∧
      (((G m).degree.unbotD 0 : ℤ) : ℚ) = α m * (m : ℚ) ^ 2 + β m * m + γ m

/-- A weaker relation keeps integral branches. -/
theorem HasIntegralBranches.mono {R R' : ℤ → ℚ → Prop} {G : ℕ → ℤ[T;T⁻¹]}
    (h : HasIntegralBranches R G) (hR : ∀ s b, R s b → R' s b) : HasIntegralBranches R' G := by
  obtain ⟨α, β, γ, hper, hS, hdeg⟩ := h
  exact ⟨α, β, γ, hper, fun n => ⟨(hS n).1, hR _ _ (hS n).2⟩, hdeg⟩

/-- An odd sequence with the values of the unknot in every colour is that of the unknot. -/
theorem eq_bracketQInt_of_forall_natCast {J : ℤ → ℤ[T;T⁻¹]} (hJ : ∀ m, J (-m) = -J m)
    (hu : ∀ n : ℕ, J n = bracketQInt n) : J = bracketQInt := funext fun m => by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact hu k
  · rw [hJ, hu k, bracketQInt, bracketQInt, qInt_neg]

/-- An integer is not a slope `P / q` in lowest terms with `q ≥ 2`. -/
theorem add_mul_ne_zero {P : ℤ} {q : ℕ} (hq : 2 ≤ q) (hco : IsCoprime P (q : ℤ)) (s : ℤ) :
    P + q * s ≠ 0 := by
  intro h
  have hdvd : (q : ℤ) ∣ P := ⟨-s, by linarith⟩
  have := Int.isUnit_iff.1 (hco.isUnit_of_dvd' hdvd dvd_rfl)
  omega

variable {P : ℤ} {q : ℕ} {G : ℤ → ℤ[T;T⁻¹]} {H : ℕ → ℤ[T;T⁻¹]} {R R' : ℤ → ℚ → Prop}

/-- One cabling of a sequence of integral branches: the annulus gives the branch `(-P q, 0)`, the
other branches come from those of the companion. -/
theorem hasIntegralBranches_cable_of_le (hq : 2 ≤ q) (hco : IsCoprime P (q : ℤ))
    (hodd : ∀ m, G (-m) = -G m) {α : ℕ → ℤ} {β γ : ℕ → ℚ}
    (hper : Function.Periodic α 2 ∧ Function.Periodic β 2 ∧ Function.Periodic γ 2)
    (hdeg : ∀ᶠ m : ℕ in atTop, G m ≠ 0 ∧
      (((G m).degree.unbotD 0 : ℤ) : ℚ) = α m * (m : ℚ) ^ 2 + β m * m + γ m)
    (hsign : ∀ m, (q : ℚ) * β m ≤ 2 * (q - 1) * |(P : ℚ) + q * α m|)
    (hann : R' (-P * q) 0)
    (hsurf : ∀ m, R' ((q : ℤ) ^ 2 * α m) (q * β m - 2 * (q - 1) * |(P : ℚ) + q * α m|))
    (hH : ∀ᶠ n : ℕ in atTop,
      H n = T (-(P * q * ((n : ℤ) ^ 2 - 1))) * cableSum P q G (fun _ => 1) n) :
    HasIntegralBranches R' H := by
  have hs : ∀ m, (P : ℚ) + q * α m ≠ 0 := fun m => by
    exact_mod_cast add_mul_ne_zero hq hco (α m)
  obtain ⟨A, B, C₀, hA, hB, hC, hk, ht⟩ :=
    exists_branch (α := fun m => (α m : ℚ)) (H := H) (u := fun _ => 1) hq
      (fun _ => one_ne_zero) hodd (fun m => congrArg _ (hper.1 m)) hper.2.1 hper.2.2 hdeg (fun m =>
          .inl (hs m))
      (fun _ => one_ne_zero) (hH.mono fun n h => by rw [h, map_one, one_mul])
  have hint : ∀ n, ∃ z : ℤ, (z : ℚ) = A n ∧ B n ≤ 0 ∧ R' z (B n) := fun n => by
    rcases hk n with ⟨eA, eB⟩ | ⟨m, eA, eB⟩
    · exact ⟨-P * q, by rw [eA]; push_cast; ring, eB.le, eB ▸ hann⟩
    · exact ⟨(q : ℤ) ^ 2 * α m, by rw [eA]; push_cast; ring,
        by rw [eB]; linarith [hsign m], eB ▸ hsurf m⟩
  choose z hz hB0 hR using hint
  exact ⟨z, B, C₀, ⟨fun n => Int.cast_injective (α := ℚ) (by rw [hz, hz, hA n]), hB, hC⟩,
    fun n => ⟨hB0 n, hR n⟩, ht.mono fun n h => by rw [hz]; exact h⟩

/-- One more cabling keeps integral branches. -/
theorem HasIntegralBranches.cable (h : HasIntegralBranches R fun m => G m) (hq : 2 ≤ q)
    (hco : IsCoprime P (q : ℤ)) (hodd : ∀ m, G (-m) = -G m) (hann : R' (-P * q) 0)
    (hsurf : ∀ s b, b ≤ 0 → R s b →
      R' ((q : ℤ) ^ 2 * s) (q * b - 2 * (q - 1) * |(P : ℚ) + q * s|))
    (hH : ∀ᶠ n : ℕ in atTop,
      H n = T (-(P * q * ((n : ℤ) ^ 2 - 1))) * cableSum P q G (fun _ => 1) n) :
    HasIntegralBranches R' H := by
  obtain ⟨α, β, γ, hper, hR, hdeg⟩ := h
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  refine hasIntegralBranches_cable_of_le hq hco hodd hper hdeg (fun m => ?_) hann
    (fun m => hsurf _ _ (hR m).1 (hR m).2) hH
  exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hR m).1).trans
    (mul_nonneg (by linarith) (abs_nonneg _))

/-- The values of the torus knots have integral branches: the annulus, and the slope zero with
the Euler ratio of a Seifert surface. -/
theorem hasIntegralBranches_torus (hq : 2 ≤ q) (hco : IsCoprime P (q : ℤ)) (hP : 2 ≤ |P|)
    (hann : R' (-P * q) 0) (hseifert : R' 0 (2 * q - 2 * (q - 1) * |(P : ℚ)|))
    (hH : ∀ᶠ n : ℕ in atTop,
      H n = T (-(P * q * ((n : ℤ) ^ 2 - 1))) * cableSum P q bracketQInt (fun _ => 1) n) :
    HasIntegralBranches R' H := by
  refine hasIntegralBranches_cable_of_le (G := bracketQInt) (α := fun _ => 0) (β := fun _ => 2)
    (γ := fun _ => -2)
    hq hco (fun m => qInt_neg _ m) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    ((eventually_ge_atTop 1).mono fun m hm => ?_) (fun m => ?_) hann (fun m => ?_) hH
  · have h := hasTopTerm_bracketQInt hm
    refine ⟨h.ne_zero one_ne_zero, ?_⟩
    rw [h.degree_eq one_ne_zero, WithBot.unbotD_coe]
    push_cast [Nat.cast_sub hm]
    ring
  · have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
    have hP' : (2 : ℚ) ≤ |(P : ℚ)| := by exact_mod_cast hP
    rw [Int.cast_zero, mul_zero, add_zero]
    nlinarith
  · simpa [mul_comm] using hseifert

/-- Integral branches are not those of the unknot, whose linear coefficient is positive. -/
theorem HasIntegralBranches.not_forall_eq_bracketQInt {J : ℤ → ℤ[T;T⁻¹]}
    (h : HasIntegralBranches R fun n => J n) : ¬ ∀ n : ℕ, J n = bracketQInt n := by
  intro hu
  obtain ⟨α, β, γ, ⟨hα, hβ, hγ⟩, hR, hdeg⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdeg
  -- the colours `2 m + 2` have one branch
  have hm : ∀ m, N ≤ m → (α 0 : ℚ) * ((2 * m + 2 : ℕ) : ℚ) ^ 2 +
      β 0 * ((2 * m + 2 : ℕ) : ℚ) + γ 0 = 2 * ((2 * m + 2 : ℕ) : ℚ) - 2 := fun m hm => by
    have e := (hN (2 * m + 2) (by omega)).2
    simp only [hu, (hasTopTerm_bracketQInt (n := 2 * m + 2) (by omega)).degree_eq one_ne_zero,
      WithBot.unbotD_coe] at e
    rw [← hα.map_mod_nat, ← hβ.map_mod_nat, ← hγ.map_mod_nat,
      show (2 * m + 2) % 2 = 0 by omega] at e
    push_cast [Nat.cast_sub (show 1 ≤ 2 * m + 2 by omega)] at e ⊢
    linarith
  have h₀ := hm N le_rfl
  have h₁ := hm (N + 1) (by omega)
  have h₂ := hm (N + 2) (by omega)
  push_cast at h₀ h₁ h₂
  have hα0 : (α 0 : ℚ) = 0 := by linarith
  rw [hα0] at h₀ h₁
  linarith [(hR 0).1]

/-- The inverse of the variable carries the cabling formula to that with the opposite
parameter. -/
theorem invert_eq_cableSum {n : ℕ}
    (h : H n = T (-(P * q * ((n : ℤ) ^ 2 - 1))) * cableSum P q G (fun _ => 1) n) :
    invert (H n) =
      T (-(-P * q * ((n : ℤ) ^ 2 - 1))) *
        cableSum (-P) q (fun m => invert (G m)) (fun _ => 1) n := by
  rw [h, map_mul, invert_T, invert_cableSum]
  congr 2
  ring

/-- A quarter of integral branches of `invert ∘ H` are the branches of the highest degree in
`q`. -/
theorem HasIntegralBranches.branchesRealized_max {S : ℚ → ℚ → Prop}
    (h : HasIntegralBranches R fun n => invert (H n)) (hS : ∀ s b, R s b → S s (b / 2)) :
    BranchesRealized S fun n => maxQDegree (H n) := by
  obtain ⟨α, β, γ, ⟨hα, hβ, hγ⟩, hR, hdeg⟩ := h
  refine ⟨fun n => (α n : ℚ) / 4, fun n => β n / 4, fun n => γ n / 4,
    ⟨⟨2, two_pos, fun n => by simp only [hα n], fun n => by simp only [hβ n],
      fun n => by simp only [hγ n]⟩, hdeg.mono fun n hn => ?_⟩, fun n => ?_⟩
  · rw [maxQDegree, hn.2]; ring
  · convert hS _ _ (hR n).2 using 1 <;> ring

/-- Minus a quarter of integral branches of `H` are the branches of the lowest degree in `q`. -/
theorem HasIntegralBranches.branchesRealized_min {S : ℚ → ℚ → Prop}
    (h : HasIntegralBranches R H) (hS : ∀ s b, R s b → S (-s) (b / 2)) :
    BranchesRealized (fun r x => S r (-x)) fun n => minQDegree (H n) := by
  obtain ⟨α, β, γ, ⟨hα, hβ, hγ⟩, hR, hdeg⟩ := h
  refine ⟨fun n => -(α n : ℚ) / 4, fun n => -β n / 4, fun n => -γ n / 4,
    ⟨⟨2, two_pos, fun n => by simp only [hα n], fun n => by simp only [hβ n],
      fun n => by simp only [hγ n]⟩, hdeg.mono fun n hn => ?_⟩, fun n => ?_⟩
  · rw [minQDegree, hn.2]; ring
  · convert hS _ _ (hR n).2 using 1 <;> ring

/-- The slopes of realised branches are rational and realised. -/
theorem exists_of_mem_degreeSlopes {S : ℚ → ℚ → Prop} {δ : ℕ → ℚ} (h : BranchesRealized S δ)
    {x : ℝ} (hx : x ∈ degreeSlopes δ) : ∃ r : ℚ, (r : ℝ) = x ∧ ∃ y, S r y := by
  obtain ⟨a, b, c, hq, hS⟩ := h
  rw [hq.degreeSlopes_eq] at hx
  obtain ⟨n, rfl⟩ := hx
  exact ⟨4 * a n, by push_cast; ring, _, hS n⟩

/-- The values of the unknot in every colour, or integral branches of both extreme degrees, each
giving a slope and an Euler ratio in the relation `S`. -/
def IsBranched (S : ℚ → ℚ → Prop) (J : ℤ → ℤ[T;T⁻¹]) : Prop :=
  (∀ n : ℕ, J n = bracketQInt n) ∨
    HasIntegralBranches (fun s b => S s (b / 2)) (fun n => invert (J n)) ∧
      HasIntegralBranches (fun s b => S (-s) (b / 2)) fun n => J n

/-- A cabling other than that of the unknot by `|p| < 2` carries a branched sequence to one with
integral branches of both extreme degrees, when the surface relation `S'` of the cable contains
the annulus and, over the unknot, the Seifert surface of the torus knot, otherwise the surfaces
glued from those of the companion. -/
theorem IsBranched.cable {S S' : ℚ → ℚ → Prop} {J J' : ℤ → ℤ[T;T⁻¹]} {p : ℤ}
    (h : IsBranched S J) (hq : 2 ≤ q) (hco : IsCoprime p (q : ℤ)) (hJ : ∀ m, J (-m) = -J m)
    (hf : ∀ n : ℕ, J' n =
      T (-(p * q * ((n : ℤ) ^ 2 - 1))) * cableSum p q J (fun _ => 1) n)
    (hp : (∀ n : ℕ, J n = bracketQInt n) → 2 ≤ |p|) (hann : S' (p * q) 0)
    (hglue : (¬ ∀ n : ℕ, J n = bracketQInt n) → ∀ (s : ℤ) (x : ℚ), x ≤ 0 → S s x →
      S' ((q : ℚ) ^ 2 * s) (q * x - (q - 1) * |(p : ℚ) - q * s|))
    (hseifert : (∀ n : ℕ, J n = bracketQInt n) → S' 0 (q - (q - 1) * |(p : ℚ)|)) :
    HasIntegralBranches (fun s b => S' s (b / 2)) (fun n => invert (J' n)) ∧
      HasIntegralBranches (fun s b => S' (-s) (b / 2)) fun n => J' n := by
  have hco' : IsCoprime (-p) (q : ℤ) := hco.neg_left
  have hinv : ∀ n : ℕ, invert (J' n) = T (-(-p * q * ((n : ℤ) ^ 2 - 1))) *
      cableSum (-p) q (fun m => invert (J m)) (fun _ => 1) n :=
    fun n => invert_eq_cableSum (H := fun k => J' k) (hf n)
  by_cases hu : ∀ n : ℕ, J n = bracketQInt n
  · have hp' := hp hu
    obtain rfl := eq_bracketQInt_of_forall_natCast hJ hu
    refine ⟨hasIntegralBranches_torus hq hco' (by rwa [abs_neg]) ?_ ?_
      (.of_forall fun n => ?_), hasIntegralBranches_torus hq hco hp' ?_ ?_ (.of_forall hf)⟩
    · convert hann using 1 <;> push_cast <;> ring
    · convert hseifert hu using 1 <;> push_cast
      · simp
      · rw [abs_neg]; ring
    · rw [hinv n]
      simp only [invert_bracketQInt]
    · convert hann using 1 <;> push_cast <;> ring
    · convert hseifert hu using 1
      · simp
      · ring
  · obtain ⟨hmax, hmin⟩ := h.resolve_left hu
    refine ⟨hmax.cable (G := fun m => invert (J m)) (H := fun n => invert (J' n))
      hq hco' (fun m => by simp [hJ]) ?_ (fun s b hb hs => ?_) (.of_forall hinv),
      hmin.cable hq hco hJ ?_ (fun s b hb hs => ?_) (.of_forall hf)⟩
    · convert hann using 1 <;> push_cast <;> ring
    · have := hglue hu s (b / 2) (by linarith) hs
      convert this using 1 <;> push_cast
      · ring
      · rw [show -(p : ℚ) + q * s = -((p : ℚ) - q * s) by ring, abs_neg]; ring
    · convert hann using 1 <;> push_cast <;> ring
    · have := hglue hu (-s) (b / 2) (by linarith) (by push_cast; exact hs)
      convert this using 1 <;> push_cast
      · ring
      · rw [show (p : ℚ) - q * -(s : ℚ) = p + q * s by ring]; ring

/-- A branched sequence has both extreme degrees realised, the disc serving for the unknot. -/
theorem IsBranched.branchesRealized {S : ℚ → ℚ → Prop} {J : ℤ → ℤ[T;T⁻¹]} (h : IsBranched S J)
    (hdisc : (∀ n : ℕ, J n = bracketQInt n) → S 0 1) :
    BranchesRealized S (fun n => maxQDegree (J n)) ∧
      BranchesRealized (fun r x => S r (-x)) fun n => minQDegree (J n) := by
  rcases h with hu | ⟨hmax, hmin⟩
  · have hev : ∀ n : ℕ, 1 ≤ n → maxQDegree (bracketQInt n) = ((n : ℚ) - 1) / 2 ∧
        minQDegree (bracketQInt n) = -(((n : ℚ) - 1) / 2) := fun n hn => by
      rw [maxQDegree, minQDegree, invert_bracketQInt,
        (hasTopTerm_bracketQInt hn).degree_eq one_ne_zero, WithBot.unbotD_coe]
      push_cast [Nat.cast_sub hn]
      exact ⟨by ring, by ring⟩
    refine ⟨⟨fun _ => 0, fun _ => 1 / 2, fun _ => -1 / 2,
      ⟨⟨1, one_pos, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩, fun _ => ?_⟩,
      ⟨fun _ => 0, fun _ => -1 / 2, fun _ => 1 / 2,
      ⟨⟨1, one_pos, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩, fun _ => ?_⟩⟩
    · exact (eventually_ge_atTop 1).mono fun n hn => by rw [hu n, (hev n hn).1]; ring
    · norm_num
      exact hdisc hu
    · exact (eventually_ge_atTop 1).mono fun n hn => by rw [hu n, (hev n hn).2]; ring
    · norm_num
      exact hdisc hu
  · exact ⟨hmax.branchesRealized_max fun _ _ hs => hs,
      hmin.branchesRealized_min fun _ _ hs => hs⟩

end Canon.CableDegree

end
