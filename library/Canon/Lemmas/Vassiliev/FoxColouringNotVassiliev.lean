/-
The number of Fox colourings is not a Vassiliev invariant.
-/
import Canon.Lemmas.Vassiliev.SingularOfCrossings
import Canon.Lemmas.Braid.TwoStrandColourings
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Knot.FiniteType
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Sum

/-!
# The number of Fox colourings is not a Vassiliev invariant

Let `p > 1` be odd.  The closure of the `e`-th power of the generator of the braid group on two
strands has `p * gcd (p, e)` Fox colourings modulo `p`.  Changing `j` of the first `d + 1`
crossings of the closure diagram of the `m`-th power, `m` odd, gives a diagram of the closure of
the power `m - 2 j`, and these diagrams are the corners of a complete resolution of a singular
knot with `d + 1` double points.  So an integer Vassiliev invariant `u` of order at most `d` that
is `p` plus the number of Fox colourings modulo `p` on every diagram would satisfy
`∑ j, (-1) ^ j * (d + 1).choose j * G (m - 2 j) = 0` for every odd `m ≥ d + 1`, where
`G e = p * gcd (p, e) + p`: the `(d + 1)`-st forward difference of the bounded sequence
`r ↦ G (1 + 2 r)` would vanish, the sequence would be constant, and it is not, since it takes the
value `2 p` at `r = 0` and `p ^ 2 + p` at `r = (p - 1) / 2`.

## Main results

* `Vassiliev.eq_apply_zero_of_fwdDiff_iter_eq_zero`: a bounded integer sequence with a vanishing
  iterated forward difference is constant.
* `Vassiliev.not_isVassilievOfOrderLE_numFoxColourings`: no integer Vassiliev invariant of knots
  of `ℝ³` is, on every knot, `p` plus the number of Fox colourings modulo `p` of its diagrams.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Vassiliev

open Knot Diagram Finset

/-- The permutation of the strands of a power of the generator on two strands is a power of the
transposition. -/
theorem strandPerm_replicate_two (m : ℕ) :
    Braid.strandPerm (List.replicate m ((0 : Fin (2 - 1)), true)) =
      (Equiv.swap (0 : Fin 2) 1) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, Braid.strandPerm_cons, ih, pow_succ]
    rfl

/-- For an odd power of the generator on two strands, both strands lie on one cycle. -/
theorem existsUnique_sameCycle_replicate_two {m : ℕ} (hm : Odd m) (k : Fin 2) :
    ∃! c : Fin 1, (Braid.strandPerm (List.replicate m ((0 : Fin (2 - 1)), true))).SameCycle
      ((fun _ : Fin 1 => (0 : Fin 2)) c) k := by
  refine ⟨0, ?_, fun c _ => Subsingleton.elim _ _⟩
  rw [strandPerm_replicate_two]
  obtain ⟨r, rfl⟩ := hm
  have h2 : (Equiv.swap (0 : Fin 2) 1) ^ (2 * r + 1) = Equiv.swap (0 : Fin 2) 1 := by
    rw [pow_succ, pow_mul, sq, Equiv.swap_mul_self, one_pow, one_mul]
  rw [h2]
  fin_cases k
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1, by simp⟩

/-- A bounded integer sequence whose `k`-th forward difference vanishes is constant. -/
theorem eq_apply_zero_of_fwdDiff_iter_eq_zero : ∀ (k : ℕ) (H : ℕ → ℤ) (B : ℤ),
    (∀ r, |H r| ≤ B) → (∀ r, (fwdDiff 1)^[k] H r = 0) → ∀ r, H r = H 0
  | 0, H, _, _, hk => fun r => by
    have h1 := hk r
    have h0 := hk 0
    simp only [Function.iterate_zero, id_eq] at h1 h0
    rw [h1, h0]
  | k + 1, H, B, hB, hk => by
    have hB' : ∀ r, |fwdDiff 1 H r| ≤ 2 * B := fun r => by
      have h1 := hB (r + 1)
      have h2 := hB r
      simp only [fwdDiff]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    have hk' : ∀ r, (fwdDiff 1)^[k] (fwdDiff 1 H) r = 0 := fun r => by
      have := hk r
      rwa [Function.iterate_succ_apply] at this
    have hc := eq_apply_zero_of_fwdDiff_iter_eq_zero k (fwdDiff 1 H) (2 * B) hB' hk'
    have hlin : ∀ r : ℕ, H r = H 0 + r * fwdDiff 1 H 0 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have h1 := hc r
        simp only [fwdDiff, zero_add] at h1 ih ⊢
        push_cast
        linear_combination h1 + ih
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have hc0 : fwdDiff 1 H 0 = 0 := by
      by_contra hne
      have h1 : 1 ≤ |fwdDiff 1 H 0| := Int.one_le_abs hne
      have h2 := hB (2 * B + 1).toNat
      have h3 := hB 0
      rw [hlin (2 * B + 1).toNat] at h2
      have h4 : (((2 * B + 1).toNat : ℕ) : ℤ) = 2 * B + 1 := Int.toNat_of_nonneg (by linarith)
      rw [h4] at h2
      have h5 : |(2 * B + 1) * fwdDiff 1 H 0| = (2 * B + 1) * |fwdDiff 1 H 0| := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ 2 * B + 1)]
      have h6 : |(2 * B + 1) * fwdDiff 1 H 0| ≤ |H 0 + (2 * B + 1) * fwdDiff 1 H 0| + |H 0| := by
        have := abs_sub (H 0 + (2 * B + 1) * fwdDiff 1 H 0) (H 0)
        simpa using this
      nlinarith
    intro r
    rw [hlin r, hc0, mul_zero, add_zero]

/-- A sum over the sequences of `k` truth values of a function of the number of entries `false`
is a sum over the possible numbers, weighted by binomial coefficients. -/
theorem sum_fun_bool_card_false (k : ℕ) (f : ℕ → ℤ) :
    ∑ ε : Fin k → Bool, f (univ.filter fun j => ε j = false).card =
      ∑ j ∈ range (k + 1), (k.choose j : ℤ) * f j := by
  have h1 := Finset.sum_powerset_apply_card (α := ℤ) f (x := (univ : Finset (Fin k)))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [show (∑ j ∈ range (k + 1), (k.choose j : ℤ) * f j) =
      ∑ j ∈ range (k + 1), k.choose j • f j from
    Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul], ← h1]
  refine Finset.sum_nbij' (fun ε => univ.filter fun j => ε j = false)
    (fun s j => decide (j ∉ s)) ?_ ?_ ?_ ?_ ?_
  · intro ε _
    simp
  · intro s _
    simp
  · intro ε _
    funext j
    simp
  · intro s _
    ext j
    simp
  · intro ε _
    rfl


/-- If an integer Vassiliev invariant of order at most `d` of knots of `ℝ³` is `p` plus the
number of Fox colourings modulo `p` of every diagram of every knot, then for every odd
`m ≥ d + 1` the alternating sum, with binomial coefficients, of the values that this forces on
the closures of the powers `m - 2 j` of the generator on two strands vanishes. -/
theorem sum_choose_mul_eq_zero_of_isVassilievOfOrderLE {p : ℕ} [NeZero p] {d : ℕ}
    {u : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → ℤ} (hu : Link.IsVassilievOfOrderLE d u)
    (h : ∀ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (P : PD) (o : P.Orientation),
      P.IsDiagramOf o L → u L = P.numFoxColourings p + p) {m : ℕ} (hm : Odd m)
    (hdm : d + 1 ≤ m) :
    ∑ j ∈ range (d + 1 + 1), ((d + 1).choose j : ℤ) *
      ((-1) ^ j * ((p : ℤ) * Int.gcd (p : ℤ) ((m : ℤ) - 2 * j) + p)) = 0 := by
  have hP := (Braid.ClosedBraid.isClosedBraid_closedBraid
    (List.replicate m ((0 : Fin (2 - 1)), true)) (fun _ : Fin 1 => (0 : Fin 2))
    (existsUnique_sameCycle_replicate_two hm)).isDiagramOf
  have hlen : (Braid.closureDiagram (List.replicate m ((0 : Fin (2 - 1)), true))).numCrossings
      = m := List.length_replicate
  let c : Fin (d + 1) →
      (Braid.closureDiagram (List.replicate m ((0 : Fin (2 - 1)), true))).Crossing :=
    fun j => ⟨j.val, by rw [hlen]; omega⟩
  have hc : Function.Injective c := fun a b hab => by
    have h1 : (c a).val = (c b).val := congrArg Fin.val hab
    exact Fin.ext h1
  obtain ⟨K, T, hres, hdiag⟩ := exists_singularLink_of_crossings hP c hc
  have hval : ∀ ε : Fin (d + 1) → Bool, u (T ε) = (p : ℤ) *
      Int.gcd (p : ℤ) ((m : ℤ) - 2 * ((univ.filter fun j => ε j = false).card : ℕ)) + p := by
    intro ε
    rw [h (T ε) _ _ (hdiag ε), numFoxColourings_crossingChanges_closureDiagram_two,
      Finset.card_image_of_injective _ hc]
    push_cast
    rfl
  have hsum := hu.2 (d + 1) K T (Nat.lt_succ_self d) hres
  simp only [hval, smul_eq_mul] at hsum
  rw [← sum_fun_bool_card_false (d + 1) fun j =>
    (-1) ^ j * ((p : ℤ) * Int.gcd (p : ℤ) ((m : ℤ) - 2 * j) + p)]
  exact hsum

/-- **The number of Fox colourings modulo an odd `p > 1` is not a Vassiliev invariant**: no
integer Vassiliev invariant of knots of `ℝ³` takes, on every knot, the value `p` plus the number
of Fox colourings modulo `p` of its diagrams. -/
theorem not_isVassilievOfOrderLE_numFoxColourings {p : ℕ} (hp : Odd p) (hp1 : 1 < p) {d : ℕ}
    {u : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → ℤ} (hu : Link.IsVassilievOfOrderLE d u)
    (h : ∀ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (P : PD) (o : P.Orientation),
      P.IsDiagramOf o L → u L = P.numFoxColourings p + p) : False := by
  have : NeZero p := ⟨by omega⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1' : (1 : ℤ) < p := by exact_mod_cast hp1
  -- the values on the closures of the odd powers `1 + 2 r` of the generator
  let H : ℕ → ℤ := fun r => (p : ℤ) * Int.gcd (p : ℤ) (1 + 2 * (r : ℤ)) + p
  have hbound : ∀ r, |H r| ≤ (p : ℤ) ^ 2 + p := by
    intro r
    have h0 : Int.gcd (p : ℤ) (1 + 2 * (r : ℤ)) ≤ p :=
      Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_left _ _))
    have h1 : ((Int.gcd (p : ℤ) (1 + 2 * (r : ℤ)) : ℕ) : ℤ) ≤ p := Int.ofNat_le.2 h0
    have h2 : (0 : ℤ) ≤ Int.gcd (p : ℤ) (1 + 2 * (r : ℤ)) := Int.natCast_nonneg _
    simp only [H]
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hdiff : ∀ r, (fwdDiff 1)^[d + 1] H r = 0 := by
    intro r
    have key := sum_choose_mul_eq_zero_of_isVassilievOfOrderLE hu h
      (m := 1 + 2 * r + 2 * (d + 1)) ⟨r + (d + 1), by ring⟩ (by omega)
    rw [fwdDiff_iter_eq_sum_shift, ← Finset.sum_range_reflect, ← key]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have e1 : d + 1 + 1 - 1 - j = d + 1 - j := by omega
    have e2 : d + 1 - (d + 1 - j) = j := by omega
    have e3 : (1 : ℤ) + 2 * ((r + (d + 1 - j) • 1 : ℕ) : ℤ) =
        ((1 + 2 * r + 2 * (d + 1) : ℕ) : ℤ) - 2 * j := by
      rw [smul_eq_mul, mul_one]
      push_cast [Nat.cast_sub hjd]
      ring
    simp only [H]
    rw [e1, e2, Nat.choose_symm hjd, e3, smul_eq_mul]
    ring
  have hconst := eq_apply_zero_of_fwdDiff_iter_eq_zero (d + 1) H _ hbound hdiff
  obtain ⟨s, hs⟩ := hp
  have h0 : H 0 = (p : ℤ) + p := by
    simp [H]
  have h1 : H s = (p : ℤ) ^ 2 + p := by
    have hd : (1 : ℤ) + 2 * (s : ℤ) = p := by
      rw [hs]
      push_cast
      ring
    simp only [H]
    rw [hd, Int.gcd_self, Int.natAbs_natCast]
    ring
  have h2 := hconst s
  rw [h0, h1] at h2
  nlinarith

end Vassiliev
