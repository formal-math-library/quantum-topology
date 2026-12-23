import Canon.Other.Proofs.KnotPolynomial.Conway
import Canon.Other.Proofs.Lemmas.Braid.Burau.Moves
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.SplitTrace
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Uniqueness

/-!
# The Burau minor is the Conway polynomial of a closed braid

For `t = v²` the minor of the Burau matrix of a word on `m + 1` strands with exponent sum `e`,
times `(-v) ^ (m - e)`, is the Conway polynomial of the closed braid at `z = v - v⁻¹`.

## See more

* J. S. Birman, *Braids, Links, and Mapping Class Groups*, Theorem 3.11.
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup Matrix

variable {K : Type*} [Field K] (v : Kˣ) {m : ℕ}

/-- The Burau minor at `t = v²`, normalised by the exponent sum. -/
def burauValue (w : BraidWord (m + 1)) : K :=
  (((-v) ^ ((m : ℤ) - Multiplicative.toAdd (exponentSum (ofWord w))) : Kˣ) : K) *
    burauMinor w (fun _ => v ^ 2)

/-- The Conway normalisation of the skein values. -/
theorem conway_rule (z : K) : z * 0 = (((1 : Kˣ)⁻¹ : Kˣ) : K) - ((1 : Kˣ) : K) := by simp

variable {v}

/-- A power that drops by one for each further crossing. -/
theorem unit_zpow_step (a e : ℤ) :
    (((-v) ^ (a - (1 + e)) : Kˣ) : K) * (-(v : K)) = (((-v) ^ (a - e) : Kˣ) : K) := by
  rw [← Units.val_neg, ← Units.val_mul, ← zpow_add_one]
  congr 2
  ring

/-- The square of the variable is not one. -/
theorem sq_ne_one (hz : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) : ((v ^ 2 : Kˣ) : K) ≠ 1 := by
  intro h
  refine hz ?_
  rw [Units.val_pow_eq_pow_val] at h
  linear_combination ((v⁻¹ : Kˣ) : K) * h - (v : K) * v.inv_mul

/-- The normalised minor does not change under rotation. -/
theorem burauValue_rotate (hz : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) (u w : BraidWord (m + 1)) :
    burauValue v (u ++ w : BraidWord (m + 1)) = burauValue v (w ++ u : BraidWord (m + 1)) := by
  have h := burauMinor_rotate u w (labelThrough_const (v ^ 2) (u ++ w : BraidWord (m + 1)))
    (sq_ne_one hz)
  rw [labelThrough_const] at h
  rw [burauValue, burauValue, exponentSum_append, exponentSum_append, add_comm,
    mul_right_cancel₀ (sub_ne_zero.2 (sq_ne_one hz).symm) h]

/-- The skein relation of the normalised minor, with a further crossing on top. -/
theorem burauValue_skein (i : Fin (m + 1 - 1)) (w : BraidWord (m + 1)) :
    burauValue v ((i, true) :: w) - burauValue v ((i, false) :: w) =
      ((v : K) - ((v⁻¹ : Kˣ) : K)) * burauValue v w := by
  have hp := unit_zpow_step (v := v) (m : ℤ) (Multiplicative.toAdd (exponentSum (ofWord w)))
  have hn := unit_zpow_step (v := v) (m : ℤ) (-1 + Multiplicative.toAdd (exponentSum (ofWord w)))
  rw [← add_assoc, add_neg_cancel, zero_add] at hn
  simp only [burauValue, exponentSum_cons, if_true, Bool.false_eq_true, if_false]
  rw [burauMinor_cons_const (v ^ 2) i false w, cond_false, ← hn, ← hp, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have h0 := v.ne_zero
  field_simp
  ring

/-- The quadratic relation of the normalised minor. -/
theorem burauValue_quadratic (i : Fin (m + 1 - 1)) (w : BraidWord (m + 1)) :
    burauValue v ((i, true) :: (i, true) :: w) =
      ((v : K) - ((v⁻¹ : Kˣ) : K)) * burauValue v ((i, true) :: w) + burauValue v w := by
  have hc : burauMinor ((i, false) :: (i, true) :: w) (fun _ => v ^ 2) =
      burauMinor w (fun _ => v ^ 2) :=
    burauMinor_append_congr (v ^ 2) (u := [(i, false), (i, true)]) (v := []) w
      (burauMatrix_congr _ fun x => letterColour_cancel i false x)
  have hs := burauValue_skein (v := v) i ((i, true) :: w)
  have he : burauValue v ((i, false) :: (i, true) :: w) = burauValue v w := by
    rw [burauValue, burauValue, hc, exponentSum_cons, exponentSum_cons]
    simp
  rw [he] at hs
  linear_combination hs

/-- Positive letters apart commute in the normalised minor. -/
theorem burauValue_comm {i j : Fin (m + 1 - 1)} (hij : (i : ℕ) + 1 < j) (w : BraidWord (m + 1)) :
    burauValue v ((i, true) :: (j, true) :: w) = burauValue v ((j, true) :: (i, true) :: w) := by
  rw [burauValue, burauValue]
  congr 1
  · simp only [exponentSum_cons]
  · exact burauMinor_append_congr (v ^ 2) (u := [(i, true), (j, true)])
      (v := [(j, true), (i, true)]) w (burauMatrix_congr _ fun x => colourThrough_comm hij x)

/-- The braid relation in the normalised minor. -/
theorem burauValue_braid {i j : Fin (m + 1 - 1)} (hij : (i : ℕ) + 1 = j) (w : BraidWord (m + 1)) :
    burauValue v ((i, true) :: (j, true) :: (i, true) :: w) =
      burauValue v ((j, true) :: (i, true) :: (j, true) :: w) := by
  rw [burauValue, burauValue]
  congr 1
  · simp only [exponentSum_cons]
  · exact burauMinor_append_congr (v ^ 2) (u := [(i, true), (j, true), (i, true)])
      (v := [(j, true), (i, true), (j, true)]) w
      (burauMatrix_congr _ fun x => colourThrough_braid hij x)

/-- A positive stabilisation keeps the normalised minor. -/
theorem burauValue_stabilisation (l : List (Fin (m + 1 - 1))) :
    burauValue v (positive (n := m + 1 + 1) (Fin.last m :: l.map Fin.castSucc)) =
      burauValue v (positive l) := by
  rw [burauValue, burauValue]
  congr 1
  · rw [exponentSum_positive, exponentSum_positive, List.length_cons, List.length_map]
    congr 2
    push_cast
    ring
  · rw [positive_cons, positive_castSucc, burauMinor_stabilisation]

/-- The skein value of a closed braid in Conway's normalisation is its normalised Burau minor. -/
theorem closureValue_eq_burauValue (hz : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) (w : BraidWord (m + 1)) :
    closureValue (conway_rule ((v : K) - ((v⁻¹ : Kˣ) : K))) w = burauValue v w := by
  set z := (v : K) - ((v⁻¹ : Kˣ) : K) with hzdef
  have hg := pow_rule (conway_rule z)
  have hskein : ∀ {n : ℕ} (i : Fin (n - 1)) (w : BraidWord n),
      closureValue (conway_rule z) ((i, true) :: w) -
        closureValue (conway_rule z) ((i, false) :: w) =
        z * closureValue (conway_rule z) w := fun i w => by
    simpa [closureValue] using skeinValue_closureDiagram_skein hg i w
  have hpos : ∀ (m : ℕ) (l : List (Fin (m + 1 - 1))),
      closureValue (conway_rule z) (positive l) = burauValue v (positive l) := by
    intro m l
    refine sub_eq_zero.1 (eq_zero_of_relations (z := z)
      (fun m l => closureValue (conway_rule z) (positive (n := m + 1) l) -
        burauValue v (positive (n := m + 1) l))
      (fun m u w => ?_) (fun m i l => ?_) (fun m i j l hij => ?_) (fun m i j l hij => ?_)
      (fun m l => ?_) (fun m l => ?_) ?_ m l)
    · simp only [positive, List.map_append, closureValue_rotate _ (u.map _),
        burauValue_rotate hz (u.map _)]
    · have hs := hskein i ((i, true) :: positive (n := m + 1) l)
      have hc : closureValue (conway_rule z) ((i, false) :: (i, true) :: positive (n := m + 1) l) =
          closureValue (conway_rule z) (positive (n := m + 1) l) :=
        skeinValue_closureDiagram_cancel _ i _
      rw [hc] at hs
      simp only [positive_cons]
      linear_combination hs - burauValue_quadratic (v := v) i (positive (n := m + 1) l)
    · simp only [positive_cons, closureValue, skeinValue_closureDiagram_comm _ hij,
        burauValue_comm hij]
    · simp only [positive_cons, closureValue, skeinValue_closureDiagram_braid _ hij,
        burauValue_braid hij]
    · rw [burauValue_stabilisation, positive_cons, positive_castSucc]
      exact congrArg (· - _) (skeinValue_closureDiagram_stabilisation hg true (positive l))
    · have hs := hskein (n := m + 1 + 1) (Fin.last m) (addStrand (positive l))
      simp only [closureValue] at hs
      rw [skeinValue_closureDiagram_stabilisation, skeinValue_closureDiagram_stabilisation,
        sub_self] at hs
      rw [positive_castSucc, burauValue, burauMinor_addStrand, mul_zero, sub_zero]
      exact (mul_eq_zero.1 hs.symm).resolve_left hz
    · rw [positive_nil, closureValue_one_strand]
      simp [burauValue, burauMinor, ofWord]
  induction hk : (w.filter fun a => !a.2).length using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases hneg : ∃ i, (i, false) ∈ w
    · obtain ⟨i, hi⟩ := hneg
      obtain ⟨u, r, rfl⟩ := List.append_of_mem hi
      rw [closureValue_rotate _ u, burauValue_rotate hz u, List.cons_append]
      have hplus := ih _ ?_ ((i, true) :: (r ++ u)) rfl
      have hsmooth := ih _ ?_ (r ++ u) rfl
      rotate_left
      · rw [← hk]; simp [List.filter_append]; omega
      · rw [← hk]; simp [List.filter_append]; omega
      linear_combination hplus - z * hsmooth - hskein i (r ++ u) +
        burauValue_skein (v := v) i (r ++ u)
    · obtain ⟨l, rfl⟩ : ∃ l, positive l = w := by
        refine ⟨w.map Prod.fst, (List.map_map ..).trans ((List.map_congr_left ?_).trans
          (List.map_id w))⟩
        rintro ⟨i, b⟩ hb
        cases b
        · exact absurd ⟨i, hb⟩ hneg
        · rfl
      exact hpos m l

/-- The Conway polynomial of a link that projects to a closed braid, at `z = v - v⁻¹`, is the
normalised Burau minor. -/
theorem conway_eq_burauValue {C : NonemptyLinkType → Polynomial ℤ} (hC : IsConwayInvariant C)
    (hz : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) {L : Link} (hL : L.numComponents ≠ 0)
    {w : BraidWord (m + 1)} (hw : w.closureDiagram.Represents L) :
    Polynomial.aeval ((v : K) - ((v⁻¹ : Kˣ) : K)) (C (.of L hL)) = burauValue v w := by
  rw [← closureValue_eq_burauValue hz w]
  refine IsHomflyInvariant.eq_skeinValue (v := (1 : Kˣ))
    (P := fun l => Polynomial.aeval ((v : K) - ((v⁻¹ : Kˣ) : K)) (C l))
    (IsRegular.of_ne_zero hz).left ⟨fun L hL hu => ?_, fun Lp Lm L₀ hp hm h₀ ht => ?_⟩
    _ (pow_zero _) hL hw
  · simp [hC.unknot L hL hu]
  · simp [← map_sub, hC.skein Lp Lm L₀ hp hm h₀ ht]

end Canon.BraidWord
