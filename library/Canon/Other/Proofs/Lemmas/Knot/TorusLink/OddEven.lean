import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Blocks
import Canon.Other.Proofs.Lemmas.Knot.TorusLink.StrandSystem

/-!
# The word read off a torus link

At half-integer values of twice the turning of the points, neighbours on the two sides of the
meridian circle pass each other, alternately the pairs from even and from odd places, so the torus
link is the closed link of alternating blocks of commuting positive letters.

## Main definitions

* `Canon.BraidWord.parityBlock`: the positive letters of one parity.
* `Canon.BraidWord.oddEvenWord`: `2q` such blocks, of alternating parity.

## Main results

* `Canon.Link.isIsotopic_closedLink_oddEvenWord`: the torus link of type `(p, q)` is isotopic to
  the closed link of that word.
-/

noncomputable section

open Set Function
open scoped Real

namespace Canon

namespace BraidWord

open BraidGroup

/-- The positive letters whose index has the parity of `s`, in increasing order. -/
def parityBlock (p s : ℕ) : BraidWord p :=
  ((List.finRange (p - 1)).filter fun i : Fin (p - 1) => (i : ℕ) % 2 == s % 2).map
    fun i => (i, true)

/-- The word of `2 q` blocks of alternating parity, the even one first. -/
def oddEvenWord (p q : ℕ) : BraidWord p :=
  (List.ofFn fun s : Fin (2 * q) => parityBlock p s).flatten

lemma mem_parityBlock {p s : ℕ} {l : Fin (p - 1) × Bool} :
    l ∈ parityBlock p s ↔ (l.1 : ℕ) % 2 = s % 2 ∧ l.2 = true := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [parityBlock]

lemma isApart_parityBlock (p s : ℕ) : (parityBlock p s).IsApart := by
  rw [IsApart, parityBlock, List.pairwise_map, List.pairwise_filter]
  refine (List.pairwise_lt_finRange (p - 1)).imp fun {i j} hij hi hj => Or.inl ?_
  simp only [beq_iff_eq] at hi hj
  have : (i : ℕ) < j := hij
  show (i : ℕ) + 2 ≤ j
  omega

end BraidWord

namespace StrandSystem

open BraidWord BraidGroup

variable {p : ℕ}

/-- The meridian angle, in units of `π / (2 p)`, of a point when twice its turning is `s`. -/
def angleStep (s : ℕ) (j : Fin p) : ℕ := (4 * (j : ℕ) + 2 * s + 1) % (4 * p)

/-- The place, counted from the outside, of a point when twice its turning is `s`. -/
def place (s : ℕ) (j : Fin p) : ℕ := (min (angleStep s j) (4 * p - angleStep s j) - 1) / 2

lemma angleStep_lt (s : ℕ) (j : Fin p) : angleStep s j < 4 * p :=
  Nat.mod_lt _ (by have := j.isLt; omega)

lemma angleStep_mod_four (s : ℕ) (j : Fin p) : angleStep s j % 4 = (2 * s + 1) % 4 := by
  rw [angleStep, Nat.mod_mod_of_dvd _ (dvd_mul_right 4 p)]
  omega

lemma angleStep_succ (s : ℕ) (j : Fin p) :
    angleStep (s + 1) j = if angleStep s j + 2 < 4 * p then angleStep s j + 2
      else angleStep s j + 2 - 4 * p := by
  have hlt := angleStep_lt s j
  have hp := j.isLt
  have e : angleStep (s + 1) j = (angleStep s j + 2) % (4 * p) := by
    rw [angleStep, angleStep, Nat.mod_add_mod]
    congr 1
  rw [e]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (not_lt.1 h), Nat.mod_eq_of_lt (by omega)]

lemma angleStep_injective (s : ℕ) : Injective (angleStep (p := p) s) := fun i j h => by
  have h' : 4 * (i : ℕ) ≡ 4 * (j : ℕ) [MOD 4 * p] :=
    Nat.ModEq.add_right_cancel' (2 * s + 1) (by simpa [Nat.ModEq, angleStep, add_assoc] using h)
  exact Fin.ext ((Nat.ModEq.mul_left_cancel' (by norm_num) h').eq_of_lt_of_lt i.isLt j.isLt)

lemma place_lt (s : ℕ) (j : Fin p) : place s j < p := by
  have := angleStep_lt s j
  have := angleStep_mod_four s j
  unfold place
  omega

lemma place_injective (s : ℕ) :
    Injective fun j : Fin p => (⟨place s j, place_lt s j⟩ : Fin p) := fun i j h => by
  refine angleStep_injective s ?_
  have := angleStep_lt s i
  have := angleStep_lt s j
  have := angleStep_mod_four s i
  have := angleStep_mod_four s j
  simp only [Fin.mk.injEq, place] at h
  omega

/-- The places of all points when twice their turning is `s`. -/
def places (s : ℕ) : Equiv.Perm (Fin p) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (place_injective s))

lemma val_places (s : ℕ) (j : Fin p) : (places s j : ℕ) = place s j := rfl

/-- From one value of twice the turning to the next the places change by a parity block. -/
lemma places_succ (s : ℕ) :
    places (p := p) (s + 1) = Layer.bottom (Layer.ofWord (parityBlock p s)) * places s := by
  rw [Layer.bottom_ofWord]
  refine Equiv.ext fun j => ?_
  have h₁ := angleStep_lt s j
  have h₂ := angleStep_mod_four s j
  have h₃ := angleStep_succ s j
  have ha : (places s j : ℕ) = (min (angleStep s j) (4 * p - angleStep s j) - 1) / 2 := rfl
  have hb : (places (s + 1) j : ℕ) =
      (min (angleStep (s + 1) j) (4 * p - angleStep (s + 1) j) - 1) / 2 := rfl
  rw [Equiv.Perm.mul_apply]
  generalize places (s + 1) j = b at hb ⊢
  generalize places s j = a at ha ⊢
  generalize angleStep (s + 1) j = u' at h₃ hb
  generalize angleStep s j = u at h₁ h₂ h₃ ha
  have hap := a.isLt
  by_cases hmoves : ((a : ℕ) % 2 = s % 2 ∧ (a : ℕ) + 1 < p) ∨ ((a : ℕ) % 2 ≠ s % 2 ∧ 0 < (a : ℕ))
  · rcases hmoves with ⟨hpar, hlt⟩ | ⟨hpar, hpos⟩
    · have hl : ((⟨a, by omega⟩, true) : Fin (p - 1) × Bool) ∈ parityBlock p s :=
        mem_parityBlock.2 ⟨hpar, rfl⟩
      refine Eq.trans ?_ (perm_track_apply_of_mem (isApart_parityBlock p s) hl).1.symm
      refine Fin.ext ?_
      show (b : ℕ) = (a : ℕ) + 1
      split_ifs at h₃ <;> omega
    · have hl : ((⟨(a : ℕ) - 1, by omega⟩, true) : Fin (p - 1) × Bool) ∈ parityBlock p s :=
        mem_parityBlock.2 ⟨by show ((a : ℕ) - 1) % 2 = _; omega, rfl⟩
      have ha' : right (⟨(a : ℕ) - 1, by omega⟩ : Fin (p - 1)) = a :=
        Fin.ext (by simp [right]; omega)
      have := (perm_track_apply_of_mem (isApart_parityBlock p s) hl).2
      rw [ha'] at this
      show b = (track (parityBlock p s)).perm a
      rw [this]
      refine Fin.ext ?_
      show (b : ℕ) = (a : ℕ) - 1
      split_ifs at h₃ <;> omega
  · show b = (track (parityBlock p s)).perm a
    rw [perm_track_apply_of_notTouched]
    · refine Fin.ext ?_
      split_ifs at h₃ <;> omega
    · intro l hl
      obtain ⟨hl, -⟩ := mem_parityBlock.1 hl
      have := l.1.isLt
      simp only [ne_eq, Fin.ext_iff, left, right]
      omega

variable [NeZero p] (q : ℕ)

lemma coe_torusAngle {s : ℕ} {τ : ℝ} (hτ : (q : ℝ) * τ = s / 2) (j : Fin p) :
    (torusAngle p q (1 / 4) j τ : Real.Angle) = (π * angleStep s j / (2 * p) : ℝ) := by
  refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨((4 * (j : ℕ) + 2 * s + 1) / (4 * p) : ℕ), ?_⟩
  have hp : (p : ℝ) ≠ 0 := NeZero.ne _
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div (4 * (j : ℕ) + 2 * s + 1) (4 * p))
  rw [torusAngle, angleStep, hτ, Int.cast_natCast]
  push_cast at h
  field_simp
  linear_combination -4 * h

lemma cos_torusAngle {s : ℕ} {τ : ℝ} (hτ : (q : ℝ) * τ = s / 2) (j : Fin p) :
    Real.cos (torusAngle p q (1 / 4) j τ) = Real.cos (π * (2 * place s j + 1) / (2 * p)) := by
  have h := congrArg Real.Angle.cos (coe_torusAngle q hτ j)
  simp only [Real.Angle.cos_coe] at h
  rw [h]
  have := angleStep_lt s j
  have := angleStep_mod_four s j
  have hp : (p : ℝ) ≠ 0 := NeZero.ne _
  rcases le_total (angleStep s j) (2 * p) with hle | hle
  · congr 3
    exact_mod_cast (show angleStep s j = 2 * place s j + 1 by unfold place; omega)
  · have e : (angleStep s j : ℝ) = 4 * p - (2 * place s j + 1) := by
      have : angleStep s j + (2 * place s j + 1) = 4 * p := by unfold place; omega
      rw [eq_sub_iff_add_eq]
      exact_mod_cast this
    rw [e, ← Real.cos_two_pi_sub]
    congr 1
    field_simp
    ring

/-- When twice the turning is `s` the first coordinates are ordered as the places. -/
lemma fst_lt_fst_of_places_lt {s : ℕ} {τ : ℝ} (hτ : (q : ℝ) * τ = s / 2) {i j : Fin p}
    (h : places s i < places s j) :
    ((torusSystem p q (1 / 4)).point i τ).1 < ((torusSystem p q (1 / 4)).point j τ).1 := by
  refine neg_lt_neg (Real.log_lt_log (two_add_cos_pos _) ?_)
  rw [cos_torusAngle q hτ i, cos_torusAngle q hτ j]
  have h' : ((place s i : ℕ) : ℝ) < place s j := by exact_mod_cast h
  have hj : ((place s j : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast place_lt s j
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  gcongr ?_ + ?_
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos) (by positivity)

/-- Points with one first coordinate, strictly between two values of twice the turning, lie above
one another as their angle steps. -/
lemma levels_torusSystem (k : ℕ) {t : ℝ} (ht : 2 * q * t ∈ Ioo (k : ℝ) (k + 1)) {i j : Fin p}
    (hij : i ≠ j)
    (e : ((torusSystem p q (1 / 4)).point i t).1 = ((torusSystem p q (1 / 4)).point j t).1) :
    0 < (((torusSystem p q (1 / 4)).point i t).2 - ((torusSystem p q (1 / 4)).point j t).2) *
      ((angleStep k i : ℝ) - angleStep k j) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hcos := Real.log_injOn_pos (two_add_cos_pos _) (two_add_cos_pos _) (neg_injective e)
  rw [add_right_inj] at hcos
  rcases Real.Angle.cos_eq_iff_coe_eq_or_eq_neg.1 hcos with h | h
  · exact absurd (torusAngle_injective p q _ t h) hij
  rw [← Real.Angle.coe_neg] at h
  obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hz' : 2 * q * t + 1 / 2 = (((p : ℤ) * z - (i : ℕ) - (j : ℕ) : ℤ) : ℝ) := by
    push_cast
    simp only [torusAngle] at hz
    field_simp at hz
    have := Real.pi_pos
    nlinarith
  have hint : ((p : ℤ) * z - (i : ℕ) - (j : ℕ) : ℤ) = k + 1 := by
    have h₁ : ((k : ℤ) : ℝ) < ((p : ℤ) * z - (i : ℕ) - (j : ℕ) : ℤ) := by
      rw [← hz']; push_cast; linarith [ht.1]
    have h₂ : (((p : ℤ) * z - (i : ℕ) - (j : ℕ) : ℤ) : ℝ) < ((k + 2 : ℤ) : ℝ) := by
      rw [← hz']; push_cast; linarith [ht.2]
    rw [Int.cast_lt] at h₁ h₂
    omega
  have hqt : (q : ℝ) * t = (k : ℝ) / 2 + 1 / 4 := by
    rw [hint] at hz'
    push_cast at hz'
    linarith
  have hy : ∀ l : Fin p, ((torusSystem p q (1 / 4)).point l t).2 =
      -Real.sin (π * ((angleStep k l : ℝ) + 1) / (2 * p)) := fun l => by
    have h' := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div (4 * (l : ℕ) + 2 * k + 1) (4 * p))
    push_cast at h'
    show -Real.sin _ = _
    congr 1
    rw [show torusAngle p q (1 / 4) l t = π * ((angleStep k l : ℝ) + 1) / (2 * p) +
      (((4 * (l : ℕ) + 2 * k + 1) / (4 * p) : ℕ) : ℝ) * (2 * π) by
        rw [torusAngle, angleStep, hqt]
        field_simp
        linear_combination -4 * h', Real.sin_add_nat_mul_two_pi]
  have hsum : angleStep k i + 1 + (angleStep k j + 1) = 4 * p := by
    have hi := angleStep_lt k i
    have hj := angleStep_lt k j
    have hne := (angleStep_injective k).ne hij
    obtain ⟨m, hm⟩ : 4 * p ∣ angleStep k i + 1 + (angleStep k j + 1) := by
      have hi' := Nat.mod_add_div (4 * (i : ℕ) + 2 * k + 1) (4 * p)
      have hj' := Nat.mod_add_div (4 * (j : ℕ) + 2 * k + 1) (4 * p)
      refine Int.natCast_dvd_natCast.1 ⟨z - ((4 * (i : ℕ) + 2 * k + 1) / (4 * p) : ℕ) -
        ((4 * (j : ℕ) + 2 * k + 1) / (4 * p) : ℕ), ?_⟩
      zify at hi' hj'
      simp only [angleStep]
      push_cast
      linear_combination hi' + hj' - 4 * hint
    have h₀ : 0 < m := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hm
    have h₂ : m < 2 := by
      by_contra h2
      have : 4 * p * 2 ≤ 4 * p * m := Nat.mul_le_mul_left _ (not_lt.1 h2)
      omega
    rw [show m = 1 by omega, mul_one] at hm
    exact hm
  have key : ∀ a b : ℕ, a + 1 + (b + 1) = 4 * p → a < b →
      -Real.sin (π * ((a : ℝ) + 1) / (2 * p)) < -Real.sin (π * ((b : ℝ) + 1) / (2 * p)) := by
    intro a b hab hlt
    have hb : ((b : ℝ) + 1) = 4 * p - ((a : ℝ) + 1) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact_mod_cast hab
    have ha : ((a : ℝ) + 1) < 2 * p := by
      have : a + 1 < 2 * p := by omega
      exact_mod_cast this
    rw [hb, show π * (4 * (p : ℝ) - ((a : ℝ) + 1)) / (2 * p) =
      2 * π - π * ((a : ℝ) + 1) / (2 * p) by field_simp; ring, Real.sin_two_pi_sub, neg_neg]
    have := Real.sin_pos_of_pos_of_lt_pi (x := π * ((a : ℝ) + 1) / (2 * p)) (by positivity) (by
      rw [div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left ha Real.pi_pos)
    linarith
  rw [hy, hy]
  rcases ((angleStep_injective k).ne hij).lt_or_gt with hlt | hlt
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (key _ _ hsum hlt))
      (sub_neg.2 (by exact_mod_cast hlt))
  · exact mul_pos (sub_pos.2 (key _ _ (by omega) hlt)) (sub_pos.2 (by exact_mod_cast hlt))

end StrandSystem

namespace Link

open StrandSystem BraidWord BraidGroup

/-- The torus link of type `(p, q)`, `p > 0`, is isotopic to the closed link of `2 q` alternating
parity blocks. -/
theorem isIsotopic_closedLink_oddEvenWord (p q : ℕ) [NeZero p] :
    (torusLink p q).IsIsotopic (closedLink (oddEvenWord p q)) := by
  refine (isIsotopic_torusSystem p q (1 / 4)).trans ?_
  set P := torusSystem p q (1 / 4)
  have hinj : ∀ (s : ℕ) (τ : ℝ), (q : ℝ) * τ = s / 2 → Injective fun i => (P.point i τ).1 := by
    intro s τ hτ i j e
    rcases lt_trichotomy (places s i) (places s j) with h | h | h
    · exact absurd e (fst_lt_fst_of_places_lt q hτ h).ne
    · exact (places s).injective h
    · exact absurd e.symm (fst_lt_fst_of_places_lt q hτ h).ne
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 : ∀ τ : ℝ, ((0 : ℕ) : ℝ) * τ = (0 : ℕ) / 2 := fun τ => by simp
    have := P.isIsotopic_closedLink_of_blocks (m := 1) (τ := fun i : Fin 2 => ((i : ℕ) : ℝ))
      (fun a b h => by simpa using h) (by simp) (by simp) (fun _ => [])
      (h := fun _ l => ((l : ℕ) : ℝ)) (fun _ a b h => Fin.ext (Nat.cast_injective (R := ℝ) h))
      ⟨fun i => hinj 0 _ (h0 _), fun k t _ a b hab e => absurd (hinj 0 t (h0 t) e) hab⟩
      (fun _ => places 0) (fun i a b h => fst_lt_fst_of_places_lt 0 (h0 _) h) (fun _ => .nil)
      (fun _ => (one_mul _).symm) (fun _ l hl => by simp at hl)
    simpa [oddEvenWord] using this
  have hq' : (0 : ℝ) < 2 * q := by positivity
  have hτ : ∀ i : Fin (2 * q + 1), (q : ℝ) * ((i : ℕ) / (2 * q)) = (i : ℕ) / 2 := fun i => by
    field_simp
  refine P.isIsotopic_closedLink_of_blocks (τ := fun i => ((i : ℕ) : ℝ) / (2 * q))
    (fun a b h => div_lt_div_of_pos_right (by exact_mod_cast h) hq') (by simp) ?_
    (fun s : Fin (2 * q) => parityBlock p s) (h := fun k l => (angleStep (k : ℕ) l : ℝ))
    (fun k a b h => angleStep_injective (k : ℕ) (Nat.cast_injective (R := ℝ) h))
    ⟨fun i => hinj i _ (hτ i), fun k t ht a b hab e => levels_torusSystem q k ?_ hab e⟩
    (fun i => places (i : ℕ)) (fun i a b h => fst_lt_fst_of_places_lt q (hτ i) h)
    (fun k => isApart_parityBlock p k) (fun k => places_succ k) (fun k l hl => ?_)
  · simp [Fin.val_last, hq.ne']
  · simp only [Fin.val_castSucc, Fin.val_succ, mem_Ioo, div_lt_iff₀ hq', lt_div_iff₀ hq'] at ht
    push_cast at ht
    constructor <;> nlinarith
  · obtain ⟨hpar, hb⟩ := mem_parityBlock.1 hl
    simp only [Fin.val_castSucc, frontPlace, backPlace, hb, if_true, Nat.cast_lt]
    have hx := fun a => congrArg Fin.val ((places (p := p) (k : ℕ)).apply_symm_apply a)
    have h₁ := hx (left l.1)
    have h₂ := hx (right l.1)
    generalize (places (p := p) (k : ℕ)).symm (left l.1) = a at h₁ ⊢
    generalize (places (p := p) (k : ℕ)).symm (right l.1) = b at h₂ ⊢
    rw [val_places] at h₁ h₂
    have := angleStep_lt (k : ℕ) a
    have := angleStep_lt (k : ℕ) b
    have := angleStep_mod_four (k : ℕ) a
    have := angleStep_mod_four (k : ℕ) b
    simp only [place, left, right] at h₁ h₂
    omega

end Link

end Canon
