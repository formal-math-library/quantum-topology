import Canon.Lemmas.Montesinos.Polygon.Lorentz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polygons with an inscribed circle

For `r ≥ 3` and integers `α i ≥ 2` on a cycle of length `r` with `∑ (1 - 1 / α i) > 2` there is
an `r`-gon in the hyperbolic plane with angles `π / α i` and an inscribed circle.  Its inward
normals make a mirror system for the Coxeter matrix of the cycle, the chamber holds the centre,
all vertices are passed in the same sense, and no vector is orthogonal to all normals.  The
directions `φ` of the sides increase by `2π` around the cycle, in steps below twice the angle
`arcsin (1 / t)` under which half an ideal side is seen from the centre.

## Main results

* `PolygonPlane.cycleCoxeter`
* `PolygonPlane.exists_incircle`
* `PolygonPlane.exists_polygon`
-/

noncomputable section

open MirrorChamber Real Finset

namespace PolygonPlane

variable {r : ℕ}

/-- The successor of a vertex of a cycle of length at least two is another vertex. -/
theorem add_one_ne_self [Fact (1 < r)] (i : ZMod r) : i + 1 ≠ i := by
  simp

/-- The two neighbours of a vertex of a cycle of length at least three differ. -/
theorem add_two_ne_self (hr : 3 ≤ r) (i : ZMod r) : i + 1 + 1 ≠ i := by
  intro h
  have h2 : ((2 : ℕ) : ZMod r) = 0 := by
    push_cast
    linear_combination h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 r).1 h2)
  omega

/-- The Coxeter matrix of a cycle with the label `α i` on the bond from `i` to `i + 1`. -/
def cycleCoxeter (hr : 3 ≤ r) (α : ZMod r → ℕ) (hα : ∀ i, 2 ≤ α i) : CoxeterMatrix (ZMod r) where
  M := Matrix.of fun i j => if j = i then 1 else if j = i + 1 then α i else
    if i = j + 1 then α j else 0
  isSymm := Matrix.IsSymm.ext fun i j => by
    have h2 := add_two_ne_self hr
    by_cases h : j = i
    · simp [h]
    · simp only [Matrix.of_apply, if_neg h, if_neg (Ne.symm h)]
      by_cases h1 : i = j + 1
      · simp only [if_pos h1]
        rw [if_neg fun e => h2 j (by rw [← h1, ← e])]
      · simp [h1]
  diagonal i := by simp
  off_diagonal i j h := by
    have := hα i
    have := hα j
    simp only [Matrix.of_apply, if_neg (Ne.symm h)]
    split_ifs <;> omega

theorem cycleCoxeter_apply (hr : 3 ≤ r) (α : ZMod r → ℕ) (hα : ∀ i, 2 ≤ α i) (i j : ZMod r) :
    cycleCoxeter hr α hα i j = if j = i then 1 else if j = i + 1 then α i else
      if i = j + 1 then α j else 0 :=
  rfl

/-- The normal of the line at distance `arcosh t` from the centre in the direction `2 h`. -/
def tangentNormal (t h : ℝ) : Fin 3 → ℝ :=
  ![-(t * cos (2 * h)), -(t * sin (2 * h)), -√(t ^ 2 - 1)]

theorem form_tangentNormal {t : ℝ} (ht : 1 ≤ t) (a b : ℝ) :
    form (tangentNormal t a) (tangentNormal t b) = 1 - 2 * (t * sin (b - a)) ^ 2 := by
  have hs : √(t ^ 2 - 1) * √(t ^ 2 - 1) = t ^ 2 - 1 := mul_self_sqrt (by nlinarith)
  have hc : cos (2 * (b - a)) = 1 - 2 * sin (b - a) ^ 2 := by
    rw [cos_two_mul, cos_sq']; ring
  rw [mul_sub, cos_sub] at hc
  simp only [form_apply, tangentNormal, Matrix.cons_val]
  linear_combination (t ^ 2) * hc - hs

/-- An angle between two pairs of adjacent sides has a large sine. -/
theorem one_le_mul_sin {t a b x : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b)
    (ha' : √2 / 2 ≤ t * sin a) (hx : a + b ≤ x) (hx' : x ≤ π / 2) : 1 ≤ t * sin x := by
  have hcos : √2 / 2 ≤ cos a := by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi ha (by linarith [pi_pos]) (by linarith)
  have hs : sin (2 * a) ≤ sin x :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hx' (by linarith)
  rw [sin_two_mul] at hs
  have h2 : √2 / 2 * (√2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, mul_self_sqrt two_pos.le]; norm_num
  have hq : 0 ≤ √2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs ht.le, mul_le_mul ha' hcos hq (hq.trans ha')]

/-- The half angles under which the sides of an inscribed polygon are seen add up to `π` for a
suitable radius. -/
theorem exists_radius {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (hsum : π < ∑ i, arcsin (c i)) :
    ∃ t, 1 < t ∧ ∑ i, arcsin (c i / t) = π := by
  set F : ℝ → ℝ := fun s => ∑ i, arcsin (c i * s) with hF
  have hcont : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_arcsin.comp (continuous_const.mul continuous_id)
  have h0 : F 0 = 0 := by simp [hF]
  have h1 : π < F 1 := by simpa [hF] using hsum
  obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show π ∈ Set.Icc (F 0) (F 1) from ⟨by rw [h0]; exact pi_pos.le, h1.le⟩)
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun e => by
    subst e; rw [h0] at hFs; exact pi_pos.ne hFs
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e => by
    subst e; exact h1.ne' hFs
  exact ⟨s⁻¹, one_lt_inv_iff₀.2 ⟨hs0, hs1⟩, by simpa [hF] using hFs⟩

/-- **The polygon with an inscribed circle**, with the directions of its sides. -/
theorem exists_incircle (hr : 3 ≤ r) [NeZero r] (α : ZMod r → ℕ) (hα : ∀ i, 2 ≤ α i)
    (hA : 2 < ∑ i, (1 - 1 / (α i : ℝ))) :
    ∃ (t : ℝ) (φ : ℕ → ℝ) (n : ZMod r → Fin 3 → ℝ), 1 < t ∧
      (∀ k, φ k < φ (k + 1) ∧ φ (k + 1) - φ k < 2 * arcsin (1 / t)) ∧
      (∀ k, φ (k + r) = φ k + 2 * π) ∧
      (∀ i, n i = tangentNormal t ((φ i.val + π / 2) / 2)) ∧
      IsMirrorSystem form (cycleCoxeter hr α hα) n ∧
      (![0, 0, 1] ∈ chamber form n) ∧ (∀ i, cross (n i) (n (i + 1)) 2 < 0) ∧
      ∀ z, (∀ i, form (n i) z = 0) → z = 0 := by
  have : Fact (1 < r) := ⟨by omega⟩
  have hα' : ∀ i, (2 : ℝ) ≤ α i := fun i => by exact_mod_cast hα i
  set c : ZMod r → ℝ := fun i => cos (π / (2 * α i)) with hc
  have hang : ∀ i, 0 < π / (2 * α i) ∧ π / (2 * α i) ≤ π / 4 := fun i => by
    refine ⟨div_pos pi_pos (by linarith [hα' i]), ?_⟩
    exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith [hα' i])
  have hcq : ∀ i, √2 / 2 ≤ c i := fun i => by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi (hang i).1.le (by linarith [pi_pos]) (hang i).2
  have hc0 : ∀ i, 0 < c i := fun i => lt_of_lt_of_le (by positivity) (hcq i)
  have hc1 : ∀ i, c i ≤ 1 := fun i => cos_le_one _
  have harc : ∀ i, arcsin (c i) = π / 2 * (1 - 1 / (α i : ℝ)) := fun i => by
    rw [hc]
    simp only
    rw [← sin_pi_div_two_sub, arcsin_sin (by linarith [(hang i).2, pi_pos])
      (by linarith [(hang i).1])]
    field_simp
  have hsum : π < ∑ i, arcsin (c i) := by
    simp only [harc, ← Finset.mul_sum]
    nlinarith [pi_pos]
  obtain ⟨t, ht, htsum⟩ := exists_radius c hsum
  have ht0 : 0 < t := by linarith
  set h : ℕ → ℝ := fun k => arcsin (c (k : ZMod r) / t) with hh
  have hh0 : ∀ k, 0 < h k := fun k => arcsin_pos.2 (div_pos (hc0 _) ht0)
  have hh1 : ∀ k, h k < π / 2 := fun k => arcsin_lt_pi_div_two.2
    ((div_lt_one ht0).2 (lt_of_le_of_lt (hc1 _) ht))
  have hsin : ∀ k, t * sin (h k) = c (k : ZMod r) := fun k => by
    rw [hh]
    simp only
    rw [sin_arcsin (by linarith [div_pos (hc0 (k : ZMod r)) ht0])
      ((div_le_one ht0).2 (le_trans (hc1 _) ht.le))]
    field_simp
  set H : ℕ → ℝ := fun j => ∑ k ∈ range j, h k with hH
  have hHr : H r = π := by
    rw [← htsum, hH, hh]
    exact Finset.sum_nbij' (fun k => (k : ZMod r)) (fun i => i.val) (fun _ _ => mem_univ _)
      (fun i _ => mem_range.2 i.val_lt) (fun k hk => ZMod.val_natCast_of_lt (mem_range.1 hk))
      (fun i _ => ZMod.natCast_zmod_val i) fun k _ => rfl
  have hmono : StrictMono H := strictMono_nat_of_lt_succ fun j => by
    simp only [hH, sum_range_succ]; linarith [hh0 j]
  have hH0 : H 0 = 0 := by simp [hH]
  have hHs : ∀ j, H (j + 1) = H j + h j := fun j => sum_range_succ _ _
  set n : ZMod r → Fin 3 → ℝ := fun i => tangentNormal t (H i.val) with hn
  -- the angle between the directions of two neighbours
  have hnext : ∀ i : ZMod r, H (i + 1).val - H i.val = h i.val ∨
      H (i + 1).val - H i.val = h i.val - π := by
    intro i
    rcases (Nat.succ_le_of_lt i.val_lt).lt_or_eq with hlt | heq
    · left
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlt, hHs]; ring
    · right
      have : (i + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one, show i.val + 1 = r from heq, Nat.mod_self]
      rw [this, hH0, ← hHr, ← congrArg H heq, hHs]; ring
  have hsin2 : ∀ i, (t * sin (H (i + 1).val - H i.val)) ^ 2 = c i ^ 2 := by
    intro i
    have e := hsin i.val
    rw [ZMod.natCast_zmod_val] at e
    rcases hnext i with h' | h' <;> rw [h'] <;> simp [← e]
  have hadj : ∀ i, form (n i) (n (i + 1)) = -cos (π / α i) := fun i => by
    rw [hn]
    simp only
    rw [form_tangentNormal ht.le, hsin2, hc]
    simp only
    rw [show π / (α i : ℝ) = 2 * (π / (2 * α i)) by field_simp, cos_two_mul]
    ring
  have hfar : ∀ i j : ZMod r, i.val < j.val → j ≠ i + 1 → i ≠ j + 1 →
      form (n i) (n j) ≤ -1 := by
    intro i j hlt h1 h2
    have hi2 : i.val + 2 ≤ j.val := by
      by_contra hlt2
      refine h1 (ZMod.val_injective r ?_)
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by have := j.val_lt; omega)]
      omega
    have hjr : ¬(i.val = 0 ∧ j.val + 1 = r) := fun ⟨h0, h1'⟩ => h2 (ZMod.val_injective r (by
      rw [h0, ZMod.val_add, ZMod.val_one, h1', Nat.mod_self]))
    set x := H j.val - H i.val with hx
    have hlo : h i.val + h (i.val + 1) ≤ x := by
      have := hmono.monotone hi2
      rw [show i.val + 2 = i.val + 1 + 1 by rfl, hHs, hHs] at this
      linarith
    have key : ∃ a b, 0 < h a + h b ∧ h a + h b ≤ π - x ∧ (√2 / 2 ≤ t * sin (h a)) ∧
        (√2 / 2 ≤ t * sin (h b)) := by
      have hpos : ∀ a b, 0 < h a + h b := fun a b => add_pos (hh0 a) (hh0 b)
      have hq : ∀ a, √2 / 2 ≤ t * sin (h a) := fun a => by rw [hsin]; exact hcq _
      by_cases hj : j.val + 2 ≤ r
      · refine ⟨j.val, j.val + 1, hpos _ _, ?_, hq _, hq _⟩
        have := hmono.monotone hj
        rw [show j.val + 2 = j.val + 1 + 1 by rfl, hHs, hHs] at this
        have := hmono.monotone (Nat.zero_le i.val)
        linarith
      · have hj1 : j.val + 1 = r := by have := j.val_lt; omega
        refine ⟨j.val, 0, hpos _ _, ?_, hq _, hq _⟩
        have e := hHs j.val
        rw [hj1, hHr] at e
        have hi0 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.2 fun h0 => hjr ⟨h0, hj1⟩
        have e' := hmono.monotone hi0
        rw [show (1 : ℕ) = 0 + 1 by rfl, hHs, hH0] at e'
        linarith
    have hq : ∀ a, √2 / 2 ≤ t * sin (h a) := fun a => by rw [hsin]; exact hcq _
    have one : 1 ≤ t * sin x := by
      obtain ⟨a, b, -, hab, -, -⟩ := key
      rcases le_total x (π / 2) with hx2 | hx2
      · rcases le_total (h i.val) (h (i.val + 1)) with h3 | h3
        · exact one_le_mul_sin ht0 (hh0 _).le h3 (hq _) hlo hx2
        · exact one_le_mul_sin ht0 (hh0 _).le h3 (hq _) (by linarith) hx2
      · rw [← sin_pi_sub]
        rcases le_total (h a) (h b) with h3 | h3
        · exact one_le_mul_sin ht0 (hh0 _).le h3 (hq _) hab (by linarith)
        · exact one_le_mul_sin ht0 (hh0 _).le h3 (hq _) (by linarith) (by linarith)
    rw [hn]
    simp only
    rw [form_tangentNormal ht.le, ← hx]
    nlinarith
  refine ⟨t, fun k => 2 * H k - π / 2, n, ht, fun k => ⟨?_, ?_⟩, fun k => ?_, fun i => ?_,
    ⟨form_comm, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩, ?_, fun i => ?_,
    fun z hz => ?_⟩
  · linarith [hmono (Nat.lt_succ_self k)]
  · have hlt : h k < arcsin (1 / t) := by
      refine strictMonoOn_arcsin ⟨by linarith [div_pos (hc0 (k : ZMod r)) ht0], ?_⟩
        ⟨by linarith [one_div_pos.2 ht0], (div_le_one ht0).2 ht.le⟩ ?_
      · exact (div_le_one ht0).2 ((hc1 _).trans ht.le)
      · refine div_lt_div_of_pos_right ?_ ht0
        rw [hc, ← cos_zero]
        exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [(hang k).2, pi_pos]) (hang k).1
    linarith [hHs k]
  · have hper : ∑ x ∈ range k, h (r + x) = H k :=
      sum_congr rfl fun x _ => by simp [hh]
    have e : H (k + r) = H k + π := by
      rw [add_comm k r, ← hHr, ← hper]
      exact (sum_range_add h r k).trans (add_comm _ _)
    simp only [e]; ring
  · rw [hn]; simp only; congr 1; ring
  · rw [hn]; simp only; rw [form_tangentNormal ht.le]; simp
  · rw [cycleCoxeter_apply] at hij ⊢
    split_ifs at hij ⊢ with h1 h2 h3
    · subst h1
      rw [hn]; simp only; rw [form_tangentNormal ht.le]; simp
    · subst h2; exact hadj i
    · subst h3; rw [form_comm]; exact hadj j
    · exact absurd rfl hij
  · rw [cycleCoxeter_apply] at hij
    have hne : j ≠ i := fun e => by simp [e] at hij
    have hne1 : j ≠ i + 1 := fun e => by
      simp [hne, ← e] at hij
      linarith [hα i]
    have hne2 : i ≠ j + 1 := fun e => by
      simp [hne, hne1, ← e] at hij
      linarith [hα j]
    rcases lt_or_gt_of_ne (fun e => hne (ZMod.val_injective r e).symm) with hlt | hlt
    · exact hfar i j hlt hne1 hne2
    · rw [form_comm]; exact hfar j i hlt hne2 hne1
  · intro i
    simp only [hn, form_apply, tangentNormal, Matrix.cons_val]
    have : 0 < √(t ^ 2 - 1) := sqrt_pos.2 (by nlinarith)
    linarith
  · have e : cross (n i) (n (i + 1)) 2 = -(t ^ 2 * sin (2 * (H (i + 1).val - H i.val))) := by
      rw [mul_sub, sin_sub]
      simp only [hn, cross, tangentNormal, Matrix.cons_val]
      ring
    have hpos : 0 < sin (2 * h i.val) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hh0 i.val]) (by linarith [hh1 i.val])
    rcases hnext i with h' | h'
    · rw [e, h']; exact neg_neg_of_pos (mul_pos (pow_pos ht0 2) hpos)
    · rw [e, h', mul_sub, sin_sub_two_pi]
      exact neg_neg_of_pos (mul_pos (pow_pos ht0 2) hpos)
  · have val : ∀ k, k < r → (k : ZMod r).val = k := fun k hk => ZMod.val_natCast_of_lt hk
    have e : ∀ k, k < r → -(t * cos (2 * H k)) * z 0 + -(t * sin (2 * H k)) * z 1 -
        -√(t ^ 2 - 1) * z 2 = 0 := fun k hk => by
      have := hz (k : ZMod r)
      simpa [hn, form_apply, tangentNormal, val k hk] using this
    have e0 := e 0 (by omega)
    rw [hH0] at e0
    simp at e0
    have hs : 0 < √(t ^ 2 - 1) := sqrt_pos.2 (by nlinarith)
    have row : ∀ k, k < r → 0 < k →
        -(z 0 * sin (H k)) + z 1 * cos (H k) = 0 := fun k hk hk0 => by
      have ek := e k hk
      rw [sin_two_mul, cos_two_mul, cos_sq'] at ek
      have hp : 0 < sin (H k) := sin_pos_of_pos_of_lt_pi (by rw [← hH0]; exact hmono hk0)
        (by rw [← hHr]; exact hmono hk)
      have : (2 * t * sin (H k)) * (-(z 0 * sin (H k)) + z 1 * cos (H k)) = 0 := by
        linear_combination e0 - ek
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have r1 := row 1 (by omega) one_pos
    have r2 := row 2 (by omega) two_pos
    have hp : 0 < sin (H 2 - H 1) := by
      rw [show H 2 - H 1 = h 1 by rw [hHs 1]; ring]
      exact sin_pos_of_pos_of_lt_pi (hh0 1) (by linarith [hh1 1, pi_pos])
    rw [sin_sub] at hp
    have z0 : z 0 = 0 := (mul_eq_zero.1 (show z 0 * (sin (H 2) * cos (H 1) - cos (H 2) * sin (H 1))
      = 0 by linear_combination cos (H 2) * r1 - cos (H 1) * r2)).resolve_right hp.ne'
    have z1 : z 1 = 0 := (mul_eq_zero.1 (show z 1 * (sin (H 2) * cos (H 1) - cos (H 2) * sin (H 1))
      = 0 by linear_combination sin (H 2) * r1 - sin (H 1) * r2)).resolve_right hp.ne'
    have z2 : z 2 = 0 := (mul_eq_zero.1 (show √(t ^ 2 - 1) * z 2 = 0 by
      rw [z0] at e0; linarith)).resolve_left hs.ne'
    funext j
    fin_cases j <;> assumption

/-- The normals of the polygon with an inscribed circle. -/
theorem exists_polygon (hr : 3 ≤ r) [NeZero r] (α : ZMod r → ℕ) (hα : ∀ i, 2 ≤ α i)
    (hA : 2 < ∑ i, (1 - 1 / (α i : ℝ))) :
    ∃ n : ZMod r → Fin 3 → ℝ, IsMirrorSystem form (cycleCoxeter hr α hα) n ∧
      (![0, 0, 1] ∈ chamber form n) ∧ (∀ i, cross (n i) (n (i + 1)) 2 < 0) ∧
      ∀ z, (∀ i, form (n i) z = 0) → z = 0 :=
  let ⟨_, _, n, _, _, _, _, h⟩ := exists_incircle hr α hα hA
  ⟨n, h⟩

end PolygonPlane

end
