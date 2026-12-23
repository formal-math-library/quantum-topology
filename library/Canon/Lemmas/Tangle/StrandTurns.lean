import Canon.Tangle.Category
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.LinkingExamples

/-!
# Vertical strands with turns of the framing

The vertical strands on a word, with further full turns of the framing along each strand
(`FramedTangleB.twistArcs` of `FramedTangleB.strands`): their framing numbers are the numbers of
turns, and they are tensor products of their parts. With the classification of the framings of
a tangle by the framing numbers this describes every framing of the vertical strands up to
isotopy.
-/

open Set

namespace FramedTangleB

/-- The framing of the vertical strands on `w` with `κ n` further full turns along the `n`-th
strand: the pairs of a point of the `n`-th strand and the blackboard vector turned about the
direction of the strand. -/
theorem mem_framing_twistArcs_strands (w : List Bool) (κ : ℕ → ℤ)
    (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    q ∈ ((strands w).twistArcs fun i => κ i).framing ↔
      ∃ (n : ℕ) (hn : n < w.length), ∃ t ∈ Icc (0 : ℝ) 1,
        q = (TangleB.Curve.strand (1 / 2 + n) 1 w[n] t,
          Real.cos (2 * Real.pi * κ n * t) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
            Real.sin (2 * Real.pi * κ n * t) •
              TangleB.cross (0, 0, if w[n] then -1 else 1) (0, -1, 0)) := by
  have key : ∀ (i : Fin w.length) (t : ℝ),
      (((strands w).twistArcs fun i => κ i).arc i t,
        ((strands w).twistArcs fun i => κ i).arcFrame i t) =
      (TangleB.Curve.strand (1 / 2 + (i : ℕ)) 1 w[(i : ℕ)] t,
        Real.cos (2 * Real.pi * κ i * t) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          Real.sin (2 * Real.pi * κ i * t) •
            TangleB.cross (0, 0, if w[(i : ℕ)] then -1 else 1) (0, -1, 0)) := by
    intro i t
    refine Prod.ext rfl ?_
    show Real.cos (2 * Real.pi * κ i * t) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
      Real.sin (2 * Real.pi * κ i * t) •
        TangleB.cross (deriv (TangleB.Curve.strand (1 / 2 + (i : ℕ)) 1 (w.get i)) t) (0, -1, 0) = _
    rw [TangleB.Curve.deriv_strand]
    rfl
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, -⟩)
    · exact ⟨i, i.2, t, ht, key i t⟩
    · exact j.elim0
  · rintro ⟨n, hn, t, ht, rfl⟩
    exact Or.inl ⟨⟨n, hn⟩, t, ht, (key ⟨n, hn⟩ t).symm⟩

/-- The vertical strands on `u ++ v` with turns of the framing are the vertical strands on `u`
with the vertical strands on `v` placed to their right, each with its turns, when neither word
is empty. -/
theorem isTensor_twistArcs_strands (u v : List Bool) (hu : u ≠ []) (hv : v ≠ [])
    {κ κ' κ'' : ℕ → ℤ} (h₁ : ∀ i < u.length, κ'' i = κ i)
    (h₂ : ∀ i < v.length, κ'' (u.length + i) = κ' i) :
    ((strands u).twistArcs fun i => κ i).IsTensor ((strands v).twistArcs fun i => κ' i)
      ((strands (u ++ v)).twistArcs fun i => κ'' i) := by
  have hu1 : (1 : ℝ) ≤ (u.length : ℝ) := by exact_mod_cast List.length_pos_iff.2 hu
  have hwu : ((strands u).twistArcs fun i => κ i).width = u.length := max_eq_right hu1
  have hadd : ∀ (x c : ℝ) (d : Bool) (t : ℝ),
      TangleB.Curve.strand x 1 d t + (c, 0, 0) = TangleB.Curve.strand (x + c) 1 d t := by
    intro x c d t
    simp [TangleB.Curve.strand]
  refine ⟨TangleB.isTensor_strands u v hu hv, ?_⟩
  ext q
  rw [mem_union, mem_image, mem_framing_twistArcs_strands, mem_framing_twistArcs_strands, hwu]
  constructor
  · rintro ⟨n, hn, t, ht, rfl⟩
    by_cases hnu : n < u.length
    · refine Or.inl ⟨n, hnu, t, ht, ?_⟩
      rw [List.getElem_append_left hnu, h₁ n hnu]
    · have hle : u.length ≤ n := not_lt.1 hnu
      have hn' : n - u.length < v.length := by
        rw [List.length_append] at hn
        omega
      have e := h₂ (n - u.length) hn'
      rw [Nat.add_sub_cancel' hle] at e
      refine Or.inr ⟨_, (mem_framing_twistArcs_strands v κ' _).2 ⟨n - u.length, hn', t, ht, rfl⟩,
        ?_⟩
      rw [List.getElem_append_right hle, e]
      refine Prod.ext ?_ rfl
      rw [hadd, Nat.cast_sub hle,
        show (1 : ℝ) / 2 + ((n : ℝ) - (u.length : ℝ)) + (u.length : ℝ) = 1 / 2 + (n : ℝ) by ring]
  · rintro (⟨n, hn, t, ht, rfl⟩ | ⟨q', hq', rfl⟩)
    · have hn' : n < (u ++ v).length := by
        rw [List.length_append]
        omega
      refine ⟨n, hn', t, ht, ?_⟩
      rw [List.getElem_append_left hn, h₁ n hn]
    · obtain ⟨n, hn, t, ht, rfl⟩ := (mem_framing_twistArcs_strands v κ' _).1 hq'
      have hn' : u.length + n < (u ++ v).length := by
        rw [List.length_append]
        omega
      refine ⟨u.length + n, hn', t, ht, ?_⟩
      have e : (u ++ v)[u.length + n] = v[n] := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      rw [e, h₂ n hn]
      refine Prod.ext ?_ rfl
      rw [hadd, Nat.cast_add,
        show (1 : ℝ) / 2 + (n : ℝ) + (u.length : ℝ) = 1 / 2 + ((u.length : ℝ) + (n : ℝ)) by ring]

/-- The framing number of a vertical strand with further turns of the framing is the number of
these turns. -/
theorem framingNumber_twistArcs_strands (w : List Bool) (k : Fin w.length → ℤ)
    (i : Fin w.length) : ((strands w).twistArcs k).framingNumber i = k i := by
  rw [framingNumber_twistArcs,
    framingNumber_eq_zero_of_planar (strands w) i (fun _ _ => rfl) (fun _ _ => rfl), zero_add]

/-- A framed vertical strand whose framing is the turning frame with `k` turns has the framing
number `k` when it is directed downwards, and `-k` when it is directed upwards. -/
theorem framingNumber_of_turningFrame_strands (s : Bool) (k : ℤ) {V : FramedTangleB 1 0}
    (hV : V.toTangleB = TangleB.strands [s])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, V.arcFrame 0 t = TangleB.Curve.turningFrame k t) :
    V.framingNumber 0 = if s then (k : ℝ) else -k := by
  have harc : ∀ t, V.arc 0 t = TangleB.Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 s t := fun t =>
    congrArg (fun T : TangleB 1 0 => T.arc 0 t) hV
  cases s
  · have hθ : ContDiff ℝ 1 fun t => 2 * Real.pi * k * TangleB.Curve.smoothStep t :=
      contDiff_const.mul (TangleB.Curve.smoothStep_contDiff.of_le (by exact_mod_cast le_top))
    have key := framingNumber_of_vertical_up V 0 (x₀ := 1 / 2 + ((0 : ℕ) : ℝ)) one_pos hθ
      (fun t _ => harc t) (fun t ht => hF t ht)
    rw [key, TangleB.Curve.smoothStep_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1),
      TangleB.Curve.smoothStep_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hpi := Real.pi_pos
    simp only [Bool.false_eq_true, if_false]
    field_simp
    ring
  · simpa using framingNumber_of_turningFrame V 0 one_pos k (fun t _ => harc t) hF

end FramedTangleB
