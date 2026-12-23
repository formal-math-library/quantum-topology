/-
Pictures of split data.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Kink
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Shift
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Split

/-!
# Pictures of split data

* `LowDimensionalTopology.GridPicture.IsPairData.exists_split`: every split has a picture, whatever the
  level of the short part.
* `LowDimensionalTopology.GridPicture.IsPairData.planeIsotopic_relevel`: that level does not matter.
* `LowDimensionalTopology.GridPicture.IsPairData.planeIsotopic_join`: a split to the right of the part
  before changes nothing.
* `LowDimensionalTopology.GridPicture.IsPairData.planeIsotopic_join_exchanged`: neither does the split left
  by an exchange, for the exchanged data.
* `LowDimensionalTopology.GridPicture.IsPairData.reidemeisterStep_loop`: if the two parts run opposite ways
  from the common row, moving the short part past the part before makes one kink.
-/

open Real Set Grid.RoundStair

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K : ℝ} {a b lev : ℤ → ℝ} {va vb va' vb' c : ℝ} {q p : ℤ}
  {D D' : Diagram.PlaneDiagram 1}

namespace IsPairData

/-- No horizontal part crosses the short part. -/
theorem not_crosses_short (h : IsPairData n K a b) {A : ℤ → ℝ}
    (hd : ((n + 1 : ℕ) : ℤ) ∣ q - (n - 1)) : ¬ Crosses A (splitRows n b) q p := by
  rintro ⟨-, hx⟩
  have h3 := h.three_le
  have P := (periodic_split n a b a 0 0 0).2.1
  obtain ⟨z, o⟩ := h.rows_near
  have e1 : splitRows n b q = 0 := by rw [IsPassing.congr_of_dvd P hd, z]
  have e2 : splitRows n b (q + 1) = splitRows n b n :=
    IsPassing.congr_of_dvd P (by rwa [show q + 1 - (n : ℤ) = q - (n - 1) by ring])
  have hN : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
  obtain ⟨r, r0, r1, er⟩ : ∃ r : ℤ, 0 ≤ r ∧ r ≤ n ∧ splitRows n b (p + 1) = splitRows n b r := by
    refine ⟨(p + 1) % ((n + 1 : ℕ) : ℤ), Int.emod_nonneg _ hN.ne', ?_, ?_⟩
    · have := Int.emod_lt_of_pos (p + 1) hN
      omega
    · conv_lhs => rw [← Int.emod_add_mul_ediv (p + 1) ((n + 1 : ℕ) : ℤ)]
      exact add_mul_eq P _ _
  rw [e1, e2, er] at hx
  rcases (by omega : r = n ∨ r = n - 1 ∨ r + 1 < n) with rfl | rfl | g
  · rcases hx with ⟨u, v⟩ | ⟨u, v⟩
    exacts [lt_irrefl _ v, lt_irrefl _ u]
  · rw [z] at hx
    rcases hx with ⟨u, v⟩ | ⟨u, v⟩
    exacts [lt_irrefl _ u, lt_irrefl _ v]
  · have e10 := h.rows_far r0 g
    obtain ⟨o1, o2⟩ := abs_le.1 o.le
    rcases le_abs.1 e10 with e | e <;> rcases hx with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith

/-- The levels of the split: vertical ones differ from horizontal ones, the short part aside. -/
theorem splitLevels_ne (h : IsPairData n K a b) (hvh : ∀ q p, lev (2 * q) ≠ lev (2 * p + 1))
    (hq : ¬ ((n + 1 : ℕ) : ℤ) ∣ q - (n - 1)) :
    splitLevels n lev c (2 * q) ≠ splitLevels n lev c (2 * p + 1) := by
  have h3 := h.three_le
  have hN : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
  have red : ∀ q : ℤ, ∀ d : ℤ, splitLevels n lev c (2 * q + d) =
      splitLevels n lev c (2 * (q % ((n + 1 : ℕ) : ℤ)) + d) := fun q d => by
    conv_lhs => rw [← Int.emod_add_mul_ediv q ((n + 1 : ℕ) : ℤ),
      show 2 * (q % ((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) * (q / ((n + 1 : ℕ) : ℤ))) + d =
        2 * (q % ((n + 1 : ℕ) : ℤ)) + d +
          (q / ((n + 1 : ℕ) : ℤ)) * (2 * ((n + 1 : ℕ) : ℤ)) by ring]
    exact Function.Periodic.int_mul (periodic_split n a b lev 0 0 c).2.2 _ _
  have e0 := red q 0
  rw [add_zero, add_zero] at e0
  rw [e0, red p 1]
  have q0 := Int.emod_nonneg q hN.ne'
  have q1 := Int.emod_lt_of_pos q hN
  have p0 := Int.emod_nonneg p hN.ne'
  have p1 := Int.emod_lt_of_pos p hN
  have qne : q % ((n + 1 : ℕ) : ℤ) ≠ (n : ℤ) - 1 := fun e =>
    hq (Int.ModEq.dvd (show ((n : ℤ) - 1) % _ = q % _ by
      rw [e, Int.emod_eq_of_lt (by omega) (by omega)]))
  generalize q % ((n + 1 : ℕ) : ℤ) = u at *
  generalize p % ((n + 1 : ℕ) : ℤ) = w at *
  rw [splitLevels_eq (by omega) (by omega), splitLevels_eq (by omega) (by omega),
    if_neg (by omega), if_neg (show ¬ (2 * w + 1 = 2 * (n : ℤ) - 2) by omega)]
  split_ifs
  · exact hvh _ _
  · rw [show 2 * w + 1 - 2 = 2 * (w - 1) + 1 by ring]
    exact hvh _ _
  · rw [show 2 * u - 2 = 2 * (u - 1) by ring]
    exact hvh _ _
  · rw [show 2 * w + 1 - 2 = 2 * (w - 1) + 1 by ring, show 2 * u - 2 = 2 * (u - 1) by ring]
    exact hvh _ _

/-- The split levels are levels of every split data. -/
theorem isLevels_split (h : IsPairData n K a b) (hvh : ∀ q p, lev (2 * q) ≠ lev (2 * p + 1))
    (A : ℤ → ℝ) : IsLevels (n + 1) A (splitRows n b) (splitLevels n lev c) :=
  ⟨(periodic_split n a b lev 0 0 c).2.2, fun _ _ hx =>
    h.splitLevels_ne hvh fun hd => h.not_crosses_short hd hx⟩

/-- **Every split has a picture.** -/
theorem exists_split (h : IsPairData n K a b) (hvh : ∀ q p, lev (2 * q) ≠ lev (2 * p + 1))
    (ha : 1 ≤ |va| ∧ |va| ≤ 3) (hb : 1 ≤ |vb| ∧ |vb| ≤ 3) (hab : 1 ≤ |va - vb|) (c : ℝ) :
    ∃ D, IsPicture (n + 1) (splitColumns n a va vb) (splitRows n b) (splitLevels n lev c) D := by
  obtain ⟨K', h'⟩ := h.exists_isCorners_split ha hb hab
  exact exists_isPicture (isLoose_of_isCorners h') (h.isLevels_split hvh _) (Nat.succ_pos n)

/-- **The level of the short part does not matter.** -/
theorem planeIsotopic_relevel (h : IsPairData n K a b) {A : ℤ → ℝ} {K' c' : ℝ}
    (hA : IsCorners (n + 1) K' A (splitRows n b)) (hvh : ∀ q p, lev (2 * q) ≠ lev (2 * p + 1))
    (hD : IsPicture (n + 1) A (splitRows n b) (splitLevels n lev c) D)
    (hD' : IsPicture (n + 1) A (splitRows n b) (splitLevels n lev c') D') : D.PlaneIsotopic D' := by
  refine planeIsotopic_of_isDeformable hD hD'
    (isDeformable_of_sameOrder hA hA (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun q p hx _ => ?_
  have hq : ¬ ((n + 1 : ℕ) : ℤ) ∣ q - (n - 1) := fun hd => h.not_crosses_short hd hx
  have h3 := h.three_le
  have e : ∀ m : ℤ, ¬ (2 * ((n + 1 : ℕ) : ℤ)) ∣ m - (2 * n - 2) →
      splitLevels n lev c' m = splitLevels n lev c m := fun m hm => by
    have : m % (2 * ((n + 1 : ℕ) : ℤ)) ≠ 2 * n - 2 := fun g =>
      hm (Int.ModEq.dvd (show (2 * (n : ℤ) - 2) % _ = m % _ by
        rw [g, Int.emod_eq_of_lt (by omega) (by omega)]))
    simp only [splitLevels, if_neg this]
  rw [e (2 * q) (fun g => hq ?_), e (2 * p + 1) (fun g => ?_)]
  · exact mul_self_pos.2 (sub_ne_zero.2 (h.splitLevels_ne hvh hq))
  · have := (dvd_mul_right 2 ((n + 1 : ℕ) : ℤ)).trans g
    omega
  · rwa [show 2 * q - (2 * (n : ℤ) - 2) = 2 * (q - (n - 1)) by ring,
      mul_dvd_mul_iff_left (two_ne_zero' ℤ)] at g

/-- The split part keeps the place of the part in the order of the columns. -/
theorem order_place (h : IsPairData n K a b) (hvb : 0 < vb ∧ vb ≤ 3) {r r' : ℤ} (h0 : 0 ≤ r)
    (h1 : r < n) (h0' : 0 ≤ r') (h1' : r' < n) :
    a r < a r' ↔ splitColumns n a va vb (if r + 1 = n then (n : ℤ) else r) <
      splitColumns n a va vb (if r' + 1 = n then (n : ℤ) else r') := by
  have h3 := h.three_le
  have kind : ∀ u : ℤ, 0 ≤ u → u < n →
      (u + 1 = n ∧ a u = a (n - 2) + 1 ∧
        splitColumns n a va vb (if u + 1 = n then (n : ℤ) else u) = vb) ∨
      (u + 2 = n ∧ a u = a (n - 2) ∧
        splitColumns n a va vb (if u + 1 = n then (n : ℤ) else u) = 0) ∨
      (u + 2 < n ∧
        splitColumns n a va vb (if u + 1 = n then (n : ℤ) else u) = splitPlace n a (a u)) := by
    intro u u0 u1
    rcases (by omega : u + 1 = n ∨ u + 2 = n ∨ u + 2 < n) with g | g | g
    · refine Or.inl ⟨g, ?_, ?_⟩
      · rw [show u = (n : ℤ) - 1 by omega, h.eq_fst]
      · rw [if_pos g, splitColumns_eq (by omega) le_rfl, if_neg (by omega), if_pos rfl]
    · refine Or.inr (Or.inl ⟨g, by rw [show u = (n : ℤ) - 2 by omega], ?_⟩)
      rw [if_neg (by omega), show u = (n : ℤ) - 2 by omega]
      exact h.place_zero
    · refine Or.inr (Or.inr ⟨g, ?_⟩)
      rw [if_neg (by omega), splitColumns_eq u0 (by omega), if_neg (by omega), if_neg (by omega)]
  rcases kind r h0 h1 with ⟨g, x, y⟩ | ⟨g, x, y⟩ | ⟨g, y⟩ <;>
    rcases kind r' h0' h1' with ⟨g', x', y'⟩ | ⟨g', x', y'⟩ | ⟨g', y'⟩ <;> rw [y, y']
  · rw [x, x']; simp
  · rw [x, x']; constructor <;> intro <;> linarith
  · rw [x]
    rcases h.place_far h0' g' with ⟨u, u'⟩ | ⟨u, u'⟩ <;> constructor <;> intro <;> linarith
  · rw [x, x']; constructor <;> intro <;> linarith
  · rw [x, x']; simp
  · rw [x]
    rcases h.place_far h0' g' with ⟨u, u'⟩ | ⟨u, u'⟩ <;> constructor <;> intro <;> linarith
  · rw [x']
    rcases h.place_far h0 g with ⟨u, u'⟩ | ⟨u, u'⟩ <;> constructor <;> intro <;> linarith
  · rw [x']
    rcases h.place_far h0 g with ⟨u, u'⟩ | ⟨u, u'⟩ <;> constructor <;> intro <;> linarith
  · rcases h.place_far h0 g with ⟨u, u'⟩ | ⟨u, u'⟩ <;>
      rcases h.place_far h0' g' with ⟨v, v'⟩ | ⟨v, v'⟩
    · rw [splitPlace, if_pos (by linarith), splitPlace, if_pos (by linarith)]
      constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith
    · rw [splitPlace, if_neg (by linarith), splitPlace, if_neg (by linarith)]
      constructor <;> intro <;> linarith

/-- The rows keep their order. -/
theorem order_rows {r r' : ℤ} (h0 : 0 ≤ r) (h1 : r < n) (h0' : 0 ≤ r')
    (h1' : r' < n) : b r < b r' ↔ splitRows n b r < splitRows n b r' := by
  rw [splitRows_eq h0 h1.le, if_neg h1.ne, splitRows_eq h0' h1'.le, if_neg h1'.ne]
  constructor <;> intro <;> linarith

/-- The jog column condition on the rows: the jog is between the rows at the far ends. -/
theorem jog_between (h : IsPairData n K a b) :
    Strictly (splitRows n b n) (splitRows n b (n - 1)) (splitRows n b 0) := by
  rw [h.rows_near.1]
  rcases h.jog_side with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u]
  · exact Or.inl ⟨one_pos, by linarith⟩
  · exact Or.inr ⟨by linarith, by norm_num⟩

/-- The levels of the split at the last parts. -/
theorem splitLevels_last (h : IsPairData n K a b) :
    (∀ m : ℤ, 0 ≤ m → m ≤ 2 * n - 2 → splitLevels n lev (lev (2 * n - 2)) m = lev m) ∧
      splitLevels n lev c (2 * n) = lev (2 * n - 2) ∧
      splitLevels n lev c (2 * n + 1) = lev (2 * n - 1) := by
  have h3 := h.three_le
  refine ⟨fun m m0 m1 => ?_, ?_, ?_⟩
  · rw [splitLevels_eq m0 (by omega)]
    split_ifs with g
    · rw [g]
    · rfl
    · omega
  · rw [splitLevels_eq (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [splitLevels_eq (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1
    ring

/-- **A split to the right of the part before changes nothing.** -/
theorem planeIsotopic_join (h : IsPairData n K a b) (ha : 1 ≤ va ∧ va ≤ 3) (hb : 1 ≤ vb ∧ vb ≤ 3)
    (hab : 1 ≤ |va - vb|) (hD : IsPicture n a b lev D)
    (hD' : IsPicture (n + 1) (splitColumns n a va vb) (splitRows n b)
      (splitLevels n lev (lev (2 * n - 2))) D') : D.PlaneIsotopic D' := by
  have h3 := h.three_le
  have ha' : |va| = va := abs_of_pos (by linarith)
  have hb' : |vb| = vb := abs_of_pos (by linarith)
  obtain ⟨K', hC⟩ := h.exists_isCorners_split (va := va) (vb := vb)
    (by rw [ha']; exact ha) (by rw [hb']; exact hb) hab
  have hJ : IsJogColumn n K' (splitColumns n a va vb) (splitRows n b) := by
    refine ⟨by omega, hC, h.jog_between, fun q q0 q1 hs => ?_⟩
    rw [splitColumns_eq (q := (n : ℤ) - 1) (by omega) (by omega), if_pos (by omega),
      splitColumns_eq (q := (n : ℤ)) (by omega) le_rfl, if_neg (by omega), if_pos rfl] at hs
    rcases (by omega : q + 2 = n ∨ q + 2 < n) with g | g
    · rw [show q = (n : ℤ) - 2 by omega, h.place_zero] at hs
      rcases hs with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith
    · rw [splitColumns_eq q0 (by omega), if_neg (by omega), if_neg (by omega)] at hs
      rcases h.place_far q0 g with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hs with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith
  exact hJ.planeIsotopic h.corners
    (fun r r' u v u' v' => h.order_place ⟨by linarith, hb.2⟩ u v u' v')
    (fun r r' u v u' v' => order_rows u v u' v') hD hD'
    (h.splitLevels_last (c := lev (2 * n - 2))).1 h.splitLevels_last.2.1 h.splitLevels_last.2.2

/-- The exchanged part stands one to the right of the other. -/
theorem exchange_eq (h : IsPairData n K a b) (q : ℤ) (h0 : 0 ≤ q) (h1 : q < n) :
    exchange n a (n - 2) (n - 1) q =
      if q + 2 = n then a (n - 2) + 1 else if q + 1 = n then a (n - 2) else a q := by
  have h3 := h.three_le
  have hb : ∀ r : ℤ, 0 ≤ r → r < n → classBump n r q = if q = r then 1 else 0 := fun r r0 r1 => by
    split_ifs with g
    · exact classBump_of_dvd (by simp [g])
    · exact classBump_of_not_dvd fun e => g (by
        have := Int.eq_zero_of_abs_lt_dvd e (abs_lt.2 ⟨by omega, by omega⟩)
        omega)
  rw [exchange, hb _ (by omega) (by omega), hb _ (by omega) (by omega)]
  rcases (by omega : q + 2 = n ∨ q + 1 = n ∨ q + 2 < n) with g | g | g
  · rw [if_pos (by omega), if_neg (by omega), if_pos g, show q = (n : ℤ) - 2 by omega, sub_zero]
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos g,
      show q = (n : ℤ) - 1 by omega, h.eq_fst]
    ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring

/-- **The split left by an exchange changes nothing for the exchanged data.** -/
theorem planeIsotopic_join_exchanged (h : IsPairData n K a b) {Ke Kx : ℝ}
    (he : IsCorners n Ke (exchange n a (n - 2) (n - 1)) b)
    (hx : IsCorners (n + 1) Kx (exchange (n + 1) (splitColumns n a (-2) 1) (n - 2) n)
      (splitRows n b))
    (hD : IsPicture n (exchange n a (n - 2) (n - 1)) b lev D)
    (hD' : IsPicture (n + 1) (exchange (n + 1) (splitColumns n a (-2) 1) (n - 2) n) (splitRows n b)
      (splitLevels n lev (lev (2 * n - 2))) D') : D.PlaneIsotopic D' := by
  have h3 := h.three_le
  have eA : ∀ q : ℤ, 0 ≤ q → q ≤ n →
      exchange (n + 1) (splitColumns n a (-2) 1) (n - 2) n q =
        if q + 2 = n then 1 else if q + 1 = n then -2 else if q = n then 0
          else splitPlace n a (a q) := by
    intro q q0 q1
    have hb : ∀ r : ℤ, 0 ≤ r → r ≤ n → classBump (n + 1) r q = if q = r then 1 else 0 :=
      fun r r0 r1 => by
        split_ifs with g
        · exact classBump_of_dvd (by simp [g])
        · exact classBump_of_not_dvd fun e => g (by
            have := Int.eq_zero_of_abs_lt_dvd e (abs_lt.2 ⟨by omega, by omega⟩)
            omega)
    rw [exchange, hb _ (by omega) (by omega), hb _ (by omega) le_rfl]
    rcases (by omega : q + 2 = n ∨ q + 1 = n ∨ q = n ∨ q + 2 < n) with g | g | g | g
    · rw [if_pos (by omega), if_neg (by omega), if_pos g, show q = (n : ℤ) - 2 by omega,
        h.place_zero]
      ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos g,
        splitColumns_eq q0 q1, if_pos g]
      ring
    · rw [if_neg (by omega), if_pos g, if_neg (by omega), if_neg (by omega), if_pos g,
        splitColumns_eq q0 q1, if_neg (by omega), if_pos g]
      ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), splitColumns_eq q0 q1, if_neg (by omega), if_neg (by omega)]
      ring
  have hJ : IsJogColumn n Kx (exchange (n + 1) (splitColumns n a (-2) 1) (n - 2) n)
      (splitRows n b) := by
    refine ⟨by omega, hx, h.jog_between, fun q q0 q1 hs => ?_⟩
    rw [eA q q0 (by omega), eA (n - 1) (by omega) (by omega), eA n (by omega) le_rfl] at hs
    rw [if_neg (show ¬ ((n : ℤ) - 1 + 2 = n) by omega), if_pos (show (n : ℤ) - 1 + 1 = n by ring),
      if_neg (show ¬ ((n : ℤ) + 2 = n) by omega), if_neg (show ¬ ((n : ℤ) + 1 = n) by omega),
      if_pos rfl] at hs
    rcases (by omega : q + 2 = n ∨ q + 2 < n) with g | g
    · rw [if_pos g] at hs
      rcases hs with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs
      rcases h.place_far q0 g with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hs with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith
  refine hJ.planeIsotopic he (fun r r' u v u' v' => ?_) (fun r r' u v u' v' => order_rows u v u' v')
    hD hD' (h.splitLevels_last (c := lev (2 * n - 2))).1 h.splitLevels_last.2.1
    h.splitLevels_last.2.2
  have kind : ∀ w : ℤ, 0 ≤ w → w < n →
      (exchange n a (n - 2) (n - 1) w = a (n - 2) + 1 ∧
        exchange (n + 1) (splitColumns n a (-2) 1) (n - 2) n (if w + 1 = n then (n : ℤ) else w)
          = 1) ∨
      (exchange n a (n - 2) (n - 1) w = a (n - 2) ∧
        exchange (n + 1) (splitColumns n a (-2) 1) (n - 2) n (if w + 1 = n then (n : ℤ) else w)
          = 0) ∨
      (w + 2 < n ∧ exchange n a (n - 2) (n - 1) w = a w ∧
        exchange (n + 1) (splitColumns n a (-2) 1) (n - 2) n (if w + 1 = n then (n : ℤ) else w)
          = splitPlace n a (a w)) := by
    intro w w0 w1
    rcases (by omega : w + 2 = n ∨ w + 1 = n ∨ w + 2 < n) with g | g | g
    · refine Or.inl ⟨by rw [h.exchange_eq w w0 w1, if_pos g], ?_⟩
      rw [if_neg (by omega), eA w w0 w1.le, if_pos g]
    · refine Or.inr (Or.inl ⟨by rw [h.exchange_eq w w0 w1, if_neg (by omega), if_pos g], ?_⟩)
      rw [if_pos g, eA n (by omega) le_rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]
    · refine Or.inr (Or.inr ⟨g, by rw [h.exchange_eq w w0 w1, if_neg (by omega), if_neg (by omega)],
        ?_⟩)
      rw [if_neg (by omega), eA w w0 w1.le, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rcases kind r u v with ⟨x, y⟩ | ⟨x, y⟩ | ⟨g, x, y⟩ <;>
    rcases kind r' u' v' with ⟨x', y'⟩ | ⟨x', y'⟩ | ⟨g', x', y'⟩ <;> rw [x, x', y, y']
  · simp
  · constructor <;> intro <;> linarith
  · rcases h.place_far u' g' with ⟨e, e'⟩ | ⟨e, e'⟩ <;> constructor <;> intro <;> linarith
  · constructor <;> intro <;> linarith
  · simp
  · rcases h.place_far u' g' with ⟨e, e'⟩ | ⟨e, e'⟩ <;> constructor <;> intro <;> linarith
  · rcases h.place_far u g with ⟨e, e'⟩ | ⟨e, e'⟩ <;> constructor <;> intro <;> linarith
  · rcases h.place_far u g with ⟨e, e'⟩ | ⟨e, e'⟩ <;> constructor <;> intro <;> linarith
  · rcases h.place_far u g with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      rcases h.place_far u' g' with ⟨f, f'⟩ | ⟨f, f'⟩
    · rw [splitPlace, if_pos (by linarith), splitPlace, if_pos (by linarith)]
      constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith
    · rw [splitPlace, if_neg (by linarith), splitPlace, if_neg (by linarith)]
      constructor <;> intro <;> linarith

/-- **The loop.**  If the two parts run opposite ways from the common row, the split with the
short part past the part before differs by one kink from that with it between. -/
theorem reidemeisterStep_loop (h : IsPairData n K a b)
    (hturn : b (n - 1) < b (n - 2) ↔ b (n - 1) < b 0)
    (hD : IsPicture (n + 1) (splitColumns n a (3 / 2) 3) (splitRows n b) (splitLevels n lev c) D)
    (hD' : IsPicture (n + 1) (splitColumns n a (-2) 3) (splitRows n b) (splitLevels n lev c) D') :
    D.ReidemeisterStep D' := by
  have h3 := h.three_le
  obtain ⟨E, hE, hiso⟩ := hD.exists_transposed
  obtain ⟨E', hE', hiso'⟩ := hD'.exists_transposed
  obtain ⟨K₁, h₁⟩ := h.exists_isCorners_split (va := 3 / 2) (vb := 3) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨K₂, h₂⟩ := h.exists_isCorners_split (va := -2) (vb := 3) (by norm_num) (by norm_num)
    (by norm_num)
  have P := (periodic_split n a b lev (3 / 2) 3 c).2.1
  have hN : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
  have res : ∀ q : ℤ, ∃ r j : ℤ, 0 ≤ r ∧ r ≤ n ∧ q = r + ((n + 1 : ℕ) : ℤ) * j := fun q =>
    ⟨q % ((n + 1 : ℕ) : ℤ), q / ((n + 1 : ℕ) : ℤ), Int.emod_nonneg _ hN.ne',
      by have := Int.emod_lt_of_pos q hN; omega, (Int.emod_add_mul_ediv _ _).symm⟩
  obtain ⟨z, o⟩ := h.rows_near
  have cols : ∀ va : ℝ, splitColumns n a va 3 (-1) = 3 ∧
      splitColumns n a va 3 (n - 1) = va ∧ splitColumns n a va 3 (n - 2) = 0 ∧
      splitColumns n a va 3 n = 3 := fun va => by
    have e1 : splitColumns n a va 3 n = 3 := by
      rw [splitColumns_eq (by omega) le_rfl, if_neg (by omega), if_pos rfl]
    refine ⟨?_, ?_, h.place_zero, e1⟩
    · refine Eq.trans ?_ e1
      rw [← (periodic_split n a b lev va 3 c).1 (-1)]
      congr 1
      omega
    · rw [splitColumns_eq (by omega) (by omega), if_pos (by ring)]
  have boxed : ∀ {va K' : ℝ}, |va| ≤ 3 → K' ≤ max K₁ K₂ →
      IsCorners (n + 1) K' (splitColumns n a va 3) (splitRows n b) →
      IsBoxed (n + 1) (max K₁ K₂) (splitRows n b) (fun q => splitColumns n a va 3 (q - 1)) n := by
    intro va K' hva hK' hC
    have hL := isLoose_of_isCorners hC.symm
    have e' : (n : ℤ) - 1 - 1 = n - 2 := by ring
    refine ⟨by omega, ⟨hL.periodic_fst, hL.periodic_snd,
      fun q => ⟨(hL.step_fst q).1, (hL.step_fst q).2.trans hK'⟩,
      fun q => ⟨(hL.step_snd q).1, (hL.step_snd q).2.trans hK'⟩, hL.sep_fst, hL.sep_snd⟩,
      by rw [z, abs_zero]; exact zero_le_one, o.le, ?_, ?_, ?_, fun q g1 g2 => ?_,
      fun q g1 g2 g3 => ?_⟩
    · rw [e', (cols va).2.2.1, abs_zero]; norm_num
    · rw [(cols va).2.1]; exact hva
    · rw [add_sub_cancel_right, (cols va).2.2.2]; norm_num
    · obtain ⟨r, j, r0, r1, rfl⟩ := res q
      rw [add_mul_eq P]
      have : r ≠ n ∧ r ≠ (n : ℤ) - 1 :=
        ⟨fun g => g2 ⟨j, by rw [g]; ring⟩, fun g => g1 ⟨j, by rw [g]; ring⟩⟩
      linarith [h.rows_far r0 (show r + 1 < n by omega)]
    · obtain ⟨r, j, r0, r1, rfl⟩ := res q
      have hne : r ≠ n ∧ r ≠ (n : ℤ) - 1 ∧ r ≠ 0 :=
        ⟨fun g => g2 ⟨j, by rw [g]; ring⟩, fun g => g1 ⟨j, by rw [g]; ring⟩,
          fun g => g3 ⟨j - 1, by rw [g]; push_cast; ring⟩⟩
      rw [show r + ((n + 1 : ℕ) : ℤ) * j - 1 = r - 1 + ((n + 1 : ℕ) : ℤ) * j by ring,
        add_mul_eq (periodic_split n a b lev va 3 c).1,
        splitColumns_eq (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
      rcases h.place_far (q := r - 1) (by omega) (by omega) with ⟨e, -⟩ | ⟨e, -⟩
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
  have wrapB : splitRows n b (n + 1) = splitRows n b 0 := by
    rw [← P 0]
    congr 1
    omega
  have no2 : ∀ va : ℝ, ¬ Crosses (splitRows n b) (fun q => splitColumns n a va 3 (q - 1))
      ((n : ℤ) - 1) n := fun va hx => by
    have := hx.1
    rw [z, wrapB] at this
    rcases h.jog_side with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u] at this <;>
      rcases this with ⟨x, y⟩ | ⟨x, y⟩ <;> linarith
  have far2 := h.rows_far (q := (n : ℤ) - 2) (by omega) (by omega)
  have side : Strictly (splitRows n b n) (splitRows n b (n - 2)) (splitRows n b (n - 1)) := by
    rw [z]
    have e2 : splitRows n b ((n : ℤ) - 2) = 10 * (b (n - 2) - b (n - 1)) := by
      rw [splitRows_eq (by omega) (by omega), if_neg (by omega)]
    rw [splitRows_eq (q := (n : ℤ)) (by omega) le_rfl, if_pos rfl, e2]
    rw [e2] at far2
    rcases le_abs.1 far2 with e | e
    · rw [if_pos (hturn.1 (by linarith))]
      exact Or.inr ⟨one_pos, by linarith⟩
    · rw [if_neg fun g => by linarith [hturn.2 g]]
      exact Or.inl ⟨by linarith, by norm_num⟩
  have hk : IsKinkData (n + 1) (max K₁ K₂) (splitRows n b)
      (fun q => splitColumns n a (3 / 2) 3 (q - 1)) (fun q => splitColumns n a (-2) 3 (q - 1))
      n := by
    refine ⟨boxed (by norm_num) (le_max_left _ _) h₁, boxed (by norm_num) (le_max_right _ _) h₂,
      fun q hq => ?_, ⟨fun hx => ?_, no2 _⟩, no2 _, ?_⟩
    · obtain ⟨r, j, r0, r1, hr⟩ := res (q - 1)
      simp only [hr, add_mul_eq (periodic_split n a b lev (-2) 3 c).1,
        add_mul_eq (periodic_split n a b lev (3 / 2) 3 c).1]
      have : r + 1 ≠ n := fun g => hq ⟨j, by omega⟩
      simp only [splitColumns_eq r0 r1, if_neg this]
    · have := hx.2
      simp only [show (n : ℤ) - 2 + 1 - 1 = n - 2 by ring, show (n : ℤ) + 1 - 1 = n by ring,
        (cols (3 / 2)).2.2.1, (cols (3 / 2)).2.1, (cols (3 / 2)).2.2.2] at this
      rcases this with ⟨x, y⟩ | ⟨x, y⟩ <;> linarith
    · refine ⟨?_, ?_⟩
      · rw [show (n : ℤ) - 2 + 1 = n - 1 by ring]
        exact side
      · simp only [show (n : ℤ) - 2 + 1 - 1 = n - 2 by ring, show (n : ℤ) + 1 - 1 = n by ring,
          (cols (-2)).2.2.1, (cols (-2)).2.1, (cols (-2)).2.2.2]
        exact Or.inl ⟨by norm_num, by norm_num⟩
  obtain ⟨F, F', i₁, hm, i₂⟩ := reidemeisterStep_transposed (hk.reidemeisterStep hE hE')
  refine ⟨F, F', Diagram.PlaneDiagram.PlaneIsotopic.trans ?_ i₁, hm, i₂.trans ?_⟩
  · have := planeIsotopic_transposed hiso
    rwa [transposed_transposed] at this
  · have := planeIsotopic_transposed hiso'
    rw [transposed_transposed] at this
    exact this.symm

end IsPairData

end LowDimensionalTopology.GridPicture
