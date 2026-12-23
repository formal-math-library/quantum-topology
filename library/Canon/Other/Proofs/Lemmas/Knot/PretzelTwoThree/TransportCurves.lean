import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.BottomFinger
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.BottomMeridian

/-!
# The relations of the bottom at the top level

Transported to the top level, the circle between the sides at the bottom is a loop that is, beside
every link above, a meridian up to framing; and the graph of class two winding `n - 1` times and the
graph of class one winding `n` times with a curl at the moving side differ by a power of `-A³`.

## Main results

* `Canon.PretzelTwoThree.levelMoves_bottomShear`
* `Canon.PretzelTwoThree.exists_isMeridianExtension_union_topLoop`
* `Canon.PretzelTwoThree.mk_union_topFinger_isFramingMultiple`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

variable {n K a b : ℤ} {ε : ℝ} {g : ℝ → ℝ} {J : Set ℝ}

lemma half_le_cos_of_abs_le {z : ℝ} (hz : |z| ≤ 1 / 6) : 1 / 2 ≤ cos (2 * π * z) := by
  rw [← cos_abs (2 * π * z), abs_mul, abs_of_pos two_pi_pos, ← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    (by nlinarith [pi_pos, abs_nonneg z])

lemma shortBump_of_near {z : ℝ} (hz : |z| ≤ 1 / 6) (l : ℤ) :
    shortBump (1 / 4 + z + l) = 1 := by
  rw [shortBump_add_int, shortBump, show 2 * π * (1 / 4 + z) = 2 * π * z + π / 2 by ring,
    sin_add_pi_div_two, step_of_ge (by norm_num) (half_le_cos_of_abs_le hz)]

lemma longBump_of_near {z : ℝ} (hz : |z| ≤ 1 / 6) (k : ℤ) :
    longBump (3 / 4 + z + k) = 1 := by
  rw [longBump_add_int, longBump,
    show 2 * π * (3 / 4 + z) = 2 * π * z + π / 2 + π by ring, sin_add_pi, sin_add_pi_div_two,
    neg_neg, step_of_ge (by norm_num) (half_le_cos_of_abs_le hz)]

/-- Near the moving side the bottom shear is a translation. -/
lemma bottomShear_of_near (n : ℤ) {x y : ℝ} (hx : |x| ≤ 1 / 6) (hy : |y| ≤ 1 / 6) (k l : ℤ) :
    bottomShear n (3 / 4 + x + k, 1 / 4 + y + l) =
      (3 / 4 + x + k, 1 / 4 + y + l) + (((-n - 1 : ℤ) : ℝ), ((-2 : ℤ) : ℝ)) := by
  have e₁ := longBump_of_near hx k
  have e₂ : shortBump (1 / 4 + y + l + -1) = 1 := by
    rw [show (1 / 4 : ℝ) + y + l + -1 = 1 / 4 + y + ((l - 1 : ℤ) : ℝ) by push_cast; ring,
      shortBump_of_near hy]
  have e₃ : longBump (3 / 4 + x + k + -(n : ℝ)) = 1 := by
    rw [show (3 / 4 : ℝ) + x + k + -(n : ℝ) = 3 / 4 + x + ((k - n : ℤ) : ℝ) by push_cast; ring,
      longBump_of_near hx]
  have e₄ : shortBump (1 / 4 + y + l + -1 + -1) = 1 := by
    rw [show (1 / 4 : ℝ) + y + l + -1 + -1 = 1 / 4 + y + ((l - 2 : ℤ) : ℝ) by push_cast; ring,
      shortBump_of_near hy]
  rw [bottomShear_eq]
  simp only [comp_apply, alongShear, aroundShear, Int.cast_neg, Int.cast_one, mul_one, e₁, e₂, e₃,
    e₄, Prod.mk_add_mk]
  push_cast
  exact Prod.ext (by ring) (by ring)

lemma IsLevelLoop.shift {c : ℝ → ℝ × ℝ} (h : IsLevelLoop c) (x : ℝ) :
    IsLevelLoop fun t => c (t + x) where
  smooth := h.smooth.comp (contDiff_id.add contDiff_const)
  periodic := by
    obtain ⟨k, l, e⟩ := h.periodic
    exact ⟨k, l, fun t => by rw [add_right_comm, e]⟩
  injective s t hst := by
    obtain ⟨m, hm⟩ := h.injective _ _ hst
    exact ⟨m, by linarith⟩
  moving t := by
    rw [deriv_comp_add_const]
    exact h.moving _
  free _ := h.free _

/-- Moves may be shifted in the parameter. -/
theorem LevelMoves.shift {J' : Set ℝ} {b₀ b₁ : ℝ → ℝ × ℝ} (h : LevelMoves J' b₀ b₁) {x : ℝ}
    (hJ : ∀ t ∈ J, t + x ∈ J') : LevelMoves J (fun t => b₀ (t + x)) fun t => b₁ (t + x) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨f, hf, hl, hJf, h0, h1⟩ := e
    exact ih.tail ⟨fun y => f (y.1, y.2 + x),
      hf.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)),
      fun s hs => (hl s hs).shift x, fun s hs t ht => hJf s hs _ (hJ t ht),
      fun t => h0 _, fun t => h1 _⟩

/-- A shear along the inner circle moves the number of the moving side of a graph. -/
lemma IsGraph.alongShear (h : IsGraph K a b g) (c : ℤ) :
    IsGraph K (a + c) b fun t => g t + c * shortBump t where
  smooth := h.smooth.add (contDiff_const.mul contDiff_shortBump)
  add_one t := by
    have := shortBump_add_int t 1
    rw [Int.cast_one] at this
    simp only [h.add_one, this]
    ring
  quarter := by
    rw [shortBump_quarter]
    push_cast
    exact ⟨by linarith [h.quarter.1], by linarith [h.quarter.2]⟩
  threeQuarters := by
    rw [shortBump_three_quarters, mul_zero, add_zero]
    exact h.threeQuarters

/-- A shear back round the inner circle and one along it move a monotone graph to a graph whose
first number has grown by the winding and the second shear. -/
theorem levelMoves_shearPair {c : ℤ} {g' g'' : ℝ → ℝ} (h : IsWinding K a b g)
    (h' : IsWinding K (a + K) b g') (h'' : IsGraph K (a + K + c) b g'')
    (hJ : ∀ t ∈ J, g' (t - 1) = g t ∧ longBump (g t) = 1 ∧
      g'' (t - 1) = g' (t - 1) + c * shortBump (t - 1)) :
    LevelMoves J (fun t => alongShear c (aroundShear ((-1 : ℤ) : ℝ) (graphLoop g t)))
      fun t => graphLoop g'' (t - 1) := by
  have m := (levelMoves_aroundShear (J := J) (e := -1) h h' (by ring) fun t ht =>
    ⟨by push_cast; rw [← sub_eq_add_neg]; exact (hJ t ht).1, (hJ t ht).2.1⟩).map
      (isSideShear_alongShear c)
  refine m.trans ?_
  have m' : LevelMoves ((fun t : ℝ => t + 1) ⁻¹' J) (graphLoop fun t => g' t + c * shortBump t)
      (graphLoop g'') := LevelMove.moves (levelMove_graph (h'.toIsGraph.alongShear c)
        h'' fun t ht => by
      have := (hJ (t + 1) ht).2.2
      rw [add_sub_cancel_right] at this
      exact this.symm)
  simpa [alongShear, graphLoop, sub_eq_add_neg] using
    m'.shift (J := J) (x := -1) fun t ht => by simpa using ht

/-- The transport from the bottom to the top of a monotone graph, by classes. -/
theorem levelMoves_bottomShear {a₀ : ℤ} {g₀ g₁ g₂ g₃ g₄ : ℝ → ℝ} (h₀ : IsWinding K a₀ b g₀)
    (h₁ : IsWinding K (a₀ + K) b g₁) (h₂ : IsWinding K (a₀ + K - n) b g₂)
    (h₃ : IsWinding K (a₀ + 2 * K - n) b g₃) (h₄ : IsGraph K (a₀ + 2 * K - n - 1) b g₄)
    (hJ : ∀ t ∈ J, (g₁ (t - 1) = g₀ t ∧ longBump (g₀ t) = 1 ∧
        g₂ (t - 1) = g₁ (t - 1) - n * shortBump (t - 1)) ∧
      g₃ (t - 2) = g₂ (t - 1) ∧ longBump (g₂ (t - 1)) = 1 ∧
        g₄ (t - 2) = g₃ (t - 2) - shortBump (t - 2)) :
    LevelMoves J (fun t => bottomShear n (graphLoop g₀ t)) fun t => graphLoop g₄ (t - 2) := by
  have p₁ := levelMoves_shearPair (J := J) (c := -n) h₀ h₁
    (by rw [← sub_eq_add_neg]; exact h₂.toIsGraph) fun t ht => by
      obtain ⟨a, b, c⟩ := (hJ t ht).1
      exact ⟨a, b, by rw [c]; push_cast; ring⟩
  have p₂ := levelMoves_shearPair (J := (fun t : ℝ => t + 1) ⁻¹' J) (c := -1) h₂
    (show IsWinding K (a₀ + K - n + K) b g₃ by
      rwa [show a₀ + K - n + K = a₀ + 2 * K - n by ring])
    (show IsGraph K (a₀ + K - n + K + -1) b g₄ by
      rwa [show a₀ + K - n + K + -1 = a₀ + 2 * K - n - 1 by ring]) fun t ht => by
      obtain ⟨a, b, c⟩ := (hJ (t + 1) ht).2
      rw [show t + 1 - 2 = t - 1 by ring, add_sub_cancel_right] at a
      rw [add_sub_cancel_right] at b
      rw [show t + 1 - 2 = t - 1 by ring] at c
      exact ⟨a, b, by rw [c]; push_cast; ring⟩
  have q := (p₁.map (isSideShear_aroundShear (-1))).map (isSideShear_alongShear (-1))
  refine LevelMoves.trans (b₁ := fun t => alongShear ((-1 : ℤ) : ℝ)
    (aroundShear ((-1 : ℤ) : ℝ) (graphLoop g₂ (t - 1)))) ?_ ?_
  · simp only [bottomShear_eq, comp_apply]
    exact q
  · have := p₂.shift (J := J) (x := -1) fun t ht => by simpa using ht
    simpa [sub_eq_add_neg, add_assoc, show (-1 : ℝ) + -1 = -2 by norm_num] using this

/-- Pinned to the right of the moving side with the slope `ε`. -/
def IsPinned (a : ℤ) (ε : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (1 / 4 : ℝ) (37 / 100), g t = 5 / 6 + ε * (t - 1 / 4) + a

/-- There are monotone graphs of the classes `0`, `1`, `K` and `K + 1`; those of the classes `0`
and `K` may be pinned. -/
theorem exists_isWinding_of_mem {d : ℤ} (hKε : 0 < (K : ℝ) * ε) (hε : |ε| ≤ 1 / 10) (a : ℤ)
    (hd : d = 0 ∨ d = 1 ∨ d = K ∨ d = K + 1) :
    ∃ g, IsWinding K a (a + d) g ∧ (d = 0 ∨ d = K → IsPinned a ε g) := by
  obtain ⟨hε1, hε2⟩ := abs_le.1 hε
  have mk : ∀ δ β : ℝ, δ ∈ Ioo (0 : ℝ) 1 → β ∈ Ioo (0 : ℝ) 1 →
      (0 < K → 1 / 20 ≤ (d : ℝ) - 1 / 2 + β - δ ∧ (d : ℝ) - 1 / 2 + β - δ ≤ K - 1 / 20) →
      (K < 0 → (d : ℝ) - 1 / 2 + β - δ ≤ -1 / 20 ∧ (K : ℝ) + 1 / 20 ≤ d - 1 / 2 + β - δ) →
      (d = 0 ∨ d = K → δ = 1 / 12) →
      ∃ g, IsWinding K a (a + d) g ∧ (d = 0 ∨ d = K → IsPinned a ε g) := by
    intro δ β hδ hβ hp hn hpin
    have hinc : (K : ℝ) * ε / 2 ≤ K * ((d : ℝ) - 1 / 2 + β - δ) ∧
        (K : ℝ) * ε / 2 ≤ K * (K - ((d : ℝ) - 1 / 2 + β - δ)) := by
      rcases lt_trichotomy K 0 with h | h | h
      · have hK : (K : ℝ) < 0 := Int.cast_lt_zero.2 h
        obtain ⟨q₁, q₂⟩ := hn h
        constructor <;> nlinarith [mul_le_mul_of_nonpos_left hε1 hK.le]
      · simp [h] at hKε
      · have hK : (0 : ℝ) < K := Int.cast_pos.2 h
        obtain ⟨q₁, q₂⟩ := hp h
        constructor <;> nlinarith [mul_le_mul_of_nonneg_left hε2 hK.le]
    obtain ⟨g, hg, -, hv⟩ := exists_isWinding (K := K) (a := a) (b := a + d)
      (x₀ := 3 / 4 + a + δ) (y₀ := 1 / 4 + ((a + d : ℤ) : ℝ) + β) (ε := ε)
      ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ ⟨by linarith [hβ.1], by linarith [hβ.2]⟩ hKε
      (by convert hinc.1 using 2; push_cast; ring) (by convert hinc.2 using 2; push_cast; ring)
    refine ⟨g, hg, fun h t ht => ?_⟩
    have := hv 0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Int.cast_zero, add_zero, zero_mul, add_zero, hpin h] at this
    linarith
  rcases lt_trichotomy K 0 with hK | hK | hK
  · have hK' : (K : ℝ) ≤ -1 := by exact_mod_cast (show K ≤ -1 by omega)
    rcases hd with rfl | rfl | rfl | rfl
    · exact mk (1 / 12) (1 / 4) (by norm_num) (by norm_num) (fun h => absurd h (by omega))
        (fun _ => ⟨by norm_num, by push_cast; linarith⟩) fun _ => rfl
    · exact mk (7 / 8) (1 / 8) (by norm_num) (by norm_num) (fun h => absurd h (by omega))
        (fun _ => ⟨by norm_num, by push_cast; linarith⟩) fun h => absurd h (by omega)
    · exact mk (1 / 12) (3 / 4) (by norm_num) (by norm_num) (fun h => absurd h (by omega))
        (fun _ => ⟨by linarith, by linarith⟩) fun _ => rfl
    · rcases eq_or_ne K (-1) with rfl | hne
      · exact mk (1 / 12) (1 / 4) (by norm_num) (by norm_num) (fun h => absurd h (by omega))
          (fun _ => ⟨by norm_num, by norm_num⟩) fun _ => rfl
      · exact mk (1 / 2) (1 / 2) (by norm_num) (by norm_num) (fun h => absurd h (by omega))
          (fun _ => ⟨by push_cast; linarith [show (K : ℝ) ≤ -2 by exact_mod_cast
              (show K ≤ -2 by omega)], by push_cast; linarith⟩) fun h => absurd h (by omega)
  · simp [hK] at hKε
  · have hK' : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    rcases hd with rfl | rfl | rfl | rfl
    · exact mk (1 / 12) (3 / 4) (by norm_num) (by norm_num)
        (fun _ => ⟨by norm_num, by push_cast; linarith⟩) (fun h => absurd h (by omega)) fun _ => rfl
    · rcases eq_or_ne K 1 with rfl | hne
      · exact mk (1 / 12) (1 / 4) (by norm_num) (by norm_num)
          (fun _ => ⟨by norm_num, by norm_num⟩) (fun h => absurd h (by omega)) fun _ => rfl
      · exact mk (1 / 2) (1 / 2) (by norm_num) (by norm_num)
          (fun _ => ⟨by norm_num, by push_cast; linarith [show (2 : ℝ) ≤ K by exact_mod_cast
            (show 2 ≤ K by omega)]⟩) (fun h => absurd h (by omega)) fun h => absurd h (by omega)
    · exact mk (1 / 12) (1 / 4) (by norm_num) (by norm_num)
        (fun _ => ⟨by linarith, by linarith⟩) (fun h => absurd h (by omega)) fun _ => rfl
    · exact mk (7 / 8) (1 / 8) (by norm_num) (by norm_num)
        (fun _ => ⟨by push_cast; linarith, by push_cast; linarith⟩) (fun h => absurd h (by omega))
        fun h => absurd h (by omega)

/-- The transport on pinned graphs winding `n` times, which have the classes `n`, `0`, `n`, `0`. -/
theorem levelMoves_bottomShear_pinned {g₀ g₄ : ℝ → ℝ} (hε : |ε| ≤ 1 / 10)
    (hnε : 0 < (n : ℝ) * ε) (h₀ : IsWinding n a (a + n) g₀) (hp₀ : IsPinned a ε g₀)
    (h₄ : IsGraph n (a + n - 1) (a + n) g₄) (hp₄ : IsPinned (a + n - 1) ε g₄) :
    LevelMoves (Icc (1 / 4) (37 / 100)) (fun t => bottomShear n (graphLoop g₀ t))
      fun t => graphLoop g₄ (t - 2) := by
  obtain ⟨g₁, h₁, hp₁⟩ := exists_isWinding_of_mem hnε hε (a + n) (.inl rfl)
  obtain ⟨g₂, h₂, hp₂⟩ :=
    exists_isWinding_of_mem hnε hε a (d := n) (.inr (.inr (.inl rfl)))
  obtain ⟨g₃, h₃, hp₃⟩ := exists_isWinding_of_mem hnε hε (a + n) (.inl rfl)
  replace hp₁ := hp₁ (.inl rfl)
  replace hp₂ := hp₂ (.inr rfl)
  replace hp₃ := hp₃ (.inl rfl)
  rw [add_zero] at h₁ h₃
  refine levelMoves_bottomShear (K := n) (b := a + n) h₀ h₁ (by rwa [add_sub_cancel_right])
    (by rwa [show a + 2 * n - n = a + n by ring])
    (by rwa [show a + 2 * n - n - 1 = a + n - 1 by ring]) fun t ht => ?_
  have he : |ε * (t - 1 / 4) + 1 / 12| ≤ 1 / 6 := by
    have : |ε * (t - 1 / 4)| ≤ 12 / 1000 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ t - 1 / 4 by linarith [ht.1])]
      exact (mul_le_mul hε (by linarith [ht.2] : t - 1 / 4 ≤ 12 / 100) (by linarith [ht.1])
        (by norm_num)).trans (by norm_num)
    obtain ⟨u, v⟩ := abs_le.1 this
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have s : ∀ j : ℤ, shortBump (t + j) = 1 := fun j => by
    rw [show t + j = 1 / 4 + (t - 1 / 4) + (j : ℝ) by ring]
    exact shortBump_of_near (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) _
  have l : ∀ j : ℤ, longBump (5 / 6 + ε * (t - 1 / 4) + j) = 1 := fun j => by
    rw [show 5 / 6 + ε * (t - 1 / 4) = 3 / 4 + (ε * (t - 1 / 4) + 1 / 12) by ring]
    exact longBump_of_near he _
  have w : ∀ (j : ℤ) {A B : ℤ} {f : ℝ → ℝ}, IsGraph n A B f → IsPinned A ε f →
      f (t + j) = 5 / 6 + ε * (t - 1 / 4) + ((A + j * n : ℤ) : ℝ) := fun j A B f hf hpf => by
    rw [hf.add_int, hpf t ht]
    push_cast
    ring
  rw [show t - 1 = t + ((-1 : ℤ) : ℝ) by push_cast; ring,
    show t - 2 = t + ((-2 : ℤ) : ℝ) by push_cast; ring, w _ h₁.toIsGraph hp₁, hp₀ t ht,
    w _ h₂.toIsGraph hp₂, w _ h₃.toIsGraph hp₃, w _ h₄ hp₄, s, s, l, l]
  refine ⟨⟨?_, rfl, ?_⟩, ?_, rfl, ?_⟩ <;> push_cast <;> ring

/-- Translated curves are the same bands. -/
theorem IsStraightBand.translate {ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    {c c' : ℝ → ℝ × ℝ × ℝ} (h : IsStraightBand n ν c) (k l : ℤ)
    (e : ∀ t, c' t = c t + ((k : ℝ), (l : ℝ), 0)) : IsStraightBand n ν c' := by
  have hp : (fun t => straightPoint n (c' t)) = fun t => straightPoint n (c t) :=
    funext fun t => by rw [e, straightPoint_add_int]
  have hf : (fun t => straightField n (c' t)) = fun t => straightField n (c t) :=
    funext fun t => by rw [e, straightField_add_int]
  simp only [IsStraightBand, hp, hf]
  exact h

/-- A loop may be lowered or raised to another time. -/
theorem isIsotopic_union_levelCurve_times {c : ℝ → ℝ × ℝ} (hc : IsLevelLoop c) {θ θ' : ℝ}
    (hθ : θ ∈ Icc (3 / 20 : ℝ) (9 / 20)) (hθ' : θ' ∈ Icc θ (9 / 20))
    {L ν ν' : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius θ ^ 2)
    (h : IsStraightBand n ν (levelCurve θ c)) (h' : IsStraightBand n ν' (levelCurve θ' c))
    (hd : Disjoint L.image ν.image) (hd' : Disjoint L.image ν'.image) :
    (L.union ν hd).IsIsotopic (L.union ν' hd') := by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, θ + s * (θ' - θ) ∈ Icc θ θ' := fun s hs =>
    ⟨by linarith [mul_nonneg hs.1 (sub_nonneg.2 hθ'.1)],
      by linarith [mul_le_of_le_one_left (sub_nonneg.2 hθ'.1) hs.2]⟩
  have hk := fun s hs => isStraightKnot_levelCurve (θ := θ + s * (θ' - θ)) hc
    ⟨by linarith [(hm s hs).1, hθ.1], by linarith [(hm s hs).2, hθ'.2]⟩
  refine isIsotopic_union_straightFamily (fun x => levelCurve (θ + x.1 * (θ' - θ)) c x.2) ?_
    (fun s hs => (hk s hs).1) (fun s hs => (hk s hs).2) (fun s hs _ p hp => ?_) ?_ ?_ hd hd'
  · have := hc.smooth.comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact this.fst.prodMk (this.snd.prodMk (contDiff_const.add (contDiff_fst.mul contDiff_const)))
  · refine sq_lt_knotRadius_sq (hL p hp) (by linarith [hθ.1]) (hm s hs).1 ?_
    show θ + s * (θ' - θ) ≤ 1 / 2
    linarith [(hm s hs).2, hθ'.2]
  · simpa using h
  · simpa using h'

/-- A loop that is the graph of a periodic function over the angle along the inner circle. -/
structure IsCrossGraph (c d : ℤ) (h : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  periodic : Periodic h 1
  threeQuarters : h (3 / 4) ∈ Ioo (1 / 4 + (c : ℝ)) (5 / 4 + c)
  quarter : h (1 / 4) ∈ Ioo (3 / 4 + (d : ℝ)) (7 / 4 + d)

variable {c d : ℤ} {h h' : ℝ → ℝ}

lemma IsCrossGraph.apply_add_int (hh : IsCrossGraph c d h) (u : ℝ) (k : ℤ) : h (u + k) = h u := by
  simpa using hh.periodic.int_mul k u

theorem IsCrossGraph.isLevelLoop (hh : IsCrossGraph c d h) : IsLevelLoop fun t => (t, h t) where
  smooth := contDiff_id.prodMk hh.smooth
  periodic := ⟨1, 0, fun t => by simp [hh.periodic t]⟩
  injective s t := fun ⟨k, l, e⟩ => ⟨-k, by
    have := congrArg Prod.fst e
    simp at this
    push_cast
    linarith⟩
  moving t e := by
    have : HasDerivAt (fun t => (t, h t)) (1, deriv h t) t :=
      (hasDerivAt_id' t).prodMk ((hh.smooth.differentiable (by simp)) t).hasDerivAt
    rw [this.deriv] at e
    simpa using congrArg Prod.fst e
  free t k l := by
    constructor <;> intro e <;> simp only [Prod.mk.injEq] at e
    · rw [e.1, hh.apply_add_int] at e
      exact int_add_ne_of_mem (k := l)
        ⟨hh.threeQuarters.1, by linarith [hh.threeQuarters.2]⟩ e.2.symm
    · rw [e.1, hh.apply_add_int] at e
      exact int_add_ne_of_mem (k := l) ⟨hh.quarter.1, by linarith [hh.quarter.2]⟩ e.2.symm

theorem levelMove_crossGraph (hh : IsCrossGraph c d h) (hh' : IsCrossGraph c d h') :
    LevelMoves ∅ (fun t => (t, h t)) fun t => (t, h' t) := by
  refine LevelMove.moves ⟨fun x => (x.2, (1 - x.1) * h x.2 + x.1 * h' x.2),
    contDiff_snd.prodMk (((contDiff_const.sub contDiff_fst).mul (hh.smooth.comp contDiff_snd)).add
      (contDiff_fst.mul (hh'.smooth.comp contDiff_snd))), fun s hs => ?_,
    fun _ _ _ h => h.elim, fun t => by simp, fun t => by simp⟩
  have hc : IsCrossGraph c d fun t => (1 - s) * h t + s * h' t :=
    { smooth := (contDiff_const.mul hh.smooth).add (contDiff_const.mul hh'.smooth)
      periodic := fun t => by simp only [hh.periodic t, hh'.periodic t]
      threeQuarters := convex_Ioo _ _ hh.threeQuarters hh'.threeQuarters (sub_nonneg.2 hs.2) hs.1
        (by ring)
      quarter := convex_Ioo _ _ hh.quarter hh'.quarter (sub_nonneg.2 hs.2) hs.1 (by ring) }
  exact hc.isLevelLoop

variable {L ν ν' : FramedLink (𝓡 3) (modelKnot n).sphereComplement}

/-- The circle between the sides at the bottom, at the top: beside every link above, it is a
meridian up to powers of `-A³`. -/
theorem exists_isMeridianExtension_union_topLoop (hh : IsCrossGraph (-2) (-1) h)
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2)
    (hν : IsStraightBand n ν
      (levelCurve (18 / 100) fun t => alongShear ((-1 : ℤ) : ℝ) (t, h t)))
    (hd : Disjoint L.image ν.image) {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ U, (modelKnot n).IsMeridianExtension L U ∧
      Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
        (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd))
        (SkeinModule.mk (modelKnot n).complementOrientation R A U) := by
  have h0 : IsCrossGraph 0 (-1) fun _ : ℝ => 1 / 2 :=
    ⟨contDiff_const, fun _ => rfl, by norm_num, by norm_num⟩
  have h1 : IsCrossGraph (-1) (-1) fun t => 1 / 2 + ((-1 : ℤ) : ℝ) * longBump t :=
    ⟨contDiff_const.add (contDiff_const.mul contDiff_longBump), fun t => by
        have := longBump_add_int t 1
        rw [Int.cast_one] at this
        simp only [this],
      by rw [longBump_three_quarters]; norm_num, by rw [longBump_quarter]; norm_num⟩
  have h1' : IsCrossGraph (-1) (-1) fun _ : ℝ => -1 / 8 :=
    ⟨contDiff_const, fun _ => rfl, by norm_num, by norm_num⟩
  have h2 : IsCrossGraph (-2) (-1) fun t => -1 / 8 + ((-1 : ℤ) : ℝ) * longBump t :=
    ⟨contDiff_const.add (contDiff_const.mul contDiff_longBump), fun t => by
        have := longBump_add_int t 1
        rw [Int.cast_one] at this
        simp only [this],
      by rw [longBump_three_quarters]; norm_num, by rw [longBump_quarter]; norm_num⟩
  have hs : shortBump (-1 / 8) = 0 := by
    rw [shortBump, show 2 * π * (-1 / 8) = -(π / 4) by ring, sin_neg, sin_pi_div_four]
    refine step_of_le (by norm_num) ?_
    have : 1 ≤ √2 := one_le_sqrt.2 one_le_two
    linarith
  have m₁ := ((levelMove_crossGraph h1 h1').map (isSideShear_alongShear (-n))).map
    ((isSideShear_alongShear (-1)).comp (isSideShear_aroundShear (-1)))
  have m₂ := (levelMove_crossGraph h2 hh).map (isSideShear_alongShear (-1))
  have m : LevelMoves ∅ (fun t => bottomShear n (t, 1 / 2))
      fun t => alongShear ((-1 : ℤ) : ℝ) (t, h t) := by
    refine LevelMoves.trans (b₁ := fun t => alongShear ((-1 : ℤ) : ℝ)
      (aroundShear ((-1 : ℤ) : ℝ) (t, -1 / 8))) ?_ ?_
    · simpa [bottomShear_eq, aroundShear, alongShear, hs] using m₁
    · simpa [aroundShear] using m₂
  have hb₀ : IsLevelLoop fun t => bottomShear n (t, (1 / 2 : ℝ)) :=
    h0.isLevelLoop.map (isSideShear_bottomShear n)
  obtain ⟨k, av⟩ := isStraightKnot_levelCurve (θ := 41 / 100) hb₀ ⟨by norm_num, by norm_num⟩
  obtain ⟨μ₀, hμ₀⟩ := exists_isStraightBand (n := n) k av
  obtain ⟨k', av'⟩ := isStraightKnot_levelCurve (θ := 18 / 100) hb₀ ⟨by norm_num, by norm_num⟩
  obtain ⟨μ₁, hμ₁⟩ := exists_isStraightBand (n := n) k' av'
  have hL' : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (41 / 100) ^ 2 :=
    fun p hp => sq_lt_knotRadius_sq (hL p hp) (by norm_num) (by norm_num) (by norm_num)
  have hd₀ := hμ₀.disjoint fun _ => hL'
  have hd₁ := hμ₁.disjoint fun _ => hL
  have i₁ := isIsotopic_union_levelCurve_of_moves m hb₀ ⟨by norm_num, by norm_num⟩ hL hμ₁ hν
    hd₁ hd
  have i₂ := isIsotopic_union_levelCurve_times hb₀ (θ := 18 / 100) (θ' := 41 / 100)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hL hμ₁ hμ₀ hd₁ hd₀
  have hr : knotRadius (41 / 100) ∈ Ico (9 / 10 : ℝ) (19 / 20) :=
    ⟨nine_tenths_le_knotRadius, (knotRadius_le_of_le (by norm_num) (by norm_num)
      (by norm_num)).trans_lt knotRadius_bottom.2⟩
  have hP : (fun t => straightPoint n (levelCurve (41 / 100) (fun t => bottomShear n (t, 1 / 2)) t))
      = fun t => torusPoint (t, 1 / 2, knotRadius (41 / 100)) :=
    funext fun t => straightPoint_bottom (by norm_num) _ _
  obtain ⟨μ, hμ⟩ := exists_isTorusBand (n := n)
    (c := fun t => (t, 1 / 2, knotRadius (41 / 100)))
    ⟨contDiff_id.prodMk (contDiff_const.prodMk contDiff_const),
      fun _ => ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      fun t => ⟨1, 0, by simp⟩,
      fun s t _ ⟨p, e⟩ _ => ⟨-p, by
        simp at e
        push_cast
        linarith⟩,
      fun t => .inl (by
        have : HasDerivAt (fun t : ℝ => (t, (1 / 2 : ℝ), knotRadius (41 / 100))) (1, 0, 0) t :=
          (hasDerivAt_id' t).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_const t _))
        rw [this.deriv]
        norm_num)⟩
    fun t => congrFun hP t ▸ straightPoint_notMem av (k.time_mem t)
  have hμd : Disjoint L.image μ.image :=
    Knot.IsSpaceBand.disjoint (P := fun t => torusPoint (t, 1 / 2, knotRadius (41 / 100))) hμ
      fun t p hp e => by
    have h := hL' p hp
    rw [← e, coe_toSphereThree_torusPoint (knotRadius_sq_lt_one _)] at h
    simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, mul_pow] at h
    rw [← mul_add, cos_sq_add_sin_sq, mul_one] at h
    exact lt_irrefl _ h
  obtain ⟨U, hU, e⟩ := exists_isMeridianExtension_union_bottomCircle hr hL' hμ hμd A
  have hμ₀' : (modelKnot n).IsSpaceBand μ₀ (fun t => torusPoint (t, 1 / 2, knotRadius (41 / 100)))
      fun t => straightField n (levelCurve (41 / 100) (fun t => bottomShear n (t, 1 / 2)) t) :=
    hP ▸ hμ₀
  exact ⟨U, hU, (Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ i₁) i₂))).trans
      ((hμ₀'.mk_union_isFramingMultiple hμ hd₀ hμd A).trans e)⟩

/-- The graph winding `n - 1` times of class two and the graph winding `n` times of class one with
a curl at the moving side differ at the top, beside every link above, by a power of `-A³`. -/
theorem mk_union_topFinger_isFramingMultiple {a' : ℤ} {g' : ℝ → ℝ} (hn : n ≠ 1)
    (hε : |ε| ≤ 1 / 10) (hnε : 0 < (n : ℝ) * ε) (hg : IsGraph (n - 1) a (a + 2) g)
    (hg' : IsGraph n a' (a' + 1) g') (hp : IsPinned a' ε g')
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2)
    (hν : IsStraightBand n ν (levelCurve (18 / 100) (graphLoop g)))
    (hν' : IsStraightBand n ν'
      (curlCurve (18 / 100) (1 / 6) 1 (3 / 100) (graphLoop g')))
    (hd : Disjoint L.image ν.image) (hd' : Disjoint L.image ν'.image) {R : Type*} [CommRing R]
    (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd))
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν' hd')) := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hnε
  have hn0 : n ≠ 0 := fun e => by simp [e] at hnε
  set K := n - 1 with hK
  have hKε : 0 < (K : ℝ) * ε := by
    rcases lt_or_gt_of_ne hn0 with h | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have hneg : ε < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg (by push_cast [hK]; linarith) hneg
    · have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      exact mul_pos (by push_cast [hK]; linarith) (pos_of_mul_pos_right hnε (by linarith))
  -- the bottom graph with the turn back
  obtain ⟨g₀, h₀, hp₀⟩ :=
    exists_isWinding_of_mem hnε hε (a' + 1 - n) (d := n) (.inr (.inr (.inl rfl)))
  replace hp₀ := hp₀ (.inr rfl)
  have hq : IsGraph K (a' + 1 - n) (a' + 1 - n + K)
      fun t => g₀ t - stair (26 / 100) (29 / 100) t := by
    have := h₀.toIsGraph.sub_stair (p := 26 / 100) (q := 29 / 100) (by norm_num) (by norm_num)
      (by norm_num)
    rwa [show a' + 1 - n + n - 1 = a' + 1 - n + K by omega] at this
  set a₀ := a' + 1 - n
  obtain ⟨w₀, k₀, -⟩ := exists_isWinding_of_mem hKε hε a₀ (d := K) (.inr (.inr (.inl rfl)))
  obtain ⟨w₁, k₁, -⟩ := exists_isWinding_of_mem hKε hε (a₀ + K) (.inl rfl)
  obtain ⟨w₂, k₂, -⟩ := exists_isWinding_of_mem hKε hε (a₀ + K - n) (d := n)
    (.inr (.inr (.inr (by omega))))
  obtain ⟨w₃, k₃, -⟩ := exists_isWinding_of_mem hKε hε (a₀ + 2 * K - n) (d := 1) (.inr (.inl rfl))
  rw [add_zero] at k₁
  rw [sub_add_cancel] at k₂
  rw [show a₀ + 2 * K - n + 1 = a₀ + K by omega] at k₃
  set m := a₀ + 2 * K - n - 1 - a with hm
  have k₄ : IsGraph K (a₀ + 2 * K - n - 1) (a₀ + K) fun t => g t + m :=
    { smooth := hg.smooth.add contDiff_const
      add_one := fun t => by simp only [hg.add_one]; ring
      quarter := by
        have := hg.quarter
        push_cast [hm]
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      threeQuarters := by
        have := hg.threeQuarters
        have e : (K : ℝ) = n - 1 := by push_cast [hK]; ring
        push_cast [hm] at this ⊢
        exact ⟨by linarith [this.1], by linarith [this.2]⟩ }
  -- the moves of the graph
  have mA : LevelMoves ∅
      (fun t => bottomShear n (graphLoop (fun t => g₀ t - stair (26 / 100) (29 / 100) t) t))
      fun t => graphLoop (fun t => g t + m) (t - 2) :=
    ((levelMove_graph hq k₀.toIsGraph (eqOn_empty _ _)).moves.map
      (isSideShear_bottomShear n)).trans
      (levelMoves_bottomShear k₀ k₁ k₂ k₃ k₄ fun t ht => ht.elim)
  have hbA := hq.isLevelLoop.map (isSideShear_bottomShear n)
  -- the moves of the curled graph
  have mB : LevelMoves (Icc (1 / 4) (37 / 100)) (fun t => bottomShear n (graphLoop g₀ t))
      fun t => graphLoop g' (t - 2) := by
    refine levelMoves_bottomShear_pinned hε hnε h₀ hp₀ ?_ ?_
    · rwa [show a₀ + n - 1 = a' by omega, show a₀ + n = a' + 1 by omega]
    · rwa [show a₀ + n - 1 = a' by omega]
  have hb₀ : IsCurlBase 0 ε fun t => bottomShear n (graphLoop g₀ t) := by
    refine ⟨h₀.toIsGraph.isLevelLoop.map (isSideShear_bottomShear n), a₀ - n - 1, -2,
      fun t ht => ?_⟩
    have he : |1 / 12 + ε * (t - 1 / 4)| ≤ 1 / 6 := by
      have : |ε * (t - 1 / 4)| ≤ 12 / 1000 := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ t - 1 / 4 by linarith [ht.1])]
        exact (mul_le_mul hε (by linarith [ht.2] : t - 1 / 4 ≤ 12 / 100) (by linarith [ht.1])
          (by norm_num)).trans (by norm_num)
      obtain ⟨u, v⟩ := abs_le.1 this
      exact abs_le.2 ⟨by linarith, by linarith⟩
    simp only [graphLoop, hp₀ t ht]
    rw [show (5 / 6 + ε * (t - 1 / 4) + (a₀ : ℝ), t) =
      (3 / 4 + (1 / 12 + ε * (t - 1 / 4)) + (a₀ : ℝ), 1 / 4 + (t - 1 / 4) + ((0 : ℤ) : ℝ)) by
        norm_num; ring,
      bottomShear_of_near n he (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    simp only [Prod.mk_add_mk, Prod.mk.injEq, Int.cast_zero, zero_mul, sub_zero]
    exact ⟨by push_cast; ring, by push_cast; ring⟩
  -- the curl is untouched by the shear
  have hcurl : ∀ t, shearCurve (bottomShear n)
      (curlCurve (41 / 100) (1 / 6) 1 (3 / 100) (graphLoop g₀)) t =
      curlCurve (41 / 100) (1 / 6) 1 (3 / 100) (fun t => bottomShear n (graphLoop g₀ t)) t := by
    have base : ∀ t ∈ Icc (0 : ℝ) 1, shearCurve (bottomShear n)
        (curlCurve (41 / 100) (1 / 6) 1 (3 / 100) (graphLoop g₀)) t =
        curlCurve (41 / 100) (1 / 6) 1 (3 / 100)
          (fun t => bottomShear n (graphLoop g₀ t)) t := fun t ht => by
      have hin : t ∈ Icc (-6 / 10 : ℝ) (12 / 10) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      by_cases hw : t ∈ Ioo (1 / 4 : ℝ) (37 / 100)
      · have hT : curlTurn t ∈ Icc (0 : ℝ) 1 := by
          rw [(curl_eq_step hin).1]
          refine ⟨sub_nonneg.2 ?_, by
            linarith [step_le_one (26 / 100) (29 / 100) t,
              step_nonneg (315 / 1000) (335 / 1000) t]⟩
          rcases le_total t (315 / 1000) with h1 | h1
          · rw [step_of_le (by norm_num) h1]; exact step_nonneg _ _ _
          · rw [step_of_ge (a := 26 / 100) (b := 29 / 100) (by norm_num) (by linarith)]
            exact step_le_one _ _ _
        have hD := curlDip_mem hin
        have hc := hp₀ t (Ioo_subset_Icc_self hw)
        have he : |ε * (t - 1 / 4)| ≤ 12 / 1000 := by
          rw [abs_mul, abs_of_pos (show 0 < t - 1 / 4 by linarith [hw.1])]
          exact (mul_le_mul hε (by linarith [hw.2] : t - 1 / 4 ≤ 12 / 100) (by linarith [hw.1])
            (by norm_num)).trans (by norm_num)
        obtain ⟨e1, e2⟩ := abs_le.1 he
        simp only [shearCurve, curlCurve, graphLoop, hc, one_mul]
        rw [show (5 / 6 + ε * (t - 1 / 4) + (a₀ : ℝ) - 1 / 6 * curlTurn t, t - curlDip t) =
          (3 / 4 + (1 / 12 + ε * (t - 1 / 4) - 1 / 6 * curlTurn t) + (a₀ : ℝ),
            1 / 4 + (t - 1 / 4 - curlDip t) + ((0 : ℤ) : ℝ)) by norm_num; constructor <;> ring,
          bottomShear_of_near n (abs_le.2 ⟨by linarith [hT.2], by linarith [hT.1]⟩)
            (abs_le.2 ⟨by linarith [hw.1, hD.2], by linarith [hw.2, hD.1]⟩),
          show (5 / 6 + ε * (t - 1 / 4) + (a₀ : ℝ), t) =
            (3 / 4 + (1 / 12 + ε * (t - 1 / 4)) + (a₀ : ℝ),
              1 / 4 + (t - 1 / 4) + ((0 : ℤ) : ℝ)) by norm_num; ring,
          bottomShear_of_near n (abs_le.2 ⟨by linarith, by linarith⟩)
            (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)]
        simp only [Prod.mk_add_mk, Prod.mk.injEq, Int.cast_zero]
        exact ⟨by ring, by ring, trivial⟩
      · obtain ⟨u, v, w⟩ := curl_of_notMem hin hw
        simp [shearCurve, curlCurve, u, v, w]
    intro t
    have e := base (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have eG : graphLoop g₀ (Int.fract t + (⌊t⌋ : ℤ)) = graphLoop g₀ (Int.fract t) +
        (((⌊t⌋ * n : ℤ) : ℝ), ((⌊t⌋ : ℤ) : ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp only [graphLoop, Prod.fst_add]
        rw [h₀.toIsGraph.add_int]
        push_cast
        ring
      · simp [graphLoop]
    have eB : bottomShear n (graphLoop g₀ (Int.fract t + (⌊t⌋ : ℤ))) =
        bottomShear n (graphLoop g₀ (Int.fract t)) +
          (((⌊t⌋ * n : ℤ) : ℝ), ((⌊t⌋ : ℤ) : ℝ)) := by
      rw [eG, (isSideShear_bottomShear n).add_int]
    have c1 := curlCurve_add_int (θ := 41 / 100) (α := 1 / 6) (σ := 1) (κ := 3 / 100) eG
    have c2 := curlCurve_add_int (θ := 41 / 100) (α := 1 / 6) (σ := 1) (κ := 3 / 100)
      (b := fun t => bottomShear n (graphLoop g₀ t)) eB
    rw [← Int.fract_add_floor t, c2, ← e]
    simp only [shearCurve, c1, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add]
    have := (isSideShear_bottomShear n).add_int
      ((curlCurve (41 / 100) (1 / 6) 1 (3 / 100) (graphLoop g₀) (Int.fract t)).1,
        (curlCurve (41 / 100) (1 / 6) 1 (3 / 100) (graphLoop g₀) (Int.fract t)).2.1)
      (⌊t⌋ * n) ⌊t⌋
    simp only [Prod.mk_add_mk] at this
    rw [this]
    ext <;> simp
  -- the bands
  have hθ : ∀ t, ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 <
      knotRadius (41 / 100 + 3 / 100 * curlBump t) ^ 2 := fun t p hp =>
    sq_lt_knotRadius_sq (hL p hp) (by norm_num)
      (by linarith [(curlBump_mem_Icc t).1]) (by linarith [(curlBump_mem_Icc t).2])
  have hL' : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (41 / 100) ^ 2 :=
    fun p hp => sq_lt_knotRadius_sq (hL p hp) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨kA, aA⟩ := isStraightKnot_levelCurve (θ := 41 / 100) hbA ⟨by norm_num, by norm_num⟩
  obtain ⟨νA, hνA⟩ := exists_isStraightBand (n := n) kA aA
  obtain ⟨kA', aA'⟩ := isStraightKnot_levelCurve (θ := 18 / 100) hbA ⟨by norm_num, by norm_num⟩
  obtain ⟨μA, hμA⟩ := exists_isStraightBand (n := n) kA' aA'
  obtain ⟨νB, hνB⟩ := exists_isStraightBand_curl (n := n) (θ := 41 / 100) (α := 1 / 6) (σ := 1)
    (κ := 3 / 100) hb₀ hε0 hε (.inl ⟨rfl, rfl, rfl⟩) (by norm_num) ⟨by norm_num, by norm_num⟩
  obtain ⟨μB, hμB⟩ := exists_isStraightBand_curl (n := n) (θ := 18 / 100) (α := 1 / 6) (σ := 1)
    (κ := 3 / 100) hb₀ hε0 hε (.inl ⟨rfl, rfl, rfl⟩) (by norm_num) ⟨by norm_num, by norm_num⟩
  have dA := hνA.disjoint fun _ => hL'
  have dA' := hμA.disjoint fun _ => hL
  have dB := hνB.disjoint hθ
  have dB' := hμB.disjoint fun t p hp =>
    sq_lt_knotRadius_curl (κ := 3 / 100) (hL p hp) (by norm_num) ⟨by norm_num, by norm_num⟩ t
  -- the graph comes down
  have hshift : ∀ t, g (t - 2) = g t - 2 * (K : ℝ) := fun t => by
    rw [show t - 2 = t + ((-2 : ℤ) : ℝ) by push_cast; ring, hg.add_int]
    push_cast
    ring
  have iA := isIsotopic_union_levelCurve_of_moves mA hbA ⟨by norm_num, by norm_num⟩ hL hμA
    (hν.translate (m - 2 * K) (-2) fun t => by
      simp only [levelCurve, graphLoop, hshift, Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
      exact ⟨by push_cast; ring, by push_cast; ring⟩) dA' hd
  have iA' := isIsotopic_union_levelCurve_times hbA (θ := 18 / 100) (θ' := 41 / 100)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hL hμA hνA dA' dA
  -- the curled graph comes up
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, 18 / 100 + s * (23 / 100) ∈ Icc (18 / 100 : ℝ) (41 / 100) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have iB' : (L.union μB dB').IsIsotopic (L.union νB dB) := by
    refine isIsotopic_union_straightFamily (fun x => curlCurve (18 / 100 + x.1 * (23 / 100))
      (1 / 6) 1 (3 / 100) (fun t => bottomShear n (graphLoop g₀ t)) x.2) ?_
      (fun s h => isStraightKnot_curlCurve (θ := 18 / 100 + s * (23 / 100)) (α := 1 / 6)
        (κ := 3 / 100) hb₀ hε0 (right_mem_Icc.2 zero_le_one) (by norm_num)
        ⟨by linarith [(hs s h).1], by linarith [(hs s h).2]⟩)
      (fun s _ => avoidsSides_curlCurve (θ := 18 / 100 + s * (23 / 100)) (κ := 3 / 100) hb₀
        (.inl ⟨rfl, rfl, rfl⟩) hε)
      (fun s h t p hp => sq_lt_knotRadius_sq (hL p hp) (by norm_num) ?_ ?_) ?_ ?_ dB' dB
    · have hb := hb₀.isLevelLoop.smooth.comp (contDiff_snd (E := ℝ) (F := ℝ))
      exact (hb.fst.sub (contDiff_const.mul (contDiff_curlTurn.comp contDiff_snd))).prodMk
        ((hb.snd.sub (contDiff_const.mul (contDiff_curlDip.comp contDiff_snd))).prodMk
          ((contDiff_const.add (contDiff_fst.mul contDiff_const)).add
            (contDiff_const.mul (contDiff_curlBump.comp contDiff_snd))))
    · simp only [curlCurve]
      linarith [(curlBump_mem_Icc t).1, (hs s h).1]
    · simp only [curlCurve]
      linarith [(curlBump_mem_Icc t).2, (hs s h).2]
    · simpa using hμB
    · norm_num
      exact hνB
  have hshift' : ∀ t, g' (t - 2) = g' t - 2 * (n : ℝ) := fun t => by
    rw [show t - 2 = t + ((-2 : ℤ) : ℝ) by push_cast; ring, hg'.add_int]
    push_cast
    ring
  have iB := isIsotopic_union_curlCurve_of_moves mB hb₀ hε0 hε (.inl ⟨rfl, rfl, rfl⟩)
    (by norm_num) ⟨by norm_num, by norm_num⟩ hL hμB
    (hν'.translate (-2 * n) (-2) fun t => by
      simp only [curlCurve, graphLoop, hshift', Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
      exact ⟨by push_cast; ring, by push_cast; ring⟩) dB' hd'
  -- the slide at the bottom
  have hνB' : IsStraightBand n νB (shearCurve (bottomShear n)
      (curlCurve (41 / 100) (1 / 6) 1 (3 / 100) (graphLoop g₀))) := funext hcurl ▸ hνB
  have slide := mk_union_finger_isFramingMultiple h₀.toIsGraph hε hp₀ hε0 hL' hνA hνB' dA dB A
  exact (Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ iA) iA'))).trans
      (slide.trans (Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ iB') iB))))

end Canon.PretzelTwoThree

end
