/-
A cell of disjoint chords that meets two edges of the rim is a strip.
-/
import Canon.Lemmas.SkeinStructure.Guts.ChordCells
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.PlaneSchoenflies

/-!
# Strips between two arcs of the rim

When every chord on a cell runs from one arc of the rim to a second one, at most one such chord
lies on each side, and the cell is the image of the unit square: the bottom and the top go into
the two arcs, and each vertical side is either a whole chord or the whole gap between the arcs.

## Main results

* `SkeinStructure.Guts.exists_homeomorph_strip`
-/

open Set Metric Topology
open scoped ComplexConjugate Real

noncomputable section

namespace SkeinStructure.Guts

/-- Two angles less than a turn apart with the same point of the rim are equal. -/
theorem eq_of_coe_exp_eq {c d : ℝ} (h : (Circle.exp c : ℂ) = Circle.exp d) (h1 : c - d < 2 * π)
    (h2 : d - c < 2 * π) : c = d := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective h)
  have hπ := Real.two_pi_pos
  have hlo : (-1 : ℝ) < n := by nlinarith
  have hhi : (n : ℝ) < 1 := by nlinarith
  have hn0 : n = 0 := by
    have : (-1 : ℤ) < n := by exact_mod_cast hlo
    have : n < (1 : ℤ) := by exact_mod_cast hhi
    omega
  simpa [hn0] using hn

/-- A point of the rim between the ends of a chord is not on its positive side. -/
theorem chordMap_exp_nonpos {a b c : ℝ} (hb : b ≤ a + 2 * π) (hac : a ≤ c) (hcb : c ≤ b) :
    chordMap (Circle.exp a) (Circle.exp b) (Circle.exp c) ≤ 0 := by
  rw [chordMap_exp]
  refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num) ?_) ?_) ?_
  · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  · exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

/-- A point of the rim past both ends of a chord is not on its negative side. -/
theorem chordMap_exp_nonneg {a b c : ℝ} (hab : a ≤ b) (hb : b ≤ a + 2 * π)
    (hc : (b ≤ c ∧ c ≤ a + 2 * π) ∨ (b - 2 * π ≤ c ∧ c ≤ a)) :
    0 ≤ chordMap (Circle.exp a) (Circle.exp b) (Circle.exp c) := by
  rw [chordMap_exp]
  have h1 : 0 ≤ 4 * Real.sin ((b - a) / 2) :=
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [mul_assoc]
  rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact mul_nonneg h1 (mul_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
  · exact mul_nonneg h1 (mul_nonneg_of_nonpos_of_nonpos
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))

/-- A point of the rim strictly past both ends of a chord is on its positive side. -/
theorem chordMap_exp_pos {a b c : ℝ} (hab : a < b) (hbc : b < c) (hc : c < a + 2 * π) :
    0 < chordMap (Circle.exp a) (Circle.exp b) (Circle.exp c) := by
  rw [chordMap_exp]
  exact mul_pos (mul_pos (mul_pos (by norm_num)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- A compact convex set with interior whose boundary is made of four arcs, each parametrised by
the unit interval, is the image of the unit square, the arcs being its four sides. -/
theorem exists_homeomorph_square_of_convex {K : Set ℂ} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) {b l r t : ℝ → ℂ} (hb : ContinuousOn b (Icc 0 1))
    (hl : ContinuousOn l (Icc 0 1)) (hr : ContinuousOn r (Icc 0 1)) (ht : ContinuousOn t (Icc 0 1))
    (hbi : InjOn b (Icc 0 1)) (hli : InjOn l (Icc 0 1)) (hri : InjOn r (Icc 0 1))
    (hti : InjOn t (Icc 0 1)) (h00 : b 0 = l 0) (h10 : b 1 = r 0) (h01 : t 0 = l 1)
    (h11 : t 1 = r 1) (hbt : Disjoint (b '' Icc 0 1) (t '' Icc 0 1))
    (hlr : Disjoint (l '' Icc 0 1) (r '' Icc 0 1))
    (hbl : b '' Icc 0 1 ∩ l '' Icc 0 1 = {b 0}) (hbr : b '' Icc 0 1 ∩ r '' Icc 0 1 = {b 1})
    (htl : t '' Icc 0 1 ∩ l '' Icc 0 1 = {t 0}) (htr : t '' Icc 0 1 ∩ r '' Icc 0 1 = {t 1})
    (hfr : frontier K = b '' Icc 0 1 ∪ l '' Icc 0 1 ∪ r '' Icc 0 1 ∪ t '' Icc 0 1) :
    ∃ G : ℂ ≃ₜ ℂ, G '' Jordan.unitSquare = K ∧
      (∀ s ∈ Icc (0 : ℝ) 1, G ⟨s, 0⟩ = b s) ∧ (∀ u ∈ Icc (0 : ℝ) 1, G ⟨0, u⟩ = l u) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G ⟨1, u⟩ = r u) ∧ (∀ s ∈ Icc (0 : ℝ) 1, G ⟨s, 1⟩ = t s) := by
  obtain ⟨G, hG⟩ := Jordan.exists_homeomorph_plane Jordan.isJordanCurve_frontier_unitSquare
    (Jordan.isJordanCurve_frontier_of_convex hK hKc hKi)
    (Jordan.continuousOn_squareGlue hb hl hr ht h00 h10 h01 h11)
    (Jordan.injOn_squareGlue hbi hli hri hti h00 h10 h01 h11 hbt hlr hbl hbr htl htr)
    (by rw [hfr, Jordan.image_squareGlue h00 h10 h01 h11])
  have himg : G '' frontier Jordan.unitSquare = frontier K := by
    rw [hG.image_eq, hfr, Jordan.image_squareGlue h00 h10 h01 h11]
  have hmem : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      (y = 0 ∨ x = 0 ∨ x = 1 ∨ y = 1) → (⟨x, y⟩ : ℂ) ∈ frontier Jordan.unitSquare := by
    intro x y hx hy h
    rw [Jordan.frontier_unitSquare]
    exact ⟨⟨hx.1, hx.2, hy.1, hy.2⟩, h⟩
  refine ⟨G, ?_, fun s hs => ?_, fun u hu => ?_, fun u hu => ?_, fun s hs => ?_⟩
  · rw [← Jordan.cell_frontier_of_convex hK hKc hKi, ← himg, Jordan.cell_image, Jordan.cell,
      Jordan.inside_union_frontier_unitSquare]
  · rw [hG (hmem s 0 hs (left_mem_Icc.2 zero_le_one) (Or.inl rfl)), Jordan.squareGlue_bottom]
  · rw [hG (hmem 0 u (left_mem_Icc.2 zero_le_one) hu (Or.inr (Or.inl rfl))),
      Jordan.squareGlue_left h00]
  · rw [hG (hmem 1 u (right_mem_Icc.2 zero_le_one) hu (Or.inr (Or.inr (Or.inl rfl)))),
      Jordan.squareGlue_right h10]
  · rw [hG (hmem s 1 hs (right_mem_Icc.2 zero_le_one) (Or.inr (Or.inr (Or.inr rfl)))),
      Jordan.squareGlue_top h01 h11]

variable {ι : Type*} [Finite ι] {p q : ι → ℂ} {x : ℂ}

omit [Finite ι] in
/-- A point of the disc where a chord vanishes is on the chord. -/
theorem exists_lineMap_eq {p q z : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (hz : ‖z‖ ≤ 1)
    (h : chordMap p q z = 0) : ∃ u ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p q u = z := by
  have := (setOf_chordMap_eq_zero hp hq hpq).subset ⟨mem_closedBall_zero_iff.2 hz, h⟩
  rwa [segment_eq_image_lineMap] at this

omit [Finite ι] in
/-- The interior of a chord lies inside the disc. -/
theorem norm_lineMap_lt {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : ‖AffineMap.lineMap p q u‖ < 1 := by
  rw [AffineMap.lineMap_apply_module]
  exact norm_combo_lt_of_ne hp.le hq.le hpq (sub_pos.2 hu.2) hu.1 (by ring)

omit [Finite ι] in
/-- Reversing some of the chords does not change the cell. -/
theorem chordCell_congr {p' q' : ι → ℂ}
    (h : ∀ j, p' j = p j ∧ q' j = q j ∨ p' j = q j ∧ q' j = p j) :
    chordCell p' q' x = chordCell p q x := by
  ext z
  simp only [chordCell, mem_inter_iff, mem_ofPred_eq]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  rcases h j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  rw [chordMap_swap (p j) (q j) x, chordMap_swap (p j) (q j) z, neg_mul_neg]

omit [Finite ι] in
/-- The cell does not depend on the direction of the chords. -/
theorem chordCell_swap (p q : ι → ℂ) (x : ℂ) : chordCell q p x = chordCell p q x :=
  chordCell_congr fun _ => Or.inr ⟨rfl, rfl⟩

omit [Finite ι] in
/-- The arc over an interval shorter than a turn is embedded. -/
theorem injOn_exp_lineMap {a b : ℝ} (hab : a ≠ b) (h : a - b < 2 * π) (h' : b - a < 2 * π) :
    InjOn (fun s : ℝ => (Circle.exp (AffineMap.lineMap a b s) : ℂ)) (Icc 0 1) := by
  intro s hs t ht he
  refine AffineMap.lineMap_injective ℝ hab (eq_of_coe_exp_eq he ?_ ?_) <;>
    (simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
     rcases hab.lt_or_gt with hl | hl <;> nlinarith [hs.1, hs.2, ht.1, ht.2])

omit [Finite ι] in
/-- A number between two others is between their ends. -/
theorem lineMap_mem_Icc {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap a b s ∈ Icc a b :=
  (convex_Icc a b).lineMap_mem (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hs

/-- The side of a cell beyond the chords with `x` on their negative side: the one chord of this
kind on the cell, or the gap from the end of the second arc to the start of the first. -/
theorem exists_stripSide (hp : ∀ j, ‖p j‖ = 1) (hq : ∀ j, ‖q j‖ = 1)
    (hpq : ∀ j, p j ≠ q j)
    (hd : Pairwise fun i j => Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)))
    (hx : ‖x‖ < 1) (hx0 : ∀ j, chordMap (p j) (q j) x ≠ 0) {A0 A1 B0 B1 : ℝ} (h0 : A0 < A1)
    (h1 : A1 < B0) (h2 : B0 < B1) (h3 : B1 < A0 + 2 * π)
    (hend : ∀ j, (∃ w ∈ chordCell p q x, chordMap (p j) (q j) w = 0) →
      ∃ a ∈ Ioo A0 A1, ∃ b ∈ Ioo B0 B1, p j = Circle.exp a ∧ q j = Circle.exp b) :
    ∃ (a b : ℝ) (l : ℝ → ℂ), (A0 ≤ a ∧ a < A1 ∧ B0 < b ∧ b ≤ B1) ∧
      Continuous l ∧ InjOn l (Icc 0 1) ∧ l 0 = Circle.exp a ∧ l 1 = Circle.exp b ∧
      (∀ u ∈ Icc (0 : ℝ) 1, l u ∈ chordCell p q x ∧
        (‖l u‖ = 1 ∨ ∃ j, chordMap (p j) (q j) (l u) = 0)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ‖l u‖ = 1 → ∃ c ∈ Icc b (a + 2 * π), l u = Circle.exp c) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Icc A0 A1 ∪ Icc B0 B1, l u ≠ Circle.exp c) ∧
      (∀ c ∈ Ioo b (a + 2 * π), (Circle.exp c : ℂ) ∈ chordCell p q x →
        (Circle.exp c : ℂ) ∈ l '' Icc 0 1) ∧
      (∀ j, (∃ w ∈ chordCell p q x, chordMap (p j) (q j) w = 0) → chordMap (p j) (q j) x < 0 →
        (∀ c ∈ Icc a b, chordMap (p j) (q j) (Circle.exp c) ≤ 0) ∧
          ∀ u, l u = AffineMap.lineMap (p j) (q j) u) ∧
      ((∃ j, chordMap (p j) (q j) x < 0 ∧ (∀ u, l u = AffineMap.lineMap (p j) (q j) u) ∧
          (∀ c ∈ Ioo b (a + 2 * π), (Circle.exp c : ℂ) ∉ chordCell p q x) ∧
          p j = Circle.exp a ∧ q j = Circle.exp b ∧ a ∈ Ioo A0 A1 ∧ b ∈ Ioo B0 B1) ∨
        (a = A0 ∧ b = B1 ∧
          ∀ u, l u = Circle.exp (AffineMap.lineMap A0 (B1 - 2 * π) u))) := by
  by_cases h : ∃ j, (∃ w ∈ chordCell p q x, chordMap (p j) (q j) w = 0) ∧
      chordMap (p j) (q j) x < 0
  · obtain ⟨j, hj, hjx⟩ := h
    obtain ⟨a, ha, b, hb, hpj, hqj⟩ := hend j hj
    have hK : ∀ k, (∃ w ∈ chordCell p q x, chordMap (p k) (q k) w = 0) →
        ∀ u ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (p k) (q k) u ∈ chordCell p q x := by
      rintro k ⟨w, hw, hw0⟩ u hu
      refine mem_chordCell_of_chord hx0 hp hq hpq hd hw
        ((setOf_chordMap_eq_zero (hp k) (hq k) (hpq k)).subset ⟨hw.1, hw0⟩) ?_
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ hu
    have hout : ∀ c ∈ Ioo b (a + 2 * π), (Circle.exp c : ℂ) ∉ chordCell p q x := by
      intro c hc hcK
      have h5 := hcK.2 j
      rw [hpj, hqj] at h5 hjx
      nlinarith [chordMap_exp_pos (a := a) (b := b) (c := c) (by linarith [ha.2, hb.1]) hc.1 hc.2]
    refine ⟨a, b, AffineMap.lineMap (p j) (q j), ⟨ha.1.le, ha.2, hb.1, hb.2.le⟩,
      AffineMap.lineMap_continuous, (AffineMap.lineMap_injective ℝ (hpq j)).injOn,
      by simp [hpj], by simp [hqj], fun u hu => ⟨hK j hj u hu, Or.inr ⟨j, ?_⟩⟩,
      fun u hu hu1 => ?_, fun u hu c hc he => (norm_lineMap_lt (hp j) (hq j) (hpq j) hu).ne
        (by rw [he, Circle.norm_coe]), fun c hc hcK => absurd hcK (hout c hc),
      fun k hk hkx => ?_, Or.inl ⟨j, hjx, fun u => rfl, hout, hpj, hqj, ha, hb⟩⟩
    · have hmem : AffineMap.lineMap (p j) (q j) u ∈ segment ℝ (p j) (q j) := by
        rw [segment_eq_image_lineMap]
        exact mem_image_of_mem _ hu
      exact ((setOf_chordMap_eq_zero (hp j) (hq j) (hpq j)).symm.subset hmem).2
    · rcases hu.1.eq_or_lt with rfl | hu0
      · exact ⟨a + 2 * π, ⟨by linarith [hb.2, ha.1], le_rfl⟩, by simp [hpj]⟩
      rcases hu.2.eq_or_lt with rfl | hu'
      · exact ⟨b, ⟨le_rfl, by linarith [hb.2, ha.1]⟩, by simp [hqj]⟩
      exact absurd hu1 (norm_lineMap_lt (hp j) (hq j) (hpq j) ⟨hu0, hu'⟩).ne
    · obtain ⟨a', ha', b', hb', hpk, hqk⟩ := hend k hk
      have e1 := (hK k hk 0 (left_mem_Icc.2 zero_le_one)).2 j
      have e2 := (hK j hj 0 (left_mem_Icc.2 zero_le_one)).2 k
      rw [AffineMap.lineMap_apply_zero] at e1 e2
      rw [hpj, hqj, hpk] at e1
      rw [hpk, hqk, hpj] at e2
      have hle : ∀ {a b a' : ℝ} {v : ℝ}, a ∈ Ioo A0 A1 → b ∈ Ioo B0 B1 → a' ∈ Ioo A0 A1 →
          v < 0 → 0 ≤ v * chordMap (Circle.exp a) (Circle.exp b) (Circle.exp a') → a ≤ a' := by
        intro a b a' v ha hb ha' hv he
        by_contra! h
        rw [← Circle.exp_add_two_pi a'] at he
        nlinarith [chordMap_exp_pos (a := a) (b := b) (c := a' + 2 * π) (by linarith [ha.2, hb.1])
          (by linarith [hb.2, ha'.1]) (by linarith)]
      have hjk : j = k := by
        by_contra hne
        refine disjoint_left.1 (hd hne) (left_mem_segment ℝ (p j) (q j)) ?_
        rw [hpj, le_antisymm (hle ha hb ha' (by rwa [hpj, hqj] at hjx) e1)
          (hle ha' hb' ha (by rwa [hpk, hqk] at hkx) e2), ← hpk]
        exact left_mem_segment ℝ _ _
      subst hjk
      exact ⟨fun c hc => by
        rw [hpj, hqj]
        exact chordMap_exp_nonpos (by linarith [hb.2, ha.1]) hc.1 hc.2, fun u => rfl⟩
  · have hl : ∀ u ∈ Icc (0 : ℝ) 1, B1 ≤ AffineMap.lineMap A0 (B1 - 2 * π) u + 2 * π ∧
        AffineMap.lineMap A0 (B1 - 2 * π) u ≤ A0 := by
      intro u hu
      rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
      constructor <;> nlinarith [hu.1, hu.2]
    refine ⟨A0, B1, fun u => Circle.exp (AffineMap.lineMap A0 (B1 - 2 * π) u),
      ⟨le_rfl, h0, h2, le_rfl⟩, by fun_prop,
      injOn_exp_lineMap (by linarith) (by linarith) (by linarith), by simp, by simp,
      fun u hu => ⟨?_, Or.inl (Circle.norm_coe _)⟩, fun u hu _ =>
        ⟨_, ⟨(hl u hu).1, by linarith [(hl u hu).2]⟩, by rw [Circle.exp_add_two_pi]⟩,
      fun u hu c hc he => ?_, fun c hc _ => ⟨(c - 2 * π - A0) / (B1 - 2 * π - A0), ⟨?_, ?_⟩, ?_⟩,
      fun k hk hkx => absurd ⟨k, hk, hkx⟩ h, Or.inr ⟨rfl, rfl, fun u => rfl⟩⟩
    · refine chordCell_eq_of_bordering hx.le hx0 (Circle.norm_coe _).le fun k hk => ?_
      obtain ⟨a, ha, b, hb, hpk, hqk⟩ := hend k hk
      refine mul_nonneg ((hx0 k).lt_or_gt.resolve_left fun hh => h ⟨k, hk, hh⟩).le ?_
      rw [hpk, hqk]
      exact chordMap_exp_nonneg (by linarith [ha.2, hb.1]) (by linarith [ha.1, hb.2])
        (Or.inr ⟨by linarith [(hl u hu).1, hb.2], by linarith [(hl u hu).2, ha.1]⟩)
    · have hu' : B1 - 2 * π < AffineMap.lineMap A0 (B1 - 2 * π) u ∧
          AffineMap.lineMap A0 (B1 - 2 * π) u < A0 := by
        rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
        constructor <;> nlinarith [hu.1, hu.2]
      dsimp only at he
      rw [← Circle.exp_add_two_pi (AffineMap.lineMap A0 (B1 - 2 * π) u)] at he
      rcases hc with hc | hc <;>
      · have := eq_of_coe_exp_eq he (by linarith [hc.1, hc.2]) (by linarith [hc.1, hc.2])
        linarith [hc.1, hc.2]
    · exact div_nonneg_of_nonpos (by linarith [hc.2]) (by linarith)
    · exact (div_le_one_of_neg (by linarith)).2 (by linarith [hc.1])
    · dsimp only
      rw [AffineMap.lineMap_apply_module', smul_eq_mul, div_mul_cancel₀ _ (by linarith),
        sub_add_cancel, Circle.exp_sub_two_pi]

/-- The boundary of a strip is made of its sides and the two arcs between them. -/
theorem frontier_chordCell_strip (hp : ∀ j, ‖p j‖ = 1) (hq : ∀ j, ‖q j‖ = 1)
    (hpq : ∀ j, p j ≠ q j) (hx : ‖x‖ < 1) (hx0 : ∀ j, chordMap (p j) (q j) x ≠ 0)
    {a0 a1 b0 b1 : ℝ} (oa : a0 < a1) (oab : a1 < b0) (ob : b0 < b1) {l r : ℝ → ℂ}
    (hlK : ∀ u ∈ Icc (0 : ℝ) 1, l u ∈ chordCell p q x ∧
      (‖l u‖ = 1 ∨ ∃ j, chordMap (p j) (q j) (l u) = 0))
    (hrK : ∀ u ∈ Icc (0 : ℝ) 1, r u ∈ chordCell p q x ∧
      (‖r u‖ = 1 ∨ ∃ j, chordMap (p j) (q j) (r u) = 0))
    (hlgap : ∀ c ∈ Ioo b1 (a0 + 2 * π), (Circle.exp c : ℂ) ∈ chordCell p q x →
      (Circle.exp c : ℂ) ∈ l '' Icc 0 1)
    (hrgap : ∀ c ∈ Ioo a1 b0, (Circle.exp c : ℂ) ∈ chordCell p q x →
      (Circle.exp c : ℂ) ∈ r '' Icc 0 1)
    (hln : ∀ j, (∃ w ∈ chordCell p q x, chordMap (p j) (q j) w = 0) →
      chordMap (p j) (q j) x < 0 → (∀ c ∈ Icc a0 b1, chordMap (p j) (q j) (Circle.exp c) ≤ 0) ∧
        ∀ u, l u = AffineMap.lineMap (p j) (q j) u)
    (hrn : ∀ j, (∃ w ∈ chordCell p q x, chordMap (p j) (q j) w = 0) →
      0 < chordMap (p j) (q j) x →
        (∀ c ∈ Icc b0 (a1 + 2 * π), 0 ≤ chordMap (p j) (q j) (Circle.exp c)) ∧
        ∀ u, r u = AffineMap.lineMap (p j) (q j) u)
    (hb : b1 < a0 + 2 * π) :
    frontier (chordCell p q x) =
      (fun s : ℝ => (Circle.exp (AffineMap.lineMap a0 a1 s) : ℂ)) '' Icc 0 1 ∪ l '' Icc 0 1 ∪
        r '' Icc 0 1 ∪ (fun s : ℝ => (Circle.exp (AffineMap.lineMap b1 b0 s) : ℂ)) '' Icc 0 1 := by
  have hmem : ∀ c, (c ∈ Icc a0 a1 ∨ c ∈ Icc b0 b1) →
      (Circle.exp c : ℂ) ∈ chordCell p q x := by
    intro c hc
    refine chordCell_eq_of_bordering hx.le hx0 (Circle.norm_coe _).le fun j hj => ?_
    rcases (hx0 j).lt_or_gt with h | h
    · refine mul_nonneg_of_nonpos_of_nonpos h.le ((hln j hj h).1 c ?_)
      rcases hc with hc | hc <;> exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · refine mul_nonneg h.le ?_
      rcases hc with hc | hc
      · rw [← Circle.exp_add_two_pi c]
        exact (hrn j hj h).1 _ ⟨by linarith [hc.1], by linarith [hc.2]⟩
      · exact (hrn j hj h).1 _ ⟨hc.1, by linarith [hc.2]⟩
  rw [(isCompact_chordCell p q x).isClosed.frontier_eq, interior_chordCell hpq hx0]
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hzK, hz⟩
    by_cases hn : ‖z‖ = 1
    · obtain ⟨c, hc, rfl⟩ : ∃ c ∈ Ico a0 (a0 + 2 * π), z = Circle.exp c := by
        obtain ⟨c, hc⟩ := Circle.exp_surjective ⟨z, mem_sphere_zero_iff_norm.2 hn⟩
        refine ⟨toIcoMod Real.two_pi_pos a0 c, toIcoMod_mem_Ico _ _ _, ?_⟩
        rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos a0 c, zsmul_eq_mul,
          Circle.periodic_exp.sub_int_mul_eq, hc]
      rcases le_or_gt c a1 with h | h
      · refine Or.inl (Or.inl (Or.inl ⟨(c - a0) / (a1 - a0), ⟨?_, ?_⟩, ?_⟩))
        · exact div_nonneg (by linarith [hc.1]) (by linarith)
        · exact (div_le_one (by linarith)).2 (by linarith)
        · dsimp only
          rw [AffineMap.lineMap_apply_module', smul_eq_mul, div_mul_cancel₀ _ (by linarith),
            sub_add_cancel]
      rcases lt_or_ge c b0 with h' | h'
      · exact Or.inl (Or.inr (hrgap c ⟨h, h'⟩ hzK))
      rcases le_or_gt c b1 with h'' | h''
      · refine Or.inr ⟨(c - b1) / (b0 - b1), ⟨?_, ?_⟩, ?_⟩
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
        · exact (div_le_one_of_neg (by linarith)).2 (by linarith)
        · dsimp only
          rw [AffineMap.lineMap_apply_module', smul_eq_mul, div_mul_cancel₀ _ (by linarith),
            sub_add_cancel]
      exact Or.inl (Or.inl (Or.inr (hlgap c ⟨h'', hc.2⟩ hzK)))
    · have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hzK.1
      obtain ⟨j, hj⟩ : ∃ j, chordMap (p j) (q j) z = 0 := by
        by_contra! h
        exact hz ⟨mem_ball_zero_iff.2 (hzn.lt_of_ne hn),
          fun j => (hzK.2 j).lt_of_ne (mul_ne_zero (hx0 j) (h j)).symm⟩
      obtain ⟨u, hu, hu'⟩ := exists_lineMap_eq (hp j) (hq j) (hpq j) hzn hj
      rcases (hx0 j).lt_or_gt with h | h
      · exact Or.inl (Or.inl (Or.inr ⟨u, hu, ((hln j ⟨z, hzK, hj⟩ h).2 u).trans hu'⟩))
      · exact Or.inl (Or.inr ⟨u, hu, ((hrn j ⟨z, hzK, hj⟩ h).2 u).trans hu'⟩)
  · have key : ∀ z ∈ chordCell p q x, (‖z‖ = 1 ∨ ∃ j, chordMap (p j) (q j) z = 0) →
        z ∈ chordCell p q x \
          (ball 0 1 ∩ {z | ∀ j, 0 < chordMap (p j) (q j) x * chordMap (p j) (q j) z}) := by
      refine fun z hz h => ⟨hz, fun hint => ?_⟩
      rcases h with h | ⟨j, hj⟩
      · exact (mem_ball_zero_iff.1 hint.1).ne h
      · simpa [hj] using hint.2 j
    rintro _ (((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact key _ (hmem _ (Or.inl (lineMap_mem_Icc oa.le hs))) (Or.inl (Circle.norm_coe _))
    · exact key _ (hlK s hs).1 (hlK s hs).2
    · exact key _ (hrK s hs).1 (hrK s hs).2
    · refine key _ (hmem _ (Or.inr ?_)) (Or.inl (Circle.norm_coe _))
      rw [← AffineMap.lineMap_apply_one_sub]
      exact lineMap_mem_Icc ob.le ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- A cell all whose chords run from the arc over `[A0, A1]` to the arc over `[B0, B1]` is a
strip.  The bottom and the top of the square go into the arcs, the middle avoids both, a chord
on the cell is a vertical side, no other point of a vertical in between lies on a chord, and
each vertical side is a chord or a gap between the arcs. -/
theorem exists_homeomorph_strip (hp : ∀ j, ‖p j‖ = 1) (hq : ∀ j, ‖q j‖ = 1)
    (hpq : ∀ j, p j ≠ q j)
    (hd : Pairwise fun i j => Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)))
    (hx : ‖x‖ < 1) (hx0 : ∀ j, chordMap (p j) (q j) x ≠ 0) {A0 A1 B0 B1 : ℝ} (h0 : A0 < A1)
    (h1 : A1 < B0) (h2 : B0 < B1) (h3 : B1 < A0 + 2 * π)
    (hend : ∀ j, (∃ w ∈ chordCell p q x, chordMap (p j) (q j) w = 0) →
      ∃ a ∈ Ioo A0 A1, ∃ b ∈ Ioo B0 B1, p j = Circle.exp a ∧ q j = Circle.exp b) :
    ∃ (G : ℂ ≃ₜ ℂ) (a0 a1 b0 b1 : ℝ), G '' Jordan.unitSquare = chordCell p q x ∧
      (A0 ≤ a0 ∧ a0 < a1 ∧ a1 ≤ A1) ∧ (B0 ≤ b0 ∧ b0 < b1 ∧ b1 ≤ B1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, G ⟨s, 0⟩ = Circle.exp (AffineMap.lineMap a0 a1 s) ∧
        G ⟨s, 1⟩ = Circle.exp (AffineMap.lineMap b1 b0 s)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Icc A0 A1 ∪ Icc B0 B1,
        G ⟨s, u⟩ ≠ Circle.exp c) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, chordMap (p j) (q j) (G ⟨s, u⟩) ≠ 0) ∧
      ((∃ j, ∀ u ∈ Icc (0 : ℝ) 1, G ⟨0, u⟩ = AffineMap.lineMap (p j) (q j) u) ∨
        ∀ u ∈ Icc (0 : ℝ) 1, G ⟨0, u⟩ = Circle.exp (AffineMap.lineMap A0 (B1 - 2 * π) u)) ∧
      ((∃ j, ∀ u ∈ Icc (0 : ℝ) 1, G ⟨1, u⟩ = AffineMap.lineMap (p j) (q j) u) ∨
        ∀ u ∈ Icc (0 : ℝ) 1, G ⟨1, u⟩ = Circle.exp (AffineMap.lineMap A1 B0 u)) ∧
      ∀ j, (∃ w ∈ chordCell p q x, chordMap (p j) (q j) w = 0) → ∃ s : ℝ, (s = 0 ∨ s = 1) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, G ⟨s, u⟩ = AffineMap.lineMap (p j) (q j) u := by
  obtain ⟨a0, b1, l, ⟨oA0, oa', ob', oB1⟩, hlc, hli, hl0, hl1, hlK, hlS, hlmid, hlgap, hln,
    hlform⟩ := exists_stripSide hp hq hpq hd hx hx0 h0 h1 h2 h3 hend
  obtain ⟨b0, a1', r', ⟨oB0, ob'', oa'', oA1⟩, hrc, hri, hr0, hr1, hrK, hrS, hrmid, hrgap, hrn,
    hrform⟩ := exists_stripSide (p := q) (q := p) hq hp (fun j => (hpq j).symm)
      (fun i j hij => by simpa only [segment_symm ℝ (q i), segment_symm ℝ (q j)] using hd hij)
      hx (fun j => by simpa [chordMap_swap (p j) (q j)] using hx0 j)
      (A0 := B0) (A1 := B1) (B0 := A0 + 2 * π) (B1 := A1 + 2 * π) h2 h3 (by linarith)
      (by linarith) (fun j hj => by
        obtain ⟨a, ha, b, hb, hpj, hqj⟩ := hend j (by
          simpa only [chordCell_swap, chordMap_swap (p j) (q j), neg_eq_zero] using hj)
        exact ⟨b, hb, a + 2 * π, ⟨by linarith [ha.1], by linarith [ha.2]⟩, hqj,
          by rw [hpj, Circle.exp_add_two_pi]⟩)
  simp only [chordCell_swap p q] at hrK hrgap hrn hrform
  obtain ⟨a1, rfl⟩ : ∃ a, a1' = a + 2 * π := ⟨a1' - 2 * π, by ring⟩
  have hrev : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → 1 - u ∈ Icc (0 : ℝ) 1 := fun hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  set r : ℝ → ℂ := fun u => r' (1 - u) with hrdef
  obtain ⟨oa, ob⟩ : a0 < a1 ∧ b0 < b1 := by
    rcases hlform with ⟨j, hjx, hlf, hlout, hpj, hqj, ha, hb⟩ | ⟨rfl, rfl, -⟩
    · rcases hrform with ⟨k, hkx, hrf, hrout, hqk, hpk, -, -⟩ | ⟨rfl, e, -⟩
      · have hjk : j ≠ k := by
          rintro rfl
          rw [chordMap_swap (p j) (q j)] at hkx
          linarith
        constructor
        · rcases lt_trichotomy a0 a1 with h | h | h
          · exact h
          · refine absurd (left_mem_segment ℝ (p j) (q j)) fun hm => ?_
            refine disjoint_left.1 (hd hjk) hm ?_
            rw [hpj, h, ← Circle.exp_add_two_pi a1, ← hpk]
            exact left_mem_segment ℝ _ _
          · refine absurd ?_ (hlout (a1 + 2 * π) ⟨by linarith, by linarith⟩)
            simpa [hr1] using (hrK 1 (right_mem_Icc.2 zero_le_one)).1
        · rcases lt_trichotomy b0 b1 with h | h | h
          · exact h
          · refine absurd (right_mem_segment ℝ (p j) (q j)) fun hm => ?_
            refine disjoint_left.1 (hd hjk) hm ?_
            rw [hqj, ← h, ← hqk]
            exact right_mem_segment ℝ _ _
          · refine absurd ?_ (hlout b0 ⟨h, by linarith⟩)
            simpa [hr0] using (hrK 0 (left_mem_Icc.2 zero_le_one)).1
      · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hrS' : ∀ u ∈ Icc (0 : ℝ) 1, ‖r u‖ = 1 → ∃ c ∈ Icc a1 b0, r u = Circle.exp c := by
    intro u hu hn
    obtain ⟨c, hc, hc'⟩ := hrS (1 - u) (hrev hu) hn
    exact ⟨c - 2 * π, ⟨by linarith [hc.1], by linarith [hc.2]⟩,
      by simp only [hrdef, hc', Circle.exp_sub_two_pi]⟩
  have hrn' : ∀ j, (∃ w ∈ chordCell p q x, chordMap (p j) (q j) w = 0) →
      0 < chordMap (p j) (q j) x →
        (∀ c ∈ Icc b0 (a1 + 2 * π), 0 ≤ chordMap (p j) (q j) (Circle.exp c)) ∧
        ∀ u, r u = AffineMap.lineMap (p j) (q j) u := by
    intro j hj hjx
    obtain ⟨h, h'⟩ := hrn j (by simpa only [chordMap_swap (p j) (q j), neg_eq_zero] using hj)
      (by rw [chordMap_swap]; linarith)
    refine ⟨fun c hc => ?_, fun u => ?_⟩
    · have := h c hc
      rw [chordMap_swap] at this
      linarith
    · rw [hrdef]
      simp only [h', AffineMap.lineMap_apply_one_sub]
  have hrK' : ∀ u ∈ Icc (0 : ℝ) 1, r u ∈ chordCell p q x ∧
      (‖r u‖ = 1 ∨ ∃ j, chordMap (p j) (q j) (r u) = 0) := fun u hu => by
    simpa only [chordMap_swap (p _) (q _), neg_eq_zero] using hrK (1 - u) (hrev hu)
  have hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, l u ≠ r v := by
    intro u hu v hv he
    by_cases hn : ‖l u‖ = 1
    · obtain ⟨c, hc, hc'⟩ := hlS u hu hn
      obtain ⟨d, hd', hd''⟩ := hrS' v hv (he ▸ hn)
      have := eq_of_coe_exp_eq (hc'.symm.trans (he.trans hd'')) (by linarith [hc.2, hd'.1])
        (by linarith [hc.1, hd'.2])
      linarith [hc.1, hd'.2]
    · rcases hlform with ⟨j, hjx, hlf, -⟩ | ⟨-, -, hlf⟩
      · rcases hrform with ⟨k, hkx, hrf, -⟩ | ⟨-, -, hrf⟩
        · have hjk : j ≠ k := by
            rintro rfl
            rw [chordMap_swap (p j) (q j)] at hkx
            linarith
          refine disjoint_left.1 (hd hjk) (?_ : l u ∈ _) (?_ : l u ∈ _)
          · rw [segment_eq_image_lineMap, hlf]; exact mem_image_of_mem _ hu
          · rw [segment_symm, segment_eq_image_lineMap, he, hrdef]
            simp only [hrf]
            exact mem_image_of_mem _ (hrev hv)
        · exact hn (by rw [he, hrdef]; simp only [hrf, Circle.norm_coe])
      · exact hn (by rw [hlf, Circle.norm_coe])
  have hz0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hz1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have er0 : r 0 = Circle.exp a1 := by simp [hrdef, hr1]
  have er1 : r 1 = Circle.exp b0 := by simp [hrdef, hr0]
  have htop : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → AffineMap.lineMap b1 b0 s ∈ Icc b0 b1 := fun hs => by
    rw [← AffineMap.lineMap_apply_one_sub]
    exact lineMap_mem_Icc ob.le (hrev hs)
  have hrgap' : ∀ c ∈ Ioo a1 b0, (Circle.exp c : ℂ) ∈ chordCell p q x →
      (Circle.exp c : ℂ) ∈ r '' Icc 0 1 := by
    intro c hc hcK
    obtain ⟨u, hu, he⟩ := hrgap (c + 2 * π) ⟨by linarith [hc.1], by linarith [hc.2]⟩
      (by rwa [Circle.exp_add_two_pi])
    exact ⟨1 - u, hrev hu, by simpa [hrdef, Circle.exp_add_two_pi] using he⟩
  obtain ⟨G, hG, hGb, hGl, hGr, hGt⟩ := exists_homeomorph_square_of_convex
    (convex_chordCell p q x) (isCompact_chordCell p q x)
    ⟨x, by rw [interior_chordCell hpq hx0]
           exact ⟨mem_ball_zero_iff.2 hx, fun j => mul_self_pos.2 (hx0 j)⟩⟩
    (b := fun s : ℝ => (Circle.exp (AffineMap.lineMap a0 a1 s) : ℂ)) (l := l) (r := r)
    (t := fun s : ℝ => (Circle.exp (AffineMap.lineMap b1 b0 s) : ℂ))
    (by fun_prop) hlc.continuousOn (hrc.comp (by fun_prop)).continuousOn (by fun_prop)
    (injOn_exp_lineMap oa.ne (by linarith) (by linarith)) hli
    (fun u hu v hv he => by linarith [hri (hrev hu) (hrev hv) he])
    (injOn_exp_lineMap ob.ne' (by linarith) (by linarith))
    (by simp [hl0]) (by simp [er0]) (by simp [hl1]) (by simp [er1])
    (by
      rw [disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
      have hc := lineMap_mem_Icc oa.le hs
      have := eq_of_coe_exp_eq he (by linarith [hc.1, (htop ht).2]) (by linarith [hc.2, (htop ht).1])
      linarith [hc.2, (htop ht).1])
    (by
      rw [disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
      exact hoff u hu v hv he.symm)
    (by
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨mem_image_of_mem _ hz0, 0, hz0, by simp [hl0]⟩)
      rintro _ ⟨⟨s, hs, rfl⟩, u, hu, he⟩
      obtain ⟨d, hd', hd''⟩ := hlS u hu (by rw [he]; exact Circle.norm_coe _)
      have hc := lineMap_mem_Icc oa.le hs
      dsimp only at he
      rw [hd'', ← Circle.exp_add_two_pi (AffineMap.lineMap a0 a1 s)] at he
      have := eq_of_coe_exp_eq he (by linarith [hd'.2, hc.1]) (by linarith [hd'.1, hc.2])
      simp [show AffineMap.lineMap a0 a1 s = a0 by linarith [hd'.2, hc.1]])
    (by
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨mem_image_of_mem _ hz1, 0, hz0, by simp [er0]⟩)
      rintro _ ⟨⟨s, hs, rfl⟩, u, hu, he⟩
      obtain ⟨d, hd', hd''⟩ := hrS' u hu (by rw [he]; exact Circle.norm_coe _)
      have hc := lineMap_mem_Icc oa.le hs
      dsimp only at he
      rw [hd''] at he
      have := eq_of_coe_exp_eq he (by linarith [hd'.2, hc.1]) (by linarith [hd'.1, hc.2])
      simp [show AffineMap.lineMap a0 a1 s = a1 by linarith [hd'.1, hc.2]])
    (by
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨mem_image_of_mem _ hz0, 1, hz1, by simp [hl1]⟩)
      rintro _ ⟨⟨s, hs, rfl⟩, u, hu, he⟩
      obtain ⟨d, hd', hd''⟩ := hlS u hu (by rw [he]; exact Circle.norm_coe _)
      have hc := htop hs
      dsimp only at he
      rw [hd''] at he
      have := eq_of_coe_exp_eq he (by linarith [hd'.2, hc.1]) (by linarith [hd'.1, hc.2])
      simp [show AffineMap.lineMap b1 b0 s = b1 by linarith [hd'.1, hc.2]])
    (by
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨mem_image_of_mem _ hz1, 1, hz1, by simp [er1]⟩)
      rintro _ ⟨⟨s, hs, rfl⟩, u, hu, he⟩
      obtain ⟨d, hd', hd''⟩ := hrS' u hu (by rw [he]; exact Circle.norm_coe _)
      have hc := htop hs
      dsimp only at he
      rw [hd''] at he
      have := eq_of_coe_exp_eq he (by linarith [hd'.2, hc.1]) (by linarith [hd'.1, hc.2])
      simp [show AffineMap.lineMap b1 b0 s = b0 by linarith [hd'.2, hc.1]])
    (frontier_chordCell_strip hp hq hpq hx hx0 oa (by linarith) ob hlK hrK' hlgap hrgap' hln hrn'
      (by linarith))
  refine ⟨G, a0, a1, b0, b1, hG, ⟨oA0, oa, by linarith⟩, ⟨oB0, ob, oB1⟩,
    fun s hs => ⟨hGb s hs, hGt s hs⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs u hu c hc
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [hGl u (Ioo_subset_Icc_self hu)]
      exact hlmid u hu c hc
    rcases hs.2.eq_or_lt with rfl | hs1
    · rw [hGr u (Ioo_subset_Icc_self hu)]
      rcases hc with hc | hc
      · rw [← Circle.exp_add_two_pi c]
        exact hrmid (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ _
          (Or.inr ⟨by linarith [hc.1], by linarith [hc.2]⟩)
      · exact hrmid (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ (Or.inl hc)
    have hint : G ⟨s, u⟩ ∈ interior (chordCell p q x) := by
      rw [← hG, ← G.image_interior]
      refine mem_image_of_mem _ ?_
      rw [Jordan.interior_unitSquare]
      exact ⟨hs0, hs1, hu.1, hu.2⟩
    rw [interior_chordCell hpq hx0] at hint
    exact fun he => (mem_ball_zero_iff.1 hint.1).ne (by rw [he, Circle.norm_coe])
  · intro s hs u hu j hj
    have hzK : G ⟨s, u⟩ ∈ chordCell p q x :=
      hG ▸ mem_image_of_mem _ ⟨hs.1.le, hs.2.le, hu.1, hu.2⟩
    obtain ⟨v, hv, hv'⟩ := exists_lineMap_eq (hp j) (hq j) (hpq j)
      (mem_closedBall_zero_iff.1 hzK.1) hj
    rcases (hx0 j).lt_or_gt with h | h
    · rw [← (hln j ⟨_, hzK, hj⟩ h).2 v, ← hGl v hv] at hv'
      exact hs.1.ne (congrArg Complex.re (G.injective hv'))
    · rw [← (hrn' j ⟨_, hzK, hj⟩ h).2 v, ← hGr v hv] at hv'
      exact hs.2.ne' (congrArg Complex.re (G.injective hv'))
  · rcases hlform with ⟨j, -, hlf, -⟩ | ⟨-, -, hlf⟩
    · exact Or.inl ⟨j, fun u hu => (hGl u hu).trans (hlf u)⟩
    · exact Or.inr fun u hu => (hGl u hu).trans (hlf u)
  · rcases hrform with ⟨j, -, hrf, -⟩ | ⟨-, -, hrf⟩
    · exact Or.inl ⟨j, fun u hu => by
        rw [hGr u hu, hrdef]; simp only [hrf, AffineMap.lineMap_apply_one_sub]⟩
    · exact Or.inr fun u hu => by
        rw [hGr u hu, hrdef]
        simp only [hrf, AffineMap.lineMap_apply_one_sub, add_sub_cancel_right]
  · intro j hj
    rcases (hx0 j).lt_or_gt with h | h
    · exact ⟨0, Or.inl rfl, fun u hu => (hGl u hu).trans ((hln j hj h).2 u)⟩
    · exact ⟨1, Or.inr rfl, fun u hu => (hGr u hu).trans ((hrn' j hj h).2 u)⟩

end SkeinStructure.Guts

end
