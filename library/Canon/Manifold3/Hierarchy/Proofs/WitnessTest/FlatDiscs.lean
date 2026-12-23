/-
The tests of sides and of connected discs decide these properties of the flat discs.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers
import Canon.Manifold3.Hierarchy.Proofs.First.EdgeSides
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.Numbers

/-!
# Flat discs on the numbers

Two flat discs that cross an edge meet there when they divide it in the same ratio.  If two flat
discs have a point in common, the segment in the first from this point to one of its crossings
with an edge stays in finitely many flat discs of the second tetrahedron, so in one, and they meet
on that edge as well.  Hence the colourings that agree on edges decide whether the flat discs have
sides there and whether they form a connected set.

## Main results

* `NormalSurfaces.Haken.Hierarchy.hasEdgeSides_iff`: sides are decided by the test.
* `NormalSurfaces.Haken.Hierarchy.isConnectedFlat_iff`: connectedness is decided by the test.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

variable {m N : ℕ} {x : Fin m × Fin 10 → ℕ} {V : Fin m → Fin 4 → Fin N}

/-- The discs of numbers. -/
private abbrev Disc (x : Fin m × Fin 10 → ℕ) : Type :=
  {p : Fin m × Fin 7 × ℕ // p.2.2 < x (p.1, p.2.1.castLE (by norm_num))}

/-- There are finitely many discs. -/
private theorem finite_disc (x : Fin m × Fin 10 → ℕ) : Finite (Disc x) := by
  refine Finite.of_injective (β := Σ q : Fin m × Fin 7, Fin (x (q.1, q.2.castLE (by norm_num))))
    (fun p => ⟨(p.1.1, p.1.2.1), ⟨p.1.2.2, p.2⟩⟩) ?_
  rintro ⟨⟨t, k, j⟩, hj⟩ ⟨⟨t', k', j'⟩, hj'⟩ h
  simp only [Sigma.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  simp [Fin.ext_iff] at h
  simp [h]

/-- The weight of the level of a disc at a corner. -/
private noncomputable abbrev weight (p : Disc x) (b : Fin 4) : ℝ :=
  discWeight x p.1.1 p.1.2.1 b

/-- The points of a disc, on the corners of its tetrahedron. -/
private def piece (p : Disc x) : Set (Fin 4 → ℝ) :=
  {y | y ∈ stdSimplex ℝ (Fin 4) ∧ ∑ b, y b * weight p b = p.1.2.2 + 1}

private theorem mem_piece {p : Disc x} {y : stdSimplex ℝ (Fin 4)} :
    (y : Fin 4 → ℝ) ∈ piece p ↔ y ∈ flatPiece x p.1.1 p.1.2.1 p.1.2.2 := by
  rw [mem_flatPiece_iff, discLevel_eq_sum]
  exact ⟨And.right, fun h => ⟨y.2, h⟩⟩

/-- A disc crosses an edge when one end is cut off. -/
private def Crosses (p : Disc x) (b c : Fin 4) : Prop :=
  ¬(b ∈ separatedCorners p.1.2.1 ↔ c ∈ separatedCorners p.1.2.1)

/-- The share of the first end in the crossing. -/
private noncomputable def share (p : Disc x) (b c : Fin 4) : ℝ :=
  |weight p c - (p.1.2.2 + 1)| / |weight p c - weight p b|

private theorem weight_lt (hx : IsDiscNumbers x) (p : Disc x) {b : Fin 4}
    (hb : b ∈ separatedCorners p.1.2.1) : weight p b < p.1.2.2 + 1 :=
  sub_neg.1 ((discWeight_sub_neg_iff hx p.2 b).1 hb)

private theorem lt_weight (hx : IsDiscNumbers x) (p : Disc x) {b : Fin 4}
    (hb : b ∉ separatedCorners p.1.2.1) : (p.1.2.2 : ℝ) + 1 < weight p b :=
  sub_pos.1 ((discWeight_sub_neg_iff hx p.2 b).2 hb)

/-- A point of a disc has a corner on each side. -/
private theorem exists_crosses (hx : IsDiscNumbers x) {p : Disc x} {y : Fin 4 → ℝ}
    (hy : y ∈ piece p) : ∃ b c, y b ≠ 0 ∧ y c ≠ 0 ∧ Crosses p b c := by
  by_contra h
  push Not at h
  have hsum : ∑ b, y b * (weight p b - (p.1.2.2 + 1)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hy.2, ← Finset.sum_mul, hy.1.2, one_mul, sub_self]
  obtain ⟨b, -, hb⟩ : ∃ b ∈ Finset.univ, y b ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hy.1.2]; exact one_ne_zero)
  have hiff : ∀ c, y c ≠ 0 → (b ∈ separatedCorners p.1.2.1 ↔ c ∈ separatedCorners p.1.2.1) :=
    fun c hc => not_not.1 (h b c hb hc)
  have hpos : 0 < y b := (hy.1.1 b).lt_of_ne' hb
  by_cases hsep : b ∈ separatedCorners p.1.2.1
  · refine (Finset.sum_neg' (fun c _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩).ne hsum
    · rcases eq_or_ne (y c) 0 with h0 | h0
      · simp [h0]
      · exact mul_nonpos_of_nonneg_of_nonpos (hy.1.1 c)
          (sub_neg.2 (weight_lt hx p ((hiff c h0).1 hsep))).le
    · exact mul_neg_of_pos_of_neg hpos (sub_neg.2 (weight_lt hx p hsep))
  · refine (Finset.sum_pos' (fun c _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩).ne' hsum
    · rcases eq_or_ne (y c) 0 with h0 | h0
      · simp [h0]
      · exact mul_nonneg (hy.1.1 c)
          (sub_pos.2 (lt_weight hx p fun e => hsep ((hiff c h0).2 e))).le
    · exact mul_pos hpos (sub_pos.2 (lt_weight hx p hsep))

private theorem share_eq (hx : IsDiscNumbers x) {p : Disc x} {b c : Fin 4} (h : Crosses p b c) :
    0 < share p b c ∧ share p b c < 1 ∧
      share p b c = (weight p c - (p.1.2.2 + 1)) / (weight p c - weight p b) := by
  unfold share
  by_cases hb : b ∈ separatedCorners p.1.2.1
  · have h1 := weight_lt hx p hb
    have h2 := lt_weight hx p fun hc => h (iff_of_true hb hc)
    rw [abs_of_pos (sub_pos.2 h2), abs_of_pos (sub_pos.2 (h1.trans h2))]
    exact ⟨div_pos (sub_pos.2 h2) (sub_pos.2 (h1.trans h2)),
      (div_lt_one (sub_pos.2 (h1.trans h2))).2 (by linarith), rfl⟩
  · have h1 := lt_weight hx p hb
    have h2 := weight_lt hx p (by_contra fun hc => h (iff_of_false hb hc))
    rw [abs_of_neg (sub_neg.2 h2), abs_of_neg (sub_neg.2 (h2.trans h1)), neg_div_neg_eq]
    exact ⟨div_pos_of_neg_of_neg (sub_neg.2 h2) (sub_neg.2 (h2.trans h1)),
      (div_lt_one_of_neg (sub_neg.2 (h2.trans h1))).2 (by linarith), rfl⟩

/-- **The crossing of a disc with an edge.** -/
private theorem exists_edgePoint (hx : IsDiscNumbers x) {p : Disc x} {b c : Fin 4}
    (h : Crosses p b c) :
    ∃ y ∈ piece p, y b = share p b c ∧ y b ≠ 0 ∧ y c ≠ 0 ∧ ∀ a, a ≠ b → a ≠ c → y a = 0 := by
  have hbc : b ≠ c := fun e => h (by rw [e])
  obtain ⟨h0, h1, he⟩ := share_eq hx h
  refine ⟨Pi.single b (share p b c) + Pi.single c (1 - share p b c), ⟨⟨fun a => ?_, ?_⟩, ?_⟩,
    by simp [hbc], by simp [hbc, h0.ne'], by simp [hbc.symm, (sub_pos.2 h1).ne'],
    fun a ha ha' => by simp [ha, ha']⟩
  · rcases eq_or_ne a b with rfl | ha
    · simp [hbc, h0.le]
    · rcases eq_or_ne a c with rfl | ha'
      · simp [ha, h1.le]
      · simp [ha, ha']
  · simp [Finset.sum_add_distrib]
  · have hne : weight p c - weight p b ≠ 0 := fun e => by
      rw [e, div_zero] at he
      exact h0.ne' he
    simp only [Pi.add_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [he]
    field_simp
    ring

/-- A point of a disc on an edge divides it in the share of the crossing. -/
private theorem crosses_of_edgePoint (hx : IsDiscNumbers x) {p : Disc x} {y : Fin 4 → ℝ}
    (hy : y ∈ piece p) {b c : Fin 4} (hb : y b ≠ 0) (hc : y c ≠ 0) (hbc : b ≠ c)
    (h0 : ∀ a, a ≠ b → a ≠ c → y a = 0) : Crosses p b c ∧ y b = share p b c := by
  have hcross : Crosses p b c := by
    obtain ⟨b', c', hb', hc', h⟩ := exists_crosses hx hy
    have hmem : ∀ a, y a ≠ 0 → a = b ∨ a = c := fun a ha => by
      by_contra hn
      push Not at hn
      exact ha (h0 a hn.1 hn.2)
    rcases hmem b' hb' with rfl | rfl <;> rcases hmem c' hc' with rfl | rfl
    exacts [absurd Iff.rfl h, h, fun e => h e.symm, absurd Iff.rfl h]
  refine ⟨hcross, ?_⟩
  obtain ⟨hpos, -, he⟩ := share_eq hx hcross
  have hne : weight p c - weight p b ≠ 0 := fun e => by
    rw [e, div_zero] at he
    exact hpos.ne' he
  have hs : y b + y c = 1 := by
    rw [← hy.1.2, ← Fintype.sum_eq_add b c hbc fun a ha => h0 a ha.1 ha.2]
  have hl := hy.2
  rw [Fintype.sum_eq_add b c hbc fun a ha => by rw [h0 a ha.1 ha.2, zero_mul]] at hl
  rw [he, eq_div_iff hne]
  linear_combination (weight p c) * hs - hl

/-- Two discs meet at one point of an edge, with the ends `b` and `c`, `b'` and `c'`. -/
private def MeetsOnEdge (V : Fin m → Fin 4 → Fin N) (p q : Disc x) (b c b' c' : Fin 4) : Prop :=
  ∃ y ∈ piece p, ∃ y' ∈ piece q, placeMap V p.1.1 y = placeMap V q.1.1 y' ∧ y b ≠ 0 ∧ y c ≠ 0 ∧
    b ≠ c ∧ (∀ a, a ≠ b → a ≠ c → y a = 0) ∧ V p.1.1 b = V q.1.1 b' ∧ V p.1.1 c = V q.1.1 c'

private theorem placeMap_eq_single_add {t : Fin m} {y : Fin 4 → ℝ} {b c : Fin 4} (hbc : b ≠ c)
    (h0 : ∀ a, a ≠ b → a ≠ c → y a = 0) :
    placeMap V t y = Pi.single (V t b) (y b) + Pi.single (V t c) (y c) := by
  simp only [placeMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  rw [Fintype.sum_eq_add b c hbc fun a ha => by rw [h0 a ha.1 ha.2, zero_smul]]
  simp [← Pi.single_smul']

/-- **Meeting on an edge is equality of shares.** -/
private theorem meetsOnEdge_iff (hx : IsLabelledNumbers V x) {p q : Disc x} {b c b' c' : Fin 4} :
    MeetsOnEdge V p q b c b' c' ↔ (Crosses p b c ∧ Crosses q b' c') ∧
      (V p.1.1 b = V q.1.1 b' ∧ V p.1.1 c = V q.1.1 c') ∧ share p b c = share q b' c' := by
  have hV := hx.label_injective
  constructor
  · rintro ⟨y, hy, y', hy', he, hb, hc, hbc, h0, hVb, hVc⟩
    have hval : ∀ {a a'}, V p.1.1 a = V q.1.1 a' → y' a' = y a := fun {a a'} h => by
      rw [← placeMap_apply_label hV q.1.1 y' a', ← he, ← h, placeMap_apply_label hV]
    have hbc' : b' ≠ c' := fun e => hbc (hV _ (by rw [hVb, hVc, e]))
    have h0' : ∀ a, a ≠ b' → a ≠ c' → y' a = 0 := fun a ha ha' => by
      by_contra hne
      obtain ⟨e, he', hye⟩ := exists_label_of_ne_zero hV he.symm hne
      rcases eq_or_ne e b with rfl | heb
      · exact ha (hV _ (he'.symm.trans hVb))
      rcases eq_or_ne e c with rfl | hec
      · exact ha' (hV _ (he'.symm.trans hVc))
      exact hne (hye.symm.trans (h0 e heb hec))
    obtain ⟨h1, e1⟩ := crosses_of_edgePoint hx.numbers hy hb hc hbc h0
    obtain ⟨h2, e2⟩ := crosses_of_edgePoint hx.numbers hy' (hval hVb ▸ hb) (hval hVc ▸ hc) hbc' h0'
    exact ⟨⟨h1, h2⟩, ⟨hVb, hVc⟩, e1.symm.trans ((hval hVb).symm.trans e2)⟩
  · rintro ⟨⟨h1, h2⟩, ⟨hVb, hVc⟩, hs⟩
    obtain ⟨y, hy, hyb, hb, hc, h0⟩ := exists_edgePoint hx.numbers h1
    obtain ⟨y', hy', hyb', -, -, h0'⟩ := exists_edgePoint hx.numbers h2
    have hbc : b ≠ c := fun e => h1 (by rw [e])
    have hbc' : b' ≠ c' := fun e => h2 (by rw [e])
    have hsum : ∀ {z : Fin 4 → ℝ} {e f : Fin 4}, z ∈ stdSimplex ℝ (Fin 4) → e ≠ f →
        (∀ a, a ≠ e → a ≠ f → z a = 0) → z f = 1 - z e := fun {z e f} hz hef h => by
      rw [← hz.2, Fintype.sum_eq_add e f hef fun a ha => h a ha.1 ha.2]
      ring
    refine ⟨y, hy, y', hy', ?_, hb, hc, hbc, h0, hVb, hVc⟩
    rw [placeMap_eq_single_add hbc h0, placeMap_eq_single_add hbc' h0', hVb, hVc,
      hsum hy.1 hbc h0, hsum hy'.1 hbc' h0', hyb, hyb', hs]

/-- An affine combination of two points keeps a level that both have. -/
private theorem sum_combination {w y z : Fin 4 → ℝ} {a a' c : ℝ} (haa : a + a' = 1)
    (hy : ∑ i, y i * w i = c) (hz : ∑ i, z i * w i = c) :
    ∑ i, (a • y + a' • z) i * w i = c := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, hy, hz]
  linear_combination c * haa

/-- The points of a disc form a convex set. -/
private theorem convex_piece (p : Disc x) : Convex ℝ (piece p) := fun _ hy _ hz _ _ ha ha' haa =>
  ⟨convex_stdSimplex ℝ (Fin 4) hy.1 hz.1 ha ha' haa, sum_combination haa hy.2 hz.2⟩

/-- The points of a disc form a compact set. -/
private theorem isCompact_piece (p : Disc x) : IsCompact (piece p) :=
  (isCompact_stdSimplex ℝ (Fin 4)).inter_right (isClosed_eq (by fun_prop) continuous_const)

/-- A segment in the discs of a tetrahedron stays in the disc of its first end: two of its points
are in one disc, so the level of that disc is constant along it. -/
private theorem mem_piece_of_segment (hx : IsDiscNumbers x) {q : Disc x} {y f : Fin 4 → ℝ}
    (hy : y ∈ piece q)
    (hseg : ∀ r : Icc (0 : ℝ) 1, ∃ s : Disc x, s.1.1 = q.1.1 ∧
      (1 - r.1) • y + r.1 • f ∈ piece s) :
    f ∈ piece q := by
  have : Infinite (Icc (0 : ℝ) 1) := (Icc_infinite zero_lt_one).to_subtype
  have hf : f ∈ stdSimplex ℝ (Fin 4) := by
    obtain ⟨s, -, hs⟩ := hseg ⟨1, right_mem_Icc.2 zero_le_one⟩
    simpa using hs.1
  choose s hsu hs using hseg
  have := finite_disc x
  obtain ⟨r, r', hne, hrr⟩ := Finite.exists_ne_map_eq_of_infinite s
  have hr := (hs r).2
  have hr' := (hs r').2
  have hu := hsu r
  rw [← hrr] at hr'
  clear hs hsu hrr
  revert hr hr' hu
  obtain ⟨⟨u, k, j⟩, hj⟩ := s r
  obtain ⟨⟨u', k', j'⟩, hj'⟩ := q
  rintro hr hr' (rfl : u = u')
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hr hr'
  set A := ∑ a, y a * weight (⟨(u, k, j), hj⟩ : Disc x) a
  set B := ∑ a, f a * weight (⟨(u, k, j), hj⟩ : Disc x) a
  have hAB : A = B := by
    have : (r.1 - r'.1) * (B - A) = 0 := by linear_combination hr - hr'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (Subtype.ext (sub_eq_zero.1 h)) hne
    · linarith
  have hA : A = (j : ℝ) + 1 := by rw [← hAB] at hr; linear_combination hr
  obtain ⟨rfl, rfl⟩ := hx.eq_of_near hj hj' (y := ⟨y, hy.1⟩)
    (by rw [discLevel_eq_sum]; show |A - _| < _; rw [hA, sub_self, abs_zero]; norm_num)
    (by
      rw [discLevel_eq_sum]
      show |∑ a, y a * _ - _| < _
      rw [hy.2, sub_self, abs_zero]
      norm_num)
  exact ⟨hf, hAB.symm.trans hA⟩

/-- A point of an edge, seen from another tetrahedron with the edge. -/
private theorem exists_placeMap_eq (hV : ∀ t, Injective (V t)) {t u : Fin m} {e : Fin 4 → ℝ}
    (he : e ∈ stdSimplex ℝ (Fin 4)) {b c b' c' : Fin 4} (hbc : b ≠ c)
    (h0 : ∀ a, a ≠ b → a ≠ c → e a = 0) (hb' : V u b' = V t b) (hc' : V u c' = V t c) :
    ∃ f ∈ stdSimplex ℝ (Fin 4), placeMap V t e = placeMap V u f := by
  have hbc' : b' ≠ c' := fun h => hbc (hV t (hb'.symm.trans ((congrArg (V u) h).trans hc')))
  have hpos : ∀ (i a : Fin 4) (r : ℝ), 0 ≤ r → 0 ≤ (Pi.single i r : Fin 4 → ℝ) a :=
    fun i a r hr => by rw [Pi.single_apply]; split_ifs <;> [exact hr; rfl]
  refine ⟨Pi.single b' (e b) + Pi.single c' (e c), ⟨fun a =>
    add_nonneg (hpos b' a _ (he.1 b)) (hpos c' a _ (he.1 c)), ?_⟩, ?_⟩
  · rw [← he.2, Fintype.sum_eq_add b c hbc fun a ha => h0 a ha.1 ha.2]
    simp [Finset.sum_add_distrib]
  · rw [placeMap_eq_single_add hbc h0, placeMap_eq_single_add hbc' fun a h h' => by simp [h, h'],
      hb', hc']
    simp [hbc', hbc'.symm]

/-- **Discs with a common point meet on an edge.** -/
private theorem exists_meetsOnEdge (hx : IsLabelledNumbers V x) {p q : Disc x} {y y' : Fin 4 → ℝ}
    (hy : y ∈ piece p) (hy' : y' ∈ piece q) (he : placeMap V p.1.1 y = placeMap V q.1.1 y') :
    ∃ b c b' c', MeetsOnEdge V p q b c b' c' := by
  have hV := hx.label_injective
  obtain ⟨b, c, hb, hc, hcross⟩ := exists_crosses hx.numbers hy
  obtain ⟨b', hb', -⟩ := exists_label_of_ne_zero hV he hb
  obtain ⟨c', hc', -⟩ := exists_label_of_ne_zero hV he hc
  obtain ⟨e, hep, -, heb, hec, he0⟩ := exists_edgePoint hx.numbers hcross
  have hbc : b ≠ c := fun e => hcross (by rw [e])
  obtain ⟨f, hf, hfe⟩ := exists_placeMap_eq hV hep.1 hbc he0 hb' hc'
  refine ⟨b, c, b', c', e, hep, f, mem_piece_of_segment hx.numbers hy' fun r => ?_, hfe, heb, hec,
    hbc, he0, hb'.symm, hc'.symm⟩
  have hz := convex_piece p hy hep (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel ..)
  have hz' := convex_stdSimplex ℝ (Fin 4) hy'.1 hf (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel ..)
  obtain ⟨i, l, hl, h⟩ := (hx.mem_flatBand_iff (R := {0}) (by simp) (by simp) (t := p.1.1)
    (u := q.1.1) (y := ⟨_, hz.1⟩) (y' := ⟨_, hz'⟩)
    (by
      show placeMap V _ ((1 - r.1) • y + r.1 • e) = placeMap V _ ((1 - r.1) • y' + r.1 • f)
      rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hfe, he])).2 (by
    rw [flatBand_singleton]
    exact mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨p.2, mem_piece.1 hz⟩⟩⟩)
  refine ⟨⟨(q.1.1, i, l), hl⟩, rfl, hz', ?_⟩
  rwa [mem_singleton_iff, sub_eq_zero, discLevel_eq_sum] at h

/-- A point with two corners at most lies on an edge. -/
private theorem exists_edge (hx : IsDiscNumbers x) {p : Disc x} {y : Fin 4 → ℝ} (hy : y ∈ piece p)
    (hcard : (Finset.univ.filter fun a => y a ≠ 0).card ≤ 2) {b : Fin 4} (hb : y b ≠ 0) :
    ∃ c, y c ≠ 0 ∧ b ≠ c ∧ ∀ a, a ≠ b → a ≠ c → y a = 0 := by
  obtain ⟨b₀, c₀, hb₀, hc₀, h⟩ := exists_crosses hx hy
  have hne : b₀ ≠ c₀ := fun e => h (by rw [e])
  have hset : ({b₀, c₀} : Finset (Fin 4)) = Finset.univ.filter fun a => y a ≠ 0 :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hb₀, hc₀])
      (by rwa [Finset.card_pair hne])
  have hmem : ∀ a, y a ≠ 0 → a = b₀ ∨ a = c₀ := fun a ha => by
    simpa [← hset] using (show a ∈ Finset.univ.filter fun a => y a ≠ 0 by simp [ha])
  rcases hmem b hb with rfl | rfl
  · exact ⟨c₀, hc₀, hne, fun a h1 h2 => by_contra fun ha => (hmem a ha).elim h1 h2⟩
  · exact ⟨b₀, hb₀, hne.symm, fun a h1 h2 => by_contra fun ha => (hmem a ha).elim h2 h1⟩

/-- A disc has a point. -/
private theorem nonempty_piece (hx : IsDiscNumbers x) (p : Disc x) : (piece p).Nonempty := by
  obtain ⟨b, c, h⟩ : ∃ b c, Crosses p b c :=
    (by decide : ∀ k : Fin 7, ∃ b c, ¬(b ∈ separatedCorners k ↔ c ∈ separatedCorners k)) _
  obtain ⟨y, hy, -⟩ := exists_edgePoint hx h
  exact ⟨y, hy⟩

/-- A finite family of connected closed sets has a preconnected union exactly when every
colouring that agrees on sets that meet is constant. -/
private theorem isPreconnected_iUnion_iff {ι α : Type*} [Finite ι] [TopologicalSpace α]
    {S : ι → Set α} (hS : ∀ i, IsPreconnected (S i)) (hcl : ∀ i, IsClosed (S i))
    (hne : ∀ i, (S i).Nonempty) :
    IsPreconnected (⋃ i, S i) ↔
      ∀ f : ι → Bool, (∀ i j, (S i ∩ S j).Nonempty → f i = f j) → ∀ i j, f i = f j := by
  classical
  refine ⟨fun h f hf i j => ?_, fun h => IsPreconnected.iUnion_of_reflTransGen hS fun i j => ?_⟩
  · by_contra hij
    have hclosed : ∀ P : ι → Prop, IsClosed (⋃ r, ⋃ (_ : P r), S r) := fun P =>
      isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun _ => hcl r
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 h _ _
      (hclosed fun r => f r = f i) (hclosed fun r => f r ≠ f i)
      (iUnion_subset fun r => (em (f r = f i)).elim
        (fun e => subset_union_of_subset_left (subset_iUnion₂ (s := fun r _ => S r) r e) _)
        (fun e => subset_union_of_subset_right (subset_iUnion₂ (s := fun r _ => S r) r e) _))
      ((hne i).mono fun z hz => ⟨mem_iUnion.2 ⟨i, hz⟩, mem_iUnion₂.2 ⟨i, rfl, hz⟩⟩)
      ((hne j).mono fun z hz => ⟨mem_iUnion.2 ⟨j, hz⟩, mem_iUnion₂.2 ⟨j, Ne.symm hij, hz⟩⟩)
    obtain ⟨r, hr, hzr⟩ := mem_iUnion₂.1 hz
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 hz'
    exact hs ((hf r s ⟨z, hzr, hzs⟩).symm.trans hr)
  · have e := h (fun r => decide (Relation.ReflTransGen (fun a b => (S a ∩ S b).Nonempty) i r))
      (fun a b hab => decide_eq_decide.2
        ⟨fun e => e.tail hab, fun e => e.tail (inter_comm (S a) (S b) ▸ hab)⟩) i j
    exact (decide_eq_decide.1 e).1 .refl

/-- The number of a disc. -/
private def discCode (p : Disc x) : ℕ × ℕ × ℕ := (p.1.1.val, p.1.2.1.val, p.1.2.2)

private theorem discCode_injective : Injective (discCode (x := x)) := by
  rintro ⟨⟨t, k, j⟩, hj⟩ ⟨⟨t', k', j'⟩, hj'⟩ h
  simp only [discCode, Prod.mk.injEq, ← Fin.ext_iff] at h
  simp [h]

private theorem isCutOff_eq (k : Fin 7) (b : Fin 4) :
    isCutOff k b = decide (b ∈ separatedCorners k) :=
  (by decide : ∀ (k : Fin 7) (b : Fin 4), isCutOff k b = decide (b ∈ separatedCorners k)) k b

section List

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}

private theorem mem_discCodes (hx : IsLabelledNumbers V x) {q : ℕ × ℕ × ℕ} :
    q ∈ discCodes d (coordinateList x) ↔ ∃ p : Disc x, discCode p = q := by
  simp only [discCodes, pieceCodes, List.headI_cons, List.mem_flatMap, List.mem_map,
    List.mem_range]
  constructor
  · rintro ⟨t, ht, k, hk, j, hj, rfl⟩
    rw [coordAt_coordinateList x ⟨t, ht⟩ ⟨k, hk⟩] at hj
    have h7 : k < 7 := by
      by_contra h
      rw [hx.numbers.octagon _ ⟨k, hk⟩ (not_lt.1 h)] at hj
      omega
    exact ⟨⟨(⟨t, ht⟩, ⟨k, h7⟩, j), hj⟩, rfl⟩
  · rintro ⟨⟨⟨t, k, j⟩, hj⟩, rfl⟩
    refine ⟨t, t.isLt, k, by omega, j, ?_, rfl⟩
    rwa [show (k : ℕ) = (k.castLE (by norm_num : 7 ≤ 10) : Fin 10) from rfl, coordAt_coordinateList]

variable (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
  (hx : IsLabelledNumbers V x)
include hV hx

private theorem meetsAt_iff (p q : Disc x) (b c b' c' : Fin 4) :
    meetsAt d (coordinateList x) (discCode p) (discCode q) b c b' c' = true ↔
      MeetsOnEdge V p q b c b' c' := by
  rw [meetsOnEdge_iff hx]
  have hgap : ∀ a b : ℕ, (gapBetween a b : ℝ) = |(a : ℝ) - b| := fun a b => by
    rcases le_total a b with h | h <;>
      simp [gapBetween, Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonneg, abs_of_nonpos, h]
  have hfrac : ∀ (r : Disc x) (b c : Fin 4),
      ((crossFraction (coordinateList x) (discCode r) b c).1 : ℝ) =
          |weight r c - (r.1.2.2 + 1)| ∧
        ((crossFraction (coordinateList x) (discCode r) b c).2 : ℝ) =
          |weight r c - weight r b| := fun r b c => by
    simp only [crossFraction, discCode, hgap, weight, discWeight_eq_weightNat, Nat.cast_add,
      Nat.cast_one]
    constructor <;> congr 1 <;> ring
  have hcross : ∀ (r : Disc x) (b c : Fin 4),
      (!(isCutOff (discCode r).2.1 b == isCutOff (discCode r).2.1 c)) = true ↔ Crosses r b c :=
    fun r b c => by simp [discCode, isCutOff_eq, Crosses]
  simp only [meetsAt, Bool.and_eq_true, hcross, decide_eq_true_iff, isSameEdge]
  refine and_congr_right fun h => and_congr ?_ ?_
  · simp only [discCode, hV, Fin.val_inj]
  · rw [← (Nat.cast_injective (R := ℝ)).eq_iff]
    simp only [Nat.cast_mul, (hfrac _ _ _).1, (hfrac _ _ _).2]
    have hne : ∀ {r : Disc x} {b c : Fin 4}, Crosses r b c → |weight r c - weight r b| ≠ 0 :=
      fun {r b c} hr e => by
        have := (share_eq hx.numbers hr).1
        rw [share, e, div_zero] at this
        exact this.ne' rfl
    rw [share, share, div_eq_div_iff (hne h.1) (hne h.2)]

omit hV in
/-- The colour of a disc in a list of colours. -/
private theorem exists_colouring (f : Disc x → Bool) :
    ∃ ν ∈ boxList (discCodes d (coordinateList x)).length 1, ∀ p : Disc x,
      decide (colourAt [(tetraList d).length] (coordinateList x) ν (discCode p) % 2 = 1) = f p := by
  refine ⟨(discCodes d (coordinateList x)).map
    (Function.extend discCode (fun p => (f p).toNat) 0), mem_boxList.2 ⟨List.length_map _,
      fun v hv => ?_⟩, fun p => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
    obtain ⟨p, rfl⟩ := (mem_discCodes hx).1 hq
    rw [discCode_injective.extend_apply]
    exact Bool.toNat_le _
  · have hlt := List.findIdx_lt_length_of_exists
      (p := fun q => decide (q = discCode p))
      ⟨_, (mem_discCodes hx).2 ⟨p, rfl⟩, decide_eq_true rfl⟩
    unfold discCodes at hlt ⊢
    rw [colourAt, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
    rw [of_decide_eq_true (List.findIdx_getElem (w := hlt)), discCode_injective.extend_apply]
    cases f p <;> rfl

private theorem agreesOnEdges_iff (ν : List ℕ) (w : Bool) :
    agreesOnEdges d (coordinateList x) ν w.toNat = true ↔
      ∀ (p q : Disc x) (b c b' c' : Fin 4), MeetsOnEdge V p q b c b' c' →
        xor (w && decide (b ∈ separatedCorners p.1.2.1))
          (decide (colourAt [(tetraList d).length] (coordinateList x) ν (discCode p) % 2 = 1)) =
        xor (w && decide (b' ∈ separatedCorners q.1.2.1))
          (decide (colourAt [(tetraList d).length] (coordinateList x) ν (discCode q) % 2 = 1)) := by
  have key : ∀ (a a' : ℕ) (P Q : Bool),
      (a + bif P then w.toNat else 0) % 2 = (a' + bif Q then w.toNat else 0) % 2 ↔
        xor (w && P) (decide (a % 2 = 1)) = xor (w && Q) (decide (a' % 2 = 1)) := by
    intro a a' P Q
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one a' with h' | h' <;>
      cases w <;> cases P <;> cases Q <;> simp [Nat.add_mod, h, h']
  simp only [agreesOnEdges, List.all_eq_true, mem_discCodes hx, allBelow_iff_forall_fin,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, forall_exists_index, forall_apply_eq_imp_iff,
    ← Bool.not_eq_true, meetsAt_iff hV hx]
  refine forall_congr' fun p => forall_congr' fun q => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun b' => forall_congr' fun c' => ?_
  rw [← key, ← imp_iff_not_or]
  simp only [discCode, isCutOff_eq]

/-- **The test of sides decides whether the discs have sides that agree on edges.** -/
theorem hasEdgeSides_iff :
    hasEdgeSides d (coordinateList x) = true ↔ ∃ ν, IsEdgeSideChoice V x ν := by
  classical
  have hw := agreesOnEdges_iff hV hx (w := true)
  simp only [Bool.toNat_true, Bool.true_and] at hw
  simp only [hasEdgeSides, List.any_eq_true, hw]
  constructor
  · rintro ⟨l, -, hl⟩
    refine ⟨fun p => decide (colourAt [(tetraList d).length] (coordinateList x) l
      (p.1.val, p.2.1.val, p.2.2) % 2 = 1), ?_⟩
    intro t u k k' j j' y y' b b' hj hj' hy hy' he hcard hb hVb
    obtain ⟨c, hc, hbc, h0⟩ := exists_edge hx.numbers ((mem_piece (p := ⟨(t, k, j), hj⟩)).2 hy)
      hcard hb
    obtain ⟨c', hc', -⟩ := exists_label_of_ne_zero hx.label_injective he hc
    exact hl ⟨(t, k, j), hj⟩ ⟨(u, k', j'), hj'⟩ b c b' c'
      ⟨y, mem_piece.2 hy, y', mem_piece.2 hy', he, hb, hc, hbc, h0, hVb, hc'.symm⟩
  · rintro ⟨μ, hμ⟩
    obtain ⟨l, hl, hf⟩ := exists_colouring hx fun p => μ p.1
    refine ⟨l, hl, fun p q b c b' c' ⟨y, hy, y', hy', he, hb, hc, hbc, h0, hVb, hVc⟩ => ?_⟩
    rw [hf p, hf q]
    refine hμ p.1.1 q.1.1 p.1.2.1 q.1.2.1 p.1.2.2 q.1.2.2 ⟨y, hy.1⟩ ⟨y', hy'.1⟩ b b' p.2 q.2
      (mem_piece.1 hy) (mem_piece.1 hy') he ?_ hb hVb
    refine (Finset.card_le_card fun a ha => ?_).trans (Finset.card_le_two (a := b) (b := c))
    simp only [Finset.mem_filter] at ha
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ha.2 (h0 a hn.1 hn.2)

omit hV hx in
/-- The flat discs, as the union of their placed pieces. -/
private theorem image_flatSet
    (hspace : tetrahedraSpace d = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' univ) :
    Subtype.val '' flatSet V x = ⋃ p : Disc x, placeMap V p.1.1 '' piece p := by
  ext z
  simp only [flatSet, flatBand_singleton, mem_image, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨z, ⟨t, y, ⟨k, j, hj, hy⟩, he⟩, rfl⟩
    exact ⟨⟨(t, k, j), hj⟩, y, mem_piece.2 hy, he⟩
  · rintro ⟨⟨⟨t, k, j⟩, hj⟩, y, hy, rfl⟩
    exact ⟨⟨placeMap V t y, hspace ▸ mem_iUnion.2 ⟨t, ⟨y, hy.1⟩, trivial, rfl⟩⟩,
      ⟨t, ⟨y, hy.1⟩, ⟨k, j, hj, (mem_piece (y := ⟨y, hy.1⟩)).1 hy⟩, rfl⟩, rfl⟩

/-- Colours agree on edges without a change exactly when they agree where discs have a common
point. -/
private theorem agreesOnEdges_zero_iff (ν : List ℕ) :
    agreesOnEdges d (coordinateList x) ν 0 = true ↔ ∀ p q : Disc x,
      (placeMap V p.1.1 '' piece p ∩ placeMap V q.1.1 '' piece q).Nonempty →
        decide (colourAt [(tetraList d).length] (coordinateList x) ν (discCode p) % 2 = 1) =
          decide (colourAt [(tetraList d).length] (coordinateList x) ν (discCode q) % 2 = 1) := by
  have h := agreesOnEdges_iff hV hx ν false
  simp only [Bool.toNat_false, Bool.false_and, Bool.false_xor] at h
  rw [h]
  constructor
  · rintro h p q ⟨_, ⟨y, hy, rfl⟩, y', hy', he⟩
    obtain ⟨b, c, b', c', hm⟩ := exists_meetsOnEdge hx hy hy' he.symm
    exact h p q b c b' c' hm
  · rintro h p q b c b' c' ⟨y, hy, y', hy', he, -⟩
    exact h p q ⟨_, mem_image_of_mem _ hy, he ▸ mem_image_of_mem _ hy'⟩

/-- **The test of connected discs decides connectedness of the flat discs.** -/
theorem isConnectedFlat_iff (hd : IsTetrahedronList d) :
    isConnectedFlat d (coordinateList x) = true ↔ IsConnected (flatSet V x) := by
  have := finite_disc x
  obtain ⟨V', hV', -, -, -, -, hspace⟩ := exists_cornerLabels hd
  obtain rfl : V' = V := funext fun t => funext fun b => Fin.ext ((hV' t b).symm.trans (hV t b))
  have hlin : ∀ p : Disc x, Continuous (placeMap V' p.1.1) := fun p =>
    LinearMap.continuous_of_finiteDimensional _
  have hne := nonempty_piece hx.numbers
  have hnil : (discCodes d (coordinateList x)).length ≠ 0 ↔ Nonempty (Disc x) := by
    rw [ne_eq, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem, not_forall_not]
    simp only [mem_discCodes hx]
    exact ⟨fun ⟨_, p, _⟩ => ⟨p⟩, fun ⟨p⟩ => ⟨_, p, rfl⟩⟩
  have hmod : ∀ a a' : ℕ, a % 2 = a' % 2 ↔ decide (a % 2 = 1) = decide (a' % 2 = 1) :=
    fun a a' => by
      rw [decide_eq_decide]
      omega
  rw [IsConnected, ← Topology.IsInducing.subtypeVal.isPreconnected_image,
    ← image_nonempty (f := Subtype.val), image_flatSet hspace,
    isPreconnected_iUnion_iff
      (fun p : Disc x => (convex_piece p).isPreconnected.image _ (hlin p).continuousOn)
      (fun p => ((isCompact_piece p).image (hlin p)).isClosed) fun p => (hne p).image _]
  simp only [isConnectedFlat, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, hnil, ← Bool.not_eq_true, agreesOnEdges_zero_iff hV hx,
    mem_discCodes hx, forall_exists_index, forall_apply_eq_imp_iff, hmod]
  refine and_congr ⟨fun ⟨p⟩ => ((hne p).image _).mono
      (subset_iUnion (fun p : Disc x => placeMap V' p.1.1 '' piece p) p),
    fun ⟨_, hz⟩ => (mem_iUnion.1 hz).elim fun p _ => ⟨p⟩⟩
    ⟨fun h f hf => ?_, fun h l _ => or_iff_not_imp_left.2 fun hag => h _ (not_not.1 hag)⟩
  obtain ⟨l, hl, hlf⟩ := exists_colouring hx f
  intro p q
  rw [← hlf p, ← hlf q]
  exact (h l hl).resolve_left
    (fun hn => hn fun r s hrs => by rw [hlf r, hlf s]; exact hf r s hrs) p q

end List

end NormalSurfaces.Haken.Hierarchy
