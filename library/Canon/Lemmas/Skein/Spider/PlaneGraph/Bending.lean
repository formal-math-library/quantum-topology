/-
Upright ends of a web are bent up in the plane.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.DrawnPieces
import Canon.Lemmas.Jordan.BentPlane
import Canon.Lemmas.Jordan.ChordStraightening
import Canon.Lemmas.Skein.Spider.Bend

/-!
# Upright ends are bent up in the plane

A homeomorphism of the plane bends the lower ends of a web to the left and up, along drawn arcs.

## Main results

* `Skein.PlanarWebSignature.exists_bending`: the homeomorphism.
-/

open Complex Jordan Set

namespace Skein.PlanarWebSignature

open WebDrawing FoamCat.Sl2

variable {S : PlanarWebSignature}

/-- The drawn arcs that bend strands to the left. -/
theorem exists_eq_drawing_arcs (s : List S.Colour) : ∃ b : ℕ → Set ℂ,
    drawing (arcs s) = ⋃ k < s.length, b k ∧
    (∀ k < s.length, IsArc (b k) ⟨s.length + k, 0⟩ ⟨s.length - 1 - k, 0⟩ ∧
      ∀ z ∈ b k, z.im < 0 ∨ z = ⟨s.length + k, 0⟩ ∨ z = ⟨s.length - 1 - k, 0⟩) ∧
    ∀ j k, j < k → k < s.length → Disjoint (b j) (b k) := by
  induction s with
  | nil => exact ⟨fun _ => ∅, by simp [arcs], by simp, by simp⟩
  | cons c u ih =>
    obtain ⟨b, hb, ha, hd⟩ := ih
    set n := u.length with hn
    set g : ℝ → ℝ := gain 0 2 (-2) with hg
    have hcup := isSideArc_cup n
    have hg0 (y : ℝ) : 0 ≤ g y := gain_nonneg 0 2 (-2) y
    have hg1 : g (-2) = 0 := by simpa using gain_of_le (m := 0) (n := 2) (s := -2) le_rfl
    have hg2 : g 0 = 2 := by simpa using gain_of_ge (m := 0) (n := 2) (s := -2) (y := 0) (by simp)
    set R : ℕ → Set ℂ := fun k => graph (fun y => n + k + g y) (-2) 0
    set L : ℕ → Set ℂ := fun k => graph (fun _ => n - 1 - k) (-2) 0
    set C : ℕ → Set ℂ := fun k => (fun z => z - 2 * I) '' b k
    have hRA (k : ℕ) : IsArc (R k) ⟨n + k, -2⟩ ⟨n + k + 2, 0⟩ := by
      have h := isArc_graph (f := fun y => n + k + g y) (u := -2) (v := 0)
        (continuous_const.add (continuous_gain 0 2 (-2))).continuousOn (by norm_num)
      rwa [hg1, hg2, add_zero] at h
    have hLA (k : ℕ) : IsArc (L k) ⟨n - 1 - k, -2⟩ ⟨n - 1 - k, 0⟩ :=
      isArc_graph continuousOn_const (by norm_num)
    have hCA {k : ℕ} (hk : k < n) : IsArc (C k) ⟨n + k, -2⟩ ⟨n - 1 - k, -2⟩ := by
      have h := (ha k hk).1.image (f := fun z => z - 2 * I) (by fun_prop) sub_left_injective.injOn
      have e (x : ℝ) : (⟨x, 0⟩ : ℂ) - 2 * I = ⟨x, -2⟩ := by apply Complex.ext <;> simp
      rwa [e, e] at h
    have hCm {k : ℕ} (hk : k < n) {z : ℂ} (hz : z ∈ C k) : z.im ≤ -2 := by
      obtain ⟨z, hz, rfl⟩ := hz
      rcases (ha k hk).2 z hz with h | rfl | rfl
      exacts [by simpa using h.le, by simp, by simp]
    have hm {k : ℕ} (hk : k < n) {z : ℂ} (hz : z ∈ R k ∪ C k ∪ L k) :
        z ∈ C k ∨ -2 < z.im ∧ (z.re = n + k + g z.im ∨ z.re = n - 1 - k) := by
      rcases hz with (⟨h, e⟩ | hz) | ⟨h, e⟩
      · replace e : z.re = n + k + g z.im := e
        rcases h.1.eq_or_lt with h' | h'
        · rw [← h', hg1, add_zero] at e
          exact .inl ((Complex.ext e h'.symm : z = ⟨n + k, -2⟩) ▸ (hCA hk).left_mem)
        · exact .inr ⟨h', .inl e⟩
      · exact .inl hz
      · rcases h.1.eq_or_lt with h' | h'
        · exact .inl ((Complex.ext e h'.symm : z = ⟨n - 1 - k, -2⟩) ▸ (hCA hk).right_mem)
        · exact .inr ⟨h', .inr e⟩
    obtain ⟨b', hb0, hb1⟩ : ∃ b' : ℕ → Set ℂ, b' 0 = ⋃ j : Fin 2, vertexLeg n 2 j ∧
        ∀ k, b' (k + 1) = R k ∪ C k ∪ L k :=
      ⟨fun k => k.casesOn (⋃ j : Fin 2, vertexLeg n 2 j) fun k => R k ∪ C k ∪ L k, rfl,
        fun _ => rfl⟩
    have hs : sideStrands 2 n n g = (⋃ k < n, R k) ∪ ⋃ k < n, L k := by
      ext z
      simp only [sideStrands, graph, mem_ofPred_eq, mem_union, mem_iUnion, exists_prop, R, L]
      constructor
      · rintro ⟨h, ⟨k, hk, e⟩ | ⟨k, hk, e⟩⟩
        · exact .inr ⟨n - 1 - k, by omega, h, by
            rw [e, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp⟩
        · exact .inl ⟨k, hk, h, e⟩
      · rintro (⟨k, hk, h, e⟩ | ⟨k, hk, h, e⟩)
        · exact ⟨h, .inr ⟨k, hk, e⟩⟩
        · exact ⟨h, .inl ⟨n - 1 - k, by omega, by
            rw [e, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp⟩⟩
    have hn' : ((c :: u).length : ℝ) = n + 1 := by simp [hn]
    refine ⟨b', ?_, fun k hk => ?_, fun j k hj hk => ?_⟩
    · rw [arcs, drawing_concat, drawLayer_eq, hb, List.length_cons, biUnion_lt_succ']
      simp only [List.length_reverse, List.length_map, ← hn, Piece.dom, Piece.cod, List.length_nil,
        List.length_cons, image_iUnion₂, iUnion_union_distrib, hb0, hb1]
      have h2 := slab_vertex n n two_pos
      rw [← hg, hs] at h2
      rw [show 0 + 1 + 1 = 2 from rfl, h2]
      ext z
      simp only [mem_union]
      tauto
    · rw [hn']
      cases k with
      | zero =>
        rw [hb0]
        have e : (n : ℝ) + 1 - 1 - (0 : ℕ) = n := by simp
        rw [e, Nat.cast_zero, add_zero]
        refine ⟨hcup.isArc.symm, fun z hz => ?_⟩
        rcases (hcup.mem z hz).2 with h | h | h
        exacts [.inr (.inr h), .inr (.inl h), .inl h.2]
      | succ k =>
        have hk : k < n := by simpa [hn] using hk
        have e₁ : (n : ℝ) + 1 + (k + 1 : ℕ) = n + k + 2 := by push_cast; ring
        have e₂ : (n : ℝ) + 1 - 1 - (k + 1 : ℕ) = n - 1 - k := by push_cast; ring
        rw [hb1, e₁, e₂]
        constructor
        · refine ((hRA k).symm.union (hCA hk) ?_).union (hLA k) ?_
          · refine Subset.antisymm (fun z ⟨h, h'⟩ => ?_)
              (singleton_subset_iff.2 ⟨(hRA k).left_mem, (hCA hk).left_mem⟩)
            have e : z.im = -2 := (hCm hk h').antisymm h.1.1
            have e' : z.re = n + k + g z.im := h.2
            exact Complex.ext (by rw [e', e, hg1, add_zero]) e
          · refine Subset.antisymm (fun z ⟨h, h'⟩ => ?_)
              (singleton_subset_iff.2 ⟨.inr (hCA hk).right_mem, (hLA k).left_mem⟩)
            rcases h with h | h
            · have e : n + k + g z.im = n - 1 - k := h.2.symm.trans h'.2
              linarith [hg0 z.im, (k.cast_nonneg : (0 : ℝ) ≤ k)]
            · exact Complex.ext h'.2 ((hCm hk h).antisymm h'.1.1)
        · rintro z ((h | h) | h)
          · exact h.1.2.lt_or_eq.imp_right fun h' =>
              .inl (Complex.ext (h.2.trans (by simp only [h', hg2])) h')
          · exact .inl (by linarith [hCm hk h])
          · exact h.1.2.lt_or_eq.imp_right fun h' => .inr (Complex.ext h.2 h')
    · cases k with
      | zero => exact absurd hj j.not_lt_zero
      | succ k =>
        rw [hb1, Set.disjoint_left]
        have hk : k < n := by simpa [hn] using hk
        cases j with
        | zero =>
          rw [hb0]
          intro z hz hz'
          obtain ⟨h₁, h₂⟩ := hcup.mem z hz
          have h₃ : -2 < z.im := by
            rcases h₂ with rfl | rfl | h
            exacts [by norm_num, by norm_num, h.1]
          have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
          rcases hm hk hz' with h | ⟨-, h | h⟩
          · linarith [hCm hk h]
          · linarith [h₁.2]
          · linarith [h₁.1]
        | succ j =>
          rw [hb1]
          intro z hz hz'
          have hj : j < k := by simpa using hj
          have hjk : (j : ℝ) < k := by exact_mod_cast hj
          rcases hm (hj.trans hk) hz with h | ⟨h, h'⟩ <;> rcases hm hk hz' with h₁ | ⟨h₁, h₂⟩
          · obtain ⟨w, hw, rfl⟩ := h
            obtain ⟨w', hw', e⟩ := h₁
            obtain rfl : w' = w := sub_left_injective e
            exact disjoint_left.1 (hd j k hj hk) hw hw'
          · linarith [hCm (hj.trans hk) h]
          · linarith [hCm hk h₁]
          · have := hg0 z.im
            have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
            rcases h' with h' | h' <;> rcases h₂ with h₂ | h₂ <;> linarith

/-- **Upright ends are bent up in the plane.** The half plane with the upper ends moves to the
right. -/
theorem exists_bending (s : List S.Colour) : ∃ β : ℂ ≃ₜ ℂ,
    (∀ z : ℂ, -1 / 2 ≤ z.re → -2 ≤ z.im → β z = z + s.length) ∧
    (∀ z, 0 ≤ z.im ∨ z.im ≤ -4 → 0 ≤ (β z).im) ∧
    (∀ k < s.length, ∀ y < (-4 : ℝ), 0 < (β ⟨k, y⟩).im) ∧
    β '' {z : ℂ | z.im ∈ Icc (-4) (-2) ∧ ∃ k < s.length, z.re = k} =
      {z : ℂ | z.im ∈ Icc (-2) 0 ∧ ∃ k < s.length, z.re = k} ∪
        {z | z + 2 * I ∈ drawing (arcs s)} := by
  obtain ⟨b, hb, ha, hd⟩ := exists_eq_drawing_arcs s
  set n := s.length
  have e (x y : ℝ) : (⟨x, y⟩ : ℂ) + (1 / 2 - n) = ⟨x + 1 / 2 - n, y⟩ := by
    apply Complex.ext <;> simp; ring
  set L : ℕ → Set ℂ := fun k => graph (fun _ => -(k + 1 / 2)) 0 2
  set C : ℕ → Set ℂ := fun k => (fun z => z + (1 / 2 - n)) '' b k
  have hLA (k : ℕ) : IsArc (L k) ⟨-(k + 1 / 2), 0⟩ ⟨-(k + 1 / 2), 2⟩ :=
    isArc_graph continuousOn_const (by norm_num)
  have hCA {k : ℕ} (hk : k < n) : IsArc (C k) ⟨k + 1 / 2, 0⟩ ⟨-(k + 1 / 2), 0⟩ := by
    have h := (ha k hk).1.image (f := fun z => z + (1 / 2 - n)) (by fun_prop)
      (add_left_injective _).injOn
    rw [e, e] at h
    convert h using 2 <;> ring
  have hCm {k : ℕ} (hk : k < n) {z : ℂ} (hz : z ∈ C k) :
      z.im < 0 ∨ z = ⟨k + 1 / 2, 0⟩ ∨ z = ⟨-(k + 1 / 2), 0⟩ := by
    obtain ⟨z, hz, rfl⟩ := hz
    rcases (ha k hk).2 z hz with h | rfl | rfl
    · exact .inl (by simpa using h)
    · exact .inr (.inl ((e _ _).trans (by congr 1; ring)))
    · exact .inr (.inr ((e _ _).trans (by congr 1; ring)))
  have hγ (k : ℕ) (hk : k < n) : IsArc (L k ∪ C k) ⟨-(k + 1 / 2), 2⟩ ⟨k + 1 / 2, 0⟩ ∧
      ∀ z ∈ L k ∪ C k, z = ⟨-(k + 1 / 2), 2⟩ ∨ z = ⟨k + 1 / 2, 0⟩ ∨
        z.im < 2 ∧ (z.im < 0 ∨ z.re ≤ -1 / 2) := by
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    refine ⟨(hLA k).symm.union (hCA hk).symm (Subset.antisymm (fun z ⟨h, h'⟩ => ?_)
      (singleton_subset_iff.2 ⟨(hLA k).left_mem, (hCA hk).right_mem⟩)), ?_⟩
    · rcases hCm hk h' with h' | rfl | h'
      · exact absurd h.1.1 h'.not_ge
      · linarith [show (k : ℝ) + 1 / 2 = -(k + 1 / 2) from h.2]
      · exact h'
    · rintro z (h | h)
      · rcases h.1.2.lt_or_eq with h' | h'
        · exact .inr (.inr ⟨h', .inr (by linarith [show z.re = -(k + 1 / 2) from h.2])⟩)
        · exact .inl (Complex.ext h.2 h')
      · rcases hCm hk h with h | rfl | rfl
        · exact .inr (.inr ⟨by linarith, .inl h⟩)
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨by norm_num, .inr (by simp only; linarith)⟩)
  have hγd (j k : ℕ) (hj : j < k) (hk : k < n) : Disjoint (L j ∪ C j) (L k ∪ C k) := by
    have hjk : (j : ℝ) < k := Nat.cast_lt.2 hj
    have hLC (i l : ℕ) (hl : l < n) (hil : i ≠ l) {z : ℂ} (h : z ∈ L i) (h' : z ∈ C l) : False := by
      have e' : z.re = -(i + 1 / 2) := h.2
      rcases hCm hl h' with h' | rfl | rfl
      · exact h'.not_ge h.1.1
      · linarith [(i.cast_nonneg : (0 : ℝ) ≤ i), (l.cast_nonneg : (0 : ℝ) ≤ l)]
      · exact hil (by simpa using e'.symm)
    rw [disjoint_left]
    rintro z (h | h) (h' | h')
    · linarith [h.2.symm.trans h'.2]
    · exact hLC j k hk hj.ne h h'
    · exact hLC k j (hj.trans hk) hj.ne' h' h
    · obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨w', hw', e'⟩ := h'
      obtain rfl : w' = w := add_left_injective _ e'
      exact disjoint_left.1 (hd j k hj hk) hw hw'
  obtain ⟨B, h₁, h₂, h₃, h₄⟩ := exists_homeomorph_bent_segments hγ hγd
  have e₁ (z : ℂ) : (z + (1 / 2 + 2 * I)).re = z.re + 1 / 2 := by simp
  have e₂ (z : ℂ) : (z + (1 / 2 + 2 * I)).im = z.im + 2 := by simp
  have e₃ (z : ℂ) : (z + (n - 1 / 2 - 2 * I)).im = z.im - 2 := by simp; ring
  refine ⟨(Homeomorph.addRight (1 / 2 + 2 * I)).trans
    (B.trans (Homeomorph.addRight (n - 1 / 2 - 2 * I))), fun z hx hy => ?_, fun z hz => ?_,
    fun k hk y hy => ?_, ?_⟩
  · simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight]
    rw [h₁ _ (by rw [e₁]; linarith) (by rw [e₂]; linarith)]
    ring
  · simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight]
    rw [e₃]
    linarith [h₂ (z + (1 / 2 + 2 * I))
      (hz.symm.imp (fun h => by rw [e₂]; linarith) fun h => by rw [e₂]; linarith)]
  · simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight]
    rw [e₃]
    linarith [h₃ (⟨k, y⟩ + (1 / 2 + 2 * I)) (by rw [e₁]; positivity) (by rw [e₂]; linarith)]
  · have hU : (fun z => z + (1 / 2 + 2 * I)) '' {z : ℂ | z.im ∈ Icc (-4) (-2) ∧ ∃ k < n, z.re = k} =
        ⋃ k < n, segment ℝ (⟨k + 1 / 2, -2⟩ : ℂ) ⟨k + 1 / 2, 0⟩ := by
      ext z
      have h (k : ℕ) := mem_segment_iff (p := ⟨k + 1 / 2, -2⟩) (q := ⟨k + 1 / 2, 0⟩) (z := z)
        (by norm_num)
      have h₁ : (z + -(1 / 2 + 2 * I)).im = z.im - 2 := by simp; ring
      have h₂ : (z + -(1 / 2 + 2 * I)).re = z.re - 1 / 2 := by simp; ring
      rw [image_add_right]
      simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, exists_prop, h, h₁, h₂]
      constructor
      · rintro ⟨h, k, hk, h'⟩
        exact ⟨k, hk, by linarith [h.1], by linarith [h.2], by linear_combination 2 * h'⟩
      · rintro ⟨k, hk, h, h', h''⟩
        exact ⟨⟨by linarith, by linarith⟩, k, hk, by linear_combination h'' / 2⟩
    have hV : (fun z => z + (n - 1 / 2 - 2 * I)) '' ⋃ k < n, (L k ∪ C k) =
        {z : ℂ | z.im ∈ Icc (-2) 0 ∧ ∃ k < n, z.re = k} ∪ {z | z + 2 * I ∈ drawing (arcs s)} := by
      ext z
      have h₁ : (z + -(n - 1 / 2 - 2 * I)).im = z.im + 2 := by simp
      have h₂ : (z + -(n - 1 / 2 - 2 * I)).re = z.re - n + 1 / 2 := by simp; ring
      have h₃ : z + -(n - 1 / 2 - 2 * I) + -(1 / 2 - n) = z + 2 * I := by ring
      have h₄ {k : ℕ} (hk : k < n) : ((n - 1 - k : ℕ) : ℝ) = n - 1 - k := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [image_add_right, hb]
      simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, exists_prop, mem_union, L, C, graph,
        image_add_right, h₁, h₂, h₃]
      constructor
      · rintro ⟨k, hk, ⟨h, h'⟩ | h⟩
        · exact .inl ⟨⟨by linarith [h.1], by linarith [h.2]⟩, n - 1 - k, by omega,
            by rw [h₄ hk]; linarith⟩
        · exact .inr ⟨k, hk, h⟩
      · rintro (⟨h, k, hk, h'⟩ | ⟨k, hk, h⟩)
        · exact ⟨n - 1 - k, by omega, .inl ⟨⟨by linarith [h.1], by linarith [h.2]⟩,
            by rw [h₄ hk]; linarith⟩⟩
        · exact ⟨k, hk, .inr h⟩
    rw [← hV, ← iUnion₂_congr h₄, ← image_iUnion₂, ← hU, image_image, image_image]
    rfl

end Skein.PlanarWebSignature
