/-
Colours of the faces of a web drawn in the lower half plane.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Layers

/-!
# Colours of the faces of a web

The faces of a web drawn in the lower half plane are coloured so that the two sides of each strand
have different colours. The colours along the real line are found from the layers of the web, the
lowest first.

## Main definitions

* `Skein.WebDrawing.Numbers.IsRow`: the rows of colours found from the pieces.

## Main results

* `Skein.WebDrawing.Numbers.isRow_iff`: they are the colours of the faces along the real line.
* `Skein.PlanarWebSignature.isRow_concat_iff`: the rows when a layer is put on top.
-/

open Set Topology

namespace Skein.WebDrawing.Numbers

variable {C : Type*} {W : Numbers}

variable (W) in
/-- The colours of the gaps along the real line, when the colours go on beside the pieces and are
different on the two sides of each strand. -/
def IsRow (γ : ℕ → C) : Prop :=
  ∃ g : ℕ → ℕ → C, W.IsColouring g ∧ (∀ i, g 0 i = g 0 0) ∧
    (∀ j < W.length, ∀ i < W.width (j + 1), g (j + 1) i ≠ g (j + 1) (i + 1)) ∧ g W.length = γ

/-- A point of a strand lies in the regions on its two sides. -/
theorem mem_region_of_strand {L i : ℕ} {z : ℂ} (h₀ : -1 ≤ z.im - W.height L)
    (h₁ : z.im - W.height L ≤ 1) (hz : z.re = W.strand L i (z.im - W.height L)) :
    z ∈ W.region L i ∧ z ∈ W.region L (i + 1) := by
  have h := strand_mono (W.low_mono L) (W.up_mono (L - 1)) h₀ h₁
  refine ⟨⟨.inr h₀, h₁, fun s hs => ?_, fun s _ hs => ?_⟩,
    .inr h₀, h₁, fun s hs => ?_, fun s _ hs => ?_⟩
  · exact (h hs.le).trans_eq hz.symm
  · exact hz.trans_le (h hs)
  · exact (h (Nat.lt_succ_iff.1 hs)).trans_eq hz.symm
  · exact hz.trans_le (h (by omega))

/-- Each point of a drawing without isolated pieces has a strand beside it. -/
theorem exists_mem_region (hW : ∀ j < W.length, 0 < W.lower j + W.upper j) {z : ℂ}
    (hz : z ∈ W.drawing) : z.im ≤ 0 ∧ ∃ j < W.length, ∃ i < W.width (j + 1),
      z ∈ W.region (j + 1) i ∧ z ∈ W.region (j + 1) (i + 1) := by
  obtain ⟨j, hj, h⟩ := hz
  have h₀ : W.height (j + 1) ≤ 0 := height_length (W := W) ▸ height_le_height.2 hj
  have e := W.height_succ j
  have hpred {i : ℕ} (hi : i < W.width j) : ∃ l, j = l + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => by simp [h, W.width_zero] at hi
  obtain rfl | ⟨h₁, h₂, i, hi, h⟩ | ⟨h₁, h₂, i, hi, h⟩ := h
  · refine ⟨by simp only [point]; linarith, ?_⟩
    have hw := W.width_eq j hj
    have hw' := W.width_succ j hj
    rcases (W.upper j).eq_zero_or_pos with hu | hu
    · have := hW j hj
      obtain ⟨l, rfl⟩ := hpred (i := W.left j) (by omega)
      exact ⟨l, by omega, W.left (l + 1), by omega,
        (point_mem_region_iff hj (by omega)).2 (by omega),
        (point_mem_region_iff hj (by omega)).2 (by omega)⟩
    · exact ⟨j, hj, W.left j, by omega, (point_mem_region_succ_iff hj (by omega)).2 (by omega),
        (point_mem_region_succ_iff hj (by omega)).2 (by omega)⟩
  · refine ⟨by linarith, ?_⟩
    obtain ⟨l, rfl⟩ := hpred hi
    exact ⟨l, by omega, i, hi, mem_region_of_strand (by linarith) (by linarith)
      (by rw [strand, strand_of_nonneg (by linarith), h])⟩
  · exact ⟨by linarith, j, hj, i, hi, mem_region_of_strand (by linarith) (by linarith)
      (by rw [strand, strand_of_nonpos (by linarith), h, Nat.add_sub_cancel])⟩

/-- The gaps on the right of all strands are one. -/
theorem gap_mem_region_min (L i : ℕ) : W.gap L i ∈ W.region L (min i (W.width L)) := by
  obtain ⟨h₀, h₁, h₂⟩ := W.gap_mem_region L i
  exact ⟨h₀, h₁, fun s hs => h₂.1 s (by omega), fun s hs hs' => h₂.2 s hs (by omega)⟩

/-- **The colours of the faces.** The rows of colours found from the pieces are those of the faces
along the real line, when each point of the drawing has points of different colours near it. -/
theorem isRow_iff (hW : ∀ j < W.length, 0 < W.lower j + W.upper j) {γ : ℕ → C} :
    W.IsRow γ ↔ ∃ c : ℂ → C,
      (∀ F ⊆ {z | z.im ≤ 0} \ W.drawing, IsPreconnected F → ∀ p ∈ F, ∀ q ∈ F, c p = c q) ∧
      (∀ z ∈ W.drawing, ∀ U ∈ 𝓝 z, ∃ p ∈ U ∩ ({z | z.im ≤ 0} \ W.drawing),
        ∃ q ∈ U ∩ ({z | z.im ≤ 0} \ W.drawing), c p ≠ c q) ∧ ∀ i : ℕ, γ i = c (i - 1 / 2) := by
  have hgap (i : ℕ) : (i - 1 / 2 : ℂ) = W.gap W.length i :=
    Complex.ext (by simp [gap]) (by simp [gap, height_length])
  constructor
  · rintro ⟨g, hg, h₀, hne, rfl⟩
    have hreg (z : ℂ) : ∃ c, z.im ≤ 0 →
        ∃ L ≤ W.length, ∃ i ≤ W.width L, z ∈ W.region L i ∧ g L i = c := by
      by_cases hz : z.im ≤ 0
      · obtain ⟨L, hL, i, hi, h⟩ := exists_region hz
        exact ⟨_, fun _ => ⟨L, hL, i, hi, h, rfl⟩⟩
      · exact ⟨g 0 0, fun h => absurd h hz⟩
    choose c hc using hreg
    have hc' {z : ℂ} {L i : ℕ} (hL : L ≤ W.length) (hi : i ≤ W.width L) (hz : z ∈ W.outside)
        (h : z ∈ W.region L i) : c z = g L i := by
      obtain ⟨L', hL', i', hi', h', e⟩ := hc z hz.1
      exact e ▸ hg.eq_of_mem hL' hL hi' hi hz h' h
    have hF : ∀ F ⊆ {z | z.im ≤ 0} \ W.drawing, IsPreconnected F → ∀ p ∈ F, ∀ q ∈ F, c p = c q := by
      intro F hF hF' p hp q hq
      obtain ⟨L, hL, i, hi, h, e⟩ := hc p (hF hp).1
      obtain ⟨L', hL', i', hi', e', h'⟩ := mem_regions_iff.1
        ((hg.subset_regions hF' hF hp (mem_regions_iff.2 ⟨L, hL, i, hi, e, h⟩)).1 hq)
      rw [hc' hL' hi' (hF hq) h', e']
    refine ⟨c, hF, fun z hz U hU => ?_, fun i => ?_⟩
    · obtain ⟨hz₀, j, hj, i, hi, h₁, h₂⟩ := exists_mem_region hW hz
      have key {i : ℕ} (hi : i ≤ W.width (j + 1)) (h : z ∈ W.region (j + 1) i) :
          ∃ p ∈ U ∩ ({z | z.im ≤ 0} \ W.drawing), c p = g (j + 1) i := by
        have hl : Continuous (AffineMap.lineMap (k := ℝ) z (W.gap (j + 1) i)) :=
          (ContinuousAffineMap.lineMap (R := ℝ) z _).continuous
        have hU' := hl.continuousAt.preimage_mem_nhds (x := 0) (by simpa using hU)
        obtain ⟨s, hs, hsU⟩ := ((nhdsGT_neBot (0 : ℝ)).nonempty_of_mem (Filter.inter_mem
          (Ioc_mem_nhdsGT one_pos) (mem_nhdsWithin_of_mem_nhds hU')))
        refine ⟨_, ⟨hsU, lineMap_gap_mem hj hz₀ h hs⟩, ?_⟩
        rw [← hc' hj hi (gap_mem hj i) (gap_mem_region _ i)]
        refine hF (AffineMap.lineMap z (W.gap (j + 1) i) '' Ioc (0 : ℝ) 1) ?_
          (isPreconnected_Ioc.image _ hl.continuousOn) _ ⟨s, hs, rfl⟩ _
          ⟨1, right_mem_Ioc.2 one_pos, by simp⟩
        rintro _ ⟨t, ht, rfl⟩
        exact lineMap_gap_mem hj hz₀ h ht
      obtain ⟨p, hp, hp'⟩ := key hi.le h₁
      obtain ⟨q, hq, hq'⟩ := key hi h₂
      exact ⟨p, hp, q, hq, hp' ▸ hq' ▸ hne j hj i hi⟩
    · rw [hgap, hc' le_rfl (min_le_right i _) (gap_mem le_rfl i) (gap_mem_region_min _ i)]
      rcases le_total i (W.width W.length) with h | h
      · rw [min_eq_left h]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [min_eq_right h, hg.apply_width_add le_rfl, h₀, ← hg.apply_width_add le_rfl, add_zero]
  · rintro ⟨c, hc, hne, hγ⟩
    have hc' {z : ℂ} {L i : ℕ} (hL : L ≤ W.length) (hz : z ∈ W.outside) (h : z ∈ W.region L i) :
        c z = c (W.gap L i) :=
      hc _ (connectedComponentIn_subset _ z) isPreconnected_connectedComponentIn _
        (mem_connectedComponentIn hz) _ ((gap_mem_face_iff hL hz h).2 (mem_connectedComponentIn hz))
    refine ⟨fun L i => c (W.gap L (min i (W.width L))), fun j hj => ?_, fun i => ?_,
      fun j hj i hi => ?_, ?_⟩
    · have hw := W.width_eq j hj
      have hw' := W.width_succ j hj
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨h₁, h₂, h₃⟩ := mem_region_of_place hj (.inl ⟨hi, rfl, rfl⟩)
        beta_reduce
        rw [min_eq_left (by omega : i ≤ W.width j), min_eq_left (by omega : i ≤ W.width (j + 1)),
          ← hc' hj.le h₁ h₂, ← hc' (L := j + 1) hj h₁ h₃]
      · obtain ⟨h₁, h₂, h₃⟩ := mem_region_of_place hj
          (.inr ⟨min i (W.left j + W.right j), by omega, rfl, rfl, rfl⟩)
        beta_reduce
        rw [(by omega : min (i + W.upper j) (W.width (j + 1)) =
            min i (W.left j + W.right j) + W.upper j),
          (by omega : min (i + W.lower j) (W.width j) = min i (W.left j + W.right j) + W.lower j),
          ← hc' hj.le h₁ h₂, ← hc' (L := j + 1) hj h₁ h₃]
    · simp [W.width_zero]
    · beta_reduce
      rw [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
      intro e
      let z : ℂ := ⟨i, W.height (j + 1)⟩
      have hz : z.im - W.height (j + 1) = 0 := sub_self _
      have hstr (s : ℕ) : W.strand (j + 1) s (z.im - W.height (j + 1)) = s := by
        rw [hz, strand, strand_of_nonneg le_rfl, sub_zero, one_mul, zero_mul, add_zero]
      have hzr (L s : ℕ) (h : z ∈ W.region L s) : L = j + 1 ∧ (s = i ∨ s = i + 1) := by
        obtain ⟨h₀, h₁, h₂, h₃⟩ := h
        have h₀ : L = 0 ∨ W.height L < W.height (j + 2) :=
          h₀.imp_right fun h => by rw [height_succ (j + 1)]; linarith
        have h₁ : W.height (j + 1) < W.height (L + 1) := by rw [height_succ L]; linarith
        rw [height_lt_height] at h₀ h₁
        obtain rfl : L = j + 1 := by omega
        have h₂ := h₂ (s - 1)
        have h₃ := h₃ s
        rw [← strand, hstr, Nat.cast_le] at h₂ h₃
        omega
      have hzd : z ∈ W.drawing := mem_drawing_of_strand (L := j + 1) hj hi (by rw [hz]; norm_num)
        (by rw [hz]; norm_num) (im_gap_nonpos (L := j + 1) hj 0) (hstr i).symm
      let far (L s : ℕ) : Prop := ¬ (L = j + 1 ∧ (s = i ∨ s = i + 1))
      have hU : (W.regions far)ᶜ ∈ 𝓝 z := (isClosed_regions far).isOpen_compl.mem_nhds fun h => by
        obtain ⟨L, -, s, -, h₁, h₂⟩ := mem_regions_iff.1 h
        exact h₁ (hzr L s h₂)
      have key {p : ℂ} (hp : p ∈ (W.regions far)ᶜ) (hp' : p ∈ {z | z.im ≤ 0} \ W.drawing) :
          c p = c (W.gap (j + 1) i) := by
        obtain ⟨L, hL, s, hs, h⟩ := exists_region hp'.1
        by_cases h' : L = j + 1 ∧ (s = i ∨ s = i + 1)
        · obtain ⟨rfl, rfl | rfl⟩ := h'
          · exact hc' hj hp' h
          · exact (hc' hj hp' h).trans e.symm
        · exact absurd (mem_regions_iff.2 ⟨L, hL, s, hs, h', h⟩) hp
      obtain ⟨p, hp, q, hq, h⟩ := hne z hzd _ hU
      exact h ((key hp.1 hp.2).trans (key hq.1 hq.2).symm)
    · funext i
      rw [hγ, hgap, hc' le_rfl (gap_mem le_rfl i) (gap_mem_region_min _ i)]

end Skein.WebDrawing.Numbers

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} {C : Type*}

/-- A web without layers has one face. -/
theorem isRow_nil_iff {t : List S.Colour} (h : S.IsWeb [] t []) {γ : ℕ → C} :
    (numbers ⟨[], h⟩).IsRow γ ↔ ∀ i, γ i = γ 0 := by
  constructor
  · rintro ⟨g, -, h, -, rfl⟩
    exact h
  · exact fun h => ⟨fun _ => γ, fun j hj => absurd hj (Nat.not_lt_zero j), h,
      fun j hj => absurd hj (Nat.not_lt_zero j), rfl⟩

/-- The faces beside the piece of a new layer go on. -/
theorem isRow_concat_iff {m t : List S.Colour} {d : List S.Layer} {x : S.Layer}
    (h : S.IsWeb [] t (d ++ [x])) (h' : S.IsWeb [] m d) {γ' : ℕ → C} :
    (numbers ⟨d ++ [x], h⟩).IsRow γ' ↔ ∃ γ, (numbers ⟨d, h'⟩).IsRow γ ∧
      WebDrawing.Continues x.1.length x.2.1.dom.length x.2.1.cod.length γ γ' ∧
      ∀ i < x.1.length + x.2.1.cod.length + x.2.2.length, γ' i ≠ γ' (i + 1) := by
  have hold {j : ℕ} (hj : j < d.length) : (d ++ [x])[j]? = d[j]? := List.getElem?_append_left hj
  have hnew : (d ++ [x])[d.length]? = some x := List.getElem?_concat_length
  constructor
  · rintro ⟨g, hg, h₀, hne, rfl⟩
    have hl : d.length < (d ++ [x]).length := by simp
    have h₁ := hg d.length hl
    have h₂ := hne d.length hl
    simp only [numbers, levelWord, hnew, Option.elim_some] at h₁ h₂
    refine ⟨g d.length, ⟨g, fun j hj => ?_, h₀, fun j hj => ?_, rfl⟩, ?_, ?_⟩
    · have h₁ := hg j (hj.trans hl)
      simp only [numbers, hold hj] at h₁
      exact h₁
    · have h₁ := hne j (hj.trans hl)
      simp only [numbers, levelWord, hold hj] at h₁
      exact h₁
    · simpa [numbers] using h₁
    · simpa [numbers, Nat.add_assoc] using h₂
  · rintro ⟨_, ⟨g, hg, h₀, hne, rfl⟩, h₁, h₂⟩
    have hlen {j : ℕ} (hj : j < (d ++ [x]).length) : j < d.length ∨ j = d.length :=
      Nat.lt_succ_iff_lt_or_eq.1 (hj.trans_eq (by simp))
    refine ⟨fun L => if L ≤ d.length then g L else γ', fun j hj => ?_, fun i => ?_,
      fun j hj => ?_, ?_⟩
    · obtain hj | rfl := hlen hj
      · have h₁ := hg j hj
        simp only [numbers] at h₁
        simpa only [numbers, hold hj, if_pos hj.le, if_pos (Nat.succ_le_of_lt hj)] using h₁
      · simpa [numbers, hnew] using h₁
    · simpa using h₀ i
    · obtain hj | rfl := hlen hj
      · have h₂ := hne j hj
        simp only [numbers, levelWord] at h₂
        simpa only [numbers, levelWord, hold hj, if_pos (Nat.succ_le_of_lt hj)] using h₂
      · simpa [numbers, levelWord, hnew, Nat.add_assoc] using h₂
    · simp [numbers]

end Skein.PlanarWebSignature
