import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CutParts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.FineCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Leaf
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.LevelComponent
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerLines

/-!
# The components of a cut below the height as leaves

A component of the edge of a fine cut below the small height whose points with non-positive cut
suture function have feet in the open plus part has all its feet there. If it reaches the height
only on one side of the sheet, its feet with the strip up to the rim are the closure of a coherent
leaf, so without bad leaves its Euler characteristic is negative.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsFine.sign_pos_of_component`
* `Canon.Sutured.CutCollar.Bounds.IsFine.exists_leaf_component`, `eulerChar_component_neg`
-/

noncomputable section

open Set Function Topology Filter Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ}

namespace Bounds.IsFine

variable [T2Space N] {B : C.Bounds} {c ε : ℝ} (hB : B.IsFine c ε)
include hB

/-- A preconnected set of points of large gauge through the foot of a point of a component below
the height consists of feet of the component. -/
theorem subset_feet_component (hφ : P.IsSheet φ) {z₀ z : N}
    (hz : z ∈ connectedComponentIn (P.cutBelow φ c ε) z₀) {x : P.edge}
    (hx : C.IsFootOf c ε x z) {S : Set P.edge} (hS : IsPreconnected S) (hxS : x ∈ S)
    (hSG : ∀ y ∈ S, ε / c ≤ cutGauge φ y.1) :
    S ⊆ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀) := fun y hy => by
  obtain ⟨w, hw⟩ := hB.toIsThin.exists_point_of_foot hφ (hSG y hy)
  refine ⟨w, ?_, hw⟩
  rw [connectedComponentIn_eq hz]
  exact (hB.toIsThin.isPreconnected_points hφ hS hSG).subset_connectedComponentIn ⟨x, hxS, hx⟩
    (fun v ⟨_, _, hv⟩ => hv.mem_cutBelow) ⟨y, hy, hw⟩

/-- A line of the window outside the rim level, on one side, stays among the feet of a component. -/
theorem window_mem_feet_component (hφ : P.IsSheet φ) {z₀ : N} {l : P.rim φ}
    {s s' : Ioo (-1 : ℝ) 1}
    (h : C.window (l, s) ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀))
    (hside : 0 < s.1 * s'.1) (hs' : C.rimLevel c ε ≤ |s'.1|) :
    C.window (l, s') ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀) := by
  obtain ⟨z, hz, hx⟩ := h
  have hs : C.rimLevel c ε ≤ |s.1| := by
    by_contra hlt
    have h1 := hB.toIsThin.cutGauge_window_le_iff hφ l s
    have h2 := hB.toIsThin.le_cutGauge_of_foot hx
    exact (not_le.1 hlt).ne (h1.2.1 (le_antisymm (h1.1.2 (not_le.1 hlt).le) h2))
  have hseg : IsPreconnected ((↑) ⁻¹' uIcc s.1 s'.1 : Set (Ioo (-1 : ℝ) 1)) :=
    IsInducing.subtypeVal.isPreconnected_image.1 (by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 (ordConnected_Ioo.uIcc_subset s.2 s'.2)]
      exact isPreconnected_uIcc)
  refine hB.subset_feet_component hφ hz hx
    (S := (fun r : Ioo (-1 : ℝ) 1 => C.window (l, r)) ''
      (Subtype.val ⁻¹' uIcc s.1 s'.1 : Set (Ioo (-1 : ℝ) 1)))
    (hseg.image _
      (C.isOpenEmbedding_window.continuous.comp (Continuous.prodMk_right l)).continuousOn)
    (mem_image_of_mem _ left_mem_uIcc) ?_ (mem_image_of_mem _ right_mem_uIcc)
  rintro _ ⟨r, hr, rfl⟩
  refine hB.toIsThin.le_cutGauge_window hφ ?_
  rcases mul_pos_iff.1 hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1] at hs
    rw [abs_of_pos h2] at hs'
    rcases mem_uIcc.1 (show r.1 ∈ uIcc s.1 s'.1 from hr) with h | h
    · exact le_trans (hs.trans h.1) (le_abs_self _)
    · exact le_trans (hs'.trans h.1) (le_abs_self _)
  · rw [abs_of_neg h1] at hs
    rw [abs_of_neg h2] at hs'
    rcases mem_uIcc.1 (show r.1 ∈ uIcc s.1 s'.1 from hr) with h | h
    · exact le_trans (hs'.trans (neg_le_neg h.2)) (neg_le_abs _)
    · exact le_trans (hs.trans (neg_le_neg h.2)) (neg_le_abs _)

/-- If the points of a component below the height with non-positive cut suture function have feet
of positive suture function, all its points have. -/
theorem sign_pos_of_component (hφ : P.IsSheet φ) {z₀ : N}
    (h : ∀ z ∈ connectedComponentIn (P.cutBelow φ c ε) z₀, P.cutSign φ z ≤ 0 →
      ∀ x, C.IsFootOf c ε x z → 0 < P.sign x.1)
    {x : P.edge} (hx : x ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀)) :
    0 < P.sign x.1 := by
  by_contra hle
  rw [not_lt] at hle
  have hm := C.margin_pos
  have hw := C.width_pos
  -- first leave the rim, then go down the band
  obtain ⟨x', hx', hle', hout⟩ : ∃ x', x' ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀)
      ∧ P.sign x'.1 ≤ 0 ∧ (x' ∈ range C.window → C.width / 4 ≤ |(φ x'.1).im|) := by
    by_cases hxw : x ∈ range C.window
    swap
    · exact ⟨x, hx, hle, fun h => absurd h hxw⟩
    obtain ⟨⟨l, s⟩, rfl⟩ := hxw
    have hr := hB.toIsThin.rimLevel_pos_lt
    have hs0 : s.1 ≠ 0 := fun h0 => by
      obtain ⟨z, -, hz⟩ := hx
      have h1 := hB.toIsThin.le_cutGauge_of_foot hz
      have h2 := (hB.toIsThin.cutGauge_window_le_iff hφ l s)
      have h3 := h2.2.1 (le_antisymm (h2.1.2 (by rw [h0, abs_zero]; exact hr.1.le)) h1)
      rw [h0, abs_zero] at h3
      exact hr.1.ne h3
    obtain ⟨s', hss, hs'⟩ : ∃ s' : Ioo (-1 : ℝ) 1, 0 < s.1 * s'.1 ∧ |s'.1| = 3 / 4 := by
      rcases lt_or_gt_of_ne hs0 with h | h
      · exact ⟨⟨-(3 / 4), by norm_num⟩, mul_pos_of_neg_of_neg h (by norm_num), by norm_num⟩
      · exact ⟨⟨3 / 4, by norm_num⟩, mul_pos h (by norm_num), by norm_num⟩
    refine ⟨_, hB.window_mem_feet_component hφ hx hss (by rw [hs']; linarith [hr.2]), ?_,
      fun _ => by rw [C.im_window, abs_mul, abs_of_pos hw, hs']; linarith⟩
    rw [← not_lt, C.sign_window_pos_iff] at hle ⊢
    exact hle
  obtain ⟨x'', hx'', hlow, hout'⟩ :
      ∃ y, y ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀) ∧
        P.sign y.1 < -(C.margin / 4) ∧ (y ∈ range C.window → C.width / 4 ≤ |(φ y.1).im|) := by
    rcases lt_or_ge (P.sign x'.1) (-(C.margin / 4)) with h | h
    · exact ⟨x', hx', h, hout⟩
    obtain ⟨⟨a, r⟩, rfl⟩ := C.mem_range_band x' (abs_lt.2 ⟨by linarith, by linarith⟩)
    obtain ⟨z, hz, hxz⟩ := hx'
    have hconst : ∀ r',
        (C.band (a, r') ∈ range C.window → C.width / 4 ≤ |(φ (C.band (a, r')).1).im|)
        ∧ ε / c ≤ cutGauge φ (C.band (a, r')).1 := fun r' => by
      by_cases hw' : C.band (a, r') ∈ range C.window
      · have he := C.apply_band_eq (s' := r) hw'
        have hin : C.band (a, r) ∈ range C.window := by
          rw [C.mem_range_window_iff] at hw' ⊢
          rwa [he]
        exact ⟨fun _ => by rw [← he]; exact hout hin, by
          simp only [cutGauge, ← he]
          exact hB.toIsThin.le_cutGauge_of_foot hxz⟩
      · exact ⟨fun h => absurd h hw', (hB.toIsThin.div_lt_cutGauge hw').le⟩
    have := Subtype.preconnectedSpace (isPreconnected_Ioo (a := (-1 : ℝ)) (b := 1))
    refine ⟨C.band (a, ⟨-(1 / 2), by norm_num⟩), hB.subset_feet_component hφ hz hxz
      (S := (fun r' => C.band (a, r')) '' univ) (isPreconnected_univ.image _
        (C.isOpenEmbedding_band.continuous.comp (Continuous.prodMk_right a)).continuousOn)
      (mem_image_of_mem _ (mem_univ r))
      (by rintro _ ⟨r', -, rfl⟩; exact (hconst r').2) (mem_image_of_mem _ (mem_univ _)), ?_,
      (hconst _).1⟩
    rw [C.sign_band]
    show C.margin * -(1 / 2) < _
    linarith
  obtain ⟨z, hz, t, ht, hzt⟩ := hx''
  refine (h z hz ?_ x'' ⟨t, ht, hzt⟩).not_ge (by linarith)
  by_contra hpos
  have h1 := (hB.toIsThin.cutSign_nonneg_iff_outer hφ ht hout').1 (hzt ▸ (not_le.1 hpos).le)
  linarith [(abs_le.1 (hB.toIsThin.abs_crossLevel_le hφ ht hout')).1]

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- The feet of a component below the height are relatively open among the points of large
gauge. -/
theorem exists_isOpen_feet_component (hφ : P.IsSheet φ) {z₀ : N}
    (hz₀ : z₀ ∈ P.cutBelow φ c ε) :
    ∃ O : Set P.edge, IsOpen O ∧ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀) =
      {x | ε / c ≤ cutGauge φ x.1} ∩ O := by
  have hBt := hB.toIsThin
  obtain ⟨-, U, hU, hFU⟩ := (hB.isLevelPart_below hφ).exists_isOpen_component (x := z₀) hz₀
  have hFG := connectedComponentIn_subset (P.cutBelow φ c ε) z₀
  obtain ⟨fG, hfG⟩ := hBt.exists_homeomorph_feet hφ (F := P.cutBelow φ c ε) subset_rfl
  have hGfeet : C.feet c ε (P.cutBelow φ c ε) = {x | ε / c ≤ cutGauge φ x.1} := Set.ext fun x =>
    ⟨fun ⟨_, _, hz⟩ => hBt.le_cutGauge_of_foot hz, fun hx =>
      let ⟨z, hz⟩ := hBt.exists_point_of_foot hφ hx
      ⟨z, hz.mem_cutBelow, hz⟩⟩
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
    ((hU.preimage (continuous_subtype_val (p := (· ∈ P.cutBelow φ c ε)))).preimage
      fG.symm.continuous)
  refine ⟨O, hO, Set.ext fun x => ⟨fun ⟨z, hz, hxz⟩ => ?_, fun ⟨hx, hxO⟩ => ?_⟩⟩
  · refine ⟨hBt.le_cutGauge_of_foot hxz, ?_⟩
    have hxG : x ∈ C.feet c ε (P.cutBelow φ c ε) := ⟨z, hFG hz, hxz⟩
    have hzx : fG.symm ⟨x, hxG⟩ = ⟨z, hFG hz⟩ := Subtype.ext (hBt.point_unique
      (by simpa using hfG (fG.symm ⟨x, hxG⟩)) hxz)
    exact hOe.symm.subset (show (fG.symm ⟨x, hxG⟩).1 ∈ U by rw [hzx]; exact (hFU.subset hz).2)
  · have hxG : x ∈ C.feet c ε (P.cutBelow φ c ε) := hGfeet.symm.subset hx
    have hin : (fG.symm ⟨x, hxG⟩).1 ∈ U := hOe.subset
      (show (⟨x, hxG⟩ : C.feet c ε (P.cutBelow φ c ε)).1 ∈ O from hxO)
    exact ⟨_, hFU.symm.subset ⟨(fG.symm ⟨x, hxG⟩).2, hin⟩, by simpa using hfG (fG.symm ⟨x, hxG⟩)⟩

/-- A component below the height with feet of positive suture function that reaches the height on
one side of the sheet only lies over a leaf in the plus part that touches the rim from that side
only, with the Euler characteristic of its closure. -/
theorem exists_leaf_component (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ) {z₀ : N}
    (hσ : ∀ x ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀), 0 < P.sign x.1)
    {e : ℝ} (he : e = 1 ∨ e = -1)
    (hside : ∀ z ∈ connectedComponentIn (P.cutBelow φ c ε) z₀, P.height z = c →
      0 < e * (φ z).im)
    (htop : ∃ z ∈ connectedComponentIn (P.cutBelow φ c ε) z₀, P.height z = c) :
    ∃ (L : Set N) (χ : ℤ), P.IsLeaf φ L ∧
      (L ⊆ P.rPlus ∧ ∀ p ∈ P.rim φ ∩ closure L, ∀ᶠ y in 𝓝[L] p, 0 < e * (φ y).im) ∧
      (∀ x ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀), x.1 ∈ L) ∧
      HasEulerChar (connectedComponentIn (P.cutBelow φ c ε) z₀) χ ∧
      HasEulerChar (closure L) χ := by
  have hBt := hB.toIsThin
  have hw := C.width_pos
  set G := P.cutBelow φ c ε
  set F := connectedComponentIn G z₀
  set F' := C.feet c ε F
  set r₀ := C.rimLevel c ε
  have hr := hBt.rimLevel_pos_lt
  have hz₀ : z₀ ∈ G := connectedComponentIn_nonempty_iff.1 (htop.imp fun _ h => h.1)
  have hFG : F ⊆ G := connectedComponentIn_subset _ _
  have hLP := hB.isLevelPart_below hφ
  obtain ⟨hFc, -⟩ := hLP.exists_isOpen_component hz₀
  obtain ⟨χ, hχ, -⟩ := hLP.exists_hasEulerChar_component hN hz₀
  obtain ⟨f, hf⟩ := hBt.exists_homeomorph_feet hφ hFG
  have habs : |e * r₀| = r₀ := by
    have hr0 : 0 ≤ r₀ := hr.1.le
    rcases he with rfl | rfl <;> simp [abs_of_nonneg hr0]
  -- the shape of the feet in the window
  have hout : ∀ {l s}, C.window (l, s) ∈ F' → r₀ ≤ e * s.1 := by
    intro l s hls
    have hs : r₀ ≤ |s.1| := by
      obtain ⟨z, -, hz⟩ := hls
      have h1 := hBt.cutGauge_window_le_iff hφ l s
      by_contra hlt
      exact (not_le.1 hlt).ne (h1.2.1 (le_antisymm (h1.1.2 (not_le.1 hlt).le)
        (hBt.le_cutGauge_of_foot hz)))
    by_contra hneg
    have hes : e * s.1 < 0 := by
      rcases he with rfl | rfl
      · rcases abs_choice s.1 with h | h <;> linarith
      · rcases abs_choice s.1 with h | h <;> linarith
    have hes' : (-e * r₀) ∈ Ioo (-1 : ℝ) 1 := by
      rcases he with rfl | rfl <;> constructor <;> linarith [hr.2, hr.1]
    have hin := hB.window_mem_feet_component hφ (s' := ⟨-e * r₀, hes'⟩) hls
      (by show 0 < s.1 * (-e * r₀); rw [show s.1 * (-e * r₀) = (-(e * s.1)) * r₀ by ring]
          exact mul_pos (neg_pos.2 hes) hr.1)
      (le_of_eq (by
        show r₀ = |-e * r₀|
        rw [neg_mul, abs_neg, habs]))
    obtain ⟨z, hz, t, ht, hzt⟩ := hin
    have hHc : P.height z = c := by
      obtain ⟨x', hx', -, hxe⟩ := hBt.exists_foot (hFG hz)
      rw [hx'.foot_unique ⟨t, ht, hzt⟩] at hxe
      refine hxe.2 ((hBt.cutGauge_window_le_iff hφ l _).2.2 ?_)
      show |-e * r₀| = r₀
      rw [neg_mul, abs_neg, habs]
    have := hside z hz hHc
    rw [← hzt, C.apply_collar_window l _ ht.pos.le, C.im_window] at this
    rcases he with rfl | rfl <;> nlinarith [mul_pos hw hr.1]
  have hes : ∀ {r : ℝ}, 0 ≤ r → r < 1 → e * r ∈ Ioo (-1 : ℝ) 1 := fun {r} h1 h2 => by
    rcases he with rfl | rfl <;> constructor <;> linarith
  set a₀ : Ioo (-1 : ℝ) 1 := ⟨e * r₀, hes hr.1.le (by linarith [hr.2])⟩
  set A := {l : P.rim φ | C.window (l, a₀) ∈ F'}
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hline : ∀ {l : P.rim φ} {s : Ioo (-1 : ℝ) 1}, l ∈ A → r₀ ≤ e * s.1 →
      C.window (l, s) ∈ F' := fun {l s} hl hs => by
    refine hB.window_mem_feet_component hφ hl ?_ ?_
    · show 0 < e * r₀ * s.1
      nlinarith [hr.1, mul_le_mul_of_nonneg_left hs hr.1.le]
    · rcases he with rfl | rfl
      · exact hs.trans (by simpa using le_abs_self s.1)
      · exact hs.trans (by simpa using neg_le_abs s.1)
  have hbase : ∀ {l : P.rim φ} {s : Ioo (-1 : ℝ) 1}, C.window (l, s) ∈ F' → l ∈ A :=
    fun {l s} h => hB.window_mem_feet_component hφ h (by
      show 0 < s.1 * (e * r₀)
      nlinarith [hout h, hr.1]) (le_of_eq (by
      show r₀ = |e * r₀|
      exact habs.symm))
  have hσl : ∀ l ∈ A, 0 < P.sign l.1 := fun l hl => (C.sign_window_pos_iff l a₀).1 (hσ _ hl)
  obtain ⟨O, hO, hF'O⟩ := hB.exists_isOpen_feet_component hφ hz₀
  have hF'G : ∀ x ∈ F', ε / c ≤ cutGauge φ x.1 := fun x ⟨_, _, hz⟩ => hBt.le_cutGauge_of_foot hz
  have hAo : IsOpen A := by
    have : A = (fun l => C.window (l, a₀)) ⁻¹' O := Set.ext fun l => ⟨fun h => (hF'O.subset h).2,
      fun h => hF'O.symm.subset ⟨hBt.le_cutGauge_window hφ (le_of_eq (by
        show r₀ = |e * r₀|
        exact habs.symm)), h⟩⟩
    rw [this]
    exact hO.preimage (C.isOpenEmbedding_window.continuous.comp (Continuous.prodMk_left a₀))
  -- the leaf and its closure
  set X : Set P.edge := F' ∪ C.window '' (A ×ˢ {s | 0 < e * s.1})
  set X' : Set P.edge := F' ∪ C.window '' (A ×ˢ {s | 0 ≤ e * s.1 ∧ e * s.1 ≤ r₀})
  have hrimc : CompactSpace (P.rim φ) := compactSpace_rim hφ
  have hF'c : IsCompact F' := by
    have : CompactSpace F := isCompact_iff_compactSpace.1
      (hLP.isCompact.of_isClosed_subset hFc hFG)
    have := f.compactSpace
    exact isCompact_iff_compactSpace.2 this
  have hX'c : IsCompact X' := by
    refine hF'c.union (((IsClosed.isCompact ?_).prod ?_).image C.isOpenEmbedding_window.continuous)
    · exact hF'c.isClosed.preimage
        (C.isOpenEmbedding_window.continuous.comp (Continuous.prodMk_left a₀))
    · refine Subtype.isCompact_iff.2 ?_
      have him : (Subtype.val '' {s : Ioo (-1 : ℝ) 1 | 0 ≤ e * s.1 ∧ e * s.1 ≤ r₀}) =
          (fun r => e * r) '' Icc 0 r₀ := Set.ext fun r => by
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨e * s.1, hs, show e * (e * s.1) = s.1 by rw [← mul_assoc, hee, one_mul]⟩
        · rintro ⟨q, hq, rfl⟩
          refine ⟨⟨e * q, hes hq.1 (by linarith [hq.2, hr.2])⟩, ?_, rfl⟩
          show 0 ≤ e * (e * q) ∧ e * (e * q) ≤ r₀
          rwa [← mul_assoc, hee, one_mul]
      rw [him]
      exact isCompact_Icc.image (continuous_const.mul continuous_id)
  have hXX' : X ⊆ X' := by
    rintro x (hx | ⟨⟨l, s⟩, ⟨hl, hs⟩, rfl⟩)
    · exact .inl hx
    · rcases le_total (e * s.1) r₀ with h | h
      · exact .inr ⟨(l, s), ⟨hl, (show 0 < e * s.1 from hs).le, h⟩, rfl⟩
      · exact .inl (hline hl h)
  have hoff : ∀ x ∈ X, φ x.1 ≠ 1 := by
    rintro x (hx | ⟨⟨l, s⟩, ⟨-, hs⟩, rfl⟩) h1
    · have h2 := hF'G x hx
      rw [cutGauge, h1, sub_self, map_zero] at h2
      exact h2.not_gt (div_pos hB.width_pos hB.height_pos)
    · have h2 := C.im_window l s
      rw [h1, Complex.one_im] at h2
      have : s.1 = 0 := by simpa [hw.ne'] using h2.symm
      rw [mem_ofPred_eq, this, mul_zero] at hs
      exact lt_irrefl _ hs
  have hX'σ : ∀ x ∈ X', 0 < P.sign x.1 := by
    rintro x (hx | ⟨⟨l, s⟩, ⟨hl, -⟩, rfl⟩)
    · exact hσ x hx
    · exact (C.sign_window_pos_iff l s).2 (hσl l hl)
  have hXo : IsOpen X := by
    have : X = ({x | ε / c < cutGauge φ x.1} ∩ O) ∪ C.window '' (A ×ˢ {s | 0 < e * s.1}) := by
      refine Subset.antisymm ?_ ?_
      · rintro x (hx | hx)
        · rcases (hF'G x hx).lt_or_eq with h | h
          · exact .inl ⟨h, (hF'O.subset hx).2⟩
          · have hxw : x ∈ range C.window := by
              by_contra hno
              exact (hBt.div_lt_cutGauge hno).ne h
            obtain ⟨⟨l, s⟩, rfl⟩ := hxw
            exact .inr ⟨(l, s), ⟨hbase hx, lt_of_lt_of_le hr.1 (hout hx)⟩, rfl⟩
        · exact .inr hx
      · rintro x (⟨h1, h2⟩ | hx)
        · exact .inl (hF'O.symm.subset ⟨(le_of_lt h1 : ε / c ≤ cutGauge φ x.1), h2⟩)
        · exact .inr hx
    rw [this]
    exact ((isOpen_lt continuous_const ((contMDiff_cutGauge hφ.contMDiff).continuous.comp
      continuous_subtype_val)).inter hO).union (C.isOpenEmbedding_window.isOpenMap _
        (hAo.prod (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val))))
  have hX'X : ∀ x ∈ X', φ x.1 ≠ 1 → x ∈ X := by
    rintro x (hx | ⟨⟨l, s⟩, ⟨hl, hs, -⟩, rfl⟩) h1
    · exact .inl hx
    · refine .inr ⟨(l, s), ⟨hl, hs.lt_of_ne' fun h0 => h1 ?_⟩, rfl⟩
      have hs0 : s = ⟨0, by norm_num⟩ := Subtype.ext
        ((mul_eq_zero.1 h0).resolve_left (by rcases he with rfl | rfl <;> norm_num))
      rw [hs0, C.window_zero]
      exact l.2.2
  -- it is a component off the rim
  have hXpre : IsPreconnected X := by
    have hF'p : IsPreconnected F' := by
      have : PreconnectedSpace F := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
      have := f.surjective.denseRange.preconnectedSpace f.continuous
      exact isPreconnected_iff_preconnectedSpace.2 this
    obtain ⟨z₁, hz₁⟩ := htop
    obtain ⟨x₁, hx₁, -⟩ := hBt.exists_foot (hFG hz₁.1)
    have hx₁F : x₁ ∈ F' := ⟨z₁, hz₁.1, hx₁⟩
    refine isPreconnected_of_forall x₁ ?_
    rintro x (hx | ⟨⟨l, s⟩, ⟨hl, hs⟩, rfl⟩)
    · exact ⟨F', subset_union_left, hx₁F, hx, hF'p⟩
    · refine ⟨F' ∪ (fun r => C.window (l, r)) '' {r | 0 < e * r.1},
        union_subset subset_union_left ?_,
        .inl hx₁F, .inr ⟨s, hs, rfl⟩, ?_⟩
      · rintro _ ⟨r, hr', rfl⟩
        exact .inr ⟨(l, r), ⟨hl, hr'⟩, rfl⟩
      · refine hF'p.union (C.window (l, a₀)) hl ⟨a₀, show 0 < e * (e * r₀) by
          rw [← mul_assoc, hee, one_mul]; exact hr.1, rfl⟩ ?_
        refine IsPreconnected.image ?_ _
          (C.isOpenEmbedding_window.continuous.comp (Continuous.prodMk_right l)).continuousOn
        refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        have : Subtype.val '' {r : Ioo (-1 : ℝ) 1 | 0 < e * r.1} =
            Ioo (-1) 1 ∩ {r : ℝ | 0 < e * r} := Set.ext fun r =>
          ⟨by rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq⟩, fun h => ⟨⟨r, h.1⟩, h.2, rfl⟩⟩
        rw [this]
        exact ((convex_Ioo (-1 : ℝ) 1).inter
          (convex_halfSpace_gt (LinearMap.mulLeft ℝ e).isLinear 0)).isPreconnected
  set L : Set N := Subtype.val '' X
  obtain ⟨z₁, hz₁F, hz₁c⟩ := htop
  obtain ⟨x₁, hx₁, -⟩ := hBt.exists_foot (hFG hz₁F)
  have hx₁X : x₁ ∈ X := .inl ⟨z₁, hz₁F, hx₁⟩
  have hLsub : L ⊆ P.rPlus \ P.rim φ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x.2, (hX'σ x (hXX' hx)).le⟩, fun h => hoff x hx h.2⟩
  have hLcomp : L = connectedComponentIn (P.rPlus \ P.rim φ) x₁.1 := by
    refine Subset.antisymm ((hXpre.image _ continuous_subtype_val.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem _ hx₁X) hLsub) ?_
    set K := connectedComponentIn (P.rPlus \ P.rim φ) x₁.1
    have hK : IsPreconnected (Subtype.val ⁻¹' K : Set P.edge) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 fun y hy =>
          (connectedComponentIn_subset _ _ hy).1.1]
        exact isPreconnected_connectedComponentIn)
    have hKX : Subtype.val ⁻¹' K ⊆ X := by
      refine hK.subset_left_of_subset_union hXo hX'c.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left hXX') (fun y hy => ?_)
        ⟨x₁, mem_connectedComponentIn (hLsub (mem_image_of_mem _ hx₁X)), hx₁X⟩
      by_cases h : y ∈ X'
      · exact .inl (hX'X y h fun h1 => (connectedComponentIn_subset _ _ hy).2 ⟨y.2, h1⟩)
      · exact .inr h
    intro y hy
    exact ⟨⟨y, (connectedComponentIn_subset _ _ hy).1.1⟩, hKX hy, rfl⟩
  have hclos : closure L = Subtype.val '' X' := by
    refine Subset.antisymm (closure_minimal (image_mono hXX')
      (hX'c.image continuous_subtype_val).isClosed) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx | ⟨⟨l, s⟩, ⟨hl, hs, hs'⟩, rfl⟩
    · exact subset_closure (mem_image_of_mem _ (.inl hx))
    · refine image_closure_subset_closure_image continuous_subtype_val (mem_image_of_mem _ ?_)
      have hmem : (l, s) ∈ closure (A ×ˢ {r : Ioo (-1 : ℝ) 1 | 0 < e * r.1}) := by
        rw [closure_prod_eq]
        refine ⟨subset_closure hl, closure_subtype.2 ?_⟩
        rcases hs.lt_or_eq with h | h
        · exact subset_closure ⟨s, h, rfl⟩
        have hs0 : s.1 = e * 0 := by rcases he with rfl | rfl <;> linarith
        rw [hs0]
        have hsub : (fun r => e * r) '' Ioo 0 1 ⊆
            Subtype.val '' {r : Ioo (-1 : ℝ) 1 | 0 < e * r.1} := by
          rintro _ ⟨q, hq, rfl⟩
          exact ⟨⟨e * q, hes hq.1.le hq.2⟩,
            show 0 < e * (e * q) by rw [← mul_assoc, hee, one_mul]; exact hq.1, rfl⟩
        exact closure_mono hsub (image_closure_subset_closure_image
            (continuous_const.mul continuous_id)
          ⟨0, by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩, rfl⟩)
      exact closure_mono (fun y hy => Or.inr hy)
        (image_closure_subset_closure_image C.isOpenEmbedding_window.continuous ⟨_, hmem, rfl⟩)
  have hA : A.Nonempty := by
    obtain ⟨l, s, t, -, -, -, hfoot, -, -⟩ :=
      hBt.exists_window_of_height_eq hφ (hFG hz₁F).1 hz₁c
    exact ⟨l, hbase ⟨z₁, hz₁F, hfoot⟩⟩
  obtain ⟨l₁, hl₁⟩ := hA
  have hisLeaf : P.IsLeaf φ L := by
    refine ⟨x₁.1, .inl ⟨hLsub (mem_image_of_mem _ hx₁X), hLcomp⟩, ?_,
      ⟨l₁.1, hclos.symm.subset ⟨C.window (l₁, ⟨0, by norm_num⟩), .inr ⟨_, ⟨hl₁,
        (mul_zero e).ge, (mul_zero e).trans_le hr.1.le⟩, rfl⟩, C.window_zero l₁⟩, l₁.2⟩⟩
    rw [hclos, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hsut
    exact (hX'σ x hx).ne' hsut.2
  have hco : ∀ p ∈ P.rim φ ∩ closure L, ∀ᶠ y in 𝓝[L] p, 0 < e * (φ y).im := by
    intro p hp
    have hg0 : cutGauge φ p < ε / c := by
      rw [cutGauge, hp.1.2, sub_self, map_zero]
      exact div_pos hB.width_pos hB.height_pos
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((isOpen_lt (contMDiff_cutGauge hφ.contMDiff).continuous continuous_const).mem_nhds hg0)]
      with y hyL hyg
    obtain ⟨x, hx, rfl⟩ := hyL
    rcases hx with hx | ⟨⟨l, s⟩, ⟨-, hs⟩, rfl⟩
    · exact absurd hyg (hF'G x hx).not_gt
    · rw [C.im_window, ← mul_assoc, mul_comm e, mul_assoc]
      exact mul_pos hw hs
  -- the Euler characteristic
  let win : P.rim φ × Ioo (-1 : ℝ) 1 → P.edge := fun p =>
    C.window (p.1, ⟨e * p.2.1, by rcases he with rfl | rfl <;>
      constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)
  have hwin : IsOpenEmbedding win := by
    rcases he with rfl | rfl
    · simpa [win] using C.isOpenEmbedding_window
    · have : win = C.window ∘ Prod.map id reverse := funext fun p =>
        congrArg C.window (Prod.ext rfl (Subtype.ext (neg_one_mul _)))
      rw [this]
      exact C.isOpenEmbedding_window.comp (IsOpenEmbedding.id.prodMap reverse.isOpenEmbedding)
  have hpush : HasEulerChar X' χ := by
    set a₁ : Ioo (-1 : ℝ) 1 := ⟨r₀, by linarith [hr.1], by linarith [hr.2]⟩
    refine (hasEulerChar_push_iff hwin (X := X') a₁
      ⟨0, by norm_num⟩ (fun p hp hlt => ?_) (fun l s s' hs h0 hss hs' => ?_)).1 ?_
    · show 0 ≤ p.2.1
      rcases hp with hp | ⟨⟨l', s'⟩, ⟨-, h0, -⟩, heq⟩
      · have h1 := hout hp
        simp only [← mul_assoc, hee, one_mul] at h1
        linarith [hr.1]
      · have h1 : s'.1 = e * p.2.1 :=
          congrArg (fun q : P.rim φ × Ioo (-1 : ℝ) 1 => q.2.1)
              (C.isOpenEmbedding_window.injective heq)
        rwa [h1, ← mul_assoc, hee, one_mul] at h0
    · have hl : l ∈ A := by
        rcases hs with hs | ⟨⟨l', q⟩, ⟨hl', -, -⟩, heq⟩
        · exact hbase hs
        · have hl : l' = l := congrArg Prod.fst (C.isOpenEmbedding_window.injective heq)
          exact hl ▸ hl'
      refine .inr ⟨(l, ⟨e * s'.1, by rcases he with rfl | rfl <;>
        constructor <;> linarith [s'.2.1, s'.2.2]⟩), ⟨hl, ?_⟩, rfl⟩
      show 0 ≤ e * (e * s'.1) ∧ e * (e * s'.1) ≤ r₀
      rw [← mul_assoc, hee, one_mul]
      exact ⟨(le_trans h0 hss :), hs'⟩
    · rw [show X' \ win '' {p | p.2 < a₁} = F' from Set.ext fun x => ?_]
      · exact hχ.of_homeomorph f
      constructor
      · rintro ⟨hx | ⟨⟨l, s⟩, ⟨hl, h0, h1⟩, rfl⟩, hno⟩
        · exact hx
        · rcases h1.lt_or_eq with h | h
          · refine absurd ⟨(l, ⟨e * s.1, by
              rcases he with rfl | rfl <;> constructor <;> linarith [s.2.1, s.2.2]⟩), h, ?_⟩ hno
            exact congrArg C.window (Prod.ext rfl (Subtype.ext (show e * (e * s.1) = s.1 by
              rw [← mul_assoc, hee, one_mul])))
          · exact hline hl h.ge
      · intro hx
        refine ⟨.inl hx, ?_⟩
        rintro ⟨⟨l, s⟩, hs, rfl⟩
        have h1 := hout hx
        simp only [← mul_assoc, hee, one_mul] at h1
        exact (show s.1 < r₀ from hs).not_ge h1
  have hcl := (hpush.of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage X')).of_homeomorph
    (Homeomorph.setCongr hclos.symm)
  exact ⟨L, χ, hisLeaf, ⟨hLsub.trans sdiff_subset, hco⟩,
    fun x hx => mem_image_of_mem _ (Or.inl hx), hχ, hcl⟩

/-- A component below the height with feet of positive suture function that reaches the height on
one side of the sheet only has negative Euler characteristic, when no leaf is bad. -/
theorem eulerChar_component_neg (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hleaf : P.HasNoBadLeaf φ) {z₀ : N}
    (hσ : ∀ x ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) z₀), 0 < P.sign x.1)
    {e : ℝ} (he : e = 1 ∨ e = -1)
    (hside : ∀ z ∈ connectedComponentIn (P.cutBelow φ c ε) z₀, P.height z = c →
      0 < e * (φ z).im)
    (htop : ∃ z ∈ connectedComponentIn (P.cutBelow φ c ε) z₀, P.height z = c) :
    ∃ χ, χ < 0 ∧ HasEulerChar (connectedComponentIn (P.cutBelow φ c ε) z₀) χ := by
  obtain ⟨L, χ, hL, ⟨-, hco⟩, -, hχ, hcl⟩ := hB.exists_leaf_component hN hφ hσ he hside htop
  refine ⟨χ, ?_, hχ⟩
  rcases hleaf L hL with h | ⟨-, ⟨p, hp, hp'⟩, q, hq, hq'⟩
  · rwa [hcl.eulerCharacteristic_eq] at h
  · rcases he with rfl | rfl
    · obtain ⟨y, hy, hy'⟩ := (hq'.and_eventually (hco q hq)).exists
      linarith
    · obtain ⟨y, hy, hy'⟩ := (hp'.and_eventually (hco p hp)).exists
      linarith

end Bounds.IsFine

end Canon.Sutured.CutCollar

end
