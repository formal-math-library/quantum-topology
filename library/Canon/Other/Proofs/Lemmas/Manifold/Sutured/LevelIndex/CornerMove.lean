import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Parallel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerPattern
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutLeaves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Finite
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.LineMove
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.WallChart

/-!
# The seams of the cornered cut moved to the rim

The seams of the cornered cut are the two walls in the window. A bend of the lines of the window
takes either of them to the rim and keeps the level and the filled sutures, so what is asked of the
rim holds of the seams: they have no trivial circle, and no bigon with the level away from circles
parallel to filled sutures. Over a parallel circle the band of the level position, kept out of the
strip between the walls by the bends that open it, joins a seam to filled sutures of either part.
So there is no bigon there either, as the part of the level on one side cannot leave the arc of a
bigon.

Original definition: the seams of the step along a sheet in the level argument for the genus
bound in zero surgery.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.noTrivialCircle_seam`
* `Canon.Sutured.CutCollar.Bounds.IsThin.band_cornerCut`
* `Canon.Sutured.CutCollar.Bounds.IsThin.no_bigon_cornerCut`
-/

noncomputable section

open Set Metric Function Topology Filter Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r : ℝ} {C : CutCollar P φ}

/-- Two products of one sign with a common factor: the other factors have one sign. -/
private theorem pos_of_signs {d a b : ℝ} (h : (0 < d * a ∧ 0 < a * b) ∨ (d * a < 0 ∧ a * b < 0)) :
    0 < d * b := by
  refine pos_of_mul_pos_left (?_ : 0 < d * b * a ^ 2) (sq_nonneg a)
  rw [show d * b * a ^ 2 = d * a * (a * b) by ring]
  rcases h with h | h
  exacts [mul_pos h.1 h.2, mul_pos_of_neg_of_neg h.1 h.2]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
variable (C) in
/-- The window as a part of the space is embedded. -/
private theorem isInducing_window : IsInducing fun p => (C.window p).1 :=
  IsEmbedding.subtypeVal.toIsInducing.comp C.isOpenEmbedding_window.isEmbedding.toIsInducing

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
variable (C) in
/-- The edge moved along the lines of the window by the bend that takes `p` to `q`. -/
private theorem exists_windowMove (hφ : P.IsSheet φ) {p q : ℝ}
    (hp : p ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (hq : q ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ∃ E : N → N, ContinuousOn E P.edge ∧ InjOn E P.edge ∧ MapsTo E P.edge P.edge ∧
      (∀ y : P.edge, y ∉ range C.window → E y = y) ∧
      ∀ l s, ∃ s' : Ioo (-1 : ℝ) 1, E (C.window (l, s)).1 = (C.window (l, s')).1 ∧
        s'.1 = bend (-(1 / 2)) (1 / 2) p q s := by
  classical
  have : CompactSpace (P.rim φ) := isCompact_iff_compactSpace.1 hφ.isCompact_rim
  obtain ⟨θ, hθ, hbij, -, hout, hmove⟩ := exists_bendMove C.isOpenEmbedding_window
    (lo := -(1 / 2)) (hi := 1 / 2) le_rfl le_rfl (p := fun _ => p) (q := fun _ => q)
    continuous_const continuous_const (fun _ => hp) (fun _ => hq)
  refine ⟨fun y => if h : y ∈ P.edge then (θ (0, ⟨y, h⟩)).1 else y, ?_, fun a ha b hb hab => ?_,
    fun a ha => ?_, fun y hy => ?_, fun l s => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp
      (hθ.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))).congr
      fun y => by simp [domRestrict, y.2]
  · simp only [dif_pos ha, dif_pos hb] at hab
    exact congrArg Subtype.val ((hbij 0).1 (Subtype.ext hab))
  · simp only [dif_pos ha]
    exact (θ (0, ⟨a, ha⟩)).2
  · simp only [dif_pos y.2]
    exact congrArg Subtype.val (hout 0 y hy)
  · obtain ⟨s', h1, -, -, -, h2⟩ := hmove 0 l s
    exact ⟨s', by simp only [dif_pos (C.window (l, s)).2]; rw [← h1], h2 rfl⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A connected set in a wall lies over one circle of the rim. -/
private theorem mem_component_of_isPreconnected {T : Set N} (hT : IsPreconnected T)
    (hsub : T ⊆ range fun p => (C.window p).1) {l l' : P.rim φ} {s s' : Ioo (-1 : ℝ) 1}
    (h : (C.window (l, s)).1 ∈ T) (h' : (C.window (l', s')).1 ∈ T) :
    l'.1 ∈ connectedComponentIn (P.rim φ) l.1 := by
  have hpre : IsPreconnected ((fun p => (C.window p).1) ⁻¹' T) := by
    rw [← (isInducing_window C).isPreconnected_image, image_preimage_eq_of_subset hsub]
    exact hT
  have hc : Continuous fun p : P.rim φ × Ioo (-1 : ℝ) 1 => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  refine (hpre.image _ hc.continuousOn).subset_connectedComponentIn ⟨(l, s), h, rfl⟩ ?_
    ⟨(l', s'), h', rfl⟩
  rintro _ ⟨p, -, rfl⟩
  exact p.1.2

omit [T2Space N] [SigmaCompactSpace N] in
/-- The level meets the rim in finitely many points. -/
theorem finite_rim_level (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hpos : P.IsLevelPosition φ z r) : (P.rim φ ∩ z ⁻¹' {r}).Finite := by
  have hc : IsCompact (P.rim φ ∩ z ⁻¹' {r}) :=
    hφ.isCompact_rim.inter_right (isClosed_singleton.preimage hz.continuous)
  refine hc.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_iff_isOpen_singleton.2
    fun ⟨p, hpr, hpz⟩ => ?_))
  obtain ⟨e, hpe, he⟩ := exists_submersionChart
    (P.isCompactSide.contMDiff.prodMk_space (hφ.contMDiff_im.prodMk_space hz))
    (hpos.rim_transverse p hpr.1 hpr.2 hpz) (k := 0) (by simp)
  rw [show ({⟨p, hpr, hpz⟩} : Set ↥(P.rim φ ∩ z ⁻¹' {r})) = Subtype.val ⁻¹' e.source from ?_]
  · exact e.open_source.preimage continuous_subtype_val
  refine Subset.antisymm (fun x hx => ?_) fun ⟨x, hxr, hxz⟩ hx => Subtype.ext ?_
  · rw [mem_singleton_iff.1 hx]; exact hpe
  · refine e.injOn hx hpe (Prod.ext ?_ (Subsingleton.elim _ _))
    rw [he x hx, he p hpe]
    simp [show P.height x = 0 from hxr.1, show P.height p = 0 from hpr.1, hxr.2, hpr.2,
      show z x = r from hxz, show z p = r from hpz]

namespace Bounds.IsThin

variable {B : C.Bounds} {c ε : ℝ} (hB : B.IsThin c ε)
include hB

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The seam is inside the middle half of the window, off the rim. -/
private theorem wall_pos_le : 0 < C.wall (ε / c) ∧ C.wall (ε / c) ≤ 1 / 8 :=
  C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A wall of the seam, as a parameter of the window. -/
private theorem exists_wall {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    ∃ w : Ioo (-1 : ℝ) 1, w.1 = δ * C.wall (ε / c) := by
  obtain ⟨h0, h1⟩ := wall_pos_le hB
  rcases hδ with rfl | rfl
  · exact ⟨⟨1 * C.wall (ε / c), by linarith, by linarith⟩, rfl⟩
  · exact ⟨⟨-1 * C.wall (ε / c), by linarith, by linarith⟩, rfl⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The parts of the edge over the window. -/
private theorem window_mem_side_iff (hφ : P.IsSheet φ) (b : Bool) (l : P.rim φ)
    (s : Ioo (-1 : ℝ) 1) : (C.window (l, s)).1 ∈ (P.cornerCut φ c ε b).side ↔
      bif b then |s.1| ≤ C.wall (ε / c) else C.wall (ε / c) ≤ |s.1| := by
  rw [← C.collar_zero (C.window (l, s)), hB.mem_side_window_iff hφ b l (le_refl (0 : ℝ)),
    C.wallAt_eq (t := (0 : ℝ)) (by simpa using hB.height_pos.le)]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Off the window the edge is in the outer part alone. -/
private theorem edge_side_of_notMem {y : P.edge} (hy : y ∉ range C.window) :
    y.1 ∈ (P.cornerCut φ c ε false).side ∧ y.1 ∉ (P.cornerCut φ c ε true).side := by
  have h0 : P.height y.1 = 0 := y.2
  have hg := (div_lt_iff₀ hB.height_pos).1 (hB.div_lt_cutGauge hy)
  rw [mem_cornerCut_side_false, mem_cornerCut_side_true, h0, max_eq_right hB.height_pos.le]
  exact ⟨⟨le_rfl, hg.le⟩, fun h => absurd h.2 hg.not_ge⟩

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A connected set in the seams has one side, which can be moved to the rim. -/
private theorem exists_moveToRim (hφ : P.IsSheet φ) (hC : ∀ l s, z (C.window (l, s)).1 = r ↔
      z l.1 = r) {T : Set N} (hT : IsPreconnected T)
    (hsub : T ⊆ seam P.pattern (P.cornerCut φ c ε)) (hne : T.Nonempty) :
    ∃ (δ : ℝ) (E : N → N), (δ = 1 ∨ δ = -1) ∧ ContinuousOn E P.edge ∧ InjOn E P.edge ∧
      MapsTo E (P.edge \ P.filled) (P.edge \ P.filled) ∧
      MapsTo E (P.edge ∩ z ⁻¹' {r}) (P.edge ∩ z ⁻¹' {r}) ∧
      ∀ y ∈ T, ∃ l s, (C.window (l, s)).1 = y ∧ s.1 = δ * C.wall (ε / c) ∧ E y = l.1 := by
  obtain ⟨h0, h1⟩ := wall_pos_le hB
  set w := C.wall (ε / c)
  obtain ⟨δ, hδ, hTδ⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ ∀ y ∈ T, ∀ l s,
      (C.window (l, s)).1 = y → s.1 = δ * w := by
    have him : ∀ y ∈ T, ∀ l (s : Ioo (-1 : ℝ) 1), (C.window (l, s)).1 = y →
        |s.1| = w ∧ (φ y).im = C.width * s := by
      intro y hy l s hls
      obtain ⟨l', s', hs', hy'⟩ := (hB.mem_seam_iff hφ).1 (hsub hy)
      obtain rfl : s' = s := congrArg Prod.snd
        (C.isOpenEmbedding_window.injective (Subtype.ext (hy'.trans hls.symm)))
      exact ⟨hs', hls ▸ C.im_window l s'⟩
    obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨l₀, s₀, hs₀, rfl⟩ := (hB.mem_seam_iff hφ).1 (hsub hy₀)
    have key : ∀ y ∈ T, ∀ l s, (C.window (l, s)).1 = y → s.1 = s₀.1 := by
      intro y hy l s hls
      obtain ⟨hs, hi⟩ := him y hy l s hls
      rcases (abs_eq_abs.1 (hs.trans hs₀.symm)) with h | h
      · exact h
      · exfalso
        have hc0 : ContinuousOn (fun y => (φ y).im) T :=
          (Complex.continuous_im.comp hφ.contMDiff.continuous).continuousOn
        obtain ⟨x, hx, hx0⟩ : (0 : ℝ) ∈ (fun y => (φ y).im) '' T := by
          have hI := (hT.image _ hc0).ordConnected
          have ha : C.width * s.1 ∈ (fun y => (φ y).im) '' T := ⟨y, hy, hi⟩
          have hb : C.width * s₀.1 ∈ (fun y => (φ y).im) '' T := ⟨_, hy₀, C.im_window l₀ s₀⟩
          refine hI.uIcc_subset ha hb (mem_uIcc.2 ?_)
          rw [h, mul_neg]
          rcases le_total 0 (C.width * s₀.1) with h' | h'
          · exact Or.inl ⟨by linarith, h'⟩
          · exact Or.inr ⟨h', by linarith⟩
        obtain ⟨lx, sx, hsx, rfl⟩ := (hB.mem_seam_iff hφ).1 (hsub hx)
        change (φ (C.window (lx, sx)).1).im = 0 at hx0
        rw [C.im_window, mul_eq_zero, or_iff_right C.width_pos.ne'] at hx0
        rw [hx0, abs_zero] at hsx
        exact h0.ne hsx
    rcases abs_eq h0.le |>.1 hs₀ with h | h
    · exact ⟨1, .inl rfl, fun y hy l s hls => by rw [key y hy l s hls, h, one_mul]⟩
    · exact ⟨-1, .inr rfl, fun y hy l s hls => by rw [key y hy l s hls, h, neg_one_mul]⟩
  have hp : δ * w ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    rcases hδ with rfl | rfl <;> constructor <;> linarith
  obtain ⟨E, hEc, hEi, hEm, hEout, hEw⟩ :=
    exists_windowMove C hφ hp (q := 0) ⟨by norm_num, by norm_num⟩
  refine ⟨δ, E, hδ, hEc, hEi, fun y hy => ⟨hEm hy.1, ?_⟩, fun y hy => ⟨hEm hy.1, ?_⟩,
    fun y hy => ?_⟩
  · by_cases hw : (⟨y, hy.1⟩ : P.edge) ∈ range C.window
    · obtain ⟨⟨l, s⟩, hls⟩ := hw
      obtain ⟨s', hs', -⟩ := hEw l s
      rw [show y = (C.window (l, s)).1 by rw [hls], hs']
      exact C.window_notMem_filled hφ _
    · exact (hEout ⟨y, hy.1⟩ hw).symm ▸ hy.2
  · by_cases hw : (⟨y, hy.1⟩ : P.edge) ∈ range C.window
    · obtain ⟨⟨l, s⟩, hls⟩ := hw
      obtain ⟨s', hs', -⟩ := hEw l s
      have hy' : y = (C.window (l, s)).1 := by rw [hls]
      rw [hy', hs']
      exact (hC l s').2 ((hC l s).1 (hy' ▸ hy.2))
    · exact (hEout ⟨y, hy.1⟩ hw).symm ▸ hy.2
  · obtain ⟨l, s, -, rfl⟩ := (hB.mem_seam_iff hφ).1 (hsub hy)
    obtain ⟨s', hs', hs''⟩ := hEw l s
    refine ⟨l, s, rfl, hTδ _ hy l s rfl, ?_⟩
    rw [hTδ _ hy l s rfl, bend_apply hp] at hs''
    rw [hs', show s' = ⟨0, by norm_num⟩ from Subtype.ext hs'']
    exact C.window_zero l

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- **The seams have no trivial circle.** -/
theorem noTrivialCircle_seam (hφ : P.IsSheet φ)
    (hrim : NoTrivialCircle (P.edge \ P.filled) (P.rim φ)) :
    NoTrivialCircle (P.edge \ P.filled) (seam P.pattern (P.cornerCut φ c ε)) := by
  intro g hg hgU hgA
  have hsph : IsPreconnected (sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
  obtain ⟨δ, E, -, hEc, hEi, hEf, -, hT⟩ := exists_moveToRim hB hφ (z := fun _ => 0) (r := 0)
    (fun _ _ => Iff.rfl) (hsph.image g (hg.continuousOn.mono sphere_subset_closedBall))
    hgA.image_subset ⟨g 1, mem_image_of_mem g (by simp)⟩
  refine hrim (E ∘ g) ⟨hEc.comp hg.continuousOn fun u hu => (hgU hu).1,
    hEi.comp hg.injOn fun u hu => (hgU hu).1⟩ (hEf.comp hgU) fun u hu => ?_
  obtain ⟨l, -, -, -, hl⟩ := hT (g u) (mem_image_of_mem g hu)
  show E (g u) ∈ _
  rw [hl]
  exact l.2

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Between the walls the level runs from a seam to the one across the strip. -/
private theorem segment_subset (hφ : P.IsSheet φ) (hC : KeepsLevel C z r) {l : P.rim φ}
    (hl : z l.1 = r) :
    IsPreconnected ((fun s => (C.window (l, s)).1) '' {s | |s.1| ≤ C.wall (ε / c)}) ∧
      (fun s => (C.window (l, s)).1) '' {s | |s.1| ≤ C.wall (ε / c)} ⊆
        (P.cornerCut φ c ε true).edge ∩ z ⁻¹' {r} := by
  obtain ⟨h0, h1⟩ := wall_pos_le hB
  refine ⟨?_, ?_⟩
  · refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp
      (C.isOpenEmbedding_window.continuous.comp (Continuous.prodMk_right l))).continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    rw [show Subtype.val '' {s : Ioo (-1 : ℝ) 1 | |s.1| ≤ C.wall (ε / c)} =
      Icc (-C.wall (ε / c)) (C.wall (ε / c)) from Set.ext fun u =>
        ⟨fun ⟨s, hs, e⟩ => e ▸ abs_le.1 hs, fun hu =>
          ⟨⟨u, by linarith [hu.1], by linarith [hu.2]⟩, abs_le.2 hu, rfl⟩⟩]
    exact isPreconnected_Icc
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨Or.inl ⟨(C.window (l, s)).2, (window_mem_side_iff hB hφ true l s).2 hs⟩,
      (hC.window l s).2 hl⟩

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The opening of the strip on one side: the rim goes to a wall, all that is beyond it outwards. -/
private theorem exists_opening (hφ : P.IsSheet φ) (hC : KeepsLevel C z r) {δ : ℝ}
    (hδ : δ = 1 ∨ δ = -1) {w : Ioo (-1 : ℝ) 1} (hw : w.1 = δ * C.wall (ε / c)) :
    ∃ E : N → N, ContinuousOn E P.edge ∧
      (∀ y : P.edge, y ∉ range C.window → E y = y) ∧
      (∀ l : P.rim φ, E l.1 = (C.window (l, w)).1) ∧
      ∀ y ∈ P.edge ∩ z ⁻¹' {r}, E y ∈ P.edge ∩ z ⁻¹' {r} ∧
        (0 ≤ δ * (φ y).im → E y ∈ (P.cornerCut φ c ε false).side) := by
  obtain ⟨h0, h1⟩ := wall_pos_le hB
  have hq : w.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    rw [hw]; rcases hδ with rfl | rfl <;> constructor <;> linarith
  have hp : (0 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  obtain ⟨E, hEc, -, hEm, hEout, hEw⟩ := exists_windowMove C hφ hp hq
  refine ⟨E, hEc, hEout, fun l => ?_, fun y hy => ?_⟩
  · obtain ⟨s', hs', hs''⟩ := hEw l ⟨0, by norm_num⟩
    rw [C.window_zero] at hs'
    rw [hs', show s' = w from Subtype.ext (hs''.trans (bend_apply hp))]
  by_cases hm : (⟨y, hy.1⟩ : P.edge) ∈ range C.window
  · obtain ⟨⟨l, s⟩, hls⟩ := hm
    obtain ⟨s', hs', hs''⟩ := hEw l s
    obtain rfl : (C.window (l, s)).1 = y := by rw [hls]
    rw [hs']
    refine ⟨⟨(C.window (l, s')).2, (hC.window l s').2 ((hC.window l s).1 hy.2)⟩, fun hd => ?_⟩
    rw [window_mem_side_iff hB hφ false l s', cond_false]
    rw [C.im_window, show δ * (C.width * s.1) = C.width * (δ * s.1) by ring] at hd
    have hd' : 0 ≤ δ * s.1 := nonneg_of_mul_nonneg_right hd C.width_pos
    have hm := (bend_strictMono (q := w.1) hp hq).monotone
    rcases hδ with rfl | rfl
    · refine le_trans ?_ (le_abs_self _)
      rw [hs'']
      calc C.wall (ε / c) = bend (-(1 / 2)) (1 / 2) 0 w.1 0 := by rw [bend_apply hp, hw, one_mul]
        _ ≤ _ := hm (by linarith)
    · refine le_trans ?_ (neg_le_abs _)
      rw [hs'']
      have : bend (-(1 / 2)) (1 / 2) 0 w.1 s.1 ≤ bend (-(1 / 2)) (1 / 2) 0 w.1 0 := hm (by linarith)
      rw [bend_apply hp] at this
      linarith
  · rw [hEout ⟨y, hy.1⟩ hm]
    exact ⟨hy, fun _ => (edge_side_of_notMem hB hm).1⟩

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The band of the level position, kept out of the strip, joins an unfilled seam over a parallel
circle to a filled suture of the outer part. -/
private theorem exists_outer_band (hφ : P.IsSheet φ) (hC : KeepsLevel C z r)
    (hpos : P.IsLevelPosition φ z r) {l : P.rim φ} (hl : P.IsParallelToFilled φ l.1)
    (hlz : z l.1 = r) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) (hsign : δ * P.sign l.1 < 0)
    {s : Ioo (-1 : ℝ) 1} (hs : s.1 = δ * C.wall (ε / c)) :
    ∃ A : Set N, IsPreconnected A ∧
      A ⊆ P.edge ∩ z ⁻¹' {r} ∩ (P.cornerCut φ c ε false).side ∧
      (C.window (l, s)).1 ∈ A ∧ (A ∩ (P.cornerCut φ c ε false).filled).Nonempty := by
  obtain ⟨h0, h1⟩ := wall_pos_le hB
  obtain ⟨γ, hγ, hγm, hγ0, hγrim, hγstart, hγend⟩ := hpos.band l.1 hl hlz
  obtain ⟨wp, hwp⟩ := exists_wall hB (δ := (1 : ℝ)) (.inl rfl)
  obtain ⟨wm, hwm⟩ := exists_wall hB (δ := (-1 : ℝ)) (.inr rfl)
  obtain ⟨Gp, hGpc, hGpo, hGpl, hGp⟩ := exists_opening hB hφ hC (.inl rfl) hwp
  obtain ⟨Gm, hGmc, hGmo, hGml, hGm⟩ := exists_opening hB hφ hC (.inr rfl) hwm
  classical
  set G : N → N := fun y => if 0 ≤ (φ y).im then Gp y else Gm y
  have hG : ∀ y ∈ P.edge ∩ z ⁻¹' {r},
      G y ∈ P.edge ∩ z ⁻¹' {r} ∩ (P.cornerCut φ c ε false).side := fun y hy => by
    by_cases h : 0 ≤ (φ y).im
    · simp only [G, if_pos h]
      exact ⟨(hGp y hy).1, (hGp y hy).2 (by linarith)⟩
    · simp only [G, if_neg h]
      exact ⟨(hGm y hy).1, (hGm y hy).2 (by linarith [not_le.1 h])⟩
  have him : Continuous fun y => (φ y).im := Complex.continuous_im.comp hφ.contMDiff.continuous
  -- off the rim the two openings agree where they meet
  have hGc : ContinuousOn G (P.edge \ P.rim φ) := by
    refine ContinuousOn.if (fun y hy => ?_) (hGpc.mono fun y hy => hy.1.1)
      (hGmc.mono fun y hy => hy.1.1)
    have h0' : 0 = (φ y).im := frontier_le_subset_eq continuous_const him hy.2
    have hout : (⟨y, hy.1.1⟩ : P.edge) ∉ range C.window := by
      rintro ⟨⟨l', u⟩, e⟩
      have e' : (C.window (l', u)).1 = y := by rw [e]
      rw [← e', C.im_window, eq_comm, mul_eq_zero, or_iff_right C.width_pos.ne'] at h0'
      refine hy.1.2 ?_
      rw [← e', show u = ⟨0, by norm_num⟩ from Subtype.ext h0', C.window_zero]
      exact l'.2
    rw [hGpo ⟨y, hy.1.1⟩ hout, hGmo ⟨y, hy.1.1⟩ hout]
  set A₀ := (G ∘ γ) '' Ioo (0 : ℝ) 1
  have hA₀ : IsPreconnected A₀ := isPreconnected_Ioo.image _
    (hGc.comp (hγ.mono Ioo_subset_Icc_self) fun t ht =>
      ⟨(hγm (Ioo_subset_Icc_self ht)).1, hγrim t ht⟩)
  -- at a parallel point the band reaches the wall on the side from which it comes
  have hlim : ∀ {t₀ d : ℝ} {F : Filter ℝ} [F.NeBot] (l' : P.rim φ) (u : Ioo (-1 : ℝ) 1),
      γ t₀ = l'.1 → F ≤ 𝓝[Ioo 0 1] t₀ → t₀ ∈ Icc (0 : ℝ) 1 → (d = 1 ∨ d = -1) →
      u.1 = d * C.wall (ε / c) → (∀ᶠ t in F, 0 < d * (φ (γ t)).im) →
      (C.window (l', u)).1 ∈ closure A₀ := by
    intro t₀ d F _ l' u ht0 hF htI hd hu hev
    have hmem : ∀ᶠ t in F, t ∈ Ioo (0 : ℝ) 1 := hF self_mem_nhdsWithin
    rcases hd with rfl | rfl
    · obtain rfl : u = wp := Subtype.ext (hu.trans hwp.symm)
      rw [← hGpl l', ← ht0]
      refine mem_closure_of_tendsto
        (((hGpc.comp hγ fun t ht => (hγm ht).1) t₀ htI).tendsto.mono_left
        (hF.trans (nhdsWithin_mono _ Ioo_subset_Icc_self))) ?_
      filter_upwards [hev, hmem] with t ht htI'
      refine ⟨t, htI', ?_⟩
      simp only [comp_apply, G, if_pos (show 0 ≤ (φ (γ t)).im by linarith)]
    · obtain rfl : u = wm := Subtype.ext (hu.trans hwm.symm)
      rw [← hGml l', ← ht0]
      refine mem_closure_of_tendsto
        (((hGmc.comp hγ fun t ht => (hγm ht).1) t₀ htI).tendsto.mono_left
        (hF.trans (nhdsWithin_mono _ Ioo_subset_Icc_self))) ?_
      filter_upwards [hev, hmem] with t ht htI'
      refine ⟨t, htI', ?_⟩
      simp only [comp_apply, G, if_neg (show ¬ 0 ≤ (φ (γ t)).im by linarith)]
  have hright : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ioo 0 1] 0 := (nhdsWithin_Ioo_eq_nhdsGT one_pos).ge
  have hleft : 𝓝[<] (1 : ℝ) ≤ 𝓝[Ioo 0 1] 1 := (nhdsWithin_Ioo_eq_nhdsLT one_pos).ge
  have hsg : ∀ t₀ ∈ Icc (0 : ℝ) 1, ContinuousWithinAt (fun t => P.sign (γ t)) (Icc 0 1) t₀ :=
    fun t₀ h => (P.contMDiff_sign.continuous.comp_continuousOn hγ) t₀ h
  have hstart : (C.window (l, s)).1 ∈ closure A₀ := by
    refine hlim l s hγ0 hright (left_mem_Icc.2 zero_le_one) hδ hs ?_
    have h := ((hsg 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
      (hright.trans (nhdsWithin_mono _ Ioo_subset_Icc_self))).const_mul δ
    rw [hγ0] at h
    filter_upwards [hγstart, h.eventually_lt_const hsign] with t ht ht'
    exact pos_of_signs (.inr ⟨ht', ht⟩)
  obtain ⟨e, he, heA, hef⟩ : ∃ e, e ∈ closure A₀ ∧
      e ∈ P.edge ∩ z ⁻¹' {r} ∩ (P.cornerCut φ c ε false).side ∧
      e ∈ (P.cornerCut φ c ε false).filled := by
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    rcases hγend with hf | ⟨hp, hev⟩
    · have hout : (⟨γ 1, (hγm h1I).1⟩ : P.edge) ∉ range C.window := fun ⟨p, hp⟩ =>
        C.window_notMem_filled hφ p (by rw [hp]; exact hf)
      have hside := (edge_side_of_notMem hB hout).1
      refine ⟨γ 1, ?_, ⟨hγm h1I, hside⟩, Or.inl ⟨hf, hside⟩⟩
      have hG1 : G (γ 1) = γ 1 := by
        simp only [G]
        split_ifs
        exacts [hGpo ⟨γ 1, _⟩ hout, hGmo ⟨γ 1, _⟩ hout]
      rw [← hG1]
      refine mem_closure_of_tendsto ((hGc (γ 1) ⟨(hγm h1I).1,
        fun h => hφ.ne_one_of_filled _ hf h.2⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(hγ 1 h1I).tendsto.mono_left (hleft.trans (nhdsWithin_mono _ Ioo_subset_Icc_self)),
            ?_⟩)) ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact ⟨(hγm (Ioo_subset_Icc_self ht)).1, hγrim t ht⟩
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact ⟨t, ht, rfl⟩
    · obtain ⟨d, hd, hdσ⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 0 < d * P.sign (γ 1) := by
        rcases lt_or_gt_of_ne hp.sign_ne_zero with h | h
        exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
      obtain ⟨u, hu⟩ := exists_wall hB hd
      have hua : |u.1| = C.wall (ε / c) := by
        rcases hd with rfl | rfl <;> rw [hu] <;> simp [abs_of_pos h0]
      refine ⟨(C.window (⟨γ 1, hp.1⟩, u)).1,
        hlim ⟨γ 1, hp.1⟩ u rfl hleft h1I hd hu ?_,
        ⟨⟨(C.window _).2, (hC.window _ u).2 (hγm h1I).2⟩,
          (window_mem_side_iff hB hφ false _ u).2 hua.ge⟩,
        (hB.window_mem_filled_iff hφ false _ hua).2 ⟨hp, ?_⟩⟩
      · have h := ((hsg 1 h1I).tendsto.mono_left
          (hleft.trans (nhdsWithin_mono _ Ioo_subset_Icc_self))).const_mul d
        filter_upwards [hev, h.eventually_const_lt hdσ] with t ht ht'
        exact pos_of_signs (.inl ⟨ht', ht⟩)
      · show 0 < (1 : ℝ) * (u.1 * P.sign (γ 1))
        rw [hu]
        nlinarith [mul_pos h0 hdσ]
  have hsm : (C.window (l, s)).1 ∈ P.edge ∩ z ⁻¹' {r} ∩ (P.cornerCut φ c ε false).side := by
    refine ⟨⟨(C.window (l, s)).2, (hC.window l s).2 hlz⟩,
      (window_mem_side_iff hB hφ false l s).2 (le_of_eq ?_)⟩
    rcases hδ with rfl | rfl <;> rw [hs] <;> simp [abs_of_pos h0]
  refine ⟨insert (C.window (l, s)).1 (insert e A₀),
    hA₀.subset_closure ((subset_insert _ _).trans (subset_insert _ _))
      (insert_subset hstart (insert_subset he subset_closure)), ?_, mem_insert _ _,
    ⟨e, mem_insert_of_mem _ (mem_insert _ _), hef⟩⟩
  refine insert_subset hsm (insert_subset heA ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact hG _ (hγm (Ioo_subset_Icc_self ht))

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- **The band of the cornered cut.** From a filled seam the level runs on either part to a filled
suture of that part. -/
theorem band_cornerCut (hφ : P.IsSheet φ) (hC : KeepsLevel C z r)
    (hpos : P.IsLevelPosition φ z r) :
    ∀ b b', ∀ x ∈ seam P.pattern (P.cornerCut φ c ε) ∩ z ⁻¹' {r},
      x ∈ (P.cornerCut φ c ε b').filled →
      (connectedComponentIn ((P.cornerCut φ c ε b).edge ∩ z ⁻¹' {r}) x ∩
        (P.cornerCut φ c ε b).filled).Nonempty := by
  rintro b b' x ⟨hx, hxz⟩ hxf
  obtain ⟨l, s, hs, rfl⟩ := (hB.mem_seam_iff hφ).1 hx
  obtain ⟨h0, h1⟩ := wall_pos_le hB
  have hlz : z l.1 = r := (hC.window l s).1 hxz
  have hxe : ∀ b, (C.window (l, s)).1 ∈ (P.cornerCut φ c ε b).edge ∩ z ⁻¹' {r} := fun b =>
    ⟨Or.inl ⟨(C.window (l, s)).2, (window_mem_side_iff hB hφ b l s).2 (by cases b <;> simp [hs])⟩,
      hxz⟩
  obtain ⟨hl, hsgn⟩ := (hB.window_mem_filled_iff hφ b' l hs).1 hxf
  cases b <;> cases b'
  · exact ⟨_, mem_connectedComponentIn (hxe false), hxf⟩
  · obtain ⟨δ, hδ, hsδ⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ s.1 = δ * C.wall (ε / c) := by
      rcases abs_eq h0.le |>.1 hs with h | h
      exacts [⟨1, .inl rfl, by rw [one_mul, h]⟩, ⟨-1, .inr rfl, by rw [neg_one_mul, h]⟩]
    rw [cond_true, hsδ] at hsgn
    obtain ⟨A, hA, hAs, hxA, hAf⟩ :=
      exists_outer_band hB hφ hC hpos hl hlz hδ (by nlinarith) hsδ
    exact hAf.mono (inter_subset_inter_left _ (hA.subset_connectedComponentIn hxA
      fun y hy => ⟨Or.inl ⟨(hAs hy).1.1, (hAs hy).2⟩, (hAs hy).1.2⟩))
  · obtain ⟨hseg, hsub⟩ := segment_subset hB hφ hC hlz
    set u : Ioo (-1 : ℝ) 1 := ⟨-s.1, by linarith [s.2.2], by linarith [s.2.1]⟩
    have hu : |u.1| = C.wall (ε / c) := (abs_neg _).trans hs
    refine ⟨(C.window (l, u)).1, hseg.subset_connectedComponentIn ⟨s, hs.le, rfl⟩ hsub
      ⟨u, hu.le, rfl⟩, (hB.window_mem_filled_iff hφ true l hu).2 ⟨hl, ?_⟩⟩
    rw [cond_false] at hsgn
    show 0 < (-1 : ℝ) * (-s.1 * P.sign l.1)
    linarith
  · exact ⟨_, mem_connectedComponentIn (hxe true), hxf⟩

omit [SigmaCompactSpace N] in
/-- **The seams have no bigon with the level.** -/
theorem no_bigon_cornerCut (hφ : P.IsSheet φ) (hC : KeepsLevel C z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hpos : P.IsLevelPosition φ z r) :
    ∀ b, ¬ HasBigon ((P.edge ∩ (P.cornerCut φ c ε b).side) \ (P.cornerCut φ c ε b).filled)
      (P.edge ∩ z ⁻¹' {r}) (seam P.pattern (P.cornerCut φ c ε)) := by
  rintro b ⟨g, ⟨hg, hup, hlo⟩, hgU⟩
  obtain ⟨h0, h1⟩ := wall_pos_le hB
  set w := C.wall (ε / c)
  set lower : Set ℂ := {u | ‖u‖ = 1 ∧ u.im ≤ 0}
  set upper : Set ℂ := {u | ‖u‖ = 1 ∧ 0 ≤ u.im}
  have hball : ∀ {u : ℂ}, ‖u‖ = 1 → u ∈ closedBall (0 : ℂ) 1 := fun h =>
    mem_closedBall_zero_iff.2 h.le
  have h1u : (1 : ℂ) ∈ upper ∧ (1 : ℂ) ∈ lower := ⟨⟨by simp, by simp⟩, by simp, by simp⟩
  have hn1 : (-1 : ℂ) ∈ upper ∧ (-1 : ℂ) ∈ lower := ⟨⟨by simp, by simp⟩, by simp, by simp⟩
  obtain ⟨δ, E, hδ, hEc, hEi, hEf, hEz, hT⟩ := exists_moveToRim hB hφ hC.window
    (isPreconnected_lower_semicircle.image g (hg.continuousOn.mono fun u hu => hball hu.1))
    hlo.image_subset ⟨g 1, mem_image_of_mem g h1u.2⟩
  have habs : ∀ {s : Ioo (-1 : ℝ) 1}, s.1 = δ * w → |s.1| = w := fun hs => by
    rcases hδ with rfl | rfl <;> rw [hs] <;> simp [abs_of_pos h0]
  obtain ⟨l₁, s₁, he₁, hs₁, -⟩ := hT _ (mem_image_of_mem g h1u.2)
  obtain ⟨l₂, s₂, he₂, hs₂, -⟩ := hT _ (mem_image_of_mem g hn1.2)
  have hne : g 1 ≠ g (-1) := fun h => by
    have := congrArg Complex.re (hg.injOn (hball (by simp)) (hball (by simp)) h)
    norm_num at this
  have hlz : ∀ {l : P.rim φ} {s : Ioo (-1 : ℝ) 1}, (C.window (l, s)).1 ∈ g '' upper →
      z l.1 = r := fun {l s} ⟨u, hu, e⟩ => (hC.window l s).1 (e ▸ (hup hu).2)
  have hUc : IsPreconnected (g '' upper) :=
    isPreconnected_upper_semicircle.image g (hg.continuousOn.mono fun u hu => hball hu.1)
  cases b
  swap
  · -- between the walls the level is straight
    have hsub : g '' upper ⊆ range fun p => (C.window p).1 := by
      rintro _ ⟨u, hu, rfl⟩
      by_contra hno
      exact (edge_side_of_notMem hB (y := ⟨g u, (hgU (hball hu.1)).1.1⟩)
        fun ⟨p, hp⟩ => hno ⟨p, congrArg Subtype.val hp⟩).2 (hgU (hball hu.1)).1.2
    have hl : l₁ = l₂ := by
      set T := (fun p => (C.window p).1) ⁻¹' (g '' upper)
      have hTc : IsPreconnected T := by
        rw [← (isInducing_window C).isPreconnected_image, image_preimage_eq_of_subset hsub]
        exact hUc
      have hfin : {l : P.rim φ | z l.1 = r}.Finite :=
        (finite_rim_level hφ hz hpos).preimage Subtype.val_injective.injOn |>.subset
          fun l hl => ⟨l.2, hl⟩
      have hss : (Prod.fst '' T).Subsingleton := by
        by_contra h
        exact (hTc.image _ continuous_fst.continuousOn).infinite_of_nontrivial
          (not_subsingleton_iff.1 h) (hfin.subset (by rintro _ ⟨p, hp, rfl⟩; exact hlz hp))
      exact hss ⟨(l₁, s₁), ⟨1, h1u.1, he₁.symm⟩, rfl⟩ ⟨(l₂, s₂), ⟨-1, hn1.1, he₂.symm⟩, rfl⟩
    refine hne ?_
    rw [← he₁, ← he₂, hl, show s₁ = s₂ from Subtype.ext (hs₁.trans hs₂.symm)]
  have hnf : ∀ u ∈ closedBall (0 : ℂ) 1, g u ∉ P.filled := fun u hu hf =>
    (hgU hu).2 (Or.inl ⟨hf, (hgU hu).1.2⟩)
  by_cases hpar : P.IsParallelToFilled φ l₁.1
  swap
  · -- moved to the rim it is a bigon away from the parallel circles
    refine hpos.no_bigon ⟨E ∘ g, ⟨⟨hEc.comp hg.continuousOn fun u hu => (hgU hu).1.1,
      hEi.comp hg.injOn fun u hu => (hgU hu).1.1⟩, fun u hu => hEz (hup hu), fun u hu => ?_⟩,
      fun u hu => hEf ⟨(hgU hu).1.1, hnf u hu⟩⟩
    obtain ⟨l, s, he, -, hl⟩ := hT _ (mem_image_of_mem g hu)
    rw [comp_apply, hl]
    refine ⟨l.2, fun hp => hpar (hp.of_mem_component ?_)⟩
    refine mem_component_of_isPreconnected
      (isPreconnected_lower_semicircle.image g (hg.continuousOn.mono fun u hu => hball hu.1))
      ?_ (he ▸ mem_image_of_mem g hu) (he₁ ▸ mem_image_of_mem g h1u.2)
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨l, s, he, -⟩ := hT _ (mem_image_of_mem g hu)
    exact ⟨(l, s), he⟩
  have hsign : δ * P.sign l₁.1 < 0 := by
    have hnot : ¬ 0 < δ * P.sign l₁.1 := fun h => (hgU (hball (by simp : ‖(1 : ℂ)‖ = 1))).2
      (he₁ ▸ (hB.window_mem_filled_iff hφ false l₁ (habs hs₁)).2 ⟨hpar, by
        show 0 < (1 : ℝ) * (s₁.1 * P.sign l₁.1)
        rw [hs₁, show δ * w * P.sign l₁.1 = w * (δ * P.sign l₁.1) by ring, one_mul]
        exact mul_pos h0 h⟩)
    refine lt_of_le_of_ne (not_lt.1 hnot) (mul_ne_zero ?_ hpar.sign_ne_zero)
    rcases hδ with rfl | rfl <;> norm_num
  have hl₁ : z l₁.1 = r := hlz ⟨1, h1u.1, he₁.symm⟩
  obtain ⟨A, hA, hAs, hxA, f, hfA, hff⟩ :=
    exists_outer_band hB hφ hC hpos hpar hl₁ hδ hsign hs₁
  -- the arc of the bigon is open in the outer level
  set S := P.edge ∩ z ⁻¹' {r} ∩ (P.cornerCut φ c ε false).side
  set γ : ℝ → N := fun t => g (Circle.exp (π * t))
  have hcirc : ∀ t ∈ Icc (0 : ℝ) 1, (Circle.exp (π * t) : ℂ) ∈ upper := fun t ht => by
    refine ⟨Circle.norm_coe _, ?_⟩
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (by nlinarith [ht.2, Real.pi_pos])
  have hγc : ContinuousOn γ (Icc 0 1) := hg.continuousOn.comp
    (continuous_subtype_val.comp (Circle.exp.continuous.comp
      (continuous_const.mul continuous_id))).continuousOn fun t ht => hball (hcirc t ht).1
  have hγi : InjOn γ (Icc 0 1) := fun a ha b hb e => by
    have h := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp)
      ⟨mul_nonneg Real.pi_pos.le ha.1, by nlinarith [ha.2, Real.pi_pos]⟩
      ⟨mul_nonneg Real.pi_pos.le hb.1, by nlinarith [hb.2, Real.pi_pos]⟩
      (Subtype.ext (hg.injOn (hball (hcirc a ha).1) (hball (hcirc b hb).1) e))
    exact mul_left_cancel₀ Real.pi_ne_zero h
  have hγS : MapsTo γ (Icc 0 1) S := fun t ht =>
    ⟨hup (hcirc t ht), (hgU (hball (hcirc t ht).1)).1.2⟩
  have hopen : ∀ p ∈ γ '' Icc 0 1, ∃ O, IsOpen O ∧ p ∈ O ∧ O ∩ S ⊆ γ '' Icc 0 1 := by
    rintro _ ⟨t₀, ht₀, rfl⟩
    by_cases ht : t₀ ∈ Ioo (0 : ℝ) 1
    · let F : ℝ → ↥(P.edge ∩ z ⁻¹' {r}) := fun t =>
        ⟨γ (projIcc 0 1 zero_le_one t), (hγS (projIcc 0 1 zero_le_one t).2).1⟩
      have hFc : Continuous F := (hγc.comp_continuous
        (continuous_subtype_val.comp continuous_projIcc) fun t =>
          (projIcc 0 1 zero_le_one t).2).subtype_mk _
      have hFγ : ∀ t ∈ Icc (0 : ℝ) 1, (F t).1 = γ t := fun t ht => by
        simp only [F, projIcc_of_mem zero_le_one ht]
      have hFi : InjOn F (Ioo 0 1) := fun a ha b hb e =>
        hγi (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) (by
          rw [← hFγ a (Ioo_subset_Icc_self ha), ← hFγ b (Ioo_subset_Icc_self hb), e])
      obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
        ((hpos.level.hasArcs hz).isOpen_image isOpen_Ioo hFc.continuousOn hFi)
      refine ⟨O, hO, ?_, fun y ⟨hyO, hyS⟩ => ?_⟩
      · have := hOe.ge ⟨t₀, ht, rfl⟩
        rwa [mem_preimage, hFγ t₀ ht₀] at this
      · obtain ⟨t, ht', e⟩ := hOe.le (show (⟨y, hyS.1⟩ : ↥(P.edge ∩ z ⁻¹' {r})) ∈ _ from hyO)
        exact ⟨t, Ioo_subset_Icc_self ht', (hFγ t (Ioo_subset_Icc_self ht')).symm.trans
          (congrArg Subtype.val e)⟩
    -- an end is on a wall, where the level leaves it outwards
    have hend : t₀ = 0 ∨ t₀ = 1 := by
      by_contra! h
      exact ht ⟨lt_of_le_of_ne ht₀.1 (Ne.symm h.1), lt_of_le_of_ne ht₀.2 h.2⟩
    obtain ⟨l, s, he, hs, -⟩ : ∃ l s, (C.window (l, s)).1 = γ t₀ ∧ s.1 = δ * w ∧
        E (γ t₀) = l.1 := by
      refine hT _ ⟨(Circle.exp (π * t₀) : ℂ), ⟨Circle.norm_coe _, ?_⟩, rfl⟩
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      rcases hend with rfl | rfl <;> simp
    have hl : z l.1 = r := (hC.window l s).1 (he ▸ (hγS ht₀).1.2)
    obtain ⟨O₀, hO₀, hlO₀, hO₀l⟩ : ∃ O₀ : Set (P.rim φ), IsOpen O₀ ∧ l ∈ O₀ ∧
        ∀ l' ∈ O₀, z l'.1 = r → l' = l := by
      have hfin : {l' : P.rim φ | z l'.1 = r ∧ l' ≠ l}.Finite :=
        ((finite_rim_level hφ hz hpos).preimage Subtype.val_injective.injOn).subset
          fun l' hl' => ⟨l'.2, hl'.1⟩
      exact ⟨_, hfin.isClosed.isOpen_compl, fun h => h.2 rfl,
        fun l' hl' hz' => by_contra fun hne' => hl' ⟨hz', hne'⟩⟩
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (C.isOpenEmbedding_window.isOpenMap _
      (hO₀.prod (isOpen_lt continuous_const
        (continuous_const.mul continuous_subtype_val) :
          IsOpen {u : Ioo (-1 : ℝ) 1 | 0 < δ * u.1})))
    have hδw : δ * (δ * w) = w := by rcases hδ with rfl | rfl <;> ring
    have hp₀ : γ t₀ ∈ O := by
      rw [← he]
      exact hOe.ge ⟨(l, s), ⟨hlO₀, by show 0 < δ * s.1; rw [hs, hδw]; exact h0⟩, rfl⟩
    set f : N → ℝ := fun y => δ * (φ y).im / C.width
    have hfc : Continuous f :=
      (continuous_const.mul (Complex.continuous_im.comp hφ.contMDiff.continuous)).div_const _
    have hOS : ∀ y ∈ O ∩ S, ∃ u : Ioo (-1 : ℝ) 1,
        (C.window (l, u)).1 = y ∧ f y = δ * u.1 ∧ w ≤ δ * u.1 := by
      rintro y ⟨hyO, hyS⟩
      obtain ⟨⟨l', u⟩, ⟨hl', hu : 0 < δ * u.1⟩, e⟩ :=
        hOe.le (show (⟨y, hyS.1.1⟩ : P.edge) ∈ _ from hyO)
      obtain rfl : (C.window (l', u)).1 = y := congrArg Subtype.val e
      obtain rfl := hO₀l l' hl' ((hC.window l' u).1 hyS.1.2)
      refine ⟨u, rfl, ?_, ?_⟩
      · simp only [f, C.im_window]
        field_simp [C.width_pos.ne']
      · refine le_of_le_of_eq ((window_mem_side_iff hB hφ false _ u).1 hyS.2) ?_
        rw [← abs_of_pos hu, abs_mul]
        rcases hδ with rfl | rfl <;> simp
    obtain ⟨t₁, ht₁, ht₁O, hne₁⟩ : ∃ t₁ ∈ Icc (0 : ℝ) 1, uIcc t₀ t₁ ⊆ γ ⁻¹' O ∧ t₁ ≠ t₀ := by
      obtain ⟨η, hη, hηO⟩ := Metric.mem_nhdsWithin_iff.1
        ((hγc t₀ ht₀).preimage_mem_nhdsWithin (hO.mem_nhds hp₀))
      set η' := min (η / 2) (1 / 2)
      have hη' : 0 < η' ∧ η' ≤ η / 2 ∧ η' ≤ 1 / 2 :=
        ⟨lt_min (by linarith) one_half_pos, min_le_left _ _, min_le_right _ _⟩
      rcases hend with rfl | rfl
      · refine ⟨η', ⟨hη'.1.le, by linarith⟩, fun t ht => hηO ⟨?_, ?_⟩, hη'.1.ne'⟩
        all_goals rw [uIcc_of_le hη'.1.le] at ht
        · rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
        · exact ⟨ht.1, by linarith [ht.2]⟩
      · refine ⟨1 - η', ⟨by linarith, by linarith⟩, fun t ht => hηO ⟨?_, ?_⟩, by linarith⟩
        all_goals rw [uIcc_of_ge (by linarith : 1 - η' ≤ 1)] at ht
        · rw [mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]
        · exact ⟨by linarith [ht.1], ht.2⟩
    have hseg : uIcc t₀ t₁ ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht₀ ht₁
    obtain ⟨u₁, heu₁, hfu₁, hwu₁⟩ := hOS _ ⟨ht₁O right_mem_uIcc, hγS ht₁⟩
    have hf₀ : f (γ t₀) = w := by
      rw [← he]
      simp only [f, C.im_window, hs]
      rw [mul_div_assoc, mul_div_cancel_left₀ _ C.width_pos.ne', hδw]
    have hlt : w < f (γ t₁) := hfu₁ ▸ lt_of_le_of_ne hwu₁ fun h => hne₁ (hγi ht₁ ht₀ (by
      rw [← heu₁, ← he, show u₁ = s from Subtype.ext (mul_left_cancel₀
        (show δ ≠ 0 by rcases hδ with rfl | rfl <;> norm_num) (by rw [← h, hs, hδw]))]))
    refine ⟨O ∩ {y | f y < f (γ t₁)}, hO.inter (isOpen_lt hfc continuous_const),
      ⟨hp₀, hf₀.trans_lt hlt⟩, fun y ⟨⟨hyO, hyf⟩, hyS⟩ => ?_⟩
    obtain ⟨u, hu, hfu, hwu⟩ := hOS y ⟨hyO, hyS⟩
    obtain ⟨t, ht', htf⟩ := intermediate_value_uIcc
      (hfc.comp_continuousOn (hγc.mono hseg))
      (show f y ∈ uIcc (f (γ t₀)) (f (γ t₁)) from
        Icc_subset_uIcc ⟨by rw [hf₀, hfu]; exact hwu, le_of_lt hyf⟩)
    obtain ⟨u', hu', hfu', -⟩ := hOS _ ⟨ht₁O ht', hγS (hseg ht')⟩
    refine ⟨t, hseg ht', ?_⟩
    rw [← hu', ← hu, show u' = u from Subtype.ext (mul_left_cancel₀
      (show δ ≠ 0 by rcases hδ with rfl | rfl <;> norm_num)
      (hfu'.symm.trans (htf.trans hfu)))]
  choose! O hO hpO hOsub using hopen
  have hK : IsClosed (γ '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hγc).isClosed
  have hfγ : f ∉ γ '' Icc 0 1 := by
    rintro ⟨t, ht, e⟩
    exact (hgU (hball (hcirc t ht).1)).2 (show γ t ∈ _ from e ▸ hff)
  have hxγ : (C.window (l₁, s₁)).1 ∈ γ '' Icc 0 1 :=
    ⟨0, left_mem_Icc.2 zero_le_one, by simp [γ, he₁]⟩
  obtain ⟨y, hyA, hy1, hy2⟩ := hA (⋃ p ∈ γ '' Icc 0 1, O p) (γ '' Icc 0 1)ᶜ
    (isOpen_biUnion hO) hK.isOpen_compl
    (fun y _ => (em (y ∈ γ '' Icc 0 1)).imp (fun h => mem_biUnion h (hpO y h)) id)
    ⟨_, hxA, mem_biUnion hxγ (hpO _ hxγ)⟩ ⟨f, hfA, hfγ⟩
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy1
  exact hy2 (hOsub p hp ⟨hyp, hAs hyA⟩)

end Bounds.IsThin

end Canon.Sutured.CutCollar

end
