import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.FilledLines
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Sections

/-!
# Which sutures of a thin cut are filled

The film of the sutures of thin cuts lies low in the collar, over the lines of window and band.
A component of it comes to a filled suture or to a circle parallel to one exactly when it lies
over the filled lines.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsGraph.filled_iff`
-/

noncomputable section

open Set Function Topology Filter Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

omit [T2Space N] in
/-- The filled sutures are open among the sutures. -/
theorem _root_.Canon.Sutured.Piece.isOpen_filled_sutures :
    IsOpen {p : P.sutures | p.1 ∈ P.filled} ∧ IsClosed {p : P.sutures | p.1 ∈ P.filled} := by
  refine ⟨isOpen_iff_mem_nhds.2 fun p hp => ?_, P.isClosed_filled.preimage continuous_subtype_val⟩
  obtain ⟨O, hO, hpO, hOc⟩ := P.isCurve_sutures.exists_nhds_subset_component p.2
  exact mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds hpO) fun q hq =>
    P.filled_components p.1 hp (hOc ⟨q.2, hq⟩)

omit [T2Space N] in
/-- The parallel circles are open and closed among the circles of the rim. -/
theorem isClopen_parallel (hφ : P.IsSheet φ) :
    IsClopen {l : P.rim φ | P.IsParallelToFilled φ l.1} := by
  have := hφ.hasArcs_rim.locallyConnectedSpace
  have hcc : ∀ l l' : P.rim φ, l' ∈ connectedComponent l →
      l'.1 ∈ connectedComponentIn (P.rim φ) l.1 := fun l l' h => by
    rw [connectedComponentIn_eq_image l.2]
    exact ⟨l', h, rfl⟩
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun l hl => ?_),
    isOpen_iff_mem_nhds.2 fun l hl => ?_⟩
  · exact mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun l' hl' h => hl (h.of_mem_component (hcc l' l (connectedComponent_eq hl' ▸
        mem_connectedComponent)))
  · exact mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun l' hl' => IsParallelToFilled.of_mem_component hl (hcc l l' hl')

/-- The lines of the band through unfilled sutures and of the window through the other circles. -/
def otherLines : Set P.edge :=
  C.band '' ({p | p.1 ∉ P.filled} ×ˢ univ) ∪
    C.window '' ({l | ¬ P.IsParallelToFilled φ l.1} ×ˢ univ)

omit [T2Space N] in
/-- Both families of lines are open. -/
theorem isOpen_lines (hφ : P.IsSheet φ) : IsOpen C.filledLines ∧ IsOpen C.otherLines := by
  obtain ⟨h1, h2⟩ := P.isOpen_filled_sutures
  obtain ⟨h3, h4⟩ := isClopen_parallel hφ
  constructor
  · have he : C.filledLines = C.band '' ({p | p.1 ∈ P.filled} ×ˢ univ) ∪
        C.window '' ({l | P.IsParallelToFilled φ l.1} ×ˢ univ) := by
      ext x
      constructor
      · rintro (⟨p, s, hp, rfl⟩ | ⟨l, s, hl, rfl⟩)
        exacts [Or.inl ⟨(p, s), ⟨hp, trivial⟩, rfl⟩, Or.inr ⟨(l, s), ⟨hl, trivial⟩, rfl⟩]
      · rintro (⟨⟨p, s⟩, ⟨hp, -⟩, rfl⟩ | ⟨⟨l, s⟩, ⟨hl, -⟩, rfl⟩)
        exacts [Or.inl ⟨p, s, hp, rfl⟩, Or.inr ⟨l, s, hl, rfl⟩]
    rw [he]
    exact (C.isOpenEmbedding_band.isOpenMap _ (h1.prod isOpen_univ)).union
      (C.isOpenEmbedding_window.isOpenMap _ (h4.prod isOpen_univ))
  · exact (C.isOpenEmbedding_band.isOpenMap _ (h2.isOpen_compl.prod isOpen_univ)).union
      (C.isOpenEmbedding_window.isOpenMap _ (h3.isOpen_compl.prod isOpen_univ))

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The two families are disjoint. -/
theorem disjoint_lines (hφ : P.IsSheet φ) : Disjoint C.filledLines C.otherLines := by
  refine disjoint_left.2 fun x hx => ?_
  rintro (⟨⟨p, s⟩, ⟨hp, -⟩, rfl⟩ | ⟨⟨l, s⟩, ⟨hl, -⟩, rfl⟩)
  · exact hp (C.band_mem_filledLines_iff.1 hx)
  · exact hl ((C.window_mem_filledLines_iff hφ).1 hx)

namespace Bounds

variable {C} {B : C.Bounds} {c ε : ℝ}

namespace IsGraph

variable {η : P.edge → Ioo (-1 : ℝ) 1} (h : IsGraph B c ε η)
include h

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A zero of the gap off the window is in the band. -/
theorem mem_range_band_of_cutGap {x : P.edge} (hw : x ∉ range C.window)
    {t : Ioo (-1 : ℝ) 1} (ht : IsOnCut C c ε x t)
    (h0 : P.cutGap φ ε (C.collar (x, t)) = 0) : x ∈ range C.band := by
  by_contra hb
  have hm := C.margin_pos
  have hbs : C.margin ≤ |P.sign x.1| := not_lt.1 fun hlt => hb (C.mem_range_band _ hlt)
  have hlev := abs_le.1 (h.thin.abs_crossLevel_le h.sheet ht fun hm => absurd hm hw)
  rw [cutGap, sub_eq_zero] at h0
  rcases le_abs'.1 hbs with e | e
  · linarith [C.sign_collar_le x t e]
  · linarith [C.margin_le_sign_collar x t e]

end IsGraph

omit [IsManifold (𝓡 3) ∞ N] in
/-- A point of the film lies low in the collar, over one of the lines. -/
theorem exists_of_mem_sutureFilm (hφ : P.IsSheet φ) (hthin : ∀ δ ∈ Ioc 0 ε, B.IsThin c δ) {z : N}
    (hz : z ∈ P.sutureFilm φ ε) :
    ∃ x t, C.collar (x, t) = z ∧ (x ∈ C.filledLines ∨ x ∈ C.otherLines) := by
  obtain ⟨hgh, hcs⟩ := hz
  set δ := cutGauge φ z * P.height z
  have hB := hthin δ hgh
  have hh : 0 < P.height z := pos_of_mul_pos_right hgh.1 (Complex.normSq_nonneg _)
  have hcut : P.cutHeight φ δ z = 0 := sub_self _
  have hlow : P.height z < c / 2 := not_le.1 fun hge => by
    have := hB.cutSign_mul_im_neg hφ hcut hge
    rw [hcs, zero_mul] at this
    exact lt_irrefl _ this
  have hc := hB.height_pos
  obtain ⟨⟨x, t⟩, rfl⟩ := C.mem_range_collar z hh.le (by linarith [hB.height_lt_depth])
  have hon : IsOnCut C c δ x t := by
    rw [C.height_collar] at hh hlow
    exact ⟨pos_of_mul_pos_right hh C.depth_pos.le, by linarith, by
      simp only [δ, C.height_collar]⟩
  refine ⟨x, t, rfl, ?_⟩
  have hline : x ∈ range C.band ∨ x ∈ range C.window := by
    by_cases hw : x ∈ range C.window
    · exact Or.inr hw
    obtain ⟨η, hη⟩ := hB.exists_isGraph hφ
    exact Or.inl (hη.mem_range_band_of_cutGap hw hon ((hon.cutSign_eq_zero_iff hgh.1).1 hcs))
  rcases hline with ⟨⟨p, s⟩, rfl⟩ | ⟨⟨l, s⟩, rfl⟩
  · by_cases hp : p.1 ∈ P.filled
    · exact Or.inl (C.band_mem_filledLines_iff.2 hp)
    · exact Or.inr (Or.inl ⟨(p, s), ⟨hp, trivial⟩, rfl⟩)
  · by_cases hl : P.IsParallelToFilled φ l.1
    · exact Or.inl ((C.window_mem_filledLines_iff hφ).2 hl)
    · exact Or.inr (Or.inr ⟨(l, s), ⟨hl, trivial⟩, rfl⟩)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A continuous family of points of the film over all small widths puts its limits in the closure
of its component. -/
theorem exists_mem_closure_of_family {X : Type*} [TopologicalSpace X] (hε : 0 < ε) {K : Set X}
    (hK : IsCompact K) {F : X → N} (hF : Continuous F) (hφc : Continuous φ) {f : Ioc 0 ε → X}
    (hf : ∀ δ, f δ ∈ K ∧ cutGauge φ (F (f δ)) * P.height (F (f δ)) = δ.1 ∧
      P.cutSign φ (F (f δ)) = 0)
    (huniq : ∀ δ : Ioc 0 ε, ∀ v ∈ K, cutGauge φ (F v) * P.height (F v) = δ.1 →
      P.cutSign φ (F v) = 0 → v = f δ) :
    ∃ v ∈ K, cutGauge φ (F v) * P.height (F v) = 0 ∧ P.cutSign φ (F v) = 0 ∧
      ∀ δ, F v ∈ closure (connectedComponentIn (P.sutureFilm φ ε) (F (f δ))) := by
  have hg : Continuous fun v => cutGauge φ (F v) * P.height (F v) :=
    ((Complex.continuous_normSq.comp ((hφc.comp hF).sub continuous_const))).mul
      (P.continuous_height.comp hF)
  have hs : Continuous fun v => P.cutSign φ (F v) := by
    unfold Piece.cutSign cutGauge
    exact ((Complex.continuous_normSq.comp ((hφc.comp hF).sub continuous_const)).mul
      (P.continuous_sign.comp hF)).sub
        ((P.continuous_height.comp hF).mul (Complex.continuous_im.comp (hφc.comp hF)))
  have hfc : Continuous f := continuous_of_isClosed_graph hK (fun δ => (hf δ).1)
    (G := {v : Ioc 0 ε × X | cutGauge φ (F v.2) * P.height (F v.2) = v.1.1 ∧
      P.cutSign φ (F v.2) = 0})
    ((isClosed_eq (hg.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_eq (hs.comp continuous_snd) continuous_const))
    (fun δ => (hf δ).2) fun δ v hv h => huniq δ v hv h.1 h.2
  let δn : ℕ → Ioc (0 : ℝ) ε := fun n => ⟨ε / (n + 1), by positivity,
    div_le_self hε.le (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hδn : Tendsto (fun n => (δn n).1) atTop (𝓝 0) := by
    simpa [δn, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
  obtain ⟨v, hv, hcl⟩ : ∃ v ∈ K, MapClusterPt v atTop fun n => f (δn n) :=
    hK (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n => (hf _).1)))
  refine ⟨v, hv, ?_, ?_, fun δ => ?_⟩
  · have h1 := hcl.continuousAt_comp (hg.continuousAt (x := v))
    rw [show (fun v => cutGauge φ (F v) * P.height (F v)) ∘ (fun n => f (δn n)) =
      fun n => (δn n).1 from funext fun n => (hf _).2.1] at h1
    exact eq_of_nhds_neBot (h1.clusterPt.mono hδn)
  · have h1 := hcl.continuousAt_comp (hs.continuousAt (x := v))
    rw [show (fun v => P.cutSign φ (F v)) ∘ (fun n => f (δn n)) = fun _ => (0 : ℝ) from
      funext fun n => (hf _).2.2] at h1
    exact eq_of_nhds_neBot (h1.clusterPt.mono tendsto_const_nhds)
  · have : PreconnectedSpace (Ioc (0 : ℝ) ε) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
    have hsub := (isPreconnected_range (hF.comp hfc)).subset_connectedComponentIn ⟨δ, rfl⟩
      (F := P.sutureFilm φ ε) fun y ⟨δ', hy⟩ => hy ▸ ⟨by
        rw [comp_apply, (hf δ').2.1]; exact δ'.2, (hf δ').2.2⟩
    refine closure_mono hsub ?_
    have h1 := hcl.continuousAt_comp (hF.continuousAt (x := v))
    exact mem_closure_iff_clusterPt.2 (h1.clusterPt.mono (le_principal_iff.2
      (mem_map.2 (Eventually.of_forall fun n => ⟨δn n, rfl⟩))))

namespace IsGraph

variable {η : P.edge → Ioo (-1 : ℝ) 1} (h : IsGraph B c ε η)
include h

/-- **The filled sutures of a thin cut are those over the filled lines.** -/
theorem filled_iff (hthin : ∀ δ ∈ Ioc 0 ε, B.IsThin c δ) {x : P.edge}
    (hx : ε / c ≤ cutGauge φ x.1) (h0 : P.cutGap φ ε (C.collar (x, η x)) = 0) :
    (∃ y ∈ closure (connectedComponentIn (P.sutureFilm φ ε) (C.collar (x, η x))),
      y ∈ P.filled ∨ P.IsParallelToFilled φ y) ↔ x ∈ C.filledLines := by
  have hε := h.thin.width_pos
  have hc := h.thin.height_pos
  have hd := C.depth_pos
  have hm := C.margin_pos
  have hw := C.width_pos
  have hφc := h.sheet.contMDiff.continuous
  have hon := h.isOnCut x hx
  have hfilm : C.collar (x, η x) ∈ P.sutureFilm φ ε :=
    ⟨by rw [C.height_collar, hon.eq]; exact ⟨hε, le_rfl⟩, (hon.cutSign_eq_zero_iff hε).2 h0⟩
  obtain ⟨hof, hoo⟩ := C.isOpen_lines h.sheet
  constructor
  · rintro ⟨y, hy, hyt⟩
    have hye : P.height y = 0 := hyt.elim (fun hy => (P.filled_subset hy).1) fun hy => hy.1.1
    have hmem : (⟨y, hye⟩ : P.edge) ∈ C.filledLines := by
      rcases hyt with hyf | hyp
      · exact Or.inl ⟨⟨y, P.filled_subset hyf⟩, ⟨0, by norm_num⟩, hyf, Subtype.ext (C.band_zero _)⟩
      · exact Or.inr ⟨⟨y, hyp.1⟩, ⟨0, by norm_num⟩, hyp, Subtype.ext (C.window_zero _)⟩
    set U := C.collar '' (C.filledLines ×ˢ univ)
    set U' := C.collar '' (C.otherLines ×ˢ univ)
    have hUo : IsOpen U := C.isOpenEmbedding_collar.isOpenMap _ (hof.prod isOpen_univ)
    have hU'o : IsOpen U' := C.isOpenEmbedding_collar.isOpenMap _ (hoo.prod isOpen_univ)
    have hdisj : Disjoint U U' :=
      (disjoint_image_iff C.isOpenEmbedding_collar.injective).2
        (disjoint_prod.2 (Or.inl (C.disjoint_lines h.sheet)))
    have hcov : connectedComponentIn (P.sutureFilm φ ε) (C.collar (x, η x)) ⊆ U ∪ U' :=
      fun z hz => by
        obtain ⟨x', t, rfl, hl | hl⟩ := exists_of_mem_sutureFilm h.sheet hthin
          (connectedComponentIn_subset _ _ hz)
        exacts [Or.inl ⟨(x', t), ⟨hl, trivial⟩, rfl⟩, Or.inr ⟨(x', t), ⟨hl, trivial⟩, rfl⟩]
    have hyU : y ∈ U := ⟨(⟨y, hye⟩, ⟨0, by norm_num⟩), ⟨hmem, trivial⟩, C.collar_zero _⟩
    obtain ⟨z, hz⟩ := mem_closure_iff.1 hy U hUo hyU
    have hall := isPreconnected_connectedComponentIn.subset_left_of_subset_union hUo hU'o hdisj
      hcov ⟨z, hz.2, hz.1⟩
    obtain ⟨⟨x', t⟩, ⟨hx', -⟩, he⟩ := hall (mem_connectedComponentIn hfilm)
    obtain rfl : x' = x := congrArg Prod.fst (C.isOpenEmbedding_collar.injective he)
    exact hx'
  rintro (⟨p, s, hp, rfl⟩ | ⟨l, s, hl, rfl⟩)
  · -- over a filled suture
    have hnw : ∀ u, C.band (p, u) ∉ range C.window :=
      fun u => C.band_notMem_range_window h.sheet hp u
    have hfar : ∀ u, C.band (p, u) ∈ C.farEdge := fun u hu => by
      obtain ⟨l, v, e, -⟩ := C.exists_eq_window_of_mem_slab
        (Ioo_subset_Ioo (by norm_num) (by norm_num)) hu
      exact hnw u ⟨_, e⟩
    let F : ℝ × ℝ → N := fun v => C.collar (C.band (p, middle v.1), middle v.2)
    have hF : Continuous F := C.isOpenEmbedding_collar.continuous.comp
      ((C.isOpenEmbedding_band.continuous.comp (continuous_const.prodMk
        (continuous_middle.comp continuous_fst))).prodMk (continuous_middle.comp continuous_snd))
    set K : Set (ℝ × ℝ) := Icc (-(1 / 4)) (1 / 4) ×ˢ Icc 0 (c / C.depth)
    have hcd : c / C.depth ≤ 1 / 2 := by
      rw [div_le_iff₀ hd]; linarith [h.thin.height_lt_depth]
    have hmid : ∀ {v : ℝ × ℝ}, v ∈ K → (middle v.1).1 = v.1 ∧ (middle v.2).1 = v.2 := fun {v} hv =>
      ⟨middle_eq (abs_le.2 ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩),
        middle_eq (abs_le.2 ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩)⟩
    have hkey : ∀ δ : Ioc 0 ε, ∃ v ∈ K, cutGauge φ (F v) * P.height (F v) = δ.1 ∧
        P.cutSign φ (F v) = 0 ∧ ∀ w ∈ K, cutGauge φ (F w) * P.height (F w) = δ.1 →
          P.cutSign φ (F w) = 0 → w = v := fun δ => by
      obtain ⟨η', hη'⟩ := (hthin δ δ.2).exists_isGraph h.sheet
      obtain ⟨σ, -, hσI, -, hσ⟩ := hη'.exists_bandSection
      have hσ' := hσ p (hfar _)
      have hs : (middle (σ p)).1 = σ p :=
        middle_eq (abs_le.2 ⟨by linarith [(hσI p).1], by linarith [(hσI p).2]⟩)
      set t := η' (C.band (p, middle (σ p)))
      have hont := hη'.isOnCut _ (hη'.le_gauge_of_farEdge (hfar (middle (σ p))))
      have ht : t.1 ∈ Icc 0 (c / C.depth) :=
        ⟨hont.pos.le, by rw [le_div_iff₀' hd]; exact hont.le⟩
      have hv : ((σ p, t.1) : ℝ × ℝ) ∈ K := ⟨hσI p, ht⟩
      have hFv : F (σ p, t.1) = C.collar (C.band (p, middle (σ p)), t) := by
        simp only [F, middle_coe (s := t) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      refine ⟨_, hv, by rw [hFv, C.height_collar]; exact hont.eq, ?_, fun w hw hgw hsw => ?_⟩
      · rw [hFv, hont.cutSign_eq_zero_iff δ.2.1]
        exact (hσ' _).2 hs
      obtain ⟨e1, e2⟩ := hmid hw
      have honw : IsOnCut C c δ (C.band (p, middle w.1)) (middle w.2) := by
        simp only [F, C.height_collar] at hgw
        refine ⟨?_, by rw [e2]; exact (le_div_iff₀' hd).1 hw.2.2, hgw⟩
        rw [e2]
        refine hw.2.1.lt_of_ne fun h0 => δ.2.1.ne ?_
        rw [← hgw, e2, ← h0, mul_zero, mul_zero]
      obtain ⟨hge, -⟩ := (hthin δ δ.2).gauge_of_isOnCut honw
      have hteq := (hthin δ δ.2).isOnCut_unique (hη'.isOnCut _ hge) honw
      simp only [F] at hsw
      rw [← hteq, (hη'.isOnCut _ hge).cutSign_eq_zero_iff δ.2.1, hσ', e1] at hsw
      refine Prod.ext hsw ?_
      rw [← e2, ← hteq]
      simp only [t, ← hsw]
    choose f hfK hfg hfs hfu using hkey
    obtain ⟨v, hv, hv1, hv2, hcl⟩ := exists_mem_closure_of_family hε
      (isCompact_Icc.prod isCompact_Icc) hF hφc (fun δ => ⟨hfK δ, hfg δ, hfs δ⟩)
      fun δ w hw => hfu δ w hw
    obtain ⟨e1, e2⟩ := hmid hv
    have hG : 0 < cutGauge φ (F v) :=
      lt_of_lt_of_le (by positivity) (C.gauge_collar _ _ (hnw _) (e2.symm ▸ hv.2.1))
    have hh : P.height (F v) = 0 := (mul_eq_zero.1 hv1).resolve_left hG.ne'
    have ht0 : middle v.2 = ⟨0, by norm_num⟩ := Subtype.ext <| by
      have : P.height (F v) = C.depth * (middle v.2).1 := C.height_collar _ _
      exact (mul_eq_zero.1 (this ▸ hh)).resolve_left hd.ne'
    have hsig : P.sign (F v) = 0 := by
      rw [cutSign, hh, zero_mul, sub_zero] at hv2
      exact (mul_eq_zero.1 hv2).resolve_left hG.ne'
    have hFp : F v = p.1 := by
      simp only [F, ht0, C.collar_zero] at hsig ⊢
      rw [C.sign_band, mul_eq_zero, or_iff_right hm.ne'] at hsig
      rw [show middle v.1 = ⟨0, by norm_num⟩ from Subtype.ext hsig, C.band_zero]
    have hFx : F (f ⟨ε, hε, le_rfl⟩) = C.collar (C.band (p, s), η (C.band (p, s))) := by
      obtain ⟨σ, -, hσI, -, hσ⟩ := h.exists_bandSection
      have hs' : s.1 = σ p := (hσ p (hfar _) s).1 h0
      have hηI := hon.le
      have hwK : ((s.1, (η (C.band (p, s))).1) : ℝ × ℝ) ∈ K :=
        ⟨hs' ▸ hσI p, hon.pos.le, by rw [le_div_iff₀' hd]; exact hon.le⟩
      obtain ⟨e1, e2⟩ := hmid hwK
      have hFw : F (s.1, (η (C.band (p, s))).1) = C.collar (C.band (p, s), η (C.band (p, s))) := by
        simp only [F, show middle s.1 = s from Subtype.ext e1,
          show middle (η (C.band (p, s))).1 = η (C.band (p, s)) from Subtype.ext e2]
      rw [← hfu ⟨ε, hε, le_rfl⟩ _ hwK (by rw [hFw, C.height_collar]; exact hon.eq)
        (by rw [hFw]; exact hfilm.2), hFw]
    exact ⟨p.1, hFp ▸ hFx ▸ hcl _, Or.inl hp⟩
  · -- over a parallel circle
    have hl0 : C.margin ≤ |P.sign l.1| := C.margin_le_abs_sign hl
    obtain ⟨e, he, hel⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ C.margin ≤ e * P.sign l.1 := by
      rcases le_abs'.1 hl0 with h' | h'
      exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
    have hea : ∀ u : ℝ, |e * u| = |u| := fun u => by rcases he with rfl | rfl <;> simp
    have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have hne : e ≠ 0 := fun h0 => by simp [h0] at hee
    have hsz : ∀ u t, C.margin / 2 ≤ e * P.sign (C.collar (C.window (l, u), t)) := fun u t => by
      rcases he with rfl | rfl
      · linarith [C.half_margin_le_sign (l := l) u t (by linarith)]
      · linarith [C.sign_le_neg_half_margin (l := l) u t (by linarith)]
    let F : ℝ × ℝ → N := fun v => C.collar (C.line (l, e * v.1), middle v.2)
    have hF : Continuous F := C.isOpenEmbedding_collar.continuous.comp
      ((C.continuous_line.comp (continuous_const.prodMk (continuous_const.mul continuous_fst))
        ).prodMk (continuous_middle.comp continuous_snd))
    set K : Set (ℝ × ℝ) := {v | v.1 ∈ Icc 0 (1 / 4) ∧ v.2 ∈ Icc 0 (c / C.depth) ∧
      C.depth * v.2 ≤ 2 * B.bound * (C.width * v.1)}
    have hKc : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        ((isClosed_Icc.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter
          (isClosed_le (continuous_const.mul continuous_snd)
            (continuous_const.mul (continuous_const.mul continuous_fst)))))
        fun v hv => ⟨hv.1, hv.2.1⟩
    have hcd : c / C.depth ≤ 1 / 2 := by
      rw [div_le_iff₀ hd]; linarith [h.thin.height_lt_depth]
    have hmid : ∀ {v : ℝ × ℝ}, v.1 ∈ Icc 0 (1 / 2) → v.2 ∈ Icc 0 (c / C.depth) →
        (middle (e * v.1)).1 = e * v.1 ∧ (middle v.2).1 = v.2 := fun {v} h1 h2 =>
      ⟨middle_eq (by rw [hea, abs_of_nonneg h1.1]; exact h1.2),
        middle_eq (abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩)⟩
    -- the height is small against the parameter
    have hsmall : ∀ (u t : Ioo (-1 : ℝ) 1), 0 ≤ t.1 → u.1 ≠ 0 →
        P.cutSign φ (C.collar (C.window (l, u), t)) = 0 →
        C.depth * t ≤ 2 * B.bound * (C.width * |u.1|) := by
      intro u t ht hu hcs
      set z := C.collar (C.window (l, u), t)
      have hz : 0 ≤ P.height z := C.height_nonneg _ ht
      have hv : |(φ z).im| = C.width * |u.1| := by
        simp only [z, C.apply_collar l u t ht, C.im_window, abs_mul, abs_of_pos hw]
      have hre : 0 ≤ (φ z).re := by
        simp only [z, C.apply_collar l u t ht]
        exact (C.re_window_pos l u).le
      have hg := normSq_sub_one_le_two_mul (h.sheet.norm_eq_one z hz) hre
      rw [← sq_abs, hv] at hg
      rw [cutSign, sub_eq_zero] at hcs
      have e1 := congrArg abs hcs
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ cutGauge φ z from Complex.normSq_nonneg _),
        hv, abs_of_nonneg hz, C.height_collar] at e1
      have hpos : 0 < C.width * |u.1| := mul_pos hw (abs_pos.2 hu)
      refine le_of_mul_le_mul_right ?_ hpos
      rw [← e1]
      calc cutGauge φ z * |P.sign z| ≤ 2 * (C.width * |u.1|) ^ 2 * B.bound :=
            mul_le_mul hg (B.abs_sign_le z hz) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hkey : ∀ δ : Ioc 0 ε, ∃ v ∈ K, cutGauge φ (F v) * P.height (F v) = δ.1 ∧
        P.cutSign φ (F v) = 0 ∧ ∀ w ∈ K, cutGauge φ (F w) * P.height (F w) = δ.1 →
          P.cutSign φ (F w) = 0 → w = v := fun δ => by
      obtain ⟨η', hη'⟩ := (hthin δ δ.2).exists_isGraph h.sheet
      obtain ⟨Z, -, hZI, hZ⟩ := hη'.exists_crossing he
      obtain ⟨ha0, ha, ha8⟩ := hη'.walls
      have h4 := (hZ l (1 / 4) ⟨by linarith, by norm_num⟩).2.2.2 rfl
      have hu4 : (middle (e * (1 / 4))).1 = e * (1 / 4) :=
        middle_eq (by rw [hea]; norm_num [abs_of_pos])
      have hlt : Z l < 1 / 4 := by
        refine h4.1 ?_
        obtain ⟨h1, h2⟩ := abs_le.1 ((hthin δ δ.2).abs_crossAt_le h.sheet l
          (s := middle (e * (1 / 4))) (by rw [hu4, hea]; norm_num [abs_of_pos]))
        have hq := hη'.isOnCut _ (hη'.le_gauge_of_wall l (s := middle (e * (1 / 4)))
          (by rw [hu4, hea]; norm_num [abs_of_pos]; linarith))
        rw [cutGap, line, C.crossLevel_window h.sheet _ _ _ hq.pos.le, mul_sub, sub_pos]
        refine lt_of_lt_of_le ?_ (hsz _ _)
        rcases he with rfl | rfl <;> linarith
      set u := middle (e * Z l)
      have hZt : Z l ∈ Icc (C.wall (δ.1 / c)) (1 / 2) :=
        ⟨by linarith [(hZI l).1], by linarith [(hZI l).2]⟩
      have hu : u.1 = e * Z l :=
        middle_eq (by rw [hea, abs_of_pos (by linarith [hZt.1])]; exact hZt.2)
      set t := η' (C.line (l, e * Z l))
      have hge : δ.1 / c ≤ cutGauge φ (C.line (l, e * Z l)).1 := hη'.le_gauge_of_wall l
        (by rw [hu, hea, abs_of_pos (by linarith [hZt.1])]; exact hZt.1)
      have hont := hη'.isOnCut _ hge
      have ht : t.1 ∈ Icc 0 (c / C.depth) :=
        ⟨hont.pos.le, by rw [le_div_iff₀' hd]; exact hont.le⟩
      have hG0 := (hZ l (Z l) hZt).2.2.1 rfl hlt
      have hFv : F (Z l, t.1) = C.collar (C.line (l, e * Z l), t) := by
        simp only [F, middle_coe (s := t) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      have hcs0 : P.cutSign φ (C.collar (C.line (l, e * Z l), t)) = 0 :=
        (hont.cutSign_eq_zero_iff δ.2.1).2 hG0
      have hb := hsmall u t ht.1 (by rw [hu]; exact mul_ne_zero hne (by linarith [hZt.1])) hcs0
      rw [hu, hea, abs_of_pos (by linarith [hZt.1] : 0 < Z l)] at hb
      refine ⟨(Z l, t.1), ⟨⟨by linarith [hZt.1], (hZI l).2⟩, ht, hb⟩,
        by rw [hFv, C.height_collar]; exact hont.eq, by rw [hFv]; exact hcs0,
        fun w hw hgw hsw => ?_⟩
      obtain ⟨e1, e2⟩ := hmid ⟨hw.1.1, by linarith [hw.1.2]⟩ hw.2.1
      have honw : IsOnCut C c δ (C.line (l, e * w.1)) (middle w.2) := by
        simp only [F, C.height_collar] at hgw
        refine ⟨?_, by rw [e2]; exact (le_div_iff₀' hd).1 hw.2.1.2, hgw⟩
        rw [e2]
        refine hw.2.1.1.lt_of_ne fun h0 => δ.2.1.ne ?_
        rw [← hgw, e2, ← h0, mul_zero, mul_zero]
      obtain ⟨hge', -⟩ := (hthin δ δ.2).gauge_of_isOnCut honw
      have hteq := (hthin δ δ.2).isOnCut_unique (hη'.isOnCut _ hge') honw
      simp only [F] at hsw
      rw [← hteq, (hη'.isOnCut _ hge').cutSign_eq_zero_iff δ.2.1] at hsw
      have hwI : w.1 ∈ Icc (C.wall (δ.1 / c)) (1 / 2) := by
        refine ⟨?_, by linarith [hw.1.2]⟩
        by_contra hcon
        refine hge'.not_gt ((C.gauge_window_lt_iff (div_pos δ.2.1 hc)
          (hthin δ δ.2).div_le_width h.sheet l (middle (e * w.1))).2 ?_)
        rw [e1, hea, abs_of_nonneg hw.1.1]
        exact not_le.1 hcon
      have hwZ : w.1 = Z l := by
        rcases lt_trichotomy w.1 (Z l) with h' | h' | h'
        · have := (hZ l w.1 hwI).1 h'
          rw [hsw, mul_zero] at this
          exact absurd this (lt_irrefl _)
        · exact h'
        · have := (hZ l w.1 hwI).2.1 h' hlt
          rw [hsw, mul_zero] at this
          exact absurd this (lt_irrefl _)
      refine Prod.ext hwZ ?_
      rw [← e2, ← hteq]
      simp only [t, hwZ]
    choose f hfK hfg hfs hfu using hkey
    obtain ⟨v, hv, hv1, hv2, hcl⟩ := exists_mem_closure_of_family hε hKc hF hφc
      (fun δ => ⟨hfK δ, hfg δ, hfs δ⟩) fun δ w hw => hfu δ w hw
    obtain ⟨e1, e2⟩ := hmid ⟨hv.1.1, by linarith [hv.1.2]⟩ hv.2.1
    have hv0 : v.1 = 0 := by
      by_contra hne0
      have hu : (middle (e * v.1)).1 ≠ 0 := by rw [e1]; exact mul_ne_zero hne hne0
      have hG : 0 < cutGauge φ (F v) := by
        refine lt_of_lt_of_le ?_ (sq_im_le_normSq_sub_one _)
        simp only [F, line, C.apply_collar l _ _ (e2.symm ▸ hv.2.1.1 : 0 ≤ (middle v.2).1),
          C.im_window]
        positivity
      have hh : P.height (F v) = 0 := (mul_eq_zero.1 hv1).resolve_left hG.ne'
      rw [cutSign, hh, zero_mul, sub_zero] at hv2
      have := hsz (middle (e * v.1)) (middle v.2)
      rw [show P.sign (C.collar (C.window (l, middle (e * v.1)), middle v.2)) = 0 from
        (mul_eq_zero.1 hv2).resolve_left hG.ne', mul_zero] at this
      linarith
    have hv20 : v.2 = 0 := by
      have := hv.2.2
      rw [hv0, mul_zero, mul_zero] at this
      exact le_antisymm (nonpos_of_mul_nonpos_right this hd) hv.2.1.1
    have hFl : F v = l.1 := by
      simp only [F, line, hv20, hv0, mul_zero,
        show middle 0 = ⟨0, by norm_num⟩ from Subtype.ext (middle_eq (by norm_num)),
        C.collar_zero, C.window_zero]
    have hFx : F (f ⟨ε, hε, le_rfl⟩) = C.collar (C.window (l, s), η (C.window (l, s))) := by
      obtain ⟨ha0, ha, ha8⟩ := h.walls
      have hsI : 0 < e * s.1 ∧ |s.1| ≤ 1 / 4 := by
        have hq : ∀ u : Ioo (-1 : ℝ) 1, 1 / 4 < |u.1| → ∀ t, IsOnCut C c ε (C.window (l, u)) t →
            P.cutGap φ ε (C.collar (C.window (l, u), t)) ≠ 0 := fun u hu t ht hG0 => by
          have hv := abs_le.1 (h.thin.abs_crossAt_le h.sheet l hu.le)
          rw [cutGap, C.crossLevel_window h.sheet ε l u ht.pos.le, sub_eq_zero] at hG0
          have := hsz u t
          rcases he with rfl | rfl <;> linarith
        refine ⟨?_, not_lt.1 fun hlt => hq s hlt _ hon h0⟩
        rw [cutGap, sub_eq_zero, crossLevel_eq_of_mem ⟨_, rfl⟩ hon.pos.le, C.im_window] at h0
        have hmul := hsz s (η (C.window (l, s)))
        rw [h0, ← mul_div_assoc, mul_comm ε, ← mul_assoc, ← mul_assoc, mul_div_assoc] at hmul
        refine pos_of_mul_pos_left (b := C.width * (ε / cutGauge φ (C.window (l, s)).1 ^ 2)) ?_
          (by positivity)
        linarith
      have hes : e * (e * s.1) = s.1 := by rw [← mul_assoc, hee, one_mul]
      have habs : e * s.1 = |s.1| := by rw [← hea, abs_of_pos hsI.1]
      have hmd : middle (e * (e * s.1)) = s := by
        rw [hes]; exact middle_coe (by linarith [hsI.2])
      have ht : (η (C.window (l, s))).1 ∈ Icc 0 (c / C.depth) :=
        ⟨hon.pos.le, by rw [le_div_iff₀' hd]; exact hon.le⟩
      have hb := hsmall s _ ht.1 (fun h0 => by rw [h0, mul_zero] at hsI; exact lt_irrefl _ hsI.1)
        hfilm.2
      have hwK : ((e * s.1, (η (C.window (l, s))).1) : ℝ × ℝ) ∈ K :=
        ⟨⟨hsI.1.le, habs.trans_le hsI.2⟩, ht, habs.symm ▸ hb⟩
      have hFw : F (e * s.1, (η (C.window (l, s))).1) =
          C.collar (C.window (l, s), η (C.window (l, s))) := by
        simp only [F, line, hmd, middle_coe (s := η (C.window (l, s)))
          (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      rw [← hfu ⟨ε, hε, le_rfl⟩ _ hwK (by rw [hFw, C.height_collar]; exact hon.eq)
        (by rw [hFw]; exact hfilm.2), hFw]
    exact ⟨l.1, hFl ▸ hFx ▸ hcl _, Or.inr hl⟩

end IsGraph

end Bounds

end Canon.Sutured.CutCollar

end
