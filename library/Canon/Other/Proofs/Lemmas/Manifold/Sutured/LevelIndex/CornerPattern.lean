import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Film
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.WallChart

/-!
# The patterns of the cornered cut

Off the sheets the patterns of the cornered cut have the sets of the piece. On a seam the parameter
across the rim times the suture function at the rim says which pattern has the seam for a suture,
and it is filled over the circles parallel to filled sutures. So the sutures of both patterns are
circles, those to be filled whole ones.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.window_mem_sutures_iff`,
  `Canon.Sutured.CutCollar.Bounds.IsThin.window_mem_filled_iff`
* `Canon.Sutured.CutCollar.Bounds.IsThin.cornerCut_filled_components`
-/

noncomputable section

open Set Function Topology Filter Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon

/-- An embedding of a space onto the part of a set in the range of an open embedding is an open
embedding into the set. -/
theorem exists_isOpenEmbedding_section {D W X : Type*} [TopologicalSpace D] [TopologicalSpace W]
    [TopologicalSpace X] {Ψ : W → X} (hΨ : IsOpenEmbedding Ψ) {h : D → W} (hh : IsEmbedding h)
    {S : Set X} (hS : ∀ w, Ψ w ∈ S ↔ w ∈ range h) :
    ∃ g : D → S, IsOpenEmbedding g ∧ ∀ d, (g d : X) = Ψ (h d) := by
  refine ⟨fun d => ⟨Ψ (h d), (hS _).2 (mem_range_self d)⟩,
    ⟨(hΨ.isEmbedding.comp hh).codRestrict S fun d => (hS _).2 (mem_range_self d), ?_⟩,
    fun _ => rfl⟩
  convert hΨ.isOpen_range.preimage continuous_subtype_val using 1
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨h d, congrArg Subtype.val hd⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨d, rfl⟩ := (hS w).1 hy
    exact ⟨d, rfl⟩

/-- An open embedding into a set is one into each set equal to it near its range. -/
theorem exists_isOpenEmbedding_of_inter_eq {D X : Type*} [TopologicalSpace D] [TopologicalSpace X]
    {S T O : Set X} (hO : IsOpen O) (hST : S ∩ O = T ∩ O) {g : D → T} (hg : IsOpenEmbedding g)
    (hgO : ∀ d, (g d : X) ∈ O) :
    ∃ g' : D → S, IsOpenEmbedding g' ∧ ∀ d, (g' d : X) = g d := by
  have hmem : ∀ d, (g d : X) ∈ S := fun d => (hST.superset ⟨(g d).2, hgO d⟩).1
  refine ⟨fun d => ⟨g d, hmem d⟩,
    ⟨(IsEmbedding.subtypeVal.comp hg.isEmbedding).codRestrict S hmem, ?_⟩, fun _ => rfl⟩
  obtain ⟨V, hV, hVg⟩ := isOpen_induced_iff.1 hg.isOpen_range
  convert (hV.inter hO).preimage continuous_subtype_val using 1
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨d, hd⟩
    obtain rfl : (g d : X) = y := congrArg Subtype.val hd
    exact ⟨(hVg.superset (mem_range_self d) :), hgO d⟩
  · rintro ⟨hyV, hyO⟩
    obtain ⟨d, hd⟩ : (⟨y, (hST.subset ⟨hy, hyO⟩).1⟩ : T) ∈ range g := hVg.subset hyV
    exact ⟨d, Subtype.ext (congrArg Subtype.val hd :)⟩

namespace Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N} {φ : N → ℂ}

omit [T2Space N] in
/-- An arc of the rim through a point, off finitely many others. -/
theorem Piece.IsSheet.exists_rimArc [T2Space N] (hφ : P.IsSheet φ) (l : P.rim φ) {F : Set N}
    (hF : F.Finite) :
    ∃ ρ : ℝ → P.rim φ, IsOpenEmbedding ρ ∧ ρ 0 = l ∧ ∀ a, (ρ a).1 ∈ F → a = 0 := by
  obtain ⟨g, hg, t, rfl⟩ := hφ.hasArcs_rim l
  obtain ⟨ρ, hρ, hρ0, hρO⟩ := exists_arc_subset hg t
    (O := Subtype.val ⁻¹' (F \ {(g t).1})ᶜ)
    (((hF.subset sdiff_subset).isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds
      fun h => h.2 rfl)
  refine ⟨ρ, hρ, hρ0, fun a ha => hρ.injective (hρ0.symm ▸ Subtype.ext ?_)⟩
  by_contra hne
  exact (hρO (mem_range_self a)).1 ⟨ha, hne⟩

omit [T2Space N] in
/-- Through a common point of rim and sutures runs an arc of the rim along which the sign is that
of the parameter. -/
theorem Piece.IsSheet.exists_rimArc_sign (hφ : P.IsSheet φ) {l : P.rim φ}
    (hl : P.sign l.1 = 0) :
    ∃ ρ : ℝ → P.rim φ, IsOpenEmbedding ρ ∧ ρ 0 = l ∧
      ∀ a, (0 < P.sign (ρ a).1 ↔ 0 < a) ∧ (P.sign (ρ a).1 = 0 ↔ a = 0) := by
  obtain ⟨e, hpe, he⟩ := exists_submersionChart
    (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hφ.contMDiff_im))
    (hφ.transverse_sutures l.1 l.2.1 hl l.2.2) (k := 0) (by simp)
  obtain ⟨g, hg, t, rfl⟩ := hφ.hasArcs_rim l
  obtain ⟨ρ, hρ, hρ0, hρe⟩ := exists_arc_subset hg t
    ((e.open_source.preimage continuous_subtype_val).mem_nhds hpe)
  have hinj : Injective fun a => P.sign (ρ a).1 := fun a b hab => by
    refine hρ.injective (Subtype.ext (e.injOn (hρe (mem_range_self a)).1 (hρe (mem_range_self b)).1
      (Prod.ext ?_ (Subsingleton.elim _ _))))
    rw [he _ (hρe (mem_range_self a)).1, he _ (hρe (mem_range_self b)).1]
    simp only [show P.height (ρ a).1 = 0 from (ρ a).2.1, show P.height (ρ b).1 = 0 from (ρ b).2.1,
      show φ (ρ a).1 = 1 from (ρ a).2.2, show φ (ρ b).1 = 1 from (ρ b).2.2]
    exact congrArg (fun s => ((0 : ℝ), s, (1 : ℂ).im)) hab
  have h0 : P.sign (ρ 0).1 = 0 := by rw [hρ0]; exact hl
  rcases ((P.continuous_sign.comp (continuous_subtype_val.comp hρ.continuous))
    ).strictMono_of_inj hinj with hm | hm
  · exact ⟨ρ, hρ, hρ0, fun a => ⟨by simpa [h0] using hm.lt_iff_lt (a := 0) (b := a),
      ⟨fun h => hinj (h.trans h0.symm), fun h => h.symm ▸ h0⟩⟩⟩
  · refine ⟨fun a => ρ (-a), hρ.comp (Homeomorph.neg ℝ).isOpenEmbedding, by simpa using hρ0,
      fun a => ⟨?_, ⟨fun h => neg_eq_zero.1 (hinj (h.trans h0.symm)), fun h => by simp [h, h0]⟩⟩⟩
    simpa [h0] using hm.lt_iff_gt (a := 0) (b := -a)

namespace Piece

variable {c ε : ℝ} {b : Bool} {y : N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A suture of a pattern of the cornered cut is an old one or on a seam. -/
theorem cornerCut_sutures_cases (hy : y ∈ (P.cornerCut φ c ε b).sutures) :
    y ∈ P.sutures ∩ (P.cornerCut φ c ε b).side ∨ y ∈ seam P.pattern (P.cornerCut φ c ε) :=
  hy.imp id fun h => ⟨h.1.1, cornerCut_inter_side.superset h.1.2⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A filled suture of a pattern of the cornered cut is an old one or on a seam. -/
theorem cornerCut_filled_cases (hy : y ∈ (P.cornerCut φ c ε b).filled) :
    y ∈ P.filled ∩ (P.cornerCut φ c ε b).side ∨ y ∈ seam P.pattern (P.cornerCut φ c ε) :=
  hy.imp id fun h => ⟨h.1.1, cornerCut_inter_side.superset h.1.2⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The filled sutures of the cornered cut are sutures. -/
theorem cornerCut_filled_subset :
    (P.cornerCut φ c ε b).filled ⊆ (P.cornerCut φ c ε b).sutures := fun _ h =>
  h.imp (fun h => ⟨P.filled_subset h.1, h.2⟩) fun h => ⟨h.1, h.2.1.le⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The parts of the cornered cut are closed. -/
theorem isClosed_cornerCut_side (hφ : P.IsSheet φ) (b : Bool) :
    IsClosed (P.cornerCut φ c ε b).side := by
  have hg : Continuous fun x => cutGauge φ x * max (P.height x) c :=
    (Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)).mul
      (P.continuous_height.max continuous_const)
  cases b
  exacts [(isClosed_le continuous_const P.continuous_height).inter
    (isClosed_le continuous_const hg),
    (isClosed_le continuous_const P.continuous_height).inter (isClosed_le hg continuous_const)]

end Piece

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The sign of the product of the suture function and the imaginary part on the window. -/
theorem CutCollar.switch_window_pos_iff (C : CutCollar P φ) (b : Bool) (l : P.rim φ)
    (s : Ioo (-1 : ℝ) 1) :
    0 < (bif b then -1 else 1) * (P.sign (C.window (l, s)).1 * (φ (C.window (l, s)).1).im) ↔
      0 < (bif b then -1 else 1) * (s.1 * P.sign l.1) := by
  have hw := C.width_pos
  rw [C.im_window]
  rcases lt_trichotomy (P.sign l.1) 0 with h | h | h
  · have h' : P.sign (C.window (l, s)).1 < 0 := lt_of_not_ge fun h0 =>
      h.not_ge ((C.le_sign_window_iff (by simpa using C.margin_pos) l s).1 h0)
    cases b <;> simp [mul_pos_iff, mul_neg_iff, h, h', h.not_gt, h'.not_gt, hw, hw.not_gt]
  · simp [h, (C.sign_window_eq_zero_iff l s).2 h]
  · have h' := (C.sign_window_pos_iff l s).2 h
    cases b <;> simp [mul_neg_iff, h, h', h.not_gt, h'.not_gt, hw, hw.not_gt]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- On a seam the switch is continuous. -/
theorem Piece.continuous_switch (b : Bool) :
    Continuous fun v : P.rim φ × Ioo (-1 : ℝ) 1 =>
      (bif b then -1 else 1 : ℝ) * (v.2.1 * P.sign v.1.1) :=
  continuous_const.mul ((continuous_subtype_val.comp continuous_snd).mul
    (P.continuous_sign.comp (continuous_subtype_val.comp continuous_fst)))

omit [IsManifold (𝓡 3) ∞ N] in
/-- A closed part of the seams is compact. -/
theorem CutCollar.isCompact_seamPart (C : CutCollar P φ) (hφ : P.IsSheet φ) (w : ℝ)
    {A : Set (P.rim φ × Ioo (-1 : ℝ) 1)}
    (hA : IsClosed A) :
    IsCompact ((fun v => (C.window v).1) '' (A ∩ {v | |v.2.1| = w})) := by
  have := compactSpace_rim hφ
  refine IsCompact.image ?_ (continuous_subtype_val.comp C.isOpenEmbedding_window.continuous)
  have hfin : {u : Ioo (-1 : ℝ) 1 | |u.1| = w}.Finite :=
    Finite.of_finite_image (((finite_singleton (-w)).insert w).subset
      fun x ⟨u, hu, hux⟩ => hux ▸
        (abs_eq (hu ▸ abs_nonneg u.1)).1 hu) Subtype.val_injective.injOn
  exact ((isCompact_univ.prod hfin.isCompact).of_isClosed_subset
    (hA.inter (isClosed_eq (continuous_subtype_val.comp continuous_snd).abs continuous_const))
    fun v hv => ⟨mem_univ _, hv.2⟩)

namespace CutCollar.Bounds.IsThin

variable {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ} (hB : B.IsThin c ε)
include hB

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The parameter of a seam across the rim is not zero. -/
theorem seam_param_ne {s : Ioo (-1 : ℝ) 1} (hs : |s.1| = C.wall (ε / c)) : s.1 ≠ 0 := fun h => by
  rw [h, abs_zero] at hs
  exact (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).1.ne hs

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A point of the seam, as a point of the copies. -/
theorem window_mem_copies (hφ : P.IsSheet φ) (l : P.rim φ) {s : Ioo (-1 : ℝ) 1}
    (hs : |s.1| = C.wall (ε / c)) :
    (C.window (l, s)).1 ∈ P.edge ∩ (P.side ∩ {x | cutGauge φ x * max (P.height x) c = ε}) :=
  cornerCut_inter_side (P := P) ▸ (hB.mem_seam_iff hφ).2 ⟨l, s, hs, rfl⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The sutures on the seams. -/
theorem window_mem_sutures_iff (hφ : P.IsSheet φ) (b : Bool) (l : P.rim φ)
    {s : Ioo (-1 : ℝ) 1} (hs : |s.1| = C.wall (ε / c)) :
    (C.window (l, s)).1 ∈ (P.cornerCut φ c ε b).sutures ↔
      0 ≤ (bif b then -1 else 1) * (s.1 * P.sign l.1) := by
  set x := (C.window (l, s)).1
  obtain ⟨he, hsd, hg⟩ := hB.window_mem_copies hφ l hs
  have hxs : x ∈ (P.cornerCut φ c ε b).side := by
    cases b
    exacts [⟨hsd, hg.ge⟩, ⟨hsd, hg.le⟩]
  rw [le_iff_lt_or_eq, ← C.switch_window_pos_iff b l s]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact Or.inr (by rw [(C.sign_window_eq_zero_iff l s).1 h.2]; ring)
    · rcases h.lt_or_eq with h' | h'
      · exact Or.inl h'
      refine Or.inr ?_
      have h1 : P.sign x = 0 := by
        cases b <;> simpa [x, C.im_window, C.width_pos.ne', hB.seam_param_ne hs] using h'.symm
      rw [(C.sign_window_eq_zero_iff l s).1 h1]
      ring
  · rintro (h | h)
    · exact Or.inr ⟨⟨he, hsd, hg⟩, h.le⟩
    · refine Or.inl ⟨⟨he, (C.sign_window_eq_zero_iff l s).2 ?_⟩, hxs⟩
      cases b <;> simpa [hB.seam_param_ne hs] using h.symm

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The filled sutures on the seams. -/
theorem window_mem_filled_iff (hφ : P.IsSheet φ) (b : Bool) (l : P.rim φ)
    {s : Ioo (-1 : ℝ) 1} (hs : |s.1| = C.wall (ε / c)) :
    (C.window (l, s)).1 ∈ (P.cornerCut φ c ε b).filled ↔
      P.IsParallelToFilled φ l.1 ∧ 0 < (bif b then -1 else 1) * (s.1 * P.sign l.1) := by
  rw [← C.switch_window_pos_iff b l s,
    ← C.exists_parallel_iff hφ (div_pos hB.width_pos hB.height_pos) hB.div_le_width hs.le]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h, h'⟩)
    · exact absurd h (C.window_notMem_filled hφ _)
    · exact ⟨h', h⟩
  · exact fun ⟨h', h⟩ => Or.inr ⟨hB.window_mem_copies hφ l hs, h, h'⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Old filled sutures are off the sheets. -/
theorem disjoint_filled_sheet (hφ : P.IsSheet φ) :
    Disjoint P.filled (Sutured.sheet (P.cornerCut φ c ε)) := disjoint_left.2 fun y hy hys => by
  obtain ⟨l, s, -, rfl⟩ := (hB.mem_seam_iff hφ).1 ⟨(P.filled_subset hy).1, hys⟩
  exact C.window_notMem_filled hφ _ hy

omit [IsManifold (𝓡 3) ∞ N] in
/-- The sutures of both patterns are closed. -/
theorem isClosed_cornerCut_sutures (hφ : P.IsSheet φ) (b : Bool) :
    IsClosed (P.cornerCut φ c ε b).sutures := by
  have h : (P.cornerCut φ c ε b).sutures = P.sutures ∩ (P.cornerCut φ c ε b).side ∪
      (fun v => (C.window v).1) '' ({v : P.rim φ × Ioo (-1 : ℝ) 1 |
        (0 : ℝ) ≤ (bif b then -1 else 1) * (v.2.1 * P.sign v.1.1)} ∩
          {v | |v.2.1| = C.wall (ε / c)}) := by
    ext y
    constructor
    · intro hy
      rcases cornerCut_sutures_cases hy with h | h
      · exact Or.inl h
      obtain ⟨l, s, hs, rfl⟩ := (hB.mem_seam_iff hφ).1 h
      exact Or.inr ⟨(l, s), ⟨(hB.window_mem_sutures_iff hφ b l hs).1 hy, hs⟩, rfl⟩
    · rintro (h | ⟨⟨l, s⟩, ⟨h, hs⟩, rfl⟩)
      exacts [Or.inl h, (hB.window_mem_sutures_iff hφ b l hs).2 h]
  rw [h]
  exact (P.isCompact_sutures.isClosed.inter (isClosed_cornerCut_side hφ b)).union
    (C.isCompact_seamPart hφ _
      (isClosed_le continuous_const (continuous_switch b))).isClosed

/-- The filled sutures of both patterns are closed. -/
theorem isClosed_cornerCut_filled (hφ : P.IsSheet φ) (b : Bool) :
    IsClosed (P.cornerCut φ c ε b).filled := by
  have h : (P.cornerCut φ c ε b).filled = P.filled ∩ (P.cornerCut φ c ε b).side ∪
      (fun v => (C.window v).1) '' (({v : P.rim φ × Ioo (-1 : ℝ) 1 |
        (0 : ℝ) ≤ (bif b then -1 else 1) * (v.2.1 * P.sign v.1.1)} ∩
          {v | P.IsParallelToFilled φ v.1.1}) ∩ {v | |v.2.1| = C.wall (ε / c)}) := by
    ext y
    constructor
    · intro hy
      rcases cornerCut_filled_cases hy with h | h
      · exact Or.inl h
      obtain ⟨l, s, hs, rfl⟩ := (hB.mem_seam_iff hφ).1 h
      obtain ⟨h1, h2⟩ := (hB.window_mem_filled_iff hφ b l hs).1 hy
      exact Or.inr ⟨(l, s), ⟨⟨h2.le, h1⟩, hs⟩, rfl⟩
    · rintro (h | ⟨⟨l, s⟩, ⟨⟨h, hp⟩, hs⟩, rfl⟩)
      · exact Or.inl h
      refine (hB.window_mem_filled_iff hφ b l hs).2 ⟨hp, h.lt_of_ne fun h0 => ?_⟩
      cases b <;> simp [hB.seam_param_ne hs,
        hp.sign_ne_zero] at h0
  rw [h]
  exact (P.isClosed_filled.inter (isClosed_cornerCut_side hφ b)).union
    (C.isCompact_seamPart hφ _ ((isClosed_le continuous_const (continuous_switch b)).inter
      ((isClopen_parallel hφ).1.preimage continuous_fst))).isClosed

/-- The sutures that are not to be filled are closed. -/
theorem isClosed_cornerCut_diff (hφ : P.IsSheet φ) (b : Bool) :
    IsClosed ((P.cornerCut φ c ε b).sutures \ (P.cornerCut φ c ε b).filled) := by
  have h : (P.cornerCut φ c ε b).sutures \ (P.cornerCut φ c ε b).filled =
      (P.sutures \ P.filled) ∩ (P.cornerCut φ c ε b).side ∪
      (fun v => (C.window v).1) '' (({v : P.rim φ × Ioo (-1 : ℝ) 1 |
        (0 : ℝ) ≤ (bif b then -1 else 1) * (v.2.1 * P.sign v.1.1)} ∩
          {v | ¬ P.IsParallelToFilled φ v.1.1}) ∩ {v | |v.2.1| = C.wall (ε / c)}) := by
    ext y
    constructor
    · rintro ⟨hy, hf⟩
      by_cases hm : y ∈ seam P.pattern (P.cornerCut φ c ε)
      · obtain ⟨l, s, hs, rfl⟩ := (hB.mem_seam_iff hφ).1 hm
        have h0 := (hB.window_mem_sutures_iff hφ b l hs).1 hy
        refine Or.inr ⟨(l, s), ⟨⟨h0, fun hp => hf
          ((hB.window_mem_filled_iff hφ b l hs).2 ⟨hp, h0.lt_of_ne fun h' => ?_⟩)⟩, hs⟩, rfl⟩
        cases b <;> simp [hB.seam_param_ne hs,
          hp.sign_ne_zero] at h'
      · have h := (cornerCut_sutures_cases hy).resolve_right hm
        exact Or.inl ⟨⟨h.1, fun hF => hf (Or.inl ⟨hF, h.2⟩)⟩, h.2⟩
    · rintro (⟨⟨hs, hf⟩, hsd⟩ | ⟨⟨l, s⟩, ⟨⟨h, hp⟩, hs⟩, rfl⟩)
      · refine ⟨Or.inl ⟨hs, hsd⟩, fun hF => ?_⟩
        rcases cornerCut_filled_cases hF with h | h
        · exact hf h.1
        obtain ⟨l, s, hls, rfl⟩ := (hB.mem_seam_iff hφ).1 h
        exact ((hB.window_mem_filled_iff hφ b l hls).1 hF).1.sign_ne_zero
          ((C.sign_window_eq_zero_iff l s).1 hs.2)
      · exact ⟨(hB.window_mem_sutures_iff hφ b l hs).2 h,
          fun hF => hp ((hB.window_mem_filled_iff hφ b l hs).1 hF).1⟩
  rw [h]
  exact (P.isCurve_sutures_diff_filled.isClosed.inter (isClosed_cornerCut_side hφ b)).union
    (C.isCompact_seamPart hφ _ ((isClosed_le continuous_const (continuous_switch b)).inter
      ((isClopen_parallel hφ).compl.1.preimage continuous_fst))).isClosed

/-- A suture to be filled is one whole. -/
theorem cornerCut_filled_components (hφ : P.IsSheet φ) (b : Bool) {x : N}
    (hx : x ∈ (P.cornerCut φ c ε b).filled) :
    connectedComponentIn (P.cornerCut φ c ε b).sutures x ⊆ (P.cornerCut φ c ε b).filled := by
  have hxs : x ∈ (P.cornerCut φ c ε b).sutures := cornerCut_filled_subset hx
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (hB.isClosed_cornerCut_filled hφ b) (hB.isClosed_cornerCut_diff hφ b)
    ((connectedComponentIn_subset _ _).trans fun y hy =>
      (em (y ∈ (P.cornerCut φ c ε b).filled)).imp id fun h => ⟨hy, h⟩)
    (eq_empty_iff_forall_notMem.2 fun y hy => hy.2.2.2 hy.2.1) with h | h
  · exact h
  · exact absurd hx (h (mem_connectedComponentIn hxs)).2

omit [T2Space N] in
/-- Off the old sutures a connected part of a seam is a suture of a pattern whole or not at all,
and is filled whole or not at all. -/
theorem cornerCut_preconnected (hφ : P.IsSheet φ) (b : Bool) {K : Set N}
    (hK : K ⊆ seam P.pattern (P.cornerCut φ c ε) \ P.sutures) (hKc : IsPreconnected K) :
    ((K ∩ (P.cornerCut φ c ε b).sutures).Nonempty → K ⊆ (P.cornerCut φ c ε b).sutures) ∧
      ((K ∩ (P.cornerCut φ c ε b).filled).Nonempty → K ⊆ (P.cornerCut φ c ε b).filled) := by
  set ι : P.rim φ × Ioo (-1 : ℝ) 1 → N := fun v => (C.window v).1
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp C.isOpenEmbedding_window.isEmbedding
  have hKr : ∀ y ∈ K, ∃ v, |v.2.1| = C.wall (ε / c) ∧ P.sign v.1.1 ≠ 0 ∧ ι v = y := fun y hy => by
    obtain ⟨l, s, hs, rfl⟩ := (hB.mem_seam_iff hφ).1 (hK hy).1
    exact ⟨(l, s), hs, fun h0 =>
      (hK hy).2 ⟨(C.window (l, s)).2, (C.sign_window_eq_zero_iff l s).2 h0⟩, rfl⟩
  have hpre : IsPreconnected (ι ⁻¹' K) := hι.toIsInducing.isPreconnected_image.1 (by
    rw [image_preimage_eq_of_subset fun y hy => (hKr y hy).imp fun v hv => hv.2.2]
    exact hKc)
  have hwall : ∀ v ∈ ι ⁻¹' K, |v.2.1| = C.wall (ε / c) ∧
      (bif b then -1 else 1 : ℝ) * (v.2.1 * P.sign v.1.1) ≠ 0 := fun v hv => by
    obtain ⟨v', h1, h2, h3⟩ := hKr _ hv
    obtain rfl : v' = v := hι.injective h3
    refine ⟨h1, ?_⟩
    cases b <;> simp [hB.seam_param_ne h1, h2]
  have hpos : ∀ v₀ ∈ ι ⁻¹' K, 0 ≤ (bif b then -1 else 1 : ℝ) * (v₀.2.1 * P.sign v₀.1.1) →
      ∀ v ∈ ι ⁻¹' K, 0 < (bif b then -1 else 1 : ℝ) * (v.2.1 * P.sign v.1.1) := by
    intro v₀ h₀ hn v hv
    by_contra hle
    obtain ⟨u, hu, hu0⟩ := hpre.intermediate_value hv h₀ (continuous_switch b).continuousOn
      ⟨not_lt.1 hle, hn⟩
    exact (hwall u hu).2 hu0
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, hys⟩ p hp
    obtain ⟨⟨l₀, s₀⟩, hs₀, -, rfl⟩ := hKr y hy
    obtain ⟨⟨l, s⟩, hs, -, rfl⟩ := hKr p hp
    exact (hB.window_mem_sutures_iff hφ b l hs).2
      (hpos _ hy ((hB.window_mem_sutures_iff hφ b l₀ hs₀).1 hys) (l, s) hp).le
  · rintro ⟨y, hy, hyf⟩ p hp
    obtain ⟨⟨l₀, s₀⟩, hs₀, -, rfl⟩ := hKr y hy
    obtain ⟨⟨l, s⟩, hs, -, rfl⟩ := hKr p hp
    obtain ⟨hpar, h0⟩ := (hB.window_mem_filled_iff hφ b l₀ hs₀).1 hyf
    exact (hB.window_mem_filled_iff hφ b l hs).2 ⟨(hpre.image Prod.fst
      continuous_fst.continuousOn).subset_isClopen (isClopen_parallel hφ)
        ⟨l₀, ⟨(l₀, s₀), hy, rfl⟩, hpar⟩ ⟨(l, s), hp, rfl⟩, hpos _ hy h0.le (l, s) hp⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- On the seams the old sutures are sutures of both patterns, and elsewhere exactly one pattern
has the seam for a suture. -/
theorem cornerCut_sutures_seam (hφ : P.IsSheet φ) {x : N}
    (hx : x ∈ seam P.pattern (P.cornerCut φ c ε)) :
    (x ∈ P.sutures → ∀ b, x ∈ (P.cornerCut φ c ε b).sutures) ∧
      (x ∉ P.sutures →
        (x ∈ (P.cornerCut φ c ε false).sutures ↔ x ∉ (P.cornerCut φ c ε true).sutures)) := by
  obtain ⟨l, s, hs, rfl⟩ := (hB.mem_seam_iff hφ).1 hx
  refine ⟨fun h b => ?_, fun h => ?_⟩
  · rw [hB.window_mem_sutures_iff hφ b l hs, (C.sign_window_eq_zero_iff l s).1 h.2]
    simp
  · have h0 : P.sign l.1 ≠ 0 := fun h0 =>
      h ⟨(C.window (l, s)).2, (C.sign_window_eq_zero_iff l s).2 h0⟩
    rw [hB.window_mem_sutures_iff hφ false l hs, hB.window_mem_sutures_iff hφ true l hs]
    simp only [cond_false, cond_true, one_mul, neg_one_mul, neg_nonneg, not_le]
    exact ⟨fun h' => h'.lt_of_ne (mul_ne_zero (hB.seam_param_ne hs) h0).symm, le_of_lt⟩

end CutCollar.Bounds.IsThin

end Sutured

end Canon

end
