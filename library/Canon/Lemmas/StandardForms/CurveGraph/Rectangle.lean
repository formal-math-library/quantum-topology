/-
Separated leaves across a natural rectangle of any shape.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor.Separated

/-!
# Separated leaves across a rectangle of any shape

The rectangle used for anchors may be any natural rectangle, and not only one with sides
proportional to one length: if the leaf through its base is separated and two vertical leaves
through the base have both ends between them, the horizontal leaves across it are separated.

* `StandardForms.CurveGraph.separates_of_natural_rectangle`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X]
  {D : FlatCover G X} {γ : G} {l p mp mn : ℝ → X} {F : ℂ → X} {xl xr yb yt : ℝ}

/-- **Separated leaves across a rectangle.** If the leaf through the base of a natural rectangle
is separated and both ends are between two vertical leaves through the base, the leaves across
the rectangle are separated. -/
theorem separates_of_natural_rectangle (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ)
    (hp : D.IsHSeg p univ) (hsep : Separates γ (range p)) (hyb : yb < 0)
    (hF : IsNatural D.charts F (Ioo xl xr ×ℂ Ioo yb yt))
    (hFp : ∀ x ∈ Ioo xl xr, F (x : ℂ) = p x) {bp bn : ℝ} (hbp : bp ∈ Ioo 0 xr)
    (hbn : bn ∈ Ioo xl 0) (hmp : D.IsVSeg mp univ) (hmp0 : mp 0 = p bp)
    (hmn : D.IsVSeg mn univ) (hmn0 : mn 0 = p bn) (hbep : EndsBeside γ (range mp) (p 0))
    (hben : EndsBeside γ (range mn) (p 0)) {a : ℝ} (ha : a ∈ Ioo 0 yt)
    (hl : D.IsHSeg l univ) (he : F ((a : ℂ) * I) ∈ range l) : Separates γ (range l) := by
  set Q := Ioo xl xr ×ℂ Ioo yb yt
  have hyt : 0 < yt := ha.1.trans ha.2
  have hmem : ∀ x y : ℝ, x ∈ Ioo xl xr → y ∈ Ioo yb yt →
      (x : ℂ) + y * I ∈ Q := fun x y hx hy => ⟨by simpa using hx, by simpa using hy⟩
  have h0 : (0 : ℝ) ∈ Ioo yb yt := ⟨hyb, hyt⟩
  have h0' : (0 : ℝ) ∈ Ioo xl xr := ⟨hbn.1.trans hbn.2, hbp.1.trans hbp.2⟩
  have hbp' : bp ∈ Ioo xl xr := ⟨(hbn.1.trans hbn.2).trans hbp.1, hbp.2⟩
  have hbn' : bn ∈ Ioo xl xr := ⟨hbn.1, hbn.2.trans (hbp.1.trans hbp.2)⟩
  have ha' : a ∈ Ioo yb yt := ⟨hyb.trans ha.1, ha.2⟩
  have hax : (a : ℂ) * I ∈ Q := by simpa using hmem 0 a h0' ha'
  have hp0 : ∀ x ∈ Ioo xl xr, (x : ℂ) ∈ Q := fun x hx => by
    simpa using hmem x 0 hx h0
  have hreim : ∀ x y : ℝ, ((x : ℂ) + y * I).re = x ∧ ((x : ℂ) + y * I).im = y := by simp
  obtain ⟨U₀, V₀, s₀, h₀⟩ := rectangle_sides P hp hF (hp0 0 h0')
    ⟨0, (hFp 0 h0').symm⟩
  obtain ⟨Uₐ, Vₐ, sₐ, hₐ⟩ := rectangle_sides P hl hF hax he
  obtain ⟨Up, Vp, sp, hP⟩ := rectangle_sides_vertical P hmp hF (hp0 bp hbp')
    ⟨0, hmp0.trans (hFp bp hbp').symm⟩
  obtain ⟨Un, Vn, sn, hN⟩ := rectangle_sides_vertical P hmn hF (hp0 bn hbn')
    ⟨0, hmn0.trans (hFp bn hbn').symm⟩
  simp only [ofReal_zero, zero_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
    add_zero] at h₀ hₐ hP hN
  set A := F '' (Icc bn bp ×ℂ Icc 0 a) ∪ (U₀ᶜ ∪ (Vₐᶜ ∪ (Vpᶜ ∪ Unᶜ))) with hA
  have hKQ : Icc bn bp ×ℂ Icc 0 a ⊆ Q := fun z hz =>
    ⟨⟨hbn.1.trans_le hz.1.1, hz.1.2.trans_lt hbp.2⟩,
      ⟨hyb.trans_le hz.2.1, hz.2.2.trans_lt ha.2⟩⟩
  have hKc : IsCompact (F '' (Icc bn bp ×ℂ Icc 0 a)) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (hF.continuousOn.mono hKQ)
  have hQo : IsOpen Q := IsOpen.reProdIm isOpen_Ioo isOpen_Ioo
  -- the four open far sides and the rectangle lie inside
  have hfar : V₀ ⊆ A ∧ Uₐ ⊆ A ∧ Up ⊆ A ∧ Vn ⊆ A :=
    ⟨fun z hz => Or.inr (Or.inl (Set.disjoint_left.1 s₀.disjoint.symm hz)),
      fun z hz => Or.inr (Or.inr (Or.inl (Set.disjoint_left.1 sₐ.disjoint hz))),
      fun z hz => Or.inr (Or.inr (Or.inr (Or.inl (Set.disjoint_left.1 sp.disjoint hz)))),
      fun z hz => Or.inr (Or.inr (Or.inr (Or.inr (Set.disjoint_left.1 sn.disjoint.symm hz))))⟩
  have hFA : F '' Q ⊆ A := image_subset_iff.2 fun z hz => by
    by_contra hzA
    refine hzA (Or.inl ⟨z, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩)
    · exact le_of_not_gt fun h => hzA (hfar.2.2.2 ((hN z hz).2.2 h))
    · exact le_of_not_gt fun h => hzA (hfar.2.2.1 ((hP z hz).2.1 h))
    · exact le_of_not_gt fun h => hzA (hfar.1 ((h₀ z hz).2.2 h))
    · exact le_of_not_gt fun h => hzA (hfar.2.1 ((hₐ z hz).2.1 h))
  have hFo : ∀ z ∈ Q, A ∈ 𝓝 (F z) := fun z hz => mem_of_superset
    (D.map_nhds_eq hF hQo hz ▸ image_mem_map (hQo.mem_nhds hz)) hFA
  -- beyond the rectangle the bounding leaves lie in far sides
  have hline : ∀ {g : ℝ → X}, D.IsHSeg g univ → ∀ {y : ℝ}, y ∈ Ioo yb yt →
      (∀ x ∈ Ioo xl xr, F ((x : ℂ) + y * I) = g x) → ∀ x, A ∈ 𝓝 (g x) := by
    intro g hg y hy hgF x
    have hoff : ∀ {m : ℝ → X} {b : ℝ}, D.IsVSeg m univ → g b ∈ range m →
        ∀ x, g x ∈ range m → x = b := fun {m b} hm ⟨u, hu⟩ x ⟨v, hv⟩ =>
      (meet_unique P ordConnected_univ ordConnected_univ hg hm (mem_univ x) (mem_univ b)
        (mem_univ v) (mem_univ u) hv.symm hu.symm).1
    rcases lt_or_ge bp x with hx | hx
    · obtain ⟨x₂, hx₂⟩ := exists_between hbp'.2
      have hx₂' : x₂ ∈ Ioo xl xr := ⟨hbp'.1.trans hx₂.1, hx₂.2⟩
      refine mem_of_superset (sp.isOpen_left.mem_nhds ?_) hfar.2.2.1
      refine mem_side_of_gt sp hg.continuous (hoff hmp ?_) hx₂.1 ?_ hx
      · exact hgF bp hbp' ▸ (hP _ (hmem bp y hbp' hy)).1 (hreim bp y).1
      · exact hgF x₂ hx₂' ▸ (hP _ (hmem x₂ y hx₂' hy)).2.1 (hx₂.1.trans_eq (hreim x₂ y).1.symm)
    rcases lt_or_ge x bn with hx' | hx'
    · obtain ⟨x₁, hx₁⟩ := exists_between hbn'.1
      have hx₁' : x₁ ∈ Ioo xl xr := ⟨hx₁.1, hx₁.2.trans hbn'.2⟩
      refine mem_of_superset (sn.isOpen_right.mem_nhds ?_) hfar.2.2.2
      refine mem_side_of_lt sn hg.continuous (hoff hmn ?_) hx₁.2 ?_ hx'
      · exact hgF bn hbn' ▸ (hN _ (hmem bn y hbn' hy)).1 (hreim bn y).1
      · exact hgF x₁ hx₁' ▸ (hN _ (hmem x₁ y hx₁' hy)).2.2 ((hreim x₁ y).1.trans_lt hx₁.2)
    · have hxQ : x ∈ Ioo xl xr := ⟨hbn'.1.trans_le hx', hx.trans_lt hbp'.2⟩
      exact hgF x hxQ ▸ hFo _ (hmem x y hxQ hy)
  have hcol : ∀ {m : ℝ → X}, D.IsVSeg m univ → ∀ {b : ℝ}, b ∈ Ioo xl xr →
      F (b : ℂ) ∈ range m → ∀ z ∈ range m, A ∈ 𝓝 z := by
    intro m hm b hb hmb z hz
    obtain ⟨u₀, hu₀⟩ := hmb
    have hg : D.IsVSeg (fun y => F ((y : ℂ) * I + b)) (Ioo yb yt) := by
      simpa using isVSeg_comp hF 1 (b : ℂ) (s := Ioo yb yt)
        fun y hy => show _ ∈ Q from by simpa [add_comm] using hmem b y hb hy
    obtain ⟨σ, hσ⟩ := hm.exists_reparam hg isPreconnected_Ioo (t₀ := 0) h0 (u₀ := u₀)
      (by simpa using hu₀.symm)
    obtain ⟨u, rfl⟩ := hz
    obtain ⟨y, rfl⟩ : ∃ y, ((σ : ℤ) : ℝ) * (y - 0) + u₀ = u := ⟨((σ : ℤ) : ℝ) * (u - u₀), by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp⟩
    set g : ℝ → X := fun y => m (((σ : ℤ) : ℝ) * (y - 0) + u₀)
    have hgv : D.IsVSeg g univ :=
      (hm.comp_affine σ u₀ (mapsTo_univ _ _)).congr fun y _ => by simp [g]
    have hgF : ∀ y ∈ Ioo yb yt, F ((b : ℂ) + y * I) = g y := fun y hy => by
      rw [add_comm]; exact hσ hy
    have hoff : ∀ {l : ℝ → X} {c : ℝ}, D.IsHSeg l univ → g c ∈ range l →
        ∀ y, g y ∈ range l → y = c := fun {l c} hl ⟨u, hu⟩ y ⟨v, hv⟩ =>
      (meet_unique P ordConnected_univ ordConnected_univ hl hgv (mem_univ v) (mem_univ u)
        (mem_univ y) (mem_univ c) hv hu).2
    rcases lt_or_ge a y with hy | hy
    · obtain ⟨y₂, hy₂⟩ := exists_between ha'.2
      have hy₂' : y₂ ∈ Ioo yb yt := ⟨ha'.1.trans hy₂.1, hy₂.2⟩
      refine mem_of_superset (sₐ.isOpen_left.mem_nhds ?_) hfar.2.1
      refine mem_side_of_gt sₐ (continuousOn_univ.1 hgv.continuousOn) (hoff hl ?_) hy₂.1 ?_ hy
      · exact hgF a ha' ▸ (hₐ _ (hmem b a hb ha')).1 (hreim b a).2
      · exact hgF y₂ hy₂' ▸ (hₐ _ (hmem b y₂ hb hy₂')).2.1 (hy₂.1.trans_eq (hreim b y₂).2.symm)
    rcases lt_or_ge y 0 with hy' | hy'
    · obtain ⟨y₁, hy₁⟩ := exists_between h0.1
      have hy₁' : y₁ ∈ Ioo yb yt := ⟨hy₁.1, hy₁.2.trans h0.2⟩
      refine mem_of_superset (s₀.isOpen_right.mem_nhds ?_) hfar.1
      refine mem_side_of_lt s₀ (continuousOn_univ.1 hgv.continuousOn) (hoff hp ?_) hy₁.2 ?_ hy'
      · exact hgF 0 h0 ▸ (h₀ _ (hmem b 0 hb h0)).1 (hreim b 0).2
      · exact hgF y₁ hy₁' ▸ (h₀ _ (hmem b y₁ hb hy₁')).2.2 ((hreim b y₁).2.trans_lt hy₁.2)
    · have hyQ : y ∈ Ioo yb yt := ⟨h0.1.trans_le hy', hy.trans_lt ha'.2⟩
      show A ∈ 𝓝 (g y)
      rw [← hgF y hyQ]
      exact hFo _ (hmem b y hb hyQ)
  have hclosed : IsClosed A := hKc.isClosed.union (s₀.isOpen_left.isClosed_compl.union
    (sₐ.isOpen_right.isClosed_compl.union
      (sp.isOpen_right.isClosed_compl.union sn.isOpen_left.isClosed_compl)))
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun z hz => by
    have hside : ∀ {L U V : Set X}, IsSidePair L U V → z ∉ U → z ∈ L ∨ z ∈ V := fun {L U V} s hU =>
      (em (z ∈ L)).imp_right fun hL => ((s.union_eq.symm.subset hL : z ∈ U ∪ V)).resolve_left hU
    rcases hz with ⟨w, hw, rfl⟩ | hz | hz | hz | hz
    · exact hFo w (hKQ hw)
    · rcases hside s₀ hz with ⟨x, rfl⟩ | h
      · exact hline hp h0 (fun x hx => by simpa using hFp x hx) x
      · exact mem_of_superset (s₀.isOpen_right.mem_nhds h) hfar.1
    · rcases hside sₐ.symm hz with ⟨x, rfl⟩ | h
      · obtain ⟨u₀, hu₀⟩ := he
        obtain ⟨σ, hσ⟩ := hl.exists_reparam (isHSeg_line hF ((a : ℂ) * I) fun x hx =>
          hmem x a hx ha') isPreconnected_Ioo h0' (u₀ := u₀) (by simpa using hu₀.symm)
        have := hline (g := fun x => l (((σ : ℤ) : ℝ) * (x - 0) + u₀))
          ((hl.comp_affine σ u₀ (mapsTo_univ _ _)).congr fun x _ => by simp) ha'
          (fun x hx => hσ hx) (((σ : ℤ) : ℝ) * (x - u₀))
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using this
      · exact mem_of_superset (sₐ.isOpen_left.mem_nhds h) hfar.2.1
    · rcases hside sp.symm hz with h | h
      · exact hcol hmp hbp' ⟨0, hmp0.trans (hFp bp hbp').symm⟩ z h
      · exact mem_of_superset (sp.isOpen_left.mem_nhds h) hfar.2.2.1
    · rcases hside sn hz with h | h
      · exact hcol hmn hbn' ⟨0, hmn0.trans (hFp bn hbn').symm⟩ z h
      · exact mem_of_superset (sn.isOpen_right.mem_nhds h) hfar.2.2.2
  have huniv : A = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, hFA (mem_image_of_mem F hax)⟩
  -- the far side of the leaf above lies above the leaf below
  have hsub : Uₐ ⊆ U₀ := by
    have hd : Disjoint (range l) (range p) := Set.disjoint_left.2 fun z hz hz' =>
      sₐ.symm.notMem_of_mem_left ((hₐ _ (hp0 0 h0')).2.2 (by simpa using ha.1))
        ((hl.range_eq hp ⟨z, hz, hz'⟩).symm ▸ ⟨0, (hFp 0 h0').symm⟩)
    exact subset_union_left.trans (s₀.subset_of_subset sₐ.symm
      (s₀.subset_of_mem (isPreconnected_range hl.continuous) hd he
        ((h₀ _ hax).2.1 (by simpa using ha.1)))
      (sₐ.symm.subset_of_mem (isPreconnected_range hp.continuous) hd.symm
        ⟨0, (hFp 0 h0').symm⟩ ((hₐ _ (hp0 0 h0')).2.2 (by simpa using ha.1)))).2
  obtain ⟨x₁, hx₁⟩ := Uₐ.eq_empty_or_nonempty.resolve_left fun h => by
    simpa [h] using sₐ.nonempty.mono sₐ.subset_closure_left
  obtain ⟨x₂, hx₂⟩ := Vₐ.eq_empty_or_nonempty.resolve_left fun h => by
    simpa [h] using sₐ.nonempty.mono sₐ.subset_closure_right
  refine (separates_or_endsBeside_side P hl hγ sₐ hx₁ hx₂).resolve_right ?_
  rintro (hb | hb)
  · -- both ends above contradict the separation of the leaf below
    obtain ⟨g₁, g₂⟩ := (endsBeside_iff_endsIn P hl hγ sₐ hx₁ (p 0)).1 hb
    rcases (separates_iff_endsIn P hp hγ s₀ (p 0)).1 hsep with ⟨-, h⟩ | ⟨h, -⟩
    exacts [(g₂.mono hsub).not_disjoint h s₀.disjoint, (g₁.mono hsub).not_disjoint h s₀.disjoint]
  · -- an end above the leaf below would stay in the compact part
    obtain ⟨δ, hδ, hδ0, hδV, hδp, hδn⟩ : ∃ δ, ¬ IsOfFinOrder δ ∧ EndsIn δ (p 0) U₀ ∧
        EndsIn δ (p 0) Vₐ ∧ EndsIn δ (p 0) Vp ∧ EndsIn δ (p 0) Un := by
      have hv := (endsBeside_iff_endsIn P hl hγ sₐ.symm hx₂ (p 0)).1 hb
      have h0p : p 0 ∈ Vp := hFp 0 h0' ▸ (hP _ (hp0 0 h0')).2.2 (by simpa using hbp.1)
      have h0n : p 0 ∈ Un := hFp 0 h0' ▸ (hN _ (hp0 0 h0')).2.1 (by simpa using hbn.2)
      have hvp := (endsBeside_iff_endsIn P.rotate (isHSeg_rotate_univ.2 hmp) hγ sp.symm h0p
        (p 0)).1 hbep
      have hvn := (endsBeside_iff_endsIn P.rotate (isHSeg_rotate_univ.2 hmn) hγ sn h0n
        (p 0)).1 hben
      rcases (separates_iff_endsIn P hp hγ s₀ (p 0)).1 hsep with ⟨h, -⟩ | ⟨-, h⟩
      exacts [⟨γ, hγ, h, hv.1, hvp.1, hvn.1⟩,
        ⟨γ⁻¹, fun hf => hγ (isOfFinOrder_inv_iff.1 hf), h, hv.2, hvp.2, hvn.2⟩]
    refine not_endsIn_compact D hδ hKc (p 0) ((((hδ0.inter hδV).inter hδp).inter hδn).mono
      fun z hz => ?_)
    rcases (huniv.symm ▸ mem_univ z : z ∈ A) with h | h | h | h | h
    exacts [h, absurd hz.1.1.1 h, absurd hz.1.1.2 h, absurd hz.1.2 h, absurd hz.2 h]

end StandardForms.CurveGraph
