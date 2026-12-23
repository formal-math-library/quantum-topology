/-
An anchor beside a separated leaf.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor.Rectangle
import Canon.Lemmas.Surface.FlatCover.Anchor.Turn
import Mathlib.Analysis.Complex.ReImTopology

/-!
# An anchor beside a separated leaf

Let a natural rectangle rest on a separated horizontal leaf and let the vertical leaves through
its two ends have both ends of the deck transformation between them.  The four leaves which
bound a part of it cover, with their far sides, everything outside this compact part, so no end
can stay inside and every horizontal leaf crossing the rectangle is separated.  At the turn of
the ends this makes the transformation horizontally long or anchored.

* `Surface.FlatCover.not_endsIn_compact`: no end stays in a compact set.
* `Surface.FlatCover.separates_of_rectangle`: the leaves across the rectangle are separated.
* `Surface.FlatCover.hLong_or_vAnchor_of_separates`: the conclusion.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {γ : G} {l p mp mn : ℝ → X} {F : ℂ → X} {ε η : ℝ}

/-- The orbit of a deck transformation of infinite order does not stay in a compact set. -/
theorem not_endsIn_compact (D : FlatCover G X) (hγ : ¬ IsOfFinOrder γ) {K : Set X}
    (hK : IsCompact K) (y : X) : ¬ EndsIn γ y K := fun h => by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.2 hγ)
    ((D.finite_smul_inter K hK).subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨γ ^ (n + N) • y, ⟨γ ^ N • y, hN N le_rfl, by simp only [pow_add, mul_smul]⟩,
    hN _ (Nat.le_add_left N n)⟩

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [ContinuousConstSMul G X]

/-- **Separated leaves across a rectangle.** If the leaf under a natural rectangle is separated
and both ends are between two vertical leaves through it, the leaves across it are separated. -/
theorem separates_of_rectangle (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ)
    (hp : D.IsHSeg p univ) (hsep : Separates γ (range p)) (hη : 0 < η)
    (hF : IsNatural D.charts F (Ioo (-(4 * ε)) (4 * ε) ×ℂ Ioo (-η) (4 * ε)))
    (hFp : ∀ x ∈ Ioo (-(4 * ε)) (4 * ε), F (x : ℂ) = p x) {bp bn : ℝ} (hbp : bp ∈ Ioo 0 (4 * ε))
    (hbn : bn ∈ Ioo (-(4 * ε)) 0) (hmp : D.IsVSeg mp univ) (hmp0 : mp 0 = p bp)
    (hmn : D.IsVSeg mn univ) (hmn0 : mn 0 = p bn) (hbep : EndsBeside γ (range mp) (p 0))
    (hben : EndsBeside γ (range mn) (p 0)) {a : ℝ} (ha : a ∈ Ioo 0 (4 * ε))
    (hl : D.IsHSeg l univ) (he : F ((a : ℂ) * I) ∈ range l) : Separates γ (range l) := by
  set Q := Ioo (-(4 * ε)) (4 * ε) ×ℂ Ioo (-η) (4 * ε)
  have hε : 0 < 4 * ε := hbp.1.trans hbp.2
  have hmem : ∀ x y : ℝ, x ∈ Ioo (-(4 * ε)) (4 * ε) → y ∈ Ioo (-η) (4 * ε) →
      (x : ℂ) + y * I ∈ Q := fun x y hx hy => ⟨by simpa using hx, by simpa using hy⟩
  have h0 : (0 : ℝ) ∈ Ioo (-η) (4 * ε) := ⟨neg_neg_of_pos hη, hε⟩
  have h0' : (0 : ℝ) ∈ Ioo (-(4 * ε)) (4 * ε) := ⟨neg_neg_of_pos hε, hε⟩
  have hbp' : bp ∈ Ioo (-(4 * ε)) (4 * ε) := ⟨by linarith [hbp.1], hbp.2⟩
  have hbn' : bn ∈ Ioo (-(4 * ε)) (4 * ε) := ⟨hbn.1, by linarith [hbn.2]⟩
  have ha' : a ∈ Ioo (-η) (4 * ε) := ⟨by linarith [ha.1], ha.2⟩
  have hax : (a : ℂ) * I ∈ Q := by simpa using hmem 0 a h0' ha'
  have hp0 : ∀ x ∈ Ioo (-(4 * ε)) (4 * ε), (x : ℂ) ∈ Q := fun x hx => by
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
      ⟨(neg_neg_of_pos hη).trans_le hz.2.1, hz.2.2.trans_lt ha.2⟩⟩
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
  have hline : ∀ {g : ℝ → X}, D.IsHSeg g univ → ∀ {y : ℝ}, y ∈ Ioo (-η) (4 * ε) →
      (∀ x ∈ Ioo (-(4 * ε)) (4 * ε), F ((x : ℂ) + y * I) = g x) → ∀ x, A ∈ 𝓝 (g x) := by
    intro g hg y hy hgF x
    have hoff : ∀ {m : ℝ → X} {b : ℝ}, D.IsVSeg m univ → g b ∈ range m →
        ∀ x, g x ∈ range m → x = b := fun {m b} hm ⟨u, hu⟩ x ⟨v, hv⟩ =>
      (meet_unique P ordConnected_univ ordConnected_univ hg hm (mem_univ x) (mem_univ b)
        (mem_univ v) (mem_univ u) hv.symm hu.symm).1
    rcases lt_or_ge bp x with hx | hx
    · obtain ⟨x₂, hx₂⟩ := exists_between hbp'.2
      have hx₂' : x₂ ∈ Ioo (-(4 * ε)) (4 * ε) := ⟨hbp'.1.trans hx₂.1, hx₂.2⟩
      refine mem_of_superset (sp.isOpen_left.mem_nhds ?_) hfar.2.2.1
      refine mem_side_of_gt sp hg.continuous (hoff hmp ?_) hx₂.1 ?_ hx
      · exact hgF bp hbp' ▸ (hP _ (hmem bp y hbp' hy)).1 (hreim bp y).1
      · exact hgF x₂ hx₂' ▸ (hP _ (hmem x₂ y hx₂' hy)).2.1 (hx₂.1.trans_eq (hreim x₂ y).1.symm)
    rcases lt_or_ge x bn with hx' | hx'
    · obtain ⟨x₁, hx₁⟩ := exists_between hbn'.1
      have hx₁' : x₁ ∈ Ioo (-(4 * ε)) (4 * ε) := ⟨hx₁.1, hx₁.2.trans hbn'.2⟩
      refine mem_of_superset (sn.isOpen_right.mem_nhds ?_) hfar.2.2.2
      refine mem_side_of_lt sn hg.continuous (hoff hmn ?_) hx₁.2 ?_ hx'
      · exact hgF bn hbn' ▸ (hN _ (hmem bn y hbn' hy)).1 (hreim bn y).1
      · exact hgF x₁ hx₁' ▸ (hN _ (hmem x₁ y hx₁' hy)).2.2 ((hreim x₁ y).1.trans_lt hx₁.2)
    · have hxQ : x ∈ Ioo (-(4 * ε)) (4 * ε) := ⟨hbn'.1.trans_le hx', hx.trans_lt hbp'.2⟩
      exact hgF x hxQ ▸ hFo _ (hmem x y hxQ hy)
  have hcol : ∀ {m : ℝ → X}, D.IsVSeg m univ → ∀ {b : ℝ}, b ∈ Ioo (-(4 * ε)) (4 * ε) →
      F (b : ℂ) ∈ range m → ∀ z ∈ range m, A ∈ 𝓝 z := by
    intro m hm b hb hmb z hz
    obtain ⟨u₀, hu₀⟩ := hmb
    have hg : D.IsVSeg (fun y => F ((y : ℂ) * I + b)) (Ioo (-η) (4 * ε)) := by
      simpa using isVSeg_comp hF 1 (b : ℂ) (s := Ioo (-η) (4 * ε))
        fun y hy => show _ ∈ Q from by simpa [add_comm] using hmem b y hb hy
    obtain ⟨σ, hσ⟩ := hm.exists_reparam hg isPreconnected_Ioo (t₀ := 0) h0 (u₀ := u₀)
      (by simpa using hu₀.symm)
    obtain ⟨u, rfl⟩ := hz
    obtain ⟨y, rfl⟩ : ∃ y, ((σ : ℤ) : ℝ) * (y - 0) + u₀ = u := ⟨((σ : ℤ) : ℝ) * (u - u₀), by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp⟩
    set g : ℝ → X := fun y => m (((σ : ℤ) : ℝ) * (y - 0) + u₀)
    have hgv : D.IsVSeg g univ :=
      (hm.comp_affine σ u₀ (mapsTo_univ _ _)).congr fun y _ => by simp [g]
    have hgF : ∀ y ∈ Ioo (-η) (4 * ε), F ((b : ℂ) + y * I) = g y := fun y hy => by
      rw [add_comm]; exact hσ hy
    have hoff : ∀ {l : ℝ → X} {c : ℝ}, D.IsHSeg l univ → g c ∈ range l →
        ∀ y, g y ∈ range l → y = c := fun {l c} hl ⟨u, hu⟩ y ⟨v, hv⟩ =>
      (meet_unique P ordConnected_univ ordConnected_univ hl hgv (mem_univ v) (mem_univ u)
        (mem_univ y) (mem_univ c) hv hu).2
    rcases lt_or_ge a y with hy | hy
    · obtain ⟨y₂, hy₂⟩ := exists_between ha'.2
      have hy₂' : y₂ ∈ Ioo (-η) (4 * ε) := ⟨ha'.1.trans hy₂.1, hy₂.2⟩
      refine mem_of_superset (sₐ.isOpen_left.mem_nhds ?_) hfar.2.1
      refine mem_side_of_gt sₐ (continuousOn_univ.1 hgv.continuousOn) (hoff hl ?_) hy₂.1 ?_ hy
      · exact hgF a ha' ▸ (hₐ _ (hmem b a hb ha')).1 (hreim b a).2
      · exact hgF y₂ hy₂' ▸ (hₐ _ (hmem b y₂ hb hy₂')).2.1 (hy₂.1.trans_eq (hreim b y₂).2.symm)
    rcases lt_or_ge y 0 with hy' | hy'
    · obtain ⟨y₁, hy₁⟩ := exists_between h0.1
      have hy₁' : y₁ ∈ Ioo (-η) (4 * ε) := ⟨hy₁.1, hy₁.2.trans h0.2⟩
      refine mem_of_superset (s₀.isOpen_right.mem_nhds ?_) hfar.1
      refine mem_side_of_lt s₀ (continuousOn_univ.1 hgv.continuousOn) (hoff hp ?_) hy₁.2 ?_ hy'
      · exact hgF 0 h0 ▸ (h₀ _ (hmem b 0 hb h0)).1 (hreim b 0).2
      · exact hgF y₁ hy₁' ▸ (h₀ _ (hmem b y₁ hb hy₁')).2.2 ((hreim b y₁).2.trans_lt hy₁.2)
    · have hyQ : y ∈ Ioo (-η) (4 * ε) := ⟨h0.1.trans_le hy', hy.trans_lt ha'.2⟩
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

/-- **A separated leaf gives a long segment or an anchor.** -/
theorem hLong_or_vAnchor_of_separates (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hγ : ¬ IsOfFinOrder γ) (hsep : Separates γ (range l)) (hε : 0 < ε)
    (hr : 24 * ε ≤ D.radius)
    (hsq : ∀ x, D.OutsideStars (8 * ε) x → ∃ f : ℂ → X, f 0 = x ∧
      IsNatural D.charts f {z | |z.re| < 4 * ε ∧ |z.im| < 4 * ε}) :
    D.HLong γ ε ∨ D.VAnchor γ ε := by
  rw [or_iff_not_imp_left]
  intro hno
  obtain ⟨u, hu⟩ := exists_turn P hl hγ hε hno
  obtain ⟨F, η, hη, σ, hF, hFl⟩ := exists_rectangle_beside hl hε hr hsq u
  set p : ℝ → X := fun x => l (((σ : ℤ) : ℝ) * x + u)
  have hp : D.IsHSeg p univ := hl.comp_affine σ u (mapsTo_univ _ _)
  have hsep' : Separates γ (range p) := by
    have : range p = range l := hp.range_eq hl ⟨p 0, mem_range_self 0, mem_range_self _⟩
    rwa [this]
  have hturn : ∀ x m, D.IsVSeg m univ → m 0 = p x → ε < |x| →
      EndsBeside γ (range m) (p 0) := fun x m hm he hx => by
    have := hu _ m hm he (by rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using hx)
    simpa [p] using this
  obtain ⟨bp, hbp, mp, hmp, hmp0⟩ :=
    hp.exists_complete (show 2 * ε < 3 * ε by linarith) (subset_univ _)
  obtain ⟨bn, hbn, mn, hmn, hmn0⟩ :=
    hp.exists_complete (show -(3 * ε) < -(2 * ε) by linarith) (subset_univ _)
  have hbp' : bp ∈ Ioo 0 (4 * ε) := ⟨by linarith [hbp.1], by linarith [hbp.2]⟩
  have hbn' : bn ∈ Ioo (-(4 * ε)) 0 := ⟨by linarith [hbn.1], by linarith [hbn.2]⟩
  have hbep := hturn bp mp hmp hmp0 (by rw [abs_of_pos hbp'.1]; linarith [hbp.1])
  have hben := hturn bn mn hmn hmn0 (by rw [abs_of_neg hbn'.2]; linarith [hbn.2])
  have hQ : ∀ x ∈ Ioo (-(4 * ε)) (4 * ε), ∀ y ∈ Ioo (-η) (4 * ε),
      (x : ℂ) + y * I ∈ Ioo (-(4 * ε)) (4 * ε) ×ℂ Ioo (-η) (4 * ε) :=
    fun x hx y hy => ⟨by simpa using hx, by simpa using hy⟩
  have h0' : (0 : ℝ) ∈ Ioo (-(4 * ε)) (4 * ε) := ⟨by linarith, by linarith⟩
  have h0η : (0 : ℝ) ∈ Ioo (-η) (4 * ε) := ⟨by linarith, by linarith⟩
  have hg := isVSeg_comp hF 1 ((ε / 2 : ℝ) * I) (s := Icc 0 ε) fun t ht => show _ ∈ _ ×ℂ _ from
    ⟨by simpa using h0', by simp; constructor <;> linarith [ht.1, ht.2]⟩
  refine ⟨_, hg, fun t ht l' hl' he => ?_⟩
  set a := t + ε / 2 with hadef
  have ha : a ∈ Ioo 0 (4 * ε) := ⟨by linarith [ht.1, hadef], by linarith [ht.2, hadef]⟩
  have ha' : a ∈ Ioo (-η) (4 * ε) := ⟨by linarith [ha.1], ha.2⟩
  have he' : l' 0 = F ((a : ℂ) * I) := he.trans (by simp [a]; ring_nf)
  refine ⟨separates_of_rectangle P hγ hp hsep' hη hF hFl hbp' hbn' hmp hmp0 hmn hmn0 hbep hben
    ha hl' ⟨0, he'⟩, fun x hx m hm hm0 => ?_⟩
  -- the far vertical leaves inherit from the ones through the sides of the rectangle
  obtain ⟨τ, hτ⟩ := hl'.exists_reparam (isHSeg_line hF ((a : ℂ) * I) fun y hy => hQ y hy a ha')
    isPreconnected_Ioo h0' (u₀ := 0) (by simpa using he'.symm)
  set q : ℝ → X := fun y => l' (((τ : ℤ) : ℝ) * y)
  have hq : D.IsHSeg q univ := by simpa using hl'.comp_affine τ 0 (mapsTo_univ _ _)
  have hqF : ∀ y ∈ Ioo (-(4 * ε)) (4 * ε), q y = F ((y : ℂ) + a * I) := fun y hy => by
    simpa [q] using (hτ hy).symm
  have hq0 : q 0 = F ((a : ℂ) * I) := by simpa using hqF 0 h0'
  have hbeside : ∀ {b : ℝ} {n : ℝ → X}, b ∈ Ioo (-(4 * ε)) (4 * ε) → b ≠ 0 → D.IsVSeg n univ →
      n 0 = p b → EndsBeside γ (range n) (p 0) →
        q b ∈ range n ∧ EndsBeside γ (range n) (q 0) := fun {b n} hb hb0 hn hnb hne => by
    obtain ⟨U, V, h, hUV⟩ := rectangle_sides_vertical P hn hF (hQ b hb 0 h0η)
      ⟨0, by simpa [p] using hnb.trans (hFl b hb).symm⟩
    refine ⟨hqF b hb ▸ (hUV _ (hQ b hb a ha')).1 (by simp), ?_⟩
    have e : connectedComponentIn (range n)ᶜ (p 0) = connectedComponentIn (range n)ᶜ (q 0) := by
      have e0 : p 0 = F ((0 : ℝ) + (0 : ℝ) * I) := by simpa [p] using (hFl 0 h0').symm
      have e1 : q 0 = F ((0 : ℝ) + (a : ℝ) * I) := by simpa using hq0
      rcases hb0.lt_or_gt with hlt | hlt
      · rw [e0, e1, h.connectedComponentIn_eq ((hUV _ (hQ 0 h0' 0 h0η)).2.1 (by simpa using hlt)),
          h.connectedComponentIn_eq ((hUV _ (hQ 0 h0' a ha')).2.1 (by simpa using hlt))]
      · rw [e0, e1,
          h.symm.connectedComponentIn_eq ((hUV _ (hQ 0 h0' 0 h0η)).2.2 (by simpa using hlt)),
          h.symm.connectedComponentIn_eq ((hUV _ (hQ 0 h0' a ha')).2.2 (by simpa using hlt))]
    exact hne.mono e.subset
  have hg0 : F (1 * ((t : ℂ) * I) + (ε / 2 : ℝ) * I) = q 0 := by
    rw [hq0]; simp [a]; ring_nf
  simp only [Units.val_one, Int.cast_one]
  rw [hg0]
  set y := ((τ : ℤ) : ℝ) * x
  have hy : |y| = |x| := by rcases Int.units_eq_one_or τ with rfl | rfl <;> simp [y]
  have hmy : q y ∈ range m := ⟨0, hm0.trans (by
    rcases Int.units_eq_one_or τ with rfl | rfl <;> simp [q, y])⟩
  rcases le_total 0 y with hy0 | hy0
  · obtain ⟨hon, hend⟩ := hbeside ⟨by linarith [hbp'.1], hbp'.2⟩ hbp'.1.ne' hmp hmp0 hbep
    exact hend.mono (subset_union_left.trans (up_subset_up P.rotate (isHSeg_rotate_univ.2 hmp)
      (isHSeg_rotate_univ.2 hm) ordConnected_univ (isVSeg_rotate.2 hq) (t := bp) (t' := y)
      (t₁ := 0) (t₂ := y + 1) (mem_univ _) (mem_univ _) hbp'.1
      (by rw [abs_of_nonneg hy0] at hy; linarith [hbp'.2]) (by linarith) hon hmy).2)
  · obtain ⟨hon, hend⟩ := hbeside ⟨hbn'.1, by linarith [hbn'.2]⟩ hbn'.2.ne hmn hmn0 hben
    exact hend.mono (subset_union_left.trans (up_subset_up P.rotate (isHSeg_rotate_univ.2 hm)
      (isHSeg_rotate_univ.2 hmn) ordConnected_univ (isVSeg_rotate.2 hq) (t := y) (t' := bn)
      (t₁ := y - 1) (t₂ := 0) (mem_univ _) (mem_univ _) (by linarith)
      (by rw [abs_of_nonpos hy0] at hy; linarith [hbn'.1]) hbn'.2 hmy hon).1)

end Surface.FlatCover
