import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.SheetCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Region
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.LeafSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.MinusDisc

/-!
# The plus part of a cut over a leaf of positive Euler characteristic

Let the sheet be connected with rim off the sutures, and let a leaf in `R₊` lie on one side of the
positive part of the rim. On the positive side the plus part of a fine cut has, below the height, a
component that is the leaf cut down along its rim, and it misses the copy of the sheet. On the
negative side it has a component made of the leaf, the copy of the sheet and a collar of the
negative part of the rim, and it misses the collar on the positive side. So when the closure of the
leaf has positive Euler characteristic and the sheet has none negative, the plus part has a
component of positive Euler characteristic and is not connected.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsFine.exists_component_of_leaf`
-/

noncomputable section

open Set Metric Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar.Bounds.IsFine

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}
  {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ} (hB : B.IsFine c ε)
include hB

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Above a foot of suture function at least the margin the cut suture function is positive away
from the rim and on the negative side of it. -/
private theorem cutSign_pos_of_margin_le (hφ : P.IsSheet φ) {x : P.edge} {z : N}
    (hxz : C.IsFootOf c ε x z) (hx : C.margin ≤ P.sign x.1)
    (hfar : x ∈ range C.window → (φ x.1).im ≤ 0 ∨ C.width / 4 ≤ |(φ x.1).im|) :
    0 < P.cutSign φ z := by
  obtain ⟨t, ht, rfl⟩ := hxz
  rw [hB.cutSign_pos_iff (show C.IsFootOf c ε x _ from ⟨t, ht, rfl⟩).mem_cutBelow.1]
  refine lt_of_le_of_lt ?_
    (lt_of_lt_of_le (by linarith [C.margin_pos] : C.margin / 4 < C.margin / 2)
    (C.margin_le_sign_collar x t hx))
  by_cases h : x ∈ range C.window → C.width / 4 ≤ |(φ x.1).im|
  · exact (le_abs_self _).trans (hB.abs_crossLevel_le hφ ht h)
  · push Not at h
    rw [crossLevel_eq_of_mem h.1 ht.pos.le]
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hB.width_pos.le
      ((hfar h.1).resolve_right h.2.not_ge)) (sq_nonneg _)) (by linarith [C.margin_pos])

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The window feet lie at or beyond the rim level. -/
private theorem rimLevel_le_of_foot (hφ : P.IsSheet φ) {l : P.rim φ} {s : Ioo (-1 : ℝ) 1} {z : N}
    (hz : C.IsFootOf c ε (C.window (l, s)) z) : C.rimLevel c ε ≤ |s.1| := by
  by_contra hlt
  obtain ⟨h1, h2⟩ := hB.toIsThin.cutGauge_window_le_iff hφ l s
  exact (not_le.1 hlt).ne (h2.1 (le_antisymm (h1.2 (not_le.1 hlt).le)
    (hB.toIsThin.le_cutGauge_of_foot hz)))

variable {L : Set N} {x₀ : N}

/-- A leaf on the positive side gives a component of the plus part below the height. -/
private theorem exists_component_of_leaf_pos (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hd : Disjoint (P.rim φ) P.sutures) (hR : IsPreconnected {l : P.rim φ | 0 < P.sign l.1})
    (hL : L = connectedComponentIn (P.rPlus \ P.rim φ) x₀) (hx₀ : x₀ ∈ P.rPlus \ P.rim φ)
    (hLd : Disjoint (closure L) P.sutures)
    (hwin : ∀ l s, (C.window (l, s)).1 ∈ L ↔ 0 < P.sign l.1 ∧ 0 < (1 : ℝ) * s.1) {l₀ : P.rim φ}
    (hl₀ : 0 < P.sign l₀.1) {k : ℤ} (hk : HasEulerChar (closure L) k) :
    ∃ z ∈ {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w},
      HasEulerChar (connectedComponentIn {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w} z) k ∧
      ¬ IsPreconnected {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w} := by
  have hBt := hB.toIsThin
  have hw := C.width_pos
  have hr := hBt.rimLevel_pos_lt
  obtain ⟨z₀, hz₀, χ, -, hχ, hcl, hFL, hFwin⟩ :=
    hB.exists_component_over_leaf hN hφ hR hd hL hx₀ hLd (.inl rfl) hwin hl₀
  obtain rfl := hcl.unique hk
  set Mp : Set N := {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w}
  have hsc : Continuous (P.cutSign φ) :=
    (Piece.contMDiff_cutSign (P := P) hφ.contMDiff).continuous
  have hMp : IsClosed Mp := (isClosed_eq (P.continuous_cutHeight hφ.contMDiff.continuous ε)
    continuous_const).inter (isClosed_le continuous_const hsc)
  set F := connectedComponentIn (P.cutBelow φ c ε) z₀
  have hFG : F ⊆ P.cutBelow φ c ε := connectedComponentIn_subset _ _
  obtain ⟨hFc, V, hV, hFV⟩ := (hB.isLevelPart_below hφ).exists_isOpen_component (x := z₀) hz₀
  have hσ : ∀ x ∈ C.feet c ε F, C.margin ≤ P.sign x.1 := fun x hx =>
    C.margin_le_sign_leaf hd hL hLd (hFL x hx)
  have hFtop : ∀ w ∈ F, c ≤ P.height w → P.cutSign φ w < 0 := by
    intro w hw' hh
    obtain ⟨l, s, -, -, -, -, hfoot, -, him⟩ :=
      hBt.exists_window_of_height_eq hφ (hFG hw').1 (le_antisymm (hFG hw').2 hh)
    have hs : 0 < s.1 := by simpa using ((hwin l s).1 (hFL _ ⟨w, hw', hfoot⟩)).2
    exact neg_of_mul_neg_left (hB.cutSign_mul_im_neg hφ (hFG hw').1 (by linarith [hB.height_pos]))
      (him ▸ (mul_pos hw hs).le)
  -- the window over the positive part of the rim
  set A : Set (P.rim φ) := {l | 0 < P.sign l.1}
  have hrimc : CompactSpace (P.rim φ) := compactSpace_rim hφ
  have hsl : Continuous fun l : P.rim φ => P.sign l.1 :=
    P.continuous_sign.comp continuous_subtype_val
  have hAc : IsClosed A := by
    rw [show A = {l : P.rim φ | 0 ≤ P.sign l.1} from Set.ext fun l => ⟨le_of_lt (α := ℝ), fun h =>
      lt_of_le_of_ne h fun e => disjoint_left.1 hd l.2 ⟨l.2.1, e.symm⟩⟩]
    exact isClosed_le continuous_const hsl
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc.isCompact
  let win : A × Ioo (-1 : ℝ) 1 → P.edge := fun p => C.window (p.1.1, p.2)
  have hwe : IsOpenEmbedding win := C.isOpenEmbedding_window.comp
    ((isOpen_lt continuous_const hsl).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  let q : Ioo (-1 : ℝ) 1 := ⟨1 / 4, by norm_num⟩
  let r₀ : Ioo (-1 : ℝ) 1 := ⟨C.rimLevel c ε, by linarith [hr.1], by linarith [hr.2]⟩
  have hF'iff : ∀ p : A × Ioo (-1 : ℝ) 1, win p ∈ C.feet c ε F ↔ r₀ ≤ p.2 := fun p => by
    refine ⟨fun h => ?_, fun h => hFwin p.1.1 p.2 p.1.2 (by rw [one_mul]; exact h)⟩
    obtain ⟨z, hz, hfoot⟩ := h
    have hs : 0 < p.2.1 := by simpa using ((hwin _ _).1 (hFL _ ⟨z, hz, hfoot⟩)).2
    exact (hB.rimLevel_le_of_foot hφ hfoot).trans_eq (abs_of_pos hs)
  set X : Set N := F ∩ {w | 0 ≤ P.cutSign φ w}
  set F' := C.feet c ε F
  set X' := C.feet c ε X
  set G : Set P.edge := F' \ win '' {p | p.2 < q}
  have hX'iff : ∀ {x z}, C.IsFootOf c ε x z → (x ∈ X' ↔ x ∈ F' ∧ 0 ≤ P.cutSign φ z) :=
    fun {x z} hxz => ⟨fun ⟨w, hw', hxw⟩ => ⟨⟨w, hw'.1, hxw⟩, hBt.point_unique hxw hxz ▸ hw'.2⟩,
      fun ⟨⟨w, hw', hxw⟩, h⟩ => ⟨z, ⟨hBt.point_unique hxw hxz ▸ hw', h⟩, hxz⟩⟩
  have hGX : G ⊆ X' := by
    rintro x ⟨hx, hxq⟩
    obtain ⟨z, hz, hxz⟩ := id hx
    refine (hX'iff hxz).2 ⟨hx, (hB.cutSign_pos_of_margin_le hφ hxz (hσ x hx) fun hxw => ?_).le⟩
    obtain ⟨⟨l, s⟩, rfl⟩ := hxw
    obtain ⟨hl, hs⟩ := (hwin l s).1 (hFL _ hx)
    have hqs : q ≤ s := not_lt.1 fun h => hxq ⟨(⟨l, hl⟩, s), h, rfl⟩
    right
    rw [C.im_window, abs_mul, abs_of_pos hw, abs_of_pos (by linarith)]
    exact le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_left (show (1 / 4 : ℝ) ≤ s.1 from hqs) hw.le)
  have hup : ∀ l s s', win (l, s) ∈ X' → r₀ ≤ s → s ≤ s' → win (l, s') ∈ X' := by
    intro l s s' hX hs hss
    obtain ⟨w, hw', t, ht, hwt⟩ := hX
    have hF' : win (l, s') ∈ F' := (hF'iff (l, s')).2 (hs.trans hss)
    obtain ⟨v, -, hfoot⟩ := id hF'
    obtain ⟨t', ht', hvt⟩ := id hfoot
    refine (hX'iff hfoot).2 ⟨hF', hvt ▸ hB.cutSign_nonneg_right hφ ht ht' hss ?_ (hwt ▸ hw'.2)⟩
    exact lt_of_lt_of_le hr.1 (show C.rimLevel c ε ≤ s.1 from hs)
  have hX'F' : X' ⊆ F' := fun x ⟨w, hw', hx⟩ => ⟨w, hw'.1, hx⟩
  obtain ⟨f, -⟩ := hBt.exists_homeomorph_feet hφ hFG
  obtain ⟨g, -⟩ := hBt.exists_homeomorph_feet hφ (F := X) (inter_subset_left.trans hFG)
  have hGeq : X' \ win '' {p | p.2 < q} = G :=
    Subset.antisymm (fun x hx => ⟨hX'F' hx.1, hx.2⟩) fun x hx => ⟨hGX hx, hx.2⟩
  have hXχ : HasEulerChar X χ := by
    have hlow : ∀ {Y : Set P.edge}, Y ⊆ F' → ∀ p, win p ∈ Y → p.2 < q → r₀ ≤ p.2 :=
      fun {Y} hY p hp _ => (hF'iff p).1 (hY hp)
    have h1 : HasEulerChar G χ := (hasEulerChar_push_iff hwe q r₀ (hlow subset_rfl)
      fun l s s' _ hs hss _ => (hF'iff (l, s')).2 (hs.trans hss)).2 (hχ.of_homeomorph f)
    rw [← hGeq] at h1
    exact ((hasEulerChar_push_iff hwe q r₀ (hlow hX'F')
      fun l s s' h hs hss _ => hup l s s' h hs hss).1 h1).of_homeomorph g.symm
  -- it is connected
  have hrq : r₀ < q := show C.rimLevel c ε < 1 / 4 by linarith [hr.2]
  have hcirc : ∀ l : A, win (l, q) ∈ G := fun l => ⟨(hF'iff (l, q)).2 hrq.le, fun ⟨p, hp, hpe⟩ =>
    (show p.2 < q from hp).ne (congrArg Prod.snd (hwe.injective hpe))⟩
  have hGp : IsPreconnected G := by
    have hF'p : IsPreconnected F' := by
      have : PreconnectedSpace F := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
      have := f.surjective.denseRange.preconnectedSpace f.continuous
      exact isPreconnected_iff_preconnectedSpace.2 this
    classical
    let push : P.edge → P.edge := fun x =>
      if h : x ∈ win '' {p | p.2 ≤ q} then win (h.choose.1, q) else x
    have hp : ∀ p : A × Ioo (-1 : ℝ) 1, p.2 ≤ q → push (win p) = win (p.1, q) := fun p hp => by
      have h : win p ∈ win '' {p | p.2 ≤ q} := ⟨p, hp, rfl⟩
      show (if h : _ then _ else _) = _
      rw [dif_pos h, hwe.injective h.choose_spec.2]
    have hp' : ∀ x ∈ G, push x = x := fun x hx => by
      by_cases h : x ∈ win '' {p | p.2 ≤ q}
      · obtain ⟨p, hp2, rfl⟩ := h
        rw [hp p hp2]
        have : q ≤ p.2 := not_lt.1 fun h => hx.2 ⟨p, h, rfl⟩
        rw [← le_antisymm hp2 this]
      · exact dif_neg h
    set K : Set P.edge := win '' (univ ×ˢ Icc r₀ q)
    have hKc : IsCompact K := (isCompact_univ.prod (Subtype.isCompact_iff.2 (by
      rw [image_subtype_val_Icc]; exact isCompact_Icc))).image hwe.continuous
    have hFc' : IsClosed F' := by
      have : CompactSpace F := isCompact_iff_compactSpace.1
        ((hB.isLevelPart_below hφ).isCompact.of_isClosed_subset hFc hFG)
      have := f.compactSpace
      exact (isCompact_iff_compactSpace.2 this).isClosed
    have hGc : IsClosed G := hFc'.sdiff
      (hwe.isOpenMap _ (isOpen_lt continuous_snd continuous_const))
    have hcont : ContinuousOn push (K ∪ G) := by
      refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hp') hKc.isClosed hGc
      rw [continuousOn_iff_continuous_domRestrict]
      let h := hwe.isEmbedding.homeomorphImage (univ ×ˢ Icc r₀ q)
      refine (hwe.continuous.comp (f := fun y : K => ((h.symm y).1.1, q))
        ((continuous_fst.comp (continuous_subtype_val.comp h.symm.continuous)).prodMk
          continuous_const)).congr fun y => ?_
      obtain ⟨p, rfl⟩ := h.surjective y
      simp only [comp_apply, Homeomorph.symm_apply_apply, domRestrict_apply]
      exact (hp p.1 p.2.2.2).symm
    have hcover : F' ⊆ K ∪ G := fun x hx => by
      by_cases h : x ∈ win '' {p | p.2 < q}
      · obtain ⟨p, hp2, rfl⟩ := h
        exact .inl ⟨p, ⟨trivial, (hF'iff p).1 hx, (show p.2 < q from hp2).le⟩, rfl⟩
      · exact .inr ⟨hx, h⟩
    have him : push '' F' = G := by
      refine Subset.antisymm ?_ fun x hx => ⟨x, hx.1, hp' x hx⟩
      rintro _ ⟨x, hx, rfl⟩
      rcases hcover hx with ⟨p, ⟨-, -, hp2⟩, rfl⟩ | h
      · rw [hp p hp2]; exact hcirc p.1
      · rwa [hp' x h]
    exact him ▸ hF'p.image push (hcont.mono hcover)
  have hX'p : IsPreconnected X' := by
    refine isPreconnected_of_forall (win (⟨l₀, hl₀⟩, q)) fun x hx => ?_
    by_cases hxq : x ∈ win '' {p | p.2 < q}
    swap
    · exact ⟨G, hGX, hcirc _, ⟨hX'F' hx, hxq⟩, hGp⟩
    obtain ⟨⟨l, s⟩, hs, rfl⟩ := hxq
    have hrs := (hF'iff (l, s)).1 (hX'F' hx)
    refine ⟨G ∪ (fun r => win (l, r)) '' Icc s q, union_subset hGX ?_, .inl (hcirc _),
      .inr ⟨s, left_mem_Icc.2 (show s < q from hs).le, rfl⟩,
      hGp.union (win (l, q)) (hcirc l) ⟨q, right_mem_Icc.2 (show s < q from hs).le, rfl⟩
        ((IsInducing.subtypeVal.isPreconnected_image.1 (by
          rw [image_subtype_val_Icc]; exact isPreconnected_Icc)).image _
          (hwe.continuous.comp (Continuous.prodMk_right l)).continuousOn)⟩
    rintro _ ⟨r, hr', rfl⟩
    exact hup l s r hx hrs hr'.1
  have hXp : IsPreconnected X := by
    have := Subtype.preconnectedSpace hX'p
    have := g.symm.surjective.denseRange.preconnectedSpace g.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this
  -- it is a component
  obtain ⟨z₁, hz₁⟩ : X.Nonempty :=
    let ⟨w, hw', _⟩ := hGX (hcirc ⟨l₀, hl₀⟩)
    ⟨w, hw'⟩
  have hXM : X ⊆ Mp := fun w hw' => ⟨(hFG hw'.1).1, hw'.2⟩
  set rest : Set N := Mp ∩ ({w | c ≤ P.height w} ∪ Vᶜ)
  have hdisj : Disjoint X rest := disjoint_left.2 fun w hw' hr' => hr'.2.elim
    (fun h => (hFtop w hw'.1 h).not_ge hw'.2) fun h => h (hFV.subset hw'.1).2
  have hcov : Mp ⊆ X ∪ rest := fun w hw' => by
    by_cases h : w ∈ {w | c ≤ P.height w} ∪ Vᶜ
    · exact .inr ⟨hw', h⟩
    · simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq, not_le] at h
      exact .inl ⟨hFV.symm.subset ⟨⟨hw'.1, h.1.le⟩, h.2⟩, hw'.2⟩
  have hXc : IsClosed X := hFc.inter (isClosed_le continuous_const hsc)
  have hrc : IsClosed rest := hMp.inter
    ((isClosed_le continuous_const P.continuous_height).union hV.isClosed_compl)
  have hstay : ∀ {S : Set N}, IsPreconnected S → S ⊆ Mp → ∀ {w}, w ∈ S → w ∈ X → S ⊆ X :=
    fun {S} hS hSM {w} hwS hwX v hv => (hcov (hSM hv)).resolve_right fun hvr => by
      obtain ⟨u, -, hu1, hu2⟩ := isPreconnected_closed_iff.1 hS X rest hXc hrc (hSM.trans hcov)
        ⟨w, hwS, hwX⟩ ⟨v, hv, hvr⟩
      exact disjoint_left.1 hdisj hu1 hu2
  have hcomp : connectedComponentIn Mp z₁ = X :=
    Subset.antisymm (hstay isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn (hXM hz₁)) hz₁) (hXp.subset_connectedComponentIn hz₁ hXM)
  refine ⟨z₁, hXM hz₁, hcomp.symm ▸ hXχ, fun hconn => ?_⟩
  -- a point over the sheet
  have hd4 := C.depth_pos
  let tc : Ioo (-1 : ℝ) 1 := ⟨c / C.depth, by linarith [div_pos hB.height_pos hd4],
    (div_lt_one hd4).2 (by linarith [hB.four_mul_height_le, hB.height_pos])⟩
  obtain ⟨w, hwA, -, hws⟩ := hB.exists_point_over hφ (a := 1)
    (y := C.collar ((⟨l₀.1, l₀.2.1⟩ : P.edge), tc))
    ⟨C.collar_mem_sheet l₀.2.2 (div_pos hB.height_pos hd4).le,
      by rw [C.height_collar]; exact (mul_div_cancel₀ _ hd4.ne').ge⟩ one_ne_zero
  rw [one_mul] at hws
  exact (hFtop w (hstay hconn subset_rfl (hXM hz₁) hz₁ ⟨hwA.1, hws.le⟩).1 hwA.2).not_ge hws.le

/-- A leaf on the negative side gives a component of the plus part through the copy of the
sheet. -/
private theorem exists_component_of_leaf_neg (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hS : IsPreconnected (P.sheet φ)) {s : ℤ} (hs : HasEulerChar (P.sheet φ) s)
    (hd : Disjoint (P.rim φ) P.sutures) (hR : IsPreconnected {l : P.rim φ | 0 < P.sign l.1})
    (hL : L = connectedComponentIn (P.rPlus \ P.rim φ) x₀) (hx₀ : x₀ ∈ P.rPlus \ P.rim φ)
    (hLd : Disjoint (closure L) P.sutures)
    (hwin : ∀ l t, (C.window (l, t)).1 ∈ L ↔ 0 < P.sign l.1 ∧ 0 < (-1 : ℝ) * t.1) {l₀ : P.rim φ}
    (hl₀ : 0 < P.sign l₀.1) {k : ℤ} (hk : HasEulerChar (closure L) k) :
    ∃ z ∈ {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w},
      HasEulerChar (connectedComponentIn {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w} z)
        (k + s) ∧
      ¬ IsPreconnected {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w} := by
  have hBt := hB.toIsThin
  have hw := C.width_pos
  have hm := C.margin_pos
  have hc := hB.height_pos
  have hd4 := C.depth_pos
  have hr := hBt.rimLevel_pos_lt
  obtain ⟨z₀, hz₀, χ, -, hχ, hcl, hFL, hFwin⟩ :=
    hB.exists_component_over_leaf hN hφ hR hd hL hx₀ hLd (.inr rfl) hwin hl₀
  obtain rfl := hcl.unique hk
  set Mp : Set N := {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w}
  have hsc : Continuous (P.cutSign φ) :=
    (Piece.contMDiff_cutSign (P := P) hφ.contMDiff).continuous
  have hMp : IsClosed Mp := (isClosed_eq (P.continuous_cutHeight hφ.contMDiff.continuous ε)
    continuous_const).inter (isClosed_le continuous_const hsc)
  set F := connectedComponentIn (P.cutBelow φ c ε) z₀
  have hFG : F ⊆ P.cutBelow φ c ε := connectedComponentIn_subset _ _
  obtain ⟨hFc, V, hV, hFV⟩ := (hB.isLevelPart_below hφ).exists_isOpen_component (x := z₀) hz₀
  have hFside : ∀ {w l t}, w ∈ F → C.IsFootOf c ε (C.window (l, t)) w →
      0 < P.sign l.1 ∧ t.1 < 0 := fun {w l t} hw' hfoot => by
    obtain ⟨h1, h2⟩ := (hwin l t).1 (hFL _ ⟨w, hw', hfoot⟩)
    exact ⟨h1, by linarith⟩
  have hFpos : ∀ w ∈ F, 0 < P.cutSign φ w := fun w hw' => by
    obtain ⟨x, hx, -⟩ := hBt.exists_foot (hFG hw')
    refine hB.cutSign_pos_of_margin_le hφ hx
      (C.margin_le_sign_leaf hd hL hLd (hFL x ⟨w, hw', hx⟩)) fun hxw => .inl ?_
    obtain ⟨⟨l, t⟩, rfl⟩ := hxw
    rw [C.im_window]
    exact (mul_neg_of_pos_of_neg hw (hFside hw' hx).2).le
  -- the negative part of the rim and the collar over it
  set A : Set (P.rim φ) := {l | P.sign l.1 < 0}
  have hrimc : CompactSpace (P.rim φ) := compactSpace_rim hφ
  have hsl : Continuous fun l : P.rim φ => P.sign l.1 :=
    P.continuous_sign.comp continuous_subtype_val
  have hne0 : ∀ l : P.rim φ, P.sign l.1 ≠ 0 := fun l h => disjoint_left.1 hd l.2 ⟨l.2.1, h⟩
  have hAc : IsClosed A := by
    rw [show A = {l : P.rim φ | P.sign l.1 ≤ 0} from Set.ext fun l =>
      ⟨le_of_lt (α := ℝ), fun h => lt_of_le_of_ne h (hne0 l)⟩]
    exact isClosed_le hsl continuous_const
  have hAo : IsOpen A := isOpen_lt hsl continuous_const
  have hA : ∀ l ∈ A, P.sign l.1 ≤ -C.margin := fun l hl => by
    have := C.margin_le_abs_sign_rim hd l
    rw [abs_of_neg hl] at this
    linarith
  let a₀ : Ioo (-1 : ℝ) 1 := ⟨-C.rimLevel c ε, by linarith [hr.2], by linarith [hr.1]⟩
  have ha₀ : |a₀.1| = C.rimLevel c ε := by
    show |-C.rimLevel c ε| = _
    rw [abs_neg, abs_of_pos hr.1]
  have hlift : ∀ l, ∃ z, C.IsFootOf c ε (C.window (l, a₀)) z ∧ P.height z = c ∧
      0 < P.cutSign φ z := fun l => by
    obtain ⟨z, hz⟩ := hBt.exists_point_of_foot hφ (x := C.window (l, a₀))
      (hBt.le_cutGauge_window hφ ha₀.ge)
    obtain ⟨x, hx, -, hge⟩ := hBt.exists_foot hz.mem_cutBelow
    have hh : P.height z = c := hge.2 (hx.foot_unique hz ▸
      (hBt.cutGauge_window_le_iff hφ l a₀).2.2 ha₀)
    refine ⟨z, hz, hh, ?_⟩
    obtain ⟨t, ht, rfl⟩ := id hz
    refine pos_of_mul_neg_left (hB.cutSign_mul_im_neg hφ hz.mem_cutBelow.1 (by linarith)) ?_
    rw [C.apply_collar_window l a₀ ht.pos.le, C.im_window]
    exact (mul_neg_of_pos_of_neg hw (neg_neg_of_pos hr.1)).le
  set W : Set N := C.collar '' ((C.window '' (A ×ˢ {t | t.1 < 0})) ×ˢ univ)
  have hWo : IsOpen W := C.isOpenEmbedding_collar.isOpenMap _
    ((C.isOpenEmbedding_window.isOpenMap _ (hAo.prod
      (isOpen_lt continuous_subtype_val continuous_const))).prod isOpen_univ)
  set Y : Set N := Mp ∩ {w | P.height w ≤ c} ∩ W
  have hYfoot : ∀ w ∈ Y, ∃ l ∈ A, ∃ t : Ioo (-1 : ℝ) 1, t ≤ a₀ ∧ -(1 / 4) < t.1 ∧
      C.IsFootOf c ε (C.window (l, t)) w := by
    rintro w ⟨⟨hwM, hwc⟩, ⟨_, u⟩, ⟨⟨⟨l, t⟩, ⟨hl, ht⟩, rfl⟩, -⟩, rfl⟩
    obtain ⟨x, hx, -⟩ := hBt.exists_foot (show _ ∈ P.cutBelow φ c ε from ⟨hwM.1, hwc⟩)
    obtain ⟨u', hu', hxu⟩ := id hx
    obtain rfl : x = C.window (l, t) := congrArg Prod.fst (C.isOpenEmbedding_collar.injective hxu)
    have hrt := hB.rimLevel_le_of_foot hφ hx
    rw [abs_of_neg ht] at hrt
    refine ⟨l, hl, t, show t.1 ≤ -C.rimLevel c ε by linarith, not_le.1 fun h14 => ?_, hx⟩
    have hfar : C.window (l, t) ∈ range C.window → C.width / 4 ≤ |(φ (C.window (l, t)).1).im| :=
      fun _ => by
        rw [C.im_window, abs_mul, abs_of_pos hw, abs_of_neg ht]
        nlinarith
    have h1 := (hBt.cutSign_nonneg_iff_outer hφ hu' hfar).1 (hxu ▸ hwM.2)
    have h2 := (abs_le.1 (hBt.abs_crossLevel_le hφ hu' hfar)).1
    linarith [C.sign_window_le l t (hA l hl)]
  set Km : Set N := {w | w ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ w}
  have hKmeq : Km = P.cutAbove φ c ε ∩ {w | 0 ≤ P.cutSign φ w} := Set.ext fun w =>
    and_congr_right fun h => ⟨le_of_lt (α := ℝ),
      fun h' => lt_of_le_of_ne h' (hB.cutSign_ne_zero hφ h).symm⟩
  obtain ⟨E, -⟩ := hB.exists_copy_pos hφ
  have hKp : IsPreconnected Km := by
    obtain ⟨r, hr1, hr2, hr3, -⟩ := C.exists_retraction hφ hc
      (by linarith [hB.four_mul_height_le])
    have hSc : IsPreconnected (P.sheetAbove φ c) := by
      rw [show P.sheetAbove φ c = r '' P.sheet φ from Subset.antisymm
        (fun y hy => ⟨y, hy.1, hr3 hy⟩) hr2.image_subset]
      exact hS.image r hr1
    have := Subtype.preconnectedSpace hSc
    have : PreconnectedSpace Km :=
      E.symm.surjective.denseRange.preconnectedSpace E.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this
  -- the top of the three parts
  have htop : ∀ w ∈ Km, P.height w ≤ c → w ∈ F ∪ Y := by
    intro w hw' hh
    obtain ⟨l, t, -, -, -, -, hfoot, habs, him⟩ :=
      hBt.exists_window_of_height_eq hφ hw'.1.1 (le_antisymm hh hw'.1.2)
    have hneg := neg_of_mul_neg_right (hB.cutSign_mul_im_neg hφ hw'.1.1
      (by linarith [hw'.1.2])) hw'.2.le
    rw [him] at hneg
    have ht : t.1 < 0 := neg_of_mul_neg_right hneg hw.le
    rcases lt_or_gt_of_ne (hne0 l) with hl | hl
    · refine .inr ⟨⟨⟨hw'.1.1, hw'.2.le⟩, hh⟩, ?_⟩
      obtain ⟨u, -, hu⟩ := hfoot
      exact ⟨_, ⟨⟨(l, t), ⟨hl, ht⟩, rfl⟩, trivial⟩, hu⟩
    · obtain ⟨v, hv, hvfoot⟩ := hFwin l t hl (by rw [← habs, abs_of_neg ht, neg_one_mul])
      exact .inl (hBt.point_unique hvfoot hfoot ▸ hv)
  set X : Set N := F ∪ Y ∪ Km
  have hXM : X ⊆ Mp := union_subset (union_subset (fun w hw' => ⟨(hFG hw').1, (hFpos w hw').le⟩)
    fun w hw' => hw'.1.1) fun w hw' => ⟨hw'.1.1, hw'.2.le⟩
  set rest : Set N := Mp ∩ {w | P.height w ≤ c} ∩ Vᶜ ∩ Wᶜ
  have hrc : IsClosed rest := ((hMp.inter (isClosed_le P.continuous_height continuous_const)).inter
    hV.isClosed_compl).inter hWo.isClosed_compl
  have hdisj : Disjoint X rest := disjoint_left.2 fun w hw' hr' => by
    rcases hw' with (h | h) | h
    · exact hr'.1.2 (hFV.subset h).2
    · exact hr'.2 h.2
    · rcases htop w h hr'.1.1.2 with h' | h'
      exacts [hr'.1.2 (hFV.subset h').2, hr'.2 h'.2]
  have hcov : Mp ⊆ X ∪ rest := fun w hw' => by
    rcases le_or_gt (P.height w) c with h | h
    · by_cases hV' : w ∈ V
      · exact .inl (.inl (.inl (hFV.symm.subset ⟨⟨hw'.1, h⟩, hV'⟩)))
      · by_cases hW' : w ∈ W
        · exact .inl (.inl (.inr ⟨⟨hw', h⟩, hW'⟩))
        · exact .inr ⟨⟨⟨hw', h⟩, hV'⟩, hW'⟩
    · exact .inl (.inr (hKmeq.symm.subset ⟨⟨hw'.1, h.le⟩, hw'.2⟩))
  have hFY : Disjoint F Y := disjoint_left.2 fun w hwF hwY => by
    obtain ⟨l, hl, t, -, -, hfoot⟩ := hYfoot w hwY
    exact (show P.sign l.1 < 0 from hl).not_gt (hFside hwF hfoot).1
  -- compactness
  have hIcc : ∀ a b : Ioo (-1 : ℝ) 1, IsCompact (Icc a b) := fun a b =>
    Subtype.isCompact_iff.2 (by rw [image_subtype_val_Icc]; exact isCompact_Icc)
  have htc : c / C.depth < 1 := (div_lt_one hd4).2 (by linarith [hB.four_mul_height_le])
  have hYc : IsClosed Y := by
    rw [show Y = Mp ∩ {w | P.height w ≤ c} ∩ C.collar '' ((C.window '' (A ×ˢ
        Icc ⟨-(1 / 4), by norm_num⟩ a₀)) ×ˢ Icc ⟨0, by norm_num⟩
          ⟨c / C.depth, by linarith [div_pos hc hd4], htc⟩) from ?_]
    · exact (hMp.inter (isClosed_le P.continuous_height continuous_const)).inter
        ((((hAc.isCompact.prod (hIcc _ _)).image C.isOpenEmbedding_window.continuous).prod
          (hIcc _ _)).image C.isOpenEmbedding_collar.continuous).isClosed
    ext w
    refine ⟨fun hw' => ?_, fun ⟨h, ⟨_, u⟩, ⟨⟨⟨l, t⟩, ⟨hl, _, ht⟩, rfl⟩, _⟩, hu⟩ =>
      ⟨h, ⟨_, u⟩, ⟨⟨(l, t), ⟨hl, lt_of_le_of_lt (show t.1 ≤ -C.rimLevel c ε from ht)
        (neg_neg_of_pos hr.1)⟩, rfl⟩, trivial⟩, hu⟩⟩
    obtain ⟨l, hl, t, ht, ht', u, hu, hwu⟩ := hYfoot w hw'
    exact ⟨hw'.1, _, ⟨⟨(l, t), ⟨hl, ht'.le, ht⟩, rfl⟩, hu.pos.le,
      show u.1 ≤ c / C.depth from (le_div_iff₀' hd4).2 hu.le⟩, hwu⟩
  have hcompact : ∀ {S : Set N}, IsClosed S → S ⊆ Mp → IsCompact S := fun hS' hSM =>
    (hB.admissible.2 ε ⟨hB.width_pos, le_rfl⟩).1.isCompact_zeros.of_isClosed_subset hS'
      fun w hw' => (hSM hw').1
  have hKc : IsClosed Km := hKmeq ▸ ((isClosed_eq (P.continuous_cutHeight hφ.contMDiff.continuous ε)
    continuous_const).inter (isClosed_le continuous_const P.continuous_height)).inter
      (isClosed_le continuous_const hsc)
  have hXc : IsClosed X := (hFc.union hYc).union hKc
  -- its Euler characteristic
  have hKχ : HasEulerChar Km s := by
    obtain ⟨H⟩ := C.nonempty_homotopyEquiv_sheet_above (c := c) (J := Ici 0)
      (by linarith [hB.four_mul_height_le]) hc.le (isUpperSet_Ici 0)
    refine HasEulerChar.of_homeomorph ?_ E.symm
    exact (hs.of_homeomorph (Homeomorph.setCongr (show P.sheet φ =
      {y | y ∈ P.sheet φ ∧ P.height y ∈ Ici (0 : ℝ)} from Set.ext fun y =>
      ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩))).of_homotopyEquiv H.symm
  have hYχ : HasEulerChar Y 0 := by
    obtain ⟨f, -⟩ := hBt.exists_homeomorph_feet hφ (F := Y) fun w hw' => ⟨hw'.1.1.1, hw'.1.2⟩
    refine HasEulerChar.of_homeomorph ?_ f.symm
    have : CompactSpace A := isCompact_iff_compactSpace.1 hAc.isCompact
    have hfeet : C.feet c ε Y = (fun p : A × Ioo (-1 : ℝ) 1 => C.window (p.1.1, p.2)) ''
        {p | p.2 ≤ a₀ ∧ ∀ w, C.IsFootOf c ε (C.window (p.1.1, p.2)) w → 0 ≤ P.cutSign φ w} := by
      ext x
      constructor
      · rintro ⟨w, hw', hx⟩
        obtain ⟨l, hl, t, ht, -, hfoot⟩ := hYfoot w hw'
        exact ⟨(⟨l, hl⟩, t), ⟨ht, fun v hv => hBt.point_unique hfoot hv ▸ hw'.1.1.2⟩,
          hfoot.foot_unique hx⟩
      · rintro ⟨⟨⟨l, hl⟩, t⟩, ⟨ht, hall⟩, rfl⟩
        have ht0 : t.1 < 0 :=
          lt_of_le_of_lt (show t.1 ≤ -C.rimLevel c ε from ht) (neg_neg_of_pos hr.1)
        obtain ⟨w, hwf⟩ := hBt.exists_point_of_foot hφ (x := C.window (l, t))
          (hBt.le_cutGauge_window hφ (by
            rw [abs_of_neg ht0]; linarith [show t.1 ≤ -C.rimLevel c ε from ht]))
        obtain ⟨u, -, hu⟩ := id hwf
        exact ⟨w, ⟨⟨⟨hwf.mem_cutBelow.1, hall w hwf⟩, hwf.mem_cutBelow.2⟩,
          _, ⟨⟨(l, t), ⟨hl, ht0⟩, rfl⟩, trivial⟩, hu⟩, hwf⟩
    rw [hfeet]
    refine hasEulerChar_of_star (e := fun p : A × Ioo (-1 : ℝ) 1 => C.window (p.1.1, p.2))
      (C.isOpenEmbedding_window.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))
      a₀ (fun l => ?_) (fun l t t' ht ht' => ?_)
      ((HasArcs.of_isOpen hφ.hasArcs_rim hAo).hasEulerChar)
    · refine ⟨le_rfl, fun w hwf => ?_⟩
      obtain ⟨z, hz, -, hpos⟩ := hlift l.1
      exact hBt.point_unique hz hwf ▸ hpos.le
    have ht'' : t' ∈ Icc t a₀ := uIcc_of_le (show t ≤ a₀ from ht.1) ▸ ht'
    refine ⟨ht''.2, fun v hv => ?_⟩
    have ht0 : ∀ {r : Ioo (-1 : ℝ) 1}, r ≤ a₀ → r.1 < 0 ∧ C.rimLevel c ε ≤ |r.1| := fun {r} h => by
      have h' : r.1 ≤ -C.rimLevel c ε := h
      exact ⟨by linarith [hr.1], by rw [abs_of_neg (by linarith [hr.1])]; linarith⟩
    obtain ⟨w, hwf⟩ := hBt.exists_point_of_foot hφ (x := C.window (l.1, t))
      (hBt.le_cutGauge_window hφ (ht0 ht.1).2)
    obtain ⟨u, hu, hwu⟩ := id hwf
    obtain ⟨u', hu', rfl⟩ := hv
    exact hB.cutSign_nonneg_left hφ hu' hu ht''.1 (ht0 ht''.2).1 (hwu ▸ ht.2 w hwf)
  have hXχ : HasEulerChar X (χ + s) := by
    have hFYχ :=
      IsLevelSplit.hasEulerChar_of_disjoint (hcompact hFc fun w hw' => hXM (.inl (.inl hw')))
      (hcompact hYc fun w hw' => hXM (.inl (.inr hw'))) hFY hχ hYχ
    rw [add_zero] at hFYχ
    have hcut := hB.admissible.2 ε ⟨hB.width_pos, le_rfl⟩
    have hlow : ∀ w ∈ F ∪ Y, P.height w ≤ c := fun w hw' => hw'.elim (fun h => (hFG h).2) (·.1.2)
    exact IsLevelSplit.hasEulerChar (O := restᶜ ∩ {w | 0 < P.cutSign φ w})
      (G := P.cutHeight φ ε) (s := fun w => P.height w - c)
      { isOpen := hrc.isOpen_compl.inter (isOpen_lt continuous_const hsc)
        contMDiff_fst := hcut.1.contMDiff
        contMDiff_snd := P.isCompactSide.contMDiff.sub contMDiff_const
        isCompact := hcompact hXc hXM
        isClosed_left := hFc.union hYc
        isClosed_right := hKc
        union_eq := rfl
        inter_subset := fun w hw' => ⟨disjoint_left.1 hdisj (.inr hw'.2), hw'.2.2⟩
        mem_iff := fun w hw' => ⟨fun h => (hXM h).1,
          fun h => (hcov ⟨h, hw'.2.le⟩).resolve_right hw'.1⟩
        left_iff := fun w _ hT => ⟨fun h => sub_nonpos.2 (hlow w h),
          fun h => hT.elim id fun hK => htop w hK (sub_nonpos.1 h)⟩
        right_iff := fun w _ hT => ⟨fun h => sub_nonneg.2 h.1.2,
          fun h => hKmeq.symm.subset ⟨⟨(hXM hT).1, sub_nonneg.1 h⟩, (hXM hT).2⟩⟩
        transverse := fun w hw' => surjective_mfderiv_swap_pair
          ((P.isCompactSide.contMDiff.sub contMDiff_const).mdifferentiableAt (by simp))
          (hcut.1.contMDiff.mdifferentiableAt (by simp))
          ((hB.isLevelPart_above hφ).transverse w hw'.2.1
            (sub_eq_zero.2 (le_antisymm (hlow w hw'.1) hw'.2.1.2))) } hFYχ hKχ
  -- it is connected
  obtain ⟨p, hp, hpc, hppos⟩ := hlift l₀
  have hpK : p ∈ Km := ⟨⟨hp.mem_cutBelow.1, hpc.ge⟩, hppos⟩
  have hpF : p ∈ F := by
    obtain ⟨v, hv, hvfoot⟩ := hFwin l₀ a₀ hl₀
      (by show C.rimLevel c ε ≤ -1 * -C.rimLevel c ε; linarith)
    exact hBt.point_unique hvfoot hp ▸ hv
  have hXp : IsPreconnected X := by
    refine isPreconnected_of_forall p fun w hw' => ?_
    rcases hw' with (h | h) | h
    · exact ⟨F, fun v hv => .inl (.inl hv), hpF, h, isPreconnected_connectedComponentIn⟩
    · obtain ⟨l, hl, t, ht, -, hfoot⟩ := hYfoot w h
      set S : Set P.edge := (fun r => C.window (l, r)) '' Icc t a₀
      have hS' : IsPreconnected S := IsPreconnected.image
        (IsInducing.subtypeVal.isPreconnected_image.1 (by
          rw [image_subtype_val_Icc]; exact isPreconnected_Icc))
        _ (C.isOpenEmbedding_window.continuous.comp (Continuous.prodMk_right l)).continuousOn
      have hneg : ∀ {r : Ioo (-1 : ℝ) 1}, r ≤ a₀ → r.1 < 0 ∧ C.rimLevel c ε ≤ |r.1| :=
        fun {r} h' => by
        have h'' : r.1 ≤ -C.rimLevel c ε := h'
        exact ⟨by linarith [hr.1], by rw [abs_of_neg (by linarith [hr.1])]; linarith⟩
      have hSG : ∀ x ∈ S, ε / c ≤ Piece.cutGauge φ x.1 := by
        rintro _ ⟨r, hr', rfl⟩
        exact hBt.le_cutGauge_window hφ (hneg hr'.2).2
      obtain ⟨v, hv, hvc, hvpos⟩ := hlift l
      refine ⟨Km ∪ {u | ∃ x ∈ S, C.IsFootOf c ε x u}, union_subset subset_union_right ?_, .inl hpK,
        .inr ⟨_, ⟨t, left_mem_Icc.2 ht, rfl⟩, hfoot⟩,
        hKp.union v ⟨⟨hv.mem_cutBelow.1, hvc.ge⟩, hvpos⟩ ⟨_, ⟨a₀, right_mem_Icc.2 ht, rfl⟩, hv⟩
          (hBt.isPreconnected_points hφ hS' hSG)⟩
      rintro u ⟨_, ⟨r, hr', rfl⟩, hu⟩
      obtain ⟨t', ht', hut⟩ := id hu
      obtain ⟨t₁, ht₁, hwt⟩ := id hfoot
      exact .inl (.inr ⟨⟨⟨hu.mem_cutBelow.1, hut ▸
        hB.cutSign_nonneg_left hφ ht' ht₁ hr'.1 (hneg hr'.2).1 (hwt ▸ h.1.1.2)⟩,
        hu.mem_cutBelow.2⟩, _, ⟨⟨(l, r), ⟨hl, (hneg hr'.2).1⟩, rfl⟩, trivial⟩, hut⟩)
    · exact ⟨Km, subset_union_right, hpK, h, hKp⟩
  have hstay : ∀ {S : Set N}, IsPreconnected S → S ⊆ Mp → p ∈ S → S ⊆ X :=
    fun {S} hS' hSM hpS v hv => (hcov (hSM hv)).resolve_right fun hvr => by
      obtain ⟨u, -, hu1, hu2⟩ := isPreconnected_closed_iff.1 hS' X rest hXc hrc (hSM.trans hcov)
        ⟨p, hpS, .inr hpK⟩ ⟨v, hv, hvr⟩
      exact disjoint_left.1 hdisj hu1 hu2
  have hcomp : connectedComponentIn Mp p = X :=
    Subset.antisymm (hstay isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn (hXM (.inr hpK)))) (hXp.subset_connectedComponentIn (.inr hpK) hXM)
  refine ⟨p, hXM (.inr hpK), hcomp.symm ▸ hXχ, fun hconn => ?_⟩
  -- a point beside the rim on the other side
  let q : Ioo (-1 : ℝ) 1 := ⟨3 / 4, by norm_num⟩
  obtain ⟨v, hv⟩ := hBt.exists_point_of_foot hφ (x := C.window (l₀, q))
    (hBt.le_cutGauge_window hφ (by
      show C.rimLevel c ε ≤ |(3 / 4 : ℝ)|
      rw [abs_of_pos (by norm_num)]; linarith [hr.2]))
  obtain ⟨x, hx, -, hge⟩ := hBt.exists_foot hv.mem_cutBelow
  have hvc : P.height v ≠ c := fun h => by
    have h1 := (hBt.cutGauge_window_le_iff hφ l₀ q).2.1 (hx.foot_unique hv ▸ hge.1 h)
    rw [show |q.1| = 3 / 4 from abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)] at h1
    linarith [hr.2]
  have hvpos : 0 ≤ P.cutSign φ v := by
    obtain ⟨u, hu, rfl⟩ := id hv
    have hfar : C.window (l₀, q) ∈ range C.window → C.width / 4 ≤ |(φ (C.window (l₀, q)).1).im| :=
      fun _ => by
        rw [C.im_window, abs_mul, abs_of_pos hw, show |q.1| = 3 / 4 from abs_of_pos
          (show (0 : ℝ) < 3 / 4 by norm_num)]
        linarith
    refine (hBt.cutSign_nonneg_iff_outer hφ hu hfar).2
      (((le_abs_self _).trans (hBt.abs_crossLevel_le hφ hu hfar)).trans ?_)
    have h1 := C.margin_le_abs_sign_rim hd l₀
    rw [abs_of_pos hl₀] at h1
    linarith [C.margin_le_sign_window l₀ q h1]
  rcases hstay hconn subset_rfl (hXM (.inr hpK)) ⟨hv.mem_cutBelow.1, hvpos⟩ with (h | h) | h
  · exact (hFside h hv).2.not_ge (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  · obtain ⟨l, hl, t, -, -, hfoot⟩ := hYfoot v h
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (C.isOpenEmbedding_window.injective (hv.foot_unique hfoot))
    exact (show P.sign l₀.1 < 0 from hl).not_gt hl₀
  · exact hvc (le_antisymm hv.mem_cutBelow.2 h.1.2)

/-- Over a leaf in `R₊` of positive Euler characteristic on one side of the positive part of the
rim, the plus part of a fine cut along a connected sheet of Euler characteristic at least zero has
a component of positive Euler characteristic and is not connected. -/
theorem exists_component_of_leaf (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hS : IsPreconnected (P.sheet φ)) {s : ℤ} (hs : HasEulerChar (P.sheet φ) s) (hs0 : 0 ≤ s)
    (hd : Disjoint (P.rim φ) P.sutures) (hR : IsPreconnected {l : P.rim φ | 0 < P.sign l.1})
    (hL : L = connectedComponentIn (P.rPlus \ P.rim φ) x₀) (hx₀ : x₀ ∈ P.rPlus \ P.rim φ)
    (hLd : Disjoint (closure L) P.sutures) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hwin : ∀ l t, (C.window (l, t)).1 ∈ L ↔ 0 < P.sign l.1 ∧ 0 < e * t.1) {l₀ : P.rim φ}
    (hl₀ : 0 < P.sign l₀.1) {k : ℤ} (hk : HasEulerChar (closure L) k) (hk0 : 0 < k) :
    ∃ z ∈ {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w}, ∃ j : ℤ, 0 < j ∧
      HasEulerChar (connectedComponentIn {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w} z) j ∧
      ¬ IsPreconnected {w | P.cutHeight φ ε w = 0 ∧ 0 ≤ P.cutSign φ w} := by
  rcases he with rfl | rfl
  · obtain ⟨z, hz, h1, h2⟩ := hB.exists_component_of_leaf_pos hN hφ hd hR hL hx₀ hLd hwin hl₀ hk
    exact ⟨z, hz, k, hk0, h1, h2⟩
  · obtain ⟨z, hz, h1, h2⟩ :=
      hB.exists_component_of_leaf_neg hN hφ hS hs hd hR hL hx₀ hLd hwin hl₀ hk
    exact ⟨z, hz, k + s, by omega, h1, h2⟩

end Canon.Sutured.CutCollar.Bounds.IsFine

end
