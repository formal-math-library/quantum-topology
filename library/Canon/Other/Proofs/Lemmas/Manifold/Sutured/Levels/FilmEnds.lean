import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath
import Mathlib.Topology.Separation.Hausdorff

/-!
# Where the films of the sutures of small cuts end

Over all small widths the sutures of the rounded cuts sweep films. A film keeps its components
under a change of width, and ends on the sutures and the rim. For small widths a component of a
film is near the filled sutures and the rim circles parallel to them exactly when it ends on them,
uniformly along a path of sheets.

## Main definitions

* `Canon.Sutured.Piece.EndsFilled`: the component of the film through a point ends on a filled
  suture or on a circle parallel to one.

## Main results

* `Canon.Sutured.Piece.IsAdmissibleWidth.endsFilled_iff`
* `Canon.Sutured.Piece.IsSheetFamily.exists_endsFilled_iff`
* `Canon.Sutured.Piece.IsSheet.exists_filled_iff`
* `Canon.Sutured.Piece.IsSheet.eventually_filled_subset`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {ε a : ℝ}

/-- The component of the film of width `ε` through `x` ends on a filled suture or on a rim circle
parallel to one. -/
def EndsFilled (P : Piece N) (φ : N → ℂ) (ε : ℝ) (x : N) : Prop :=
  ∃ y ∈ closure (connectedComponentIn (P.sutureFilm φ ε) x), y ∈ P.filmEnd φ

theorem IsChildOfWidth.mem_filled_iff {P' : Piece N} (h : P.IsChildOfWidth φ ε P') {x : N}
    (hx : x ∈ P'.sutures) : x ∈ P'.filled ↔ P.EndsFilled φ ε x :=
  h.2.2.2.2 x hx

/-- A suture of a cut is in the film. -/
theorem mem_sutureFilm (hε : 0 < ε) {x : N} (h : P.cutHeight φ ε x = 0) (hs : P.cutSign φ x = 0) :
    x ∈ P.sutureFilm φ ε :=
  ⟨⟨(sub_eq_zero.1 h).symm ▸ hε, (sub_eq_zero.1 h).le⟩, hs⟩

theorem sutureFilm_mono (h : a ≤ ε) : P.sutureFilm φ a ⊆ P.sutureFilm φ ε :=
  fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩

/-- The film lies in the open piece. -/
theorem sutureFilm_subset (P : Piece N) (φ : N → ℂ) (ε : ℝ) :
    P.sutureFilm φ ε ⊆ {x | 0 < P.height x} := fun _ hx =>
  pos_of_mul_pos_right hx.1.1 (Complex.normSq_nonneg _)

variable {P : ℝ → Piece N} {Φ : ℝ → N → ℂ}

/-- Near the points of weight zero that are off the sutures and the rim there are no films. -/
theorem IsSheetFamily.eventually_cutSign_ne_zero (h : IsSheetFamily P Φ) {p : ℝ × N}
    (hp : p.2 ∈ (P p.1).side) (h0 : cutGauge (Φ p.1) p.2 * (P p.1).height p.2 = 0)
    (hoff : p.2 ∉ (P p.1).sutures ∪ (P p.1).rim (Φ p.1)) :
    ∀ᶠ q in 𝓝 p, 0 < cutGauge (Φ q.1) q.2 * (P q.1).height q.2 →
      (P q.1).cutSign (Φ q.1) q.2 ≠ 0 := by
  have cH := h.height.continuous
  have cS := h.sign.continuous
  have cI : Continuous fun q : ℝ × N => (Φ q.1 q.2).im :=
    Complex.continuous_im.comp h.contMDiff.continuous
  have cR : Continuous fun q : ℝ × N => (Φ q.1 q.2).re :=
    Complex.continuous_re.comp h.contMDiff.continuous
  by_cases hh : (P p.1).height p.2 = 0
  · have hS : (P p.1).sign p.2 ≠ 0 := fun hs => hoff (.inl ⟨hh, hs⟩)
    have hg : Complex.normSq (Φ p.1 p.2 - 1) ≠ 0 := fun hg =>
      hoff (.inr ⟨hh, sub_eq_zero.1 (Complex.normSq_eq_zero.1 hg)⟩)
    have hc : Continuous fun q : ℝ × N => (P q.1).cutSign (Φ q.1) q.2 :=
      ((Complex.continuous_normSq.comp (h.contMDiff.continuous.sub continuous_const)).mul cS).sub
        (cH.mul cI)
    refine ((hc.tendsto p).eventually_ne ?_).mono fun q hq _ => hq
    simp [cutSign, cutGauge, hh, hg, hS]
  · have hpos : 0 < (P p.1).height p.2 := (show 0 ≤ (P p.1).height p.2 from hp).lt_of_ne' hh
    have h1 : Φ p.1 p.2 = 1 :=
      sub_eq_zero.1 (Complex.normSq_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hh))
    have hA : ContinuousAt (fun q : ℝ × N => 2 * (Φ q.1 q.2).im * (P q.1).sign q.2 /
        (1 + (Φ q.1 q.2).re) - (P q.1).height q.2) p :=
      ((((continuous_const.mul cI).mul cS).continuousAt).div
        (continuous_const.add cR).continuousAt (by simp [h1])).sub cH.continuousAt
    filter_upwards [hA.eventually_ne (show _ ≠ (0 : ℝ) by simp [h1, hh]),
      (cH.tendsto p).eventually_const_lt hpos,
      (cR.tendsto p).eventually_const_lt (show (0 : ℝ) < (Φ p.1 p.2).re by simp [h1])]
      with q hq hqh hqr hu hcut
    have hne : Φ q.1 q.2 ≠ 1 := fun he => by simp [cutGauge, he] at hu
    have hn : (Φ q.1 q.2).re * (Φ q.1 q.2).re + (Φ q.1 q.2).im * (Φ q.1 q.2).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
        (h.isSheet q.1).norm_eq_one _ hqh.le, one_pow]
    have hv : (Φ q.1 q.2).im ≠ 0 := fun hv =>
      hne ((h.isSheet q.1).eq_one_of_im_eq_zero hqh.le hv hqr.le)
    refine hq ?_
    have hu' : 1 + (Φ q.1 q.2).re ≠ 0 := by linarith
    refine (mul_eq_zero.1 (?_ : (Φ q.1 q.2).im * _ = 0)).resolve_left hv
    simp only [cutSign, cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero] at hcut
    field_simp
    linear_combination (1 + (Φ q.1 q.2).re) * hcut -
      (P q.1).sign q.2 * ((Φ q.1 q.2).re - 1) * hn

variable {P : Piece N}

/-- A film ends at weight zero on sutures and rim. -/
theorem IsSheet.mem_of_mem_closure_film [T2Space N] (hφ : P.IsSheet φ) {y : N}
    (hy : y ∈ closure (P.sutureFilm φ ε)) (h0 : cutGauge φ y * P.height y = 0) :
    y ∈ P.sutures ∪ P.rim φ := by
  by_contra hoff
  have hside : y ∈ P.side := closure_minimal
    (fun z hz => (sutureFilm_subset P φ ε hz).out.le) P.isCompact_side.isClosed hy
  obtain ⟨z, hzev, hz⟩ := mem_closure_iff_nhds.1 hy _
    (((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousAt.eventually
      (hφ.isSheetFamily.eventually_cutSign_ne_zero (p := (0, y)) hside h0 hoff))
  exact hzev.out hz.1.1 hz.2

/-- Points of the closure of a film have weight at most the width. -/
theorem mem_closure_film (hφ : Continuous φ) {y : N} (hy : y ∈ closure (P.sutureFilm φ ε)) :
    cutGauge φ y * P.height y ∈ Icc 0 ε ∧ P.cutSign φ y = 0 :=
  closure_minimal (t := {z | cutGauge φ z * P.height z ∈ Icc 0 ε ∧ P.cutSign φ z = 0})
    (fun _ hz => ⟨Ioc_subset_Icc_self hz.1, hz.2⟩)
    ((isClosed_Icc.preimage ((Complex.continuous_normSq.comp (hφ.sub continuous_const)).mul
      P.continuous_height)).inter (isClosed_eq
        (((Complex.continuous_normSq.comp (hφ.sub continuous_const)).mul P.continuous_sign).sub
          (P.continuous_height.mul (Complex.continuous_im.comp hφ))) continuous_const)) hy

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The film of an admissible width retracts onto that of each smaller width, inside its
components. -/
theorem IsAdmissibleWidth.exists_film_retraction (h : P.IsAdmissibleWidth φ ε) (hφ : P.IsSheet φ)
    (ha : a ∈ Ioo 0 ε) :
    ∃ R : N → N, ContinuousOn R (P.sutureFilm φ ε) ∧
      MapsTo R (P.sutureFilm φ ε) (P.sutureFilm φ a) ∧ (∀ z ∈ P.sutureFilm φ a, R z = z) ∧
      ∀ z ∈ P.sutureFilm φ ε, R z ∈ connectedComponentIn (P.sutureFilm φ ε) z := by
  classical
  set w : ℝ → ℝ := fun s => ε + (a - ε) * s
  have hlt : 0 < ε - a := sub_pos.2 ha.2
  have hwI : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ Icc a ε := fun s hs => by
    constructor <;> simp only [w] <;> nlinarith [hs.1, hs.2]
  obtain ⟨e, he, he', he0, -, heS⟩ := hφ.isSheetFamily.exists_cutMotion (W := univ) isOpen_univ
    (subset_univ _) (w := w) (contDiff_const.add (contDiff_const.mul contDiff_id))
    fun s hs => h.mono ⟨ha.1.trans_le (hwI s hs).1, (hwI s hs).2⟩
  set u : N → ℝ := fun z => cutGauge φ z * P.height z
  have hu : Continuous u := ((Complex.continuous_normSq.comp
    (hφ.contMDiff.continuous.sub continuous_const)).mul P.continuous_height)
  set τ : N → ℝ := fun z => (ε - max a (u z)) / (ε - a)
  have hτc : Continuous τ := (continuous_const.sub (continuous_const.max hu)).div_const _
  set R : N → N := fun z => e 1 ((e (τ z)).symm z)
  set R' : N → N := fun z => if u z ≤ a then z else R z
  have hRc : Continuous R := he.comp
    (continuous_const.prodMk (he'.comp (hτc.prodMk continuous_id)))
  have hz : ∀ z ∈ P.sutureFilm φ ε, a ≤ u z → τ z ∈ Icc (0 : ℝ) 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, e t ((e (τ z)).symm z) ∈ P.sutureFilm φ ε ∧
        u (e t ((e (τ z)).symm z)) = w t := by
    intro z hz hza
    have hτ : τ z ∈ Icc (0 : ℝ) 1 := by
      simp only [τ, max_eq_right hza]
      exact ⟨div_nonneg (by linarith [(show u z ≤ ε from hz.1.2)]) hlt.le,
        (div_le_one hlt).2 (by linarith)⟩
    have hw : w (τ z) = u z := by
      simp only [τ, w, max_eq_right hza]
      field_simp
      ring
    set x := (e (τ z)).symm z
    have hx : e (τ z) x = z := (e (τ z)).apply_symm_apply z
    obtain ⟨-, h2, h3⟩ := heS (τ z) hτ x
    rw [hx, show P.cutHeight φ (w (τ z)) z = 0 by rw [hw]; exact sub_self _] at h2
    have hx0 := h2.1 rfl
    have hs0 : P.cutSign φ x = 0 := by
      have h3' := (h3 hx0).1
      rw [hx] at h3'
      exact h3'.1 hz.2
    refine ⟨hτ, fun t ht => ?_⟩
    obtain ⟨-, g2, g3⟩ := heS t ht x
    have hh := sub_eq_zero.1 (g2.2 hx0)
    exact ⟨⟨⟨hh.symm ▸ ha.1.trans_le (hwI t ht).1, hh.le.trans (hwI t ht).2⟩,
      (g3 hx0).1.2 hs0⟩, hh⟩
  have hfix : ∀ z ∈ P.sutureFilm φ ε, u z = a → R z = z := fun z hzf hza => by
    have hτ : τ z = 1 := by simp [τ, hza, div_self hlt.ne']
    show e 1 ((e (τ z)).symm z) = z
    rw [hτ]
    exact (e 1).apply_symm_apply z
  refine ⟨R', ?_, fun z hz' => ?_, fun z hz' => if_pos hz'.1.2, fun z hz' => ?_⟩
  · refine ContinuousOn.if (fun z hz' => ?_) continuousOn_id hRc.continuousOn
    exact (hfix z hz'.1 (frontier_le_subset_eq hu continuous_const hz'.2)).symm
  · simp only [R']
    split_ifs with hle
    · exact ⟨⟨hz'.1.1, hle⟩, hz'.2⟩
    · obtain ⟨h1, h2⟩ := (hz z hz' (le_of_not_ge hle)).2 1 (right_mem_Icc.2 zero_le_one)
      exact ⟨⟨h1.1.1, h2.trans_le (by simp [w])⟩, h1.2⟩
  · simp only [R']
    split_ifs with hle
    · exact mem_connectedComponentIn hz'
    · obtain ⟨hτ, hp⟩ := hz z hz' (le_of_not_ge hle)
      refine ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image
        (fun t => e t ((e (τ z)).symm z))
        (he.comp (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
        ⟨τ z, hτ, (e (τ z)).apply_symm_apply z⟩ ?_ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      exact (hp t ht).1

/-- A component of a film meets the film of a smaller width in one component of that. -/
theorem IsAdmissibleWidth.connectedComponentIn_film_inter (h : P.IsAdmissibleWidth φ ε)
    (hφ : P.IsSheet φ) (ha : a ∈ Ioc 0 ε) {y : N} (hy : y ∈ P.sutureFilm φ a) :
    connectedComponentIn (P.sutureFilm φ a) y =
      connectedComponentIn (P.sutureFilm φ ε) y ∩ P.sutureFilm φ a := by
  refine (subset_inter (connectedComponentIn_mono y (sutureFilm_mono ha.2))
    (connectedComponentIn_subset _ _)).antisymm ?_
  rcases ha.2.eq_or_lt with rfl | hlt
  · exact inter_subset_left
  obtain ⟨R, hR, hRm, hRf, -⟩ := h.exists_film_retraction hφ ⟨ha.1, hlt⟩
  rintro z ⟨hz, hza⟩
  have hsub := connectedComponentIn_subset (P.sutureFilm φ ε) y
  exact ((isPreconnected_connectedComponentIn.image R (hR.mono hsub)).subset_connectedComponentIn
    ⟨y, mem_connectedComponentIn (sutureFilm_mono ha.2 hy), hRf y hy⟩
      ((image_mono hsub).trans hRm.image_subset) ⟨z, hz, hRf z hza⟩)

/-- Each component of a film comes down to every smaller width. -/
theorem IsAdmissibleWidth.exists_mem_component (h : P.IsAdmissibleWidth φ ε) (hφ : P.IsSheet φ)
    (ha : a ∈ Ioc 0 ε) {x : N} (hx : x ∈ P.sutureFilm φ ε) :
    ∃ y ∈ connectedComponentIn (P.sutureFilm φ ε) x, y ∈ P.sutureFilm φ a := by
  rcases ha.2.eq_or_lt with rfl | hlt
  · exact ⟨x, mem_connectedComponentIn hx, hx⟩
  obtain ⟨R, -, hRm, -, hRc⟩ := h.exists_film_retraction hφ ⟨ha.1, hlt⟩
  exact ⟨R x, hRc x hx, hRm hx⟩

/-- Whether a component ends on something filled does not depend on the width. -/
theorem IsAdmissibleWidth.endsFilled_iff (h : P.IsAdmissibleWidth φ ε) (hφ : P.IsSheet φ)
    (ha : a ∈ Ioc 0 ε) {x y : N} (hy : y ∈ connectedComponentIn (P.sutureFilm φ ε) x)
    (hya : y ∈ P.sutureFilm φ a) : P.EndsFilled φ a y ↔ P.EndsFilled φ ε x := by
  rw [EndsFilled, EndsFilled, connectedComponentIn_eq hy,
    h.connectedComponentIn_film_inter hφ ha hya]
  refine ⟨fun ⟨z, hz, hzf⟩ => ⟨z, closure_mono inter_subset_left hz, hzf⟩,
    fun ⟨z, hz, hzf⟩ => ⟨z, ?_, hzf⟩⟩
  have hz0 : cutGauge φ z * P.height z = 0 := by
    rcases filmEnd_subset hzf with h' | h' <;> simp [h'.1]
  have hopen : IsOpen {w | cutGauge φ w * P.height w < a} := isOpen_lt
    ((Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)).mul
      P.continuous_height) continuous_const
  refine closure_mono ?_ (hopen.inter_closure ⟨hz0.trans_lt ha.1, hz⟩)
  rintro w ⟨hwa, hw⟩
  exact ⟨hw, ⟨(connectedComponentIn_subset _ _ hw).1.1, le_of_lt hwa⟩,
    (connectedComponentIn_subset _ _ hw).2⟩

variable {P : ℝ → Piece N}

/-- At small widths a component of a film along a path of sheets ends on something filled exactly
if it runs in a given neighbourhood of these ends, carried along by the end motion. -/
theorem IsSheetFamily.exists_endsFilled_iff (h : IsSheetFamily P Φ)
    {r : ℝ → (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)} (hr : Continuous fun p : ℝ × N => (r p.1).symm p.2)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      (r t x ∈ (P t).sutures ∪ (P t).rim (Φ t) ↔ x ∈ (P 0).sutures ∪ (P 0).rim (Φ 0)) ∧
      (r t x ∈ (P t).filmEnd (Φ t) ↔ x ∈ (P 0).filmEnd (Φ 0)))
    {O₁ O₂ : Set N} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hd : Disjoint O₁ O₂)
    (h₁ : (P 0).filmEnd (Φ 0) ⊆ O₁)
    (h₂ : ((P 0).sutures ∪ (P 0).rim (Φ 0)) \ (P 0).filmEnd (Φ 0) ⊆ O₂) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ ∈ Ioc 0 η, ∀ t ∈ Icc (0 : ℝ) 1, (P t).IsAdmissibleWidth (Φ t) ε₀ ∧
      ∀ x ∈ (P t).sutureFilm (Φ t) ε₀, (r t).symm x ∈ O₁ ∪ O₂ ∧
        ((P t).EndsFilled (Φ t) ε₀ x ↔ (r t).symm x ∈ O₁) := by
  set u : ℝ × N → ℝ := fun p => cutGauge (Φ p.1) p.2 * (P p.1).height p.2
  have hu : Continuous u := (Complex.continuous_normSq.comp
    (h.contMDiff.continuous.sub continuous_const)).mul h.height.continuous
  set W := interior {q : ℝ × N | 0 < u q → (P q.1).cutSign (Φ q.1) q.2 ≠ 0}
  set O := (fun q : ℝ × N => (r q.1).symm q.2) ⁻¹' (O₁ ∪ O₂)
  set Kc := (Icc (0 : ℝ) 1 ×ˢ (P 0).side) \ (W ∪ O)
  have hK : IsCompact Kc := (isCompact_Icc.prod (P 0).isCompact_side).diff
    (isOpen_interior.union ((hO₁.union hO₂).preimage hr))
  have hpos : ∀ q ∈ Kc, 0 < u q := by
    rintro ⟨t, x⟩ ⟨⟨ht, hx⟩, hq⟩
    rw [← h.side_eq t] at hx
    refine (mul_nonneg (Complex.normSq_nonneg _) hx).lt_of_ne' fun h0 => ?_
    by_cases hxe : x ∈ (P t).sutures ∪ (P t).rim (Φ t)
    · refine hq (.inr ?_)
      have hy := ((hend t ht ((r t).symm x)).1.1 (by rwa [(r t).apply_symm_apply]))
      exact (em _).imp (fun h' => h₁ h') fun h' => h₂ ⟨hy, h'⟩
    · exact hq (.inl (mem_interior_iff_mem_nhds.2
        (h.eventually_cutSign_ne_zero (p := (t, x)) hx h0 hxe)))
  obtain ⟨m, hm, hmin⟩ : ∃ m > (0 : ℝ), ∀ q ∈ Kc, m ≤ u q := by
    rcases Kc.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun q hq => absurd (he ▸ hq) (notMem_empty q)⟩
    · obtain ⟨q, hq, hle⟩ := hK.exists_isMinOn hne hu.continuousOn
      exact ⟨_, hpos q hq, fun q' hq' => hle hq'⟩
  obtain ⟨ε, hε, hε0, hadm⟩ := exists_isAdmissibleWidth_family
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (P 0).isCompact_side
    (fun s _ => (h.side_eq s).le) h.height h.sign h.contMDiff (fun s _ => h.isSheet s)
    (lt_min hη (half_pos hm))
  refine ⟨ε, ⟨hε0, hε.trans (min_le_left _ _)⟩, fun t ht => ⟨hadm t ht, fun x hx => ?_⟩⟩
  set C := connectedComponentIn ((P t).sutureFilm (Φ t) ε) x
  have hfilm : ∀ z ∈ (P t).sutureFilm (Φ t) ε, (r t).symm z ∈ O₁ ∪ O₂ := fun z hz => by
    by_contra hzO
    have hzs : z ∈ (P 0).side := (h.side_eq t).le
      (show 0 ≤ (P t).height z from le_of_lt (sutureFilm_subset (P t) (Φ t) ε hz))
    have := hmin (t, z) ⟨⟨ht, hzs⟩, fun hq => hq.elim
      (fun hW' => interior_subset hW' hz.1.1 hz.2) fun hO' => hzO hO'⟩
    linarith [hz.1.2, hε.trans (min_le_right _ _)]
  refine ⟨hfilm x hx, ?_⟩
  have hpre : IsPreconnected ((r t).symm '' C) :=
    isPreconnected_connectedComponentIn.image _ (r t).symm.continuous.continuousOn
  have hsub : (r t).symm '' C ⊆ O₁ ∪ O₂ :=
    image_subset_iff.2 fun z hz => hfilm z (connectedComponentIn_subset _ _ hz)
  have hxC : (r t).symm x ∈ (r t).symm '' C := mem_image_of_mem _ (mem_connectedComponentIn hx)
  have hcl : ∀ z ∈ closure C, (r t).symm z ∈ closure ((r t).symm '' C) := fun z hz =>
    image_closure_subset_closure_image (r t).symm.continuous ⟨z, hz, rfl⟩
  constructor
  · rintro ⟨z, hz, hzf⟩
    by_contra hxO
    have hC₂ := hpre.subset_right_of_subset_union hO₁ hO₂ hd hsub
      ⟨_, hxC, (hsub hxC).resolve_left hxO⟩
    have hz₁ := h₁ ((hend t ht ((r t).symm z)).2.1 (by rwa [(r t).apply_symm_apply]))
    exact (hd.closure_right hO₁).le_bot ⟨hz₁, closure_mono hC₂ (hcl z hz)⟩
  · intro hxO
    have hC₁ := hpre.subset_left_of_subset_union hO₁ hO₂ hd hsub ⟨_, hxC, hxO⟩
    -- the component comes down to weight zero
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ closure C, u (t, z) = 0 := by
      have hzc : IsCompact (closure C) := (P t).isCompact_side.of_isClosed_subset isClosed_closure
        (closure_minimal (fun z hz => (show 0 ≤ (P t).height z from
          le_of_lt (sutureFilm_subset (P t) (Φ t) ε (connectedComponentIn_subset _ _ hz))))
          (P t).isCompact_side.isClosed)
      have hut : Continuous fun z => u (t, z) := hu.comp (continuous_const.prodMk continuous_id)
      obtain ⟨z, hz, hle⟩ := hzc.exists_isMinOn
        ⟨x, subset_closure (mem_connectedComponentIn hx)⟩ hut.continuousOn
      refine ⟨z, hz, le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) ?_⟩
      · obtain ⟨y, hyC, hya⟩ := (hadm t ht).exists_mem_component (h.isSheet t)
          (a := min δ ε) ⟨lt_min hδ hε0, min_le_right _ _⟩ hx
        exact (hle (subset_closure hyC)).trans ((hya.1.2.trans (min_le_left _ _)).trans
          (zero_add δ).ge)
      · exact (mem_closure_film (h.isSheet t).contMDiff.continuous
          (closure_mono (connectedComponentIn_subset _ _) hz)).1.1
    have hze : z ∈ (P t).sutures ∪ (P t).rim (Φ t) :=
      (h.isSheet t).mem_of_mem_closure_film (closure_mono (connectedComponentIn_subset _ _) hz) hz0
    refine ⟨z, hz, ?_⟩
    rw [← (r t).apply_symm_apply z]
    refine (hend t ht _).2.2 (by_contra fun hf => ?_)
    exact (hd.closure_left hO₂).le_bot ⟨closure_mono hC₁ (hcl z hz),
      h₂ ⟨(hend t ht _).1.1 (by rwa [(r t).apply_symm_apply]), hf⟩⟩

variable {P : Piece N}

omit [SigmaCompactSpace N] in
/-- Open sets about the filled ends of the films and about the rest of sutures and rim. -/
theorem IsSheet.exists_separated (hφ : P.IsSheet φ) : ∃ O₁ O₂ : Set N, IsOpen O₁ ∧ IsOpen O₂ ∧
    Disjoint O₁ O₂ ∧ P.filmEnd φ ⊆ O₁ ∧ (P.sutures ∪ P.rim φ) \ P.filmEnd φ ⊆ O₂ :=
  have ⟨O₁, O₂, hO₁, hO₂, h₁, h₂, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    hφ.isCompact_filmEnd.1 hφ.isCompact_filmEnd.2 disjoint_sdiff_right
  ⟨O₁, O₂, hO₁, hO₂, hd, h₁, h₂⟩

/-- At small widths the filled sutures of a child are those in a given neighbourhood of the filled
sutures and the circles parallel to them, and all others are in one of the rest of sutures and
rim. -/
theorem IsSheet.exists_filled_iff (hφ : P.IsSheet φ) {O₁ O₂ : Set N} (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) (hd : Disjoint O₁ O₂) (h₁ : P.filmEnd φ ⊆ O₁)
    (h₂ : (P.sutures ∪ P.rim φ) \ P.filmEnd φ ⊆ O₂) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ P', P.IsChildOfWidth φ ε P' →
      ∀ x ∈ P'.sutures, x ∈ O₁ ∪ O₂ ∧ (x ∈ P'.filled ↔ x ∈ O₁) := by
  obtain ⟨ε₀, hε₀, hall⟩ := hφ.isSheetFamily.exists_endsFilled_iff
    (r := fun _ => Diffeomorph.refl (𝓡 3) N ∞) continuous_snd (fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩)
    hO₁ hO₂ hd h₁ h₂ one_pos
  obtain ⟨hadm, hiff⟩ := hall 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨ε₀, hε₀.1, fun ε hε P' hc x hx => ?_⟩
  have hxs := hc.sutures_eq.le hx
  have hxf : x ∈ P.sutureFilm φ ε := mem_sutureFilm hε.1 (hc.edge_eq.le hxs.1).2 hxs.2
  obtain ⟨h1, h2⟩ := hiff x (sutureFilm_mono hε.2 hxf)
  refine ⟨h1, (hc.mem_filled_iff hx).trans ?_⟩
  exact (hadm.endsFilled_iff hφ hε (mem_connectedComponentIn (sutureFilm_mono hε.2 hxf)) hxf).trans
    h2

/-- Which sutures of a thin child are filled lie near filled sutures and parallel circles. -/
theorem IsSheet.eventually_filled_subset (hφ : P.IsSheet φ) {O : Set N} (hO : IsOpen O)
    (hf : P.filled ⊆ O) (hp : ∀ y, P.IsParallelToFilled φ y → y ∈ O) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ P', P.IsChildOfWidth φ ε P' → P'.filled ⊆ O := by
  obtain ⟨O₁, O₂, hO₁, hO₂, hd, h₁, h₂⟩ := hφ.exists_separated
  obtain ⟨ε₀, hε₀, h⟩ := hφ.exists_filled_iff (hO₁.inter hO) hO₂
    (hd.mono_left inter_subset_left) (subset_inter h₁ (union_subset hf hp)) h₂
  exact ⟨ε₀, hε₀, fun ε hε P' hc x hx =>
    ((h ε hε P' hc x (P'.filled_subset hx)).2.1 hx).2⟩

end Canon.Sutured.Piece

end
