import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Good
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.NoReturn
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedLift

/-!
# The arcs at the levels after slides

After the slides each level of a crossed core runs along each ray from the segment at `t = 5/2`
into the box, where it follows the copy of the square of the base down to the edge. So its arc has
one end in the inner part of that strip. If no arc before the slides joins two levels of one core,
none joins two afterwards: between two such points the arc would avoid all inner strips and be one
from before.

## Main definitions

* `Canon.Sutured.Frame.Slides.levelArc`, `Canon.Sutured.Frame.Slides.innerStrip`

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.mem_component_of_mem_levelArc`
* `Canon.Sutured.Frame.Slides.IsSlid.eq_of_point_mem_levelArc`
* `Canon.Sutured.Frame.Slides.IsSlid.levelArc_inter_innerStrip_subsingleton`
* `Canon.Sutured.Frame.Slides.IsSlid.exists_levelEnd`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable [T2Space N] [IsManifold (𝓡 3) ∞ N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b b' : S.Index} {m m' l l' : ℝ}
  {q : ℝ × ℝ}

/-- A component of the sheet on transversal discs is an arc whose ends are its points on the
edge. -/
theorem Frame.IsTransversal.exists_arc_param (hpos : F.IsTransversal φ) (hφ : P.IsSheet φ) {x : N}
    (hx : x ∈ discSet P F.core F.disc) (h1 : φ x = 1) :
    ∃ α : Icc (0 : ℝ) 1 ≃ₜ ↥(connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x),
      ∀ t, P.height (α t) = 0 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  set D := connectedComponentIn (discSet P F.core F.disc) x
  have hD : D ∈ F.discs := mem_image_of_mem _ hx
  have hDs := F.subset_discSet hD
  have hxD : x ∈ D ∩ φ ⁻¹' {1} := ⟨mem_connectedComponentIn hx, h1⟩
  have hA : connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x =
      connectedComponentIn (D ∩ φ ⁻¹' {1}) x := by
    refine (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (F := D ∩ φ ⁻¹' {1})
      (mem_connectedComponentIn (show x ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} from ⟨hx, h1⟩))
        fun z hz => ⟨?_, (connectedComponentIn_subset _ _ hz).2⟩).antisymm
      (connectedComponentIn_mono _ (inter_subset_inter_left _ hDs))
    exact connectedComponentIn_mono _ inter_subset_left hz
  have : CompactSpace ↥(D ∩ φ ⁻¹' {1}) := isCompact_iff_compactSpace.1
    ((F.isCompact_of_mem_discs hD).inter_right
      (isClosed_singleton.preimage hφ.contMDiff.continuous))
  have hM := oneManifoldBoundary F hφ hD hpos.off_cores
    (fun z hz => hpos.transverse z (hDs hz)) (fun z hz => hpos.transverse_edge z (hDs hz))
  obtain ⟨y, hy, hy0⟩ := hpos.arcs x hx h1
  rw [hA, connectedComponentIn_eq_image hxD] at hy ⊢
  obtain ⟨y, hyC, rfl⟩ := hy
  rcases hM.arc_or_circle ⟨x, hxD⟩ with ⟨E, hE⟩ | ⟨-, hp⟩
  swap
  · exact absurd hy0 (hp y hyC).ne'
  exact ⟨E.trans (IsEmbedding.subtypeVal.homeomorphImage _), hE⟩

namespace Frame.Slides

/-- The composite through the copy of the ray of slope `m` at the level `l`. -/
def levelArc (S : F.Slides φ) (F₂ : Frame O P) (φ' : N → ℂ) (b : S.Index) (m l : ℝ) : Set N :=
  connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) (S.point b m (5 / 2, l))

/-- The part of a strip up to `t = 5/2`. -/
def innerStrip (S : F.Slides φ) (b : S.Index) (m : ℝ) : Set N :=
  S.point b m '' {q ∈ slidStrip (S.shape b) m | q.1 ≤ 5 / 2}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A level lies on the segment at `t = 5/2`. -/
theorem level_mem_Ioc (hl : l ∈ S.levels b) : l ∈ Ioc 0 (S.top b) :=
  ⟨((S.isSlideChart b).top_mem.2 l hl).1, ((S.isSlideChart b).top_mem.2 l hl).2.1⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The point of a level on the segment at `t = 5/2` is in the strip. -/
theorem level_mem_slidStrip (hl : l ∈ S.levels b) :
    ((5 / 2 : ℝ), l) ∈ slidStrip (S.shape b) m :=
  S.mem_slidStrip ⟨(S.level_mem_Ioc hl).1.le,
    ((S.level_mem_Ioc hl).2.trans (by linarith [(S.top_mem_Ioo b).2]))⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The inner part of a strip is closed. -/
theorem isClosed_innerStrip (hm : m ∈ S.slopes b) : IsClosed (S.innerStrip b m) :=
  (((isCompact_slidStrip _ _).inter_right (isClosed_le continuous_fst continuous_const)
    ).image_of_continuousOn ((S.continuousOn_point hm).mono inter_subset_left)).isClosed

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Where the ray is left of `re = 1` the sheet is the levels. -/
theorem phi_point_iff_of_re_le (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m)
    (hre : (slidRay (S.shift b) m q).1.re ≤ 1) :
    φ (S.point b m q) = 1 ↔ q.2 ∈ S.levels b := by
  have he := S.isSlideChart b
  obtain ⟨hbox, -, hlo, -⟩ := he.slidRay_mem hm hq
  obtain ⟨hm0, hmΛ⟩ := he.slopes m hm
  exact (he.sheet_iff _ hbox hq.2.1).trans (he.levels q.2 hq.2 _ ⟨by linarith, hre⟩)

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

omit [IsManifold (𝓡 3) ∞ N] in
/-- A point of the sheet on an inner strip runs inside it along the sheet over the whole component
of its point of the square of the base, so to the edge, and is kept. -/
theorem exists_lift_baseSquare (hplanar : ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m) (ht : q.1 ≤ 5 / 2)
    (h1 : φ (S.point b m q) = 1) :
    ∃ C, IsPreconnected C ∧ S.point b m q ∈ C ∧ (C ∩ P.edge).Nonempty ∧
      C ⊆ S.innerStrip b m ∩ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} ∧
      ∀ y x : ℝ, S.chart b ((y : ℂ), x) ∈ connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1})
          (S.chart b ((max (slidRay (S.shift b) m q).1.re 1 : ℝ), q.2)) →
        ((y : ℂ), x) ∈ slideBox (S.len b) → ∃ t ≤ (5 / 2 : ℝ), (t, x) ∈ slidStrip (S.shape b) m ∧
          (slidRay (S.shift b) m (t, x)).1.re = y ∧ S.point b m (t, x) ∈ C := by
  have he := S.isSlideChart b
  obtain ⟨hm0, hmΛ⟩ := he.slopes m hm
  obtain ⟨hr, har, hafter⟩ := he.top_edge
  set t₁ := ‖S.shape b ⟨-m, 1⟩‖⁻¹
  obtain ⟨ht₁0, ht₁1, ht₁m⟩ := he.norm_ray_mem (m := m)
  set re : ℝ × ℝ → ℝ := fun q => (slidRay (S.shift b) m q).1.re
  have hrec : Continuous re := Complex.continuous_re.comp
    (continuous_fst.comp (continuous_slidRay he.contDiff_profile.continuous m))
  -- beyond the copy there is no sheet
  have hle : q.2 ≤ S.arc b (re q) := not_lt.1 fun hlt => by
    have := (he.sheet_slidRay_iff hm hq hlt.le).1 h1
    exact hlt.ne' this
  have hrer : re q ≤ S.reach b := not_lt.1 fun hlt => by
    linarith [hafter _ hlt, hq.2.1]
  -- the point of the base square
  set y₀ := max (re q) 1
  have hy₀ : y₀ ∈ Icc 1 (S.reach b) := ⟨le_max_right _ _, max_le hrer hr.le⟩
  have hxa : q.2 ≤ S.arc b y₀ := by
    rcases le_total (re q) 1 with h' | h'
    · rw [show y₀ = 1 from max_eq_right h', he.top_left 1 le_rfl]
      exact hle.trans (he.top_arc_le _)
    · rwa [show y₀ = re q from max_eq_left h']
  set B := {p ∈ slideBox (S.len b) | p.1.im = 0 ∧ p.1.re ∈ Icc 1 (S.reach b) ∧
    p.2 ∈ Icc 0 (S.arc b p.1.re)}
  have hΛ : ∀ y ≤ S.reach b, y ≤ S.len b := fun y hy => by
    obtain ⟨p, hp, hpre, -⟩ := he.exists_mem_topArc hm (y := S.reach b) ⟨by linarith, le_rfl⟩
    linarith [(abs_le.1 (he.slidRay_mem hm hp).1.1).2]
  have hp₀ : ((y₀ : ℂ), q.2) ∈ B := by
    refine ⟨⟨?_, by simp, ?_⟩, by simp, by simpa using hy₀, ⟨hq.2.1, by simpa using hxa⟩⟩
    · simp only [Complex.ofReal_re]
      rw [abs_of_nonneg (by linarith [hy₀.1])]
      exact hΛ _ hy₀.2
    · simpa [abs_of_nonneg hq.2.1] using hq.2.2
  have hg₀ : φ (S.chart b ((y₀ : ℂ), q.2)) = 1 := by
    obtain ⟨hbox, -, hlo, -⟩ := he.slidRay_mem hm hq
    rw [he.sheet_iff _ hp₀.1 hq.2.1, Complex.ofReal_re]
    rcases le_total (re q) 1 with h' | h'
    · rw [show y₀ = 1 from max_eq_right h']
      exact (he.levels q.2 hq.2 1 ⟨by linarith [hΛ 1 hr.le], le_rfl⟩).2
        ((S.phi_point_iff_of_re_le hm hq h').1 h1)
    · rw [show y₀ = re q from max_eq_left h']
      exact (he.sheet_iff _ hbox hq.2.1).1 h1
  set z₀ := S.chart b ((y₀ : ℂ), q.2)
  set C₀ := connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z₀
  have hz₀ : z₀ ∈ S.baseSquare b ∩ φ ⁻¹' {1} := ⟨mem_image_of_mem _ hp₀, hg₀⟩
  obtain ⟨z₁, hz₁C, hz₁e⟩ := hplanar z₀ hz₀.1 hg₀
  -- its component in the coordinates
  set Γ := (fun z => ((S.chart b).symm z |>.1.re, ((S.chart b).symm z).2)) '' C₀
  have hC₀t : C₀ ⊆ (S.chart b).target := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := (connectedComponentIn_subset _ _ hz).1
    exact (S.chart b).map_source (he.box_subset hp.1)
  have hcoord : ContinuousOn (fun z => ((S.chart b).symm z |>.1.re, ((S.chart b).symm z).2)) C₀ :=
    (Continuous.comp_continuousOn (g := fun p : ℂ × ℝ => (p.1.re, p.2)) (by fun_prop)
      ((S.chart b).continuousOn_symm.mono hC₀t))
  have hΓc : IsPreconnected Γ := isPreconnected_connectedComponentIn.image _ hcoord
  have hBK : IsCompact (S.baseSquare b ∩ φ ⁻¹' {1}) := by
    have hB : IsCompact (B ∩ {p | S.sheet b (p.2, p.1.re) = 0}) := by
      refine (isCompact_slideBox _).of_isClosed_subset ?_ fun p hp => hp.1.1
      have h1 : Continuous fun p : ℂ × ℝ => S.arc b p.1.re :=
        he.contDiff_top.continuous.comp (by fun_prop)
      have h2 : Continuous fun p : ℂ × ℝ => S.sheet b (p.2, p.1.re) :=
        he.contDiff_sheet.continuous.comp (by fun_prop)
      exact ((isCompact_slideBox _).isClosed.inter ((isClosed_eq (by fun_prop)
        continuous_const).inter ((isClosed_Icc.preimage (by fun_prop : Continuous
          fun p : ℂ × ℝ => p.1.re)).inter ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le continuous_snd h1))))).inter (isClosed_eq h2 continuous_const)
    convert hB.image_of_continuousOn ((S.chart b).continuousOn.mono fun p hp =>
      he.box_subset hp.1.1) using 1
    ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hp1⟩
      exact ⟨p, ⟨hp, (he.sheet_iff p hp.1 hp.2.2.2.1).1 hp1⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hp1⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hp, (he.sheet_iff p hp.1 hp.2.2.2.1).2 hp1⟩
  have hΓK : IsCompact Γ :=
    (hBK.of_isClosed_subset (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hBK.isClosed _)
      (connectedComponentIn_subset _ _)).image_of_continuousOn hcoord
  have hΓmem : ∀ w ∈ Γ, w.1 ∈ Icc 1 (S.reach b) ∧ w.2 ∈ Icc 0 (S.arc b w.1) ∧
      S.sheet b (w.2, w.1) = 0 ∧ ∃ z ∈ C₀, S.chart b ((w.1 : ℂ), w.2) = z := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨p, hp, rfl⟩, hz1⟩ := connectedComponentIn_subset _ _ hz
    simp only [(S.chart b).left_inv (he.box_subset hp.1)]
    refine ⟨hp.2.2.1, hp.2.2.2, (he.sheet_iff p hp.1 hp.2.2.2.1).1 hz1, _, hz, congrArg _ ?_⟩
    exact Prod.ext (Complex.ext (by simp) (by simp [hp.2.1])) rfl
  -- its lift to the strip
  set K := {v ∈ slidStrip (S.shape b) m | v.1 ≤ 5 / 2 ∧ (re v, v.2) ∈ Γ}
  have hKc : IsCompact K := (isCompact_slidStrip _ _).of_isClosed_subset
    ((isCompact_slidStrip _ _).isClosed.inter ((isClosed_le continuous_fst continuous_const).inter
      (hΓK.isClosed.preimage (hrec.prodMk continuous_snd)))) fun v hv => hv.1
  have hlift : ∀ w ∈ Γ, ∃ v ∈ K, (re v, v.2) = w := by
    rintro ⟨y, x⟩ hw
    obtain ⟨hy, hx, -, -⟩ := hΓmem _ hw
    have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ((he.top_arc_le _).trans
      (by linarith [(S.top_mem_Ioo b).2]))⟩
    have hleft : y - S.shift b x < -(1 / 2) := by
      by_contra! hge
      have hL := (he.profile_mem x).1.1
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (show -3 * m ≤ y by linarith [hy.1])
        ((continuous_id.sub continuous_const).continuousOn (s := Icc (-3 * m) y)
          (f := fun u => u - S.shift b x))
        (show min (y - S.shift b x) (max (-(1 / 2)) (-3 * m - S.shift b x)) ∈
          Icc (-3 * m - S.shift b x) (y - S.shift b x) from
          ⟨le_min (by linarith [hy.1]) (le_max_right _ _), min_le_left _ _⟩)
      simp only at hu'
      have habs : |u - S.shift b x| ≤ 1 / 2 := by
        rw [hu']
        refine abs_le.2 ⟨le_min hge (le_max_left _ _), (min_le_right _ _).trans ?_⟩
        exact max_le (by norm_num) (by linarith)
      have := (he.clear x hx1 u habs).2
      linarith [he.antitone_top hu.2, hx.2]
    have h1' : y ∈ Icc (re (5 / 2, x)) (re (t₁, x)) := by
      refine ⟨le_trans ((S.re_slidRay_of_two_le hm (by norm_num) x).1.le)
        (zero_le_one.trans hy.1), ?_⟩
      simp only [re, slidRay,
        smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - t₁ by linarith)]
      nlinarith
    obtain ⟨t, ht', hty⟩ := intermediate_value_Icc' (show t₁ ≤ 5 / 2 by linarith)
      ((hrec.comp (continuous_id.prodMk continuous_const)).continuousOn) h1'
    simp only [comp, id] at hty
    exact ⟨(t, x), ⟨⟨⟨ht'.1, by linarith [ht'.2]⟩, hx1⟩, ht'.2, by rw [hty]; exact hw⟩,
      by rw [hty]⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let u : K → Γ := fun v => ⟨(re v.1, v.1.2), v.2.2.2⟩
  have hu : Bijective u := by
    refine ⟨?_, fun w => let ⟨v, hv, hvw⟩ := hlift w w.2; ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩
    rintro ⟨⟨t, x⟩, hv⟩ ⟨⟨t', x'⟩, hv'⟩ heq
    have h' : (re (t, x), x) = (re (t', x'), x') := congrArg Subtype.val heq
    obtain rfl : x = x' := congrArg Prod.snd h'
    rcases lt_trichotomy t t' with hlt | rfl | hlt
    · exact absurd (congrArg Prod.fst h') (he.re_slidRay_lt hm hlt).ne'
    · rfl
    · exact absurd (congrArg Prod.fst h') (he.re_slidRay_lt hm hlt).ne
  let E : K ≃ₜ Γ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective u hu)
    (((hrec.comp continuous_subtype_val).prodMk (continuous_snd.comp
      continuous_subtype_val)).subtype_mk _)
  have hKp : IsPreconnected K := by
    rw [isPreconnected_iff_preconnectedSpace]
    have : PreconnectedSpace Γ := isPreconnected_iff_preconnectedSpace.1 hΓc
    exact E.symm.surjective.denseRange.preconnectedSpace E.symm.continuous
  obtain ⟨v₀, hv₀, hv₀w⟩ := hlift (y₀, q.2) ⟨z₀, mem_connectedComponentIn hz₀, by
    simp [z₀, (S.chart b).left_inv (he.box_subset hp₀.1)]⟩
  obtain ⟨t', x'⟩ := v₀
  obtain ⟨hv₀re, rfl⟩ := Prod.ext_iff.1 hv₀w
  -- the segment to it
  set J := Icc (min t' q.1) (max t' q.1) ×ˢ {q.2}
  have hJ : ∀ v ∈ J, v ∈ slidStrip (S.shape b) m ∧ v.1 ≤ 5 / 2 ∧ φ (S.point b m v) = 1 := by
    rintro ⟨s, x⟩ ⟨hs, rfl⟩
    have hst : (s, q.2) ∈ slidStrip (S.shape b) m :=
      ⟨⟨(le_min hv₀.1.1.1 hq.1.1).trans hs.1, hs.2.trans (max_le hv₀.1.1.2 hq.1.2)⟩, hq.2⟩
    refine ⟨hst, hs.2.trans (max_le hv₀.2.1 ht), ?_⟩
    rcases le_or_gt (re q) 1 with h' | h'
    · have htt : t' ≤ q.1 := not_lt.1 fun hlt => by
        have := he.re_slidRay_lt hm (x := q.2) hlt
        change re (t', q.2) < re (q.1, q.2) at this
        rw [show ((q.1, q.2) : ℝ × ℝ) = q from rfl,
          show re (t', q.2) = y₀ from hv₀re] at this
        linarith [hy₀.1]
      refine (S.phi_point_iff_of_re_le hm hst ?_).2 ((S.phi_point_iff_of_re_le hm hq h').1 h1)
      rw [min_eq_left htt] at hs
      rcases hs.1.eq_or_lt with rfl | hlt
      · exact (show re (t', q.2) ≤ 1 by rw [show re (t', q.2) = y₀ from hv₀re,
          show y₀ = 1 from max_eq_right h'])
      · exact (he.re_slidRay_lt hm hlt).le.trans (show re (t', q.2) ≤ 1 by
          rw [show re (t', q.2) = y₀ from hv₀re, show y₀ = 1 from max_eq_right h'])
    · have htt : t' = q.1 := by
        have hy : re (t', q.2) = re (q.1, q.2) := hv₀re.trans (max_eq_left h'.le)
        rcases lt_trichotomy t' q.1 with hlt | heq | hlt
        · exact absurd hy (he.re_slidRay_lt hm hlt).ne'
        · exact heq
        · exact absurd hy (he.re_slidRay_lt hm hlt).ne
      rw [htt, min_self, max_self] at hs
      obtain rfl : s = q.1 := le_antisymm hs.2 hs.1
      exact h1
  set C := S.point b m '' (K ∪ J)
  have hKJ : K ∪ J ⊆ {v ∈ slidStrip (S.shape b) m | v.1 ≤ 5 / 2} :=
    union_subset (fun v hv => ⟨hv.1, hv.2.1⟩) fun v hv => ⟨(hJ v hv).1, (hJ v hv).2.1⟩
  have hJp : IsPreconnected J := isPreconnected_Icc.prod isPreconnected_singleton
  have hCc : IsPreconnected C := (IsPreconnected.union (t', q.2) hv₀
    (show (t', q.2) ∈ J from ⟨⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩) hKp hJp).image _
      ((S.continuousOn_point hm).mono fun v hv => (hKJ hv).1)
  have hCφ : C ⊆ discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨h.point_mem hm (hKJ hv).1, ?_⟩
    rcases hv with hv | hv
    · exact (he.sheet_iff _ (he.slidRay_mem hm hv.1).1 hv.1.2.1).2 (hΓmem _ hv.2.2).2.2.1
    · exact (hJ v hv).2.2
  -- it comes to the edge
  have hCe : (C ∩ P.edge).Nonempty := by
    obtain ⟨v, hv, hvw⟩ := hlift _ (mem_image_of_mem _ hz₁C)
    obtain ⟨⟨p, hp, rfl⟩, -⟩ := connectedComponentIn_subset _ _ hz₁C
    refine ⟨_, mem_image_of_mem _ (.inl hv), (S.height_point_nonneg hm hv.1).2.2 ?_⟩
    have := congrArg Prod.snd hvw
    simp only [(S.chart b).left_inv (he.box_subset hp.1)] at this
    rw [this]
    exact (he.isLevelChart.eq_zero_iff _ (he.box_subset hp.1)).1 hz₁e
  have hqC : S.point b m q ∈ C :=
    mem_image_of_mem _ (.inr ⟨⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩)
  refine ⟨C, hCc, hqC, hCe, fun w hw => ⟨⟨image_mono hKJ hw, (hCφ hw).1⟩, ?_⟩,
    fun y x hyx hbox => ?_⟩
  · exact h.arcs_kept w (hCφ hw).1 (hCφ hw).2
      (hCe.mono (inter_subset_inter_left _ (hCc.subset_connectedComponentIn hw hCφ)))
  have hyΓ : (y, x) ∈ Γ := ⟨_, hyx, by simp [(S.chart b).left_inv (he.box_subset hbox)]⟩
  obtain ⟨⟨t, x₁⟩, hv, hvw⟩ := hlift _ hyΓ
  obtain ⟨hre', rfl⟩ := Prod.ext_iff.1 hvw
  exact ⟨t, hv.2.1, hv.1, hre', mem_image_of_mem _ (.inl hv)⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A point of the sheet on an inner strip runs inside it along the sheet to the edge. -/
theorem exists_to_edge (hplanar : ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m) (ht : q.1 ≤ 5 / 2)
    (h1 : φ (S.point b m q) = 1) :
    ∃ C, IsPreconnected C ∧ S.point b m q ∈ C ∧ (C ∩ P.edge).Nonempty ∧
      C ⊆ S.innerStrip b m ∩ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} :=
  let ⟨C, h1, h2, h3, h4, _⟩ := h.exists_lift_baseSquare hplanar hm hq ht h1
  ⟨C, h1, h2, h3, h4⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The point of a level on the segment at `t = 5/2` lies on its arc. -/
theorem point_mem_levelArc (hplanar : ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) :
    S.point b m (5 / 2, l) ∈ S.levelArc F₂ φ' b m l := by
  obtain ⟨C, -, hpC, -, hC⟩ := h.exists_to_edge hplanar hm (S.level_mem_slidStrip hl) le_rfl
    ((S.mem_levels_of_two_le hm (S.level_mem_slidStrip hl) (by norm_num)).2 hl)
  exact mem_connectedComponentIn ⟨(hC hpC).1.2, (hC hpC).2⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- On the discs the sheet afterwards is on the sheet from before. -/
theorem eq_one_of_eq_one {z : N} (hz : z ∈ discSet P F₂.core F₂.disc) (h1 : φ' z = 1) :
    φ z = 1 :=
  (h.eventuallyEq z ⟨hz.1.1, h1⟩ (.inl hz)).self_of_nhds.symm.trans h1

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Near a point of the sheet on an inner strip before `t = 5/2` the discs are that strip. -/
theorem eventually_innerStrip (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m)
    (ht : q.1 < 5 / 2) (h1 : φ (S.point b m q) = 1) :
    ∀ᶠ y in 𝓝 (S.point b m q), y ∈ discSet P F₂.core F₂.disc → y ∈ S.innerStrip b m := by
  have he := S.isSlideChart b
  have hx : q.2 < 1 := by
    by_contra! hge
    have htop := S.top_mem_Ioo b
    have hlt : S.arc b (slidRay (S.shift b) m q).1.re < q.2 := by
      linarith [he.top_arc_le (slidRay (S.shift b) m q).1.re, htop.2]
    exact hlt.ne' ((he.sheet_slidRay_iff hm hq hlt.le).1 h1)
  filter_upwards [h.eventually_eq_point hm hq (by linarith) hx
    ((isOpen_lt continuous_fst continuous_const).mem_nhds
      (show q ∈ {v : ℝ × ℝ | v.1 < 5 / 2} from ht))] with y hy hyd
  obtain ⟨v, hv, rfl⟩ := hy hyd
  exact ⟨v, ⟨hv.1, (show v.1 < 5 / 2 from hv.2).le⟩, rfl⟩

variable {A : Set N} (α : Icc (0 : ℝ) 1 ≃ₜ A)

omit h [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A connected part of an arc holds the points between two of its points. -/
theorem mem_of_between {C : Set N} (hC : IsPreconnected C) (hCA : C ⊆ A) {i k : Icc (0 : ℝ) 1}
    (hi : (α i : N) ∈ C) (hk : (α k : N) ∈ C) : ∀ s ∈ Icc i k, (α s : N) ∈ C := by
  have hemb : IsEmbedding fun s => (α s : N) := IsEmbedding.subtypeVal.comp α.isEmbedding
  have hpre : IsPreconnected ((fun s => (α s : N)) ⁻¹' C) := by
    rw [← hemb.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
    · exact hC
    intro z hz
    exact ⟨α.symm ⟨z, hCA hz⟩, by simp⟩
  exact fun s hs => hpre.ordConnected.out hi hk hs

omit [IsManifold (𝓡 3) ∞ N] in
/-- A connected part in an inner strip of an arc does not pass a level of the segment at
`t = 5/2` there. -/
theorem notMem_of_between
    (hA : ∀ a ∈ A, A = connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) a)
    (hm : m ∈ S.slopes b) (hm' : m' ∈ S.slopes b') (hl : l ∈ S.levels b') {C : Set N}
    (hC : IsPreconnected C) (hCA : C ⊆ A) (hCW : C ⊆ S.innerStrip b m)
    {i j k : Icc (0 : ℝ) 1} (hij : i < j) (hjk : j < k) (hi : (α i : N) ∈ C)
    (hk : (α k : N) ∈ C) (hbase : ∀ z ∈ S.baseSquare b', φ z = 1 →
      (connectedComponentIn (S.baseSquare b' ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty) :
    (α j : N) ≠ S.point b' m' (5 / 2, l) := by
  intro hj
  have he := S.isSlideChart b'
  have htop := S.top_mem_Ioo b'
  have hsub := mem_of_between α hC hCA hi hk
  -- points of the arc just beyond `t = 5/2`
  have hmem : ∀ t ∈ Ioo (5 / 2 : ℝ) 3, S.point b' m' (t, l) ∈ A := by
    intro t ht
    have hp := h.point_mem_levelArc hbase hm' hl
    rw [hA _ (α j).2, hj]
    have hseg : ∀ v ∈ Icc (5 / 2 : ℝ) t ×ˢ {l},
        v ∈ slidStrip (S.shape b') m' ∧ 2 ≤ v.1 ∧ v.2 = l := fun v hv =>
      ⟨⟨⟨by linarith [hv.1.1, (he.norm_ray_mem (m := m')).2.1], hv.1.2.trans ht.2.le⟩,
        by rw [show v.2 = l from hv.2]; exact (S.level_mem_slidStrip (m := m') hl).2⟩,
        by linarith [hv.1.1], hv.2⟩
    have hsub : S.point b' m' '' (Icc (5 / 2 : ℝ) t ×ˢ {l}) ⊆
        discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} := by
      rintro _ ⟨⟨s, x⟩, hv, rfl⟩
      obtain ⟨hst, h2, rfl⟩ := hseg _ hv
      exact ⟨h.point_mem hm' hst, (S.mem_levels_of_two_le hm' hst h2).2 hl⟩
    have hpre : IsPreconnected (S.point b' m' '' (Icc (5 / 2 : ℝ) t ×ˢ {l})) :=
      (isPreconnected_Icc.prod isPreconnected_singleton).image _
        ((S.continuousOn_point hm').mono fun v hv => (hseg v hv).1)
    have h0 := mem_image_of_mem (S.point b' m')
      (show ((5 / 2 : ℝ), l) ∈ Icc (5 / 2 : ℝ) t ×ˢ {l} from ⟨left_mem_Icc.2 ht.1.le, rfl⟩)
    obtain ⟨C', hC', hpC', hC'e, hC'sub⟩ := h.exists_to_edge hbase hm'
      (S.level_mem_slidStrip hl) le_rfl
      ((S.mem_levels_of_two_le hm' (S.level_mem_slidStrip hl) (by norm_num)).2 hl)
    refine hpre.subset_connectedComponentIn (F := discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) h0
      (fun w hw => ⟨(hsub hw).1, ?_⟩)
      (mem_image_of_mem _ ⟨right_mem_Icc.2 ht.1.le, rfl⟩)
    have hU : IsPreconnected (C' ∪ S.point b' m' '' (Icc (5 / 2 : ℝ) t ×ˢ {l})) :=
      IsPreconnected.union _ hpC' h0 hC' hpre
    have hUs : C' ∪ S.point b' m' '' (Icc (5 / 2 : ℝ) t ×ˢ {l}) ⊆
        discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} :=
      union_subset (fun v hv => ⟨(hC'sub hv).1.2,
        h.eq_one_of_eq_one (hC'sub hv).1.2 (hC'sub hv).2⟩) hsub
    exact h.arcs_kept w (hsub hw).1 (hsub hw).2 (hC'e.mono (inter_subset_inter
      (subset_union_left.trans (hU.subset_connectedComponentIn (.inr hw) hUs)) Subset.rfl))
  -- their parameters come to `j`, so they are in `C`
  have hst := S.level_mem_slidStrip (m := m') hl
  have hcont : Tendsto (fun t : ℝ => S.point b' m' (t, l)) (𝓝[>] (5 / 2))
      (𝓝 (S.point b' m' (5 / 2, l))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((S.chart b').continuousAt (he.box_subset (he.slidRay_mem hm' hst).1)).tendsto.comp
      (((continuous_slidRay he.contDiff_profile.continuous m').comp (by fun_prop)).tendsto _)
  have hN : Ioo i k ∈ 𝓝 j := Ioo_mem_nhds hij hjk
  have himg : ∀ᶠ z in 𝓝 (α j), z ∈ α '' Ioo i k := α.isOpenMap.image_mem_nhds hN
  rw [nhds_subtype, eventually_comap, hj] at himg
  obtain ⟨t, hts, ht⟩ :=
    ((hcont.eventually himg).and (Ioo_mem_nhdsGT (show (5 / 2 : ℝ) < 3 by norm_num))).exists
  obtain ⟨s, hs, hst'⟩ := hts ⟨_, hmem t ht⟩ rfl
  obtain ⟨v, ⟨hv, hv52⟩, hveq⟩ := hCW (hsub s (Ioo_subset_Icc_self hs))
  rw [hst'] at hveq
  obtain ⟨-, -, hv'⟩ := eq_of_point_eq hm hv hm'
    (⟨⟨by linarith [(he.norm_ray_mem (m := m')).2.1, ht.1], ht.2.le⟩, hst.2⟩ :
      (t, l) ∈ slidStrip (S.shape b') m') hveq
  rw [hv'] at hv52
  linarith [ht.1, (show t ≤ 5 / 2 from hv52)]

variable (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
include hplanar

/-- A point of the arc at a level outside the boxes, or on a segment at `t = 5/2`, lies in the
component from before of the point of that level: between the two the arc meets nothing that the
slides move. -/
theorem mem_component_of_mem_levelArc (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) {w : N}
    (hw : w ∈ S.levelArc F₂ φ' b m l)
    (hout : w ∉ S.boxes ∨
      ∃ b', ∃ m' ∈ S.slopes b', ∃ x ∈ Icc (0 : ℝ) 1, S.point b' m' (5 / 2, x) = w) :
    w ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (S.point b m (5 / 2, l)) := by
  have hpA := h.point_mem_levelArc (hplanar b) hm hl
  set A := S.levelArc F₂ φ' b m l
  have hAs : A ⊆ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  have hA : ∀ a ∈ A, A = connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) a :=
    fun a ha => connectedComponentIn_eq ha
  obtain ⟨α, hα⟩ : ∃ α : Icc (0 : ℝ) 1 ≃ₜ A,
      ∀ t, P.height (α t) = 0 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 :=
    h.isTransversal.exists_arc_param h.isSheet (hAs hpA).1 (hAs hpA).2
  set j := α.symm ⟨_, hpA⟩
  set j' := α.symm ⟨w, hw⟩
  have hj : (α j : N) = S.point b m (5 / 2, l) := by simp [j]
  have hj' : (α j' : N) = w := by simp [j']
  -- both are outside the boxes or at levels of the segments
  have hstop : ∀ k ∈ ({j, j'} : Set (Icc (0 : ℝ) 1)), (α k : N) ∉ S.boxes ∨
      ∃ m' ∈ S.slopes b, ∃ y ∈ S.levels b, (α k : N) = S.point b m' (5 / 2, y) := by
    rintro k (rfl | rfl)
    · exact .inr ⟨m, hm, l, hl, hj⟩
    rw [hj']
    refine hout.imp_right ?_
    rintro ⟨b', m', hm', x, hx, rfl⟩
    have hst' : ((5 / 2 : ℝ), x) ∈ slidStrip (S.shape b') m' := S.mem_slidStrip hx
    obtain rfl : b' = b := h.eq_of_mem_disc hm hm' hst' <| by
      rw [← F₂.eq_of_mem_discs (h.disc_mem_discs hm)
        (h.point_mem_disc hm (S.level_mem_slidStrip hl))]
      exact connectedComponentIn_mono _ inter_subset_left hw
    exact ⟨m', hm', x, (S.mem_levels_of_two_le hm' hst' (by norm_num)).1
      (h.eq_one_of_eq_one (hAs hw).1 (hAs hw).2), rfl⟩
  -- each point of the arc in an inner strip is joined to an end there
  have hend : ∀ (s : S.Index) (n : ℝ), n ∈ S.slopes s → ∀ v ∈ slidStrip (S.shape s) n,
      v.1 ≤ 5 / 2 → ∀ i, (α i : N) = S.point s n v →
      ∃ C, IsPreconnected C ∧ C ⊆ A ∧ C ⊆ S.innerStrip s n ∧ (α i : N) ∈ C ∧
        ∃ e : Icc (0 : ℝ) 1, (α e : N) ∈ C ∧ ((e : ℝ) = 0 ∨ (e : ℝ) = 1) := by
    intro s n hn v hv hv52 i hi
    obtain ⟨C, hC, hiC, ⟨w, hwC, hwe⟩, hsub⟩ := h.exists_to_edge (hplanar s) hn hv hv52
      (h.eq_one_of_eq_one (hi ▸ (hAs (α i).2).1) (hi ▸ (hAs (α i).2).2))
    have hCA : C ⊆ A := by
      rw [hA _ (α i).2, hi]
      exact hC.subset_connectedComponentIn hiC fun z hz => ⟨(hsub hz).1.2, (hsub hz).2⟩
    exact ⟨C, hC, hCA, fun z hz => (hsub hz).1.1, hi ▸ hiC, α.symm ⟨w, hCA hwC⟩,
      by simpa using hwC, (hα _).1 (by simpa [Piece.edge] using hwe)⟩
  -- so between the two points it misses what the slides move
  suffices hmid : ∀ i, i ∈ uIcc j j' → G.symm (α i : N) = α i by
    set M := (fun i => (α i : N)) '' uIcc j j'
    have hMc : IsPreconnected M := isPreconnected_uIcc.image _
      (continuous_subtype_val.comp α.continuous).continuousOn
    have hMs : M ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1} := by
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨hd, h1⟩ := hAs (α i).2
      have hfix : G (α i : N) = α i := by
        conv_lhs => rw [← hmid i hi]
        exact G.apply_symm_apply _
      exact ⟨(h.mem_discSet_iff_of_fixed hfix).1 hd, h.eq_one_of_eq_one hd h1⟩
    have hsub := hMc.subset_connectedComponentIn ⟨j, left_mem_uIcc, rfl⟩ hMs
      (⟨j', right_mem_uIcc, rfl⟩ : (α j' : N) ∈ M)
    simpa only [hj, hj'] using hsub
  intro i hi
  by_cases hib : (α i : N) ∈ S.boxes
  swap
  · obtain ⟨hfix, -⟩ := h.eq_of_notMem_boxes hib
    conv_lhs => rw [← hfix]
    exact G.symm_apply_apply _
  obtain ⟨s, p, hp, hpi⟩ := mem_iUnion.1 hib
  have hd : S.chart s p ∈ discSet P F₂.core F₂.disc := hpi ▸ (hAs (α i).2).1
  obtain ⟨n, hn, hv, heq⟩ := h.exists_eq_point hp (((S.isSlideChart s).nonneg_iff hp).1 hd.1.1) hd
  have hi' : (α i : N) = S.point s n (p.1.im, p.2) := by rw [point, heq, hpi]
  rcases le_or_gt 2 p.1.im with h2 | h2
  · have hfix : G (S.chart s p) = S.chart s p :=
      ((h.chart_map s p hp).2.1) (.inl (h2.trans (le_abs_self _)))
    rw [← hpi]
    conv_lhs => rw [← hfix]
    exact G.symm_apply_apply _
  exfalso
  obtain ⟨C, hC, hCA, hCW, hiC, e, heC, hee⟩ := hend s n hn _ hv (by linarith) i hi'
  have heb : (α e : N) ∈ S.boxes := by
    obtain ⟨u, hu, hue⟩ := hCW heC
    exact hue ▸ mem_iUnion.2
      ⟨s, mem_image_of_mem _ ((S.isSlideChart s).slidRay_mem hn hu.1).1⟩
  -- neither is at the point, at the end or between them
  have hsep : ∀ k ∈ ({j, j'} : Set (Icc (0 : ℝ) 1)),
      i ≠ k ∧ e ≠ k ∧ (e < k → i ≤ k) ∧ (k < e → k ≤ i) := by
    intro k hk
    rcases hstop k hk with hkb | ⟨n', hn', y, hy, hky⟩
    · refine ⟨fun heq => hkb (heq ▸ hib), fun heq => hkb (heq ▸ heb),
        fun hek => not_lt.1 fun hki => ?_, fun hke => not_lt.1 fun hik => ?_⟩ <;>
      refine hkb ?_
      · obtain ⟨u, hu, hue⟩ := hCW (mem_of_between α hC hCA heC hiC k ⟨hek.le, hki.le⟩)
        exact hue ▸ mem_iUnion.2
          ⟨s, mem_image_of_mem _ ((S.isSlideChart s).slidRay_mem hn hu.1).1⟩
      · obtain ⟨u, hu, hue⟩ := hCW (mem_of_between α hC hCA hiC heC k ⟨hik.le, hke.le⟩)
        exact hue ▸ mem_iUnion.2
          ⟨s, mem_image_of_mem _ ((S.isSlideChart s).slidRay_mem hn hu.1).1⟩
    refine ⟨fun hik => ?_, fun hek => ?_, fun hek => not_lt.1 fun hki => h.notMem_of_between α hA hn
        hn' hy hC hCA hCW hek hki heC hiC (hplanar b) hky,
      fun hke => not_lt.1 fun hik => h.notMem_of_between α hA hn hn' hy hC hCA hCW
        hik hke hiC heC (hplanar b) hky⟩
    · have := congrArg Prod.fst (eq_of_point_eq hn hv hn' (S.level_mem_slidStrip hy)
        (hi'.symm.trans (hik ▸ hky))).2.2
      simp only at this
      linarith
    · exact (S.level_mem_Ioc hy).1.ne' ((S.height_point_nonneg hn' (S.level_mem_slidStrip hy)).2.1
        (hky ▸ hek ▸ (hα e).2 hee))
  obtain ⟨hij, hej, hjl, hjr⟩ := hsep j (.inl rfl)
  obtain ⟨hij', hej', hjl', hjr'⟩ := hsep j' (.inr rfl)
  obtain ⟨hle, hge⟩ := hi
  rcases hee with he0 | he1
  · have hlt : ∀ k, e ≠ k → e < k := fun k hk => lt_of_le_of_ne
      (Subtype.coe_le_coe.1 (by rw [he0]; exact k.2.1)) hk
    exact (lt_min ((hjl (hlt j hej)).lt_of_ne hij)
      ((hjl' (hlt j' hej')).lt_of_ne hij')).not_ge hle
  · have hlt : ∀ k, e ≠ k → k < e := fun k hk => lt_of_le_of_ne
      (Subtype.coe_le_coe.1 (by rw [he1]; exact k.2.2)) hk.symm
    exact (max_lt ((hjr (hlt j hej)).lt_of_ne hij.symm)
      ((hjr' (hlt j' hej')).lt_of_ne hij'.symm)).not_ge hge

/-- **No return after the slides.** An arc of a level meets the segments at `t = 5/2` at that
level alone, on the rays of its core. -/
theorem eq_of_point_mem_levelArc (hret : S.NoReturn) (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b)
    (hm' : m' ∈ S.slopes b') {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hmem : S.point b' m' (5 / 2, x) ∈ S.levelArc F₂ φ' b m l) : b' = b ∧ x = l := by
  have hst' : ((5 / 2 : ℝ), x) ∈ slidStrip (S.shape b') m' := S.mem_slidStrip hx
  obtain rfl : b' = b := h.eq_of_mem_disc hm hm' hst' <| by
    rw [← F₂.eq_of_mem_discs (h.disc_mem_discs hm) (h.point_mem_disc hm (S.level_mem_slidStrip hl))]
    exact connectedComponentIn_mono _ inter_subset_left hmem
  refine ⟨rfl, ?_⟩
  have hxl : x ∈ S.levels b' := (S.mem_levels_of_two_le hm' hst' (by norm_num)).1
    (h.eq_one_of_eq_one (connectedComponentIn_subset _ _ hmem).1
      (connectedComponentIn_subset _ _ hmem).2)
  have hsub := h.mem_component_of_mem_levelArc hplanar hm hl hmem (.inr ⟨b', m', hm', x, hx, rfl⟩)
  have he := S.isSlideChart b'
  have hray : ∀ (n y : ℝ), S.point b' n (5 / 2, y) = S.chart b' (slidRay 0 n (5 / 2, y)) :=
    fun n y => by rw [point, slidRay_of_two_le (by norm_num), slidRay_of_two_le (by norm_num)]
  rw [hray, hray] at hsub
  have htI : ∀ n : ℝ, ‖S.shape b' ⟨-n, 1⟩‖⁻¹ ∈ Icc ‖S.shape b' ⟨-n, 1⟩‖⁻¹ 3 ∧
      (5 / 2 : ℝ) ∈ Icc ‖S.shape b' ⟨-n, 1⟩‖⁻¹ 3 := fun n => by
    have := (he.norm_ray_mem (m := n)).2.1
    exact ⟨⟨le_rfl, by linarith⟩, by linarith, by norm_num⟩
  have h₁ := he.ray_mem_component hm hl (htI m).2 (htI m).1
  have h₂ := he.ray_mem_component hm' hxl (htI m').2 (htI m').1
  rw [← connectedComponentIn_eq hsub] at h₂
  exact hret b' m hm m' hm' l hl x hxl ((connectedComponentIn_eq h₁).le h₂)

omit [IsManifold (𝓡 3) ∞ N] in
/-- **The end at a level in the boxes.** The arc at a level comes down to the edge in each inner
strip that it passes at one value of `re`, the same for all rays. -/
theorem exists_levelEnd (hl : l ∈ S.levels b) :
    ∃ y ∈ Icc 1 (S.reach b), ∀ m ∈ S.slopes b, ∃ t ≤ (5 / 2 : ℝ),
      (t, (0 : ℝ)) ∈ slidStrip (S.shape b) m ∧ (slidRay (S.shift b) m (t, 0)).1.re = y ∧
      S.point b m (t, 0) ∈ S.levelArc F₂ φ' b m l := by
  have he := S.isSlideChart b
  obtain ⟨hr, -, -⟩ := he.top_edge
  obtain ⟨hl0, hltop⟩ := S.level_mem_Ioc hl
  by_cases hne : (S.slopes b).Nonempty
  swap
  · exact ⟨1, ⟨le_rfl, hr.le⟩, fun m hm => absurd ⟨m, hm⟩ hne⟩
  obtain ⟨m₀, hm₀⟩ := hne
  obtain ⟨p₁, hp₁, hp₁re, -⟩ := he.exists_mem_topArc hm₀ (y := S.reach b)
    ⟨by linarith [(he.slopes m₀ hm₀).1], le_rfl⟩
  have hΛ : S.reach b ≤ S.len b := hp₁re ▸ (abs_le.1 (he.slidRay_mem hm₀ hp₁).1.1).2
  have hz : S.chart b (((1 : ℝ) : ℂ), l) ∈ S.baseSquare b ∩ φ ⁻¹' {1} := by
    have hbox : (((1 : ℝ) : ℂ), l) ∈ slideBox (S.len b) := by
      have htop := (S.top_mem_Ioo b).2
      exact ⟨by rw [Complex.ofReal_re, abs_one]; linarith, by simp,
        abs_le.2 ⟨by linarith, by linarith⟩⟩
    refine ⟨mem_image_of_mem _ ⟨hbox, by simp, by simp [hr.le], hl0.le,
      by simpa [he.top_left 1 le_rfl] using hltop⟩, (he.sheet_iff _ hbox hl0.le).2 ?_⟩
    exact (he.levels l (S.level_mem_slidStrip (m := m₀) hl).2 1
      ⟨by linarith, le_rfl⟩).2 hl
  obtain ⟨z₁, hz₁, hz₁e⟩ := hplanar b _ hz.1 hz.2
  obtain ⟨⟨p, hp, hpz⟩, -⟩ := connectedComponentIn_subset _ _ hz₁
  subst hpz
  have hp0 : p.2 = 0 := (he.isLevelChart.eq_zero_iff _ (he.box_subset hp.1)).1 hz₁e
  refine ⟨p.1.re, hp.2.2.1, fun m hm => ?_⟩
  have hst := S.level_mem_slidStrip (m := m) hl
  obtain ⟨C, hC, hpC, -, hCsub, hlift⟩ := h.exists_lift_baseSquare (hplanar b) hm hst le_rfl
    ((S.mem_levels_of_two_le hm hst (by norm_num)).2 hl)
  have hpeq : ((p.1.re : ℂ), (0 : ℝ)) = p :=
    Prod.ext (Complex.ext (by simp) (by simp [hp.2.1])) hp0.symm
  obtain ⟨t, ht, htst, htre, htC⟩ := hlift p.1.re 0 (by
    rw [hpeq, max_eq_right ((S.re_slidRay_of_two_le hm (by norm_num) l).1.le.trans zero_le_one)]
    exact hz₁) (hpeq.symm ▸ hp.1)
  exact ⟨t, ht, htst, htre,
    hC.subset_connectedComponentIn (F := discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) hpC
      (fun w hw => ⟨(hCsub hw).1.2, (hCsub hw).2⟩) htC⟩

variable (hret : S.NoReturn)
include hret

/-- An arc of a level meets the inner part of a strip only if it passes that strip at its level,
and then in one connected part that has one end of the arc. -/
theorem exists_param_innerStrip (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b)
    (hm' : m' ∈ S.slopes b') {w : N} (hw : w ∈ S.levelArc F₂ φ' b m l ∩ S.innerStrip b' m') :
    b' = b ∧ S.point b m' (5 / 2, l) ∈ S.levelArc F₂ φ' b m l ∧
      ∃ C, IsPreconnected C ∧ S.point b m' (5 / 2, l) ∈ C ∧ w ∈ C ∧
        C ⊆ S.levelArc F₂ φ' b m l ∩ S.innerStrip b' m' := by
  obtain ⟨hwA, v, ⟨hv, hv52⟩, rfl⟩ := hw
  set A := S.levelArc F₂ φ' b m l
  have hAs : A ⊆ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  set W := S.innerStrip b' m'
  have hpA := h.point_mem_levelArc (hplanar b) hm hl
  -- the part in the strip at the point
  set C := connectedComponentIn (A ∩ W) (S.point b' m' v)
  have hwC : S.point b' m' v ∈ C := mem_connectedComponentIn ⟨hwA, v, ⟨hv, hv52⟩, rfl⟩
  obtain ⟨α, -⟩ : ∃ α : Icc (0 : ℝ) 1 ≃ₜ A,
      ∀ t, P.height (α t) = 0 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 :=
    h.isTransversal.exists_arc_param h.isSheet (hAs hpA).1 (hAs hpA).2
  have hAc : IsCompact A := isCompact_iff_compactSpace.2 α.compactSpace
  obtain ⟨hst, hlev⟩ : ∃ x, S.point b' m' (5 / 2, x) ∈ C ∧ x ∈ Icc (0 : ℝ) 1 := by
    by_contra! hno
    have hCc : IsClosed C := TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
      (hAc.isClosed.inter (S.isClosed_innerStrip hm')) _
    have hopen : ∀ z ∈ C, ∀ᶠ y in 𝓝 z, y ∈ A → y ∈ C := by
      intro z hz
      obtain ⟨hzA, u, ⟨hu, hu52⟩, rfl⟩ := connectedComponentIn_subset _ _ hz
      have hu' : u.1 < 5 / 2 := lt_of_le_of_ne hu52 fun heq =>
        hno u.2 (by rwa [show ((5 / 2 : ℝ), u.2) = u from Prod.ext heq.symm rfl]) hu.2
      have hd := hAs hzA
      obtain ⟨D, hD, hzD, hDsub, hev⟩ : ∃ D, IsPreconnected D ∧ S.point b' m' u ∈ D ∧
          D ⊆ A ∩ W ∧ ∀ᶠ y in 𝓝 (S.point b' m' u), y ∈ A → y ∈ D := by
        have hev := h.eventually_innerStrip hm' hu hu' (h.eq_one_of_eq_one hd.1 hd.2)
        obtain ⟨s, hs⟩ := α.surjective ⟨_, hzA⟩
        have hs' : (α s : N) = S.point b' m' u := congrArg Subtype.val hs
        have hemb : IsEmbedding fun t => (α t : N) := IsEmbedding.subtypeVal.comp α.isEmbedding
        have hpre : (fun t => (α t : N)) ⁻¹' W ∈ 𝓝 s := by
          have : ∀ᶠ t in 𝓝 s, (α t : N) ∈ discSet P F₂.core F₂.disc → (α t : N) ∈ W :=
            (hemb.continuous.tendsto s).eventually (hs'.symm ▸ hev)
          exact this.mono fun t ht => ht (hAs (α t).2).1
        have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
        refine ⟨(fun t => (α t : N)) '' connectedComponentIn ((fun t => (α t : N)) ⁻¹' W) s,
          isPreconnected_connectedComponentIn.image _ hemb.continuous.continuousOn,
          ⟨s, mem_connectedComponentIn (mem_of_mem_nhds hpre), hs'⟩, ?_,
          eventually_nhdsWithin_iff.1 ?_⟩
        · rintro _ ⟨t, ht, rfl⟩
          exact ⟨(α t).2, connectedComponentIn_subset ((fun t => (α t : N)) ⁻¹' W) _ ht⟩
        · have hrange : range (fun t => (α t : N)) = A :=
            Subset.antisymm (range_subset_iff.2 fun t => (α t).2)
              fun y hy => ⟨α.symm ⟨y, hy⟩, by simp⟩
          have := image_mem_map (m := fun t => (α t : N)) (connectedComponentIn_mem_nhds hpre)
          rwa [hemb.map_nhds_eq, hrange, hs'] at this
      have hDC : D ⊆ C := (hD.subset_connectedComponentIn hzD hDsub).trans
        (connectedComponentIn_eq hz).ge
      exact hev.mono fun y hy hyA => hDC (hy hyA)
    -- then the whole arc is in the strip, also its point just beyond
    have hAC : A ⊆ C := by
      intro a ha
      by_contra haC
      obtain ⟨z, hzA, hzU, hzC⟩ := isPreconnected_connectedComponentIn
        (interior {y | y ∈ A → y ∈ C}) Cᶜ isOpen_interior hCc.isOpen_compl
        (fun y hy => (em (y ∈ C)).imp (fun h' => mem_interior_iff_mem_nhds.2 (hopen y h')) id)
        ⟨_, hwA, mem_interior_iff_mem_nhds.2 (hopen _ hwC)⟩ ⟨a, ha, haC⟩
      exact hzC (interior_subset (s := {y | y ∈ A → y ∈ C}) hzU hzA)
    obtain ⟨hb, hlast⟩ : b' = b ∧ S.point b m (5 / 2, l) ∈ S.innerStrip b' m' := by
      obtain ⟨u, ⟨hu, hu52⟩, hueq⟩ := (connectedComponentIn_subset _ _ (hAC hpA)).2
      exact ⟨(eq_of_point_eq hm' hu hm (S.level_mem_slidStrip hl) hueq).1,
        u, ⟨hu, hu52⟩, hueq⟩
    obtain ⟨u, ⟨hu, -⟩, hueq⟩ := hlast
    obtain ⟨-, rfl, rfl⟩ := eq_of_point_eq hm' hu hm (S.level_mem_slidStrip hl) hueq
    subst hb
    exact hno l (hAC hpA) (S.level_mem_slidStrip (m := m') hl).2
  have hsub : C ⊆ A ∩ W := connectedComponentIn_subset _ _
  obtain ⟨rfl, rfl⟩ := h.eq_of_point_mem_levelArc hplanar hret hm hl hm' hlev.2 (hsub hlev.1).1
  exact ⟨rfl, (hsub hlev.1).1, C, isPreconnected_connectedComponentIn, hlev.1, hwC, hsub⟩

/-- An arc of a level has at most one end in the inner part of a strip. -/
theorem levelArc_inter_innerStrip_subsingleton (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b)
    (hm' : m' ∈ S.slopes b') :
    (S.levelArc F₂ φ' b m l ∩ S.innerStrip b' m' ∩ P.edge).Subsingleton := by
  rintro w ⟨hw, hwe⟩ w' ⟨hw', hwe'⟩
  obtain ⟨rfl, hpA, C, hC, hpC, hwC, hCsub⟩ := h.exists_param_innerStrip hplanar hret hm hl hm' hw
  obtain ⟨-, -, C', hC', hpC', hwC', hC'sub⟩ := h.exists_param_innerStrip hplanar hret hm hl hm' hw'
  set A := S.levelArc F₂ φ' b' m l
  have hAs : A ⊆ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  have hp := h.point_mem_levelArc (hplanar b') hm hl
  obtain ⟨α, hα⟩ : ∃ α : Icc (0 : ℝ) 1 ≃ₜ A,
      ∀ t, P.height (α t) = 0 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 :=
    h.isTransversal.exists_arc_param h.isSheet (hAs hp).1 (hAs hp).2
  by_contra hne
  set i := α.symm ⟨w, hw.1⟩
  set k := α.symm ⟨w', hw'.1⟩
  set j := α.symm ⟨_, hpA⟩
  have hi : (α i : N) = w := by simp [i]
  have hk : (α k : N) = w' := by simp [k]
  have hj : (α j : N) = S.point b' m' (5 / 2, l) := by simp [j]
  have hj01 : (j : ℝ) ≠ 0 ∧ (j : ℝ) ≠ 1 := not_or.1 fun hor =>
    (S.level_mem_Ioc hl).1.ne' ((S.height_point_nonneg hm' (S.level_mem_slidStrip hl)).2.1
      (hj ▸ (hα j).2 hor))
  have hA : ∀ a ∈ A, A = connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) a :=
    fun a ha => connectedComponentIn_eq ha
  have hU := IsPreconnected.union _ hpC hpC' hC hC'
  have hUA : C ∪ C' ⊆ A := union_subset (fun z hz => (hCsub hz).1) fun z hz => (hC'sub hz).1
  have hUW : C ∪ C' ⊆ S.innerStrip b' m' :=
    union_subset (fun z hz => (hCsub hz).2) fun z hz => (hC'sub hz).2
  have hiU : (α i : N) ∈ C ∪ C' := hi.symm ▸ .inl hwC
  have hkU : (α k : N) ∈ C ∪ C' := hk.symm ▸ .inr hwC'
  have hi01 := (hα i).1 (hi.symm ▸ hwe)
  have hk01 := (hα k).1 (hk.symm ▸ hwe')
  have hik : (i : ℝ) ≠ k := fun heq => hne (by rw [← hi, ← hk, Subtype.ext heq])
  have hj0 : (0 : ℝ) < j := lt_of_le_of_ne j.2.1 (Ne.symm hj01.1)
  have hj1 : (j : ℝ) < 1 := lt_of_le_of_ne j.2.2 hj01.2
  rcases hi01 with hi0 | hi0 <;> rcases hk01 with hk0 | hk0
  · exact hik (hi0.trans hk0.symm)
  · exact h.notMem_of_between α hA hm' hm' hl hU hUA hUW
      (Subtype.coe_lt_coe.1 (by rw [hi0]; exact hj0))
      (Subtype.coe_lt_coe.1 (by rw [hk0]; exact hj1))
      hiU hkU (hplanar b') hj
  · exact h.notMem_of_between α hA hm' hm' hl hU hUA hUW
      (Subtype.coe_lt_coe.1 (by rw [hk0]; exact hj0))
      (Subtype.coe_lt_coe.1 (by rw [hi0]; exact hj1))
      hkU hiU (hplanar b') hj
  · exact hik (hi0.trans hk0.symm)

end IsSlid

end Frame.Slides

end Canon.Sutured

end
