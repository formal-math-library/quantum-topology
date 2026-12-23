import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PushAcross
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Data

/-!
# Mouths pushed back after slides

After slides each mouth lies beyond the sutures that it was carried across, and near the edge the
squares at it run straight back along the bottom of the box. Where a frame agrees with the slid
one on the bottom of the box from a place `e` on, the bottom is pushed towards `e`: the mouth
comes to lie between `e` and the next suture and the squares lose their crossings beyond `e`.

Route: the field `-χ (y - e) ∂_y`, `χ` a bump that is one on the bottom from `e` up to the mouth,
has a flow that fixes the plane `y = e` and takes that part of the bottom as close to it as wanted.

## Main definitions

* `Canon.Sutured.Frame.Slides.column`

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.disc_bottom`
* `Canon.Sutured.Frame.Slides.IsSlid.exists_pushBack`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A compression along the real axis towards the plane `re = e`, cut off near a rectangle in
`height = 0` that starts on it. -/
private theorem exists_columnPush (e Y : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (g : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (C : Set (ℂ × ℝ)), IsCompact C ∧
      C ⊆ {p | e - ε < p.1.re ∧ p.1.re < Y + 1 / 4 ∧ |p.1.im| < 3 ∧ |p.2| < 1} ∧
      (∀ p ∉ C, g p = p) ∧ (∀ p, (g p).2 = p.2) ∧ (∀ p, p.1.re < e → (g p).1.re < e) ∧
      ∀ p : ℂ × ℝ, p.2 = 0 → p.1.re ∈ Icc e Y → p.1.im ∈ Icc (-1 : ℝ) 2 →
        (g p).1.re ∈ Ico e (e + δ) := by
  set ι : ℝ × ℝ → ℂ × ℝ := fun q => ((q.1 : ℂ) + q.2 * Complex.I, 0)
  have hι : Continuous ι := by fun_prop
  have hιre : ∀ u, (ι u).1.re = u.1 := fun u => by simp [ι]
  set L := ι '' Icc e Y ×ˢ Icc (-1 : ℝ) 2
  set B := {p : ℂ × ℝ | e - ε < p.1.re ∧ p.1.re < Y + 1 / 4 ∧ |p.1.im| < 3 ∧ |p.2| < 1}
  have hre : Continuous fun p : ℂ × ℝ => p.1.re := Complex.continuous_re.comp continuous_fst
  have hB : IsOpen B :=
    (isOpen_lt continuous_const hre).inter ((isOpen_lt hre continuous_const).inter
      ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)))
  have hL : IsCompact L := (isCompact_Icc.prod isCompact_Icc).image hι
  have hLB : L ⊆ B := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ι, abs_lt] <;>
      first | linarith [hx.1, hx.2] | constructor <;> linarith [hy.1, hy.2]
  obtain ⟨χ, hχ, hχ1, hχc, hχs⟩ := exists_contDiff_bump hL hB hLB
  let v : ℂ × ℝ := (1, 0)
  let V : ℂ × ℝ → ℂ × ℝ := fun p => (χ p * (e - p.1.re)) • v
  have hV : ContDiff ℝ ∞ V := (hχ.mul (contDiff_const.sub
    (Complex.reCLM.contDiff.comp contDiff_fst))).smul contDiff_const
  obtain ⟨g, hgs, hg0, -, hgd, hgfix, hguniq⟩ :=
    exists_fieldFlow hV (hχc.mul_right.smul_right : HasCompactSupport V)
  have hfix : ∀ t, ∀ p ∉ tsupport χ, g t p = p := fun t p hp =>
    hgfix t p fun h => hp (tsupport_mul_subset_left (tsupport_smul_subset_left _ _ h))
  have hconst : ∀ (f : ℂ × ℝ →L[ℝ] ℝ), f v = 0 → ∀ t p, f (g t p) = f p := fun f hf t p => by
    have hd : ∀ s, HasDerivAt (fun u => f (g u p)) 0 s := fun s =>
      (f.hasFDerivAt.comp_hasDerivAt s (hgd p s)).congr_deriv (by simp [V, hf])
    simpa [hg0] using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
  have h2 : ∀ t p, (g t p).2 = p.2 := hconst (ContinuousLinearMap.snd ℝ ℂ ℝ) rfl
  obtain ⟨T, hTY, hT⟩ := (((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Y - e)).eventually
    (eventually_lt_nhds (show (Y - e) * 0 < δ by simpa using hδ))).and
      (eventually_ge_atTop (0 : ℝ))).exists
  refine ⟨g T, tsupport χ, hχc.isCompact, hχs, hfix T, h2 T, fun p hp => ?_,
    fun p hp0 hpr hpi => ?_⟩
  · by_contra! hle
    have hc : Continuous fun s => (g s p).1.re :=
      hre.comp (hgs.continuous.comp (continuous_id.prodMk continuous_const))
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc hT hc.continuousOn
      (show e ∈ Icc (g 0 p).1.re (g T p).1.re from ⟨by rw [hg0]; exact hp.le, hle⟩)
    have h := hguniq (fun _ => g s p) s hs.1 fun u _ => (hasDerivAt_const u (g s p)).congr_deriv
      (by show (0 : ℂ × ℝ) = V (g s p); simp [V, show (g s p).1.re = e from hse])
    rw [← (g s).injective h] at hp
    exact hp.ne (by simpa using hse)
  · set y := p.1.re
    set q : ℝ → ℂ × ℝ := fun s => ι (e + (y - e) * Real.exp (-s), p.1.im)
    have h := hguniq q T hT fun s hs => by
      have hex : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
      have hmem : q s ∈ L := mem_image_of_mem ι
        ⟨⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hpr.1) (Real.exp_pos _).le),
          by nlinarith [hpr.1, hpr.2]⟩, hpi⟩
      have h1 : HasDerivAt q ((e - (e + (y - e) * Real.exp (-s))) • v) s := by
        refine ((((((hasDerivAt_id' s).neg.exp).const_mul (y - e)).const_add e).ofReal_comp
          ).add_const ((p.1.im : ℂ) * Complex.I)).prodMk (hasDerivAt_const s (0 : ℝ))
          |>.congr_deriv ?_
        simp [v, Complex.real_smul]
      refine h1.congr_deriv ?_
      show _ = (χ (q s) * (e - (q s).1.re)) • v
      rw [hχ1.self_of_nhdsSet _ hmem, hιre, one_mul]
    have hq0 : q 0 = p := Prod.ext (Complex.ext (by simp [q, ι, y]) (by simp [q, ι]))
      (by simp [q, ι, hp0])
    rw [hq0] at h
    rw [h]
    show (ι _).1.re ∈ _
    rw [hιre]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hpr.1) (Real.exp_pos _).le), ?_⟩
    show e + (y - e) * Real.exp (-T) < e + δ
    exact add_lt_add_right (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by linarith [hpr.2]) (Real.exp_pos _).le) hTY) e

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ}
  {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ}
  {φ' : N → ℂ}

/-- The parts of the boxes of the slides from the places `e b` on to just beyond the fingers. -/
def Frame.Slides.column (S : F.Slides φ) (e : S.Index → ℝ) : Set N :=
  ⋃ b, S.chart b '' {p ∈ slideBox (S.len b) | e b ≤ p.1.re ∧ p.1.re ≤ S.shift b 0 + 1 / 2}

/-- On the bottom of a box from `e` on the discs after the slides are the rays below `t = 2`,
joined to the core there. -/
theorem Frame.Slides.IsSlid.disc_bottom (h : S.IsSlid F₂ G σ ψ φ') {b : S.Index} {e : ℝ}
    (he : 1 ≤ e) {p : ℂ × ℝ} (hp : p ∈ slideBox (S.len b)) (hp0 : p.2 = 0) (hre : e ≤ p.1.re)
    (hd : S.chart b p ∈ discSet P F₂.core F₂.disc) :
    (p.1.re ≤ S.shift b 0 ∧ p.1.im ∈ Icc (-1 : ℝ) 2) ∧
      ∃ Z ⊆ discSet P F₂.core F₂.disc ∩
          S.chart b '' {q ∈ slideBox (S.len b) | e ≤ q.1.re ∧ q.1.re ≤ S.shift b 0 ∧ q.2 = 0},
        IsPreconnected Z ∧ S.chart b p ∈ Z ∧ ∃ y ∈ Z, ∃ j, F₂.core j y = 0 := by
  have hc := S.isSlideChart b
  obtain ⟨j, -, -, hj, -, hdisc⟩ := h.box b p hp hp0.ge
  obtain ⟨hn, ht, m, hm, hy⟩ := hdisc.1 hd
  rw [hp0] at hy hn
  obtain ⟨hm0, -⟩ := hc.slopes m hm
  obtain ⟨ht0, ht1, -⟩ := hc.norm_ray_mem (m := m)
  have hL : 0 ≤ S.shift b 0 := (hc.profile_mem 0).1.1
  have ht2 : p.1.im < 2 := by
    by_contra! h2
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero] at hy
    nlinarith
  have hle : p.1.re ≤ S.shift b 0 := by
    rw [hy]
    nlinarith [Real.smoothTransition.le_one (2 - p.1.im),
      Real.smoothTransition.nonneg (2 - p.1.im)]
  set t₀ := ‖S.shape b ⟨-m, 1⟩‖⁻¹
  have hline : ∀ s : ℝ, s ≤ 1 → ‖S.shape b ((slidRay (S.shift b) m (s, 0)).1 - S.shift b 0)‖ =
      |s| / t₀ := fun s hs => by
    have : (slidRay (S.shift b) m (s, 0)).1 - S.shift b 0 = s • (⟨-m, 1⟩ : ℂ) := by
      refine Complex.ext ?_ ?_ <;> simp [slidRay,
        Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - s by linarith), mul_comm]
    rw [this, map_smul, norm_smul, Real.norm_eq_abs, div_eq_mul_inv, inv_inv]
  have hpray : slidRay (S.shift b) m (p.1.im, 0) = p :=
    Prod.ext (Complex.ext (by simp [slidRay, hy]) (by simp [slidRay])) hp0.symm
  have htt : t₀ ≤ p.1.im := by
    by_contra! hlt
    have := hline p.1.im (by linarith)
    rw [hpray, abs_of_pos ht] at this
    rw [this, le_div_iff₀ ht0] at hn
    linarith
  refine ⟨⟨hle, by linarith, ht2.le⟩,
    S.point b m '' (Icc t₀ p.1.im ×ˢ {0}), ?_, ?_,
    ⟨(p.1.im, 0), ⟨⟨htt, le_rfl⟩, rfl⟩, congrArg (S.chart b) hpray⟩, ?_⟩
  · rintro _ ⟨⟨s, _⟩, ⟨hs, rfl : _ = (0 : ℝ)⟩, rfl⟩
    have hq : ((s, 0) : ℝ × ℝ) ∈ slidStrip (S.shape b) m :=
      ⟨⟨hs.1, by linarith [hs.2]⟩, le_rfl, zero_le_one⟩
    refine ⟨h.point_mem hm hq, _, ⟨(hc.slidRay_mem hm hq).1, hre.trans ?_, ?_, rfl⟩, rfl⟩
    swap
    · simp only [slidRay]
      nlinarith [hs.1, Real.smoothTransition.le_one (2 - s),
        Real.smoothTransition.nonneg (2 - s)]
    rw [hy]
    simp only [slidRay]
    have hτ := Real.smoothTransition.monotone (show 2 - p.1.im ≤ 2 - s by linarith [hs.2])
    nlinarith [hs.2]
  · refine (isPreconnected_Icc.prod isPreconnected_singleton).image _
      ((S.chart b).continuousOn.comp
        (continuous_slidRay hc.contDiff_profile.continuous m).continuousOn ?_)
    rintro ⟨s, _⟩ ⟨hs, rfl : _ = (0 : ℝ)⟩
    exact hc.box_subset (hc.slidRay_mem hm
      (⟨⟨hs.1, by linarith [hs.2]⟩, le_rfl, zero_le_one⟩ : (s, (0 : ℝ)) ∈ slidStrip _ m)).1
  · refine ⟨_, mem_image_of_mem _ (show (t₀, (0 : ℝ)) ∈ Icc t₀ p.1.im ×ˢ {0} from
      ⟨⟨le_rfl, htt⟩, rfl⟩), ?_⟩
    have hq : ((t₀, 0) : ℝ × ℝ) ∈ slidStrip (S.shape b) m :=
      ⟨⟨le_rfl, by linarith⟩, le_rfl, zero_le_one⟩
    obtain ⟨k, -, -, hk, -, -⟩ := h.box b _ (hc.slidRay_mem hm hq).1 le_rfl
    refine ⟨k, hk.2 ?_⟩
    rw [show (slidRay (S.shift b) m (t₀, 0)).2 = 0 from rfl, hline t₀ ht1.le, abs_of_pos ht0,
      div_self ht0.ne']

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- **Mouths pushed back.** Where a frame agrees with the slid one on the bottoms of the boxes
from the places `e b` on, which are off the sutures, it has a frame with the same labels, total,
positive discs and regions beside them whose crossings are those of its squares elsewhere. -/
theorem Frame.Slides.IsSlid.exists_pushBack (h : S.IsSlid F₂ G σ ψ φ') {e : S.Index → ℝ}
    (he : ∀ b, e b ∈ Icc 1 (S.shift b 0 - 1 / 4) ∧ e b ∉ S.cuts b) {F₃ : Frame O P} {K : Set N}
    (hF : F₂.AgreesNear F₃ K)
    (hK : ∀ b, ∀ p ∈ slideBox (S.len b), p.2 = 0 → e b ≤ p.1.re →
      p.1.re ≤ S.shift b 0 + 1 / 2 → S.chart b p ∈ K) :
    ∃ F₄ : Frame O P, Finset.univ.val.map F₄.label = Finset.univ.val.map F₃.label ∧
      F₄.collarIndex = ((⋃₀ F₃.squares ∩ P.sutures) \ S.column e).ncard ∧
      F₄.total = F₃.total ∧ F₄.posDiscs.ncard = F₃.posDiscs.ncard ∧
      F₄.posRegions.ncard = F₃.posRegions.ncard := by
  classical
  obtain ⟨π, hπ⟩ := hF.1
  have hc := S.isSlideChart
  -- no suture near the places
  have hgap : ∀ b, ∃ ε > 0, ∀ c ∈ S.cuts b, c ∉ Ioo (e b - ε) (e b + ε) := fun b => by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((S.cuts b).finite_toSet.isClosed.isOpen_compl.mem_nhds (he b).2)
    refine ⟨ε, hε, fun c hcC hcI => hball ?_ (Finset.mem_coe.2 hcC)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hcI.1], by linarith [hcI.2]⟩
  choose ε hε hgap using hgap
  choose g C hC hCB hfix hg2 hleft hright using fun b =>
    exists_columnPush (e b) (S.shift b 0 + 1 / 4) (ε := min (ε b) 1) (δ := ε b)
      (lt_min (hε b) one_pos) (hε b)
  have hCbox : ∀ b, C b ⊆ slideBox (S.len b) := fun b p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hCB b hp
    have := (he b).1.1
    have := ((hc b).profile_mem 0).1.2
    exact ⟨abs_le.2 ⟨by linarith [min_le_right (ε b) 1], by linarith⟩, h3.le, h4.le⟩
  have hsgn : ∀ b, ∀ p ∈ (S.chart b).source, (0 < P.height (S.chart b p) ↔ 0 < p.2) ∧
      (P.height (S.chart b p) = 0 ↔ p.2 = 0) := fun b p hp =>
    ⟨(hc b).isLevelChart.pos_iff p hp, (hc b).isLevelChart.eq_zero_iff p hp⟩
  obtain ⟨Γ, hΓ, hΓe, hΓfix⟩ := exists_diffeomorph_keeping_sides_boxes (L := Prod.snd) S.chart
    (fun b => (hc b).isLevelChart.contMDiffOn) (fun b => (hc b).isLevelChart.contMDiffOn_symm)
    hsgn g hC hCbox (fun b => (hc b).box_subset) hfix
    (fun b p _ => by rw [hg2]; exact ⟨Iff.rfl, Iff.rfl⟩) S.pairwise_disjoint
  -- what is carried off the sutures
  have hoff : ∀ b, ∀ p ∈ slideBox (S.len b), p.2 = 0 →
      (g b p).1.re ∈ Ioo (e b - ε b) (e b + ε b) → P.sign (Γ (S.chart b p)) ≠ 0 :=
    fun b p hp hp0 hI h0 => by
      rw [(hΓe b p hp).2] at h0
      exact hgap b _ (((hc b).suture_iff _ (hΓe b p hp).1 ((hg2 b p).trans hp0)).1 h0) hI
  have hoff₁ : ∀ b, ∀ p ∈ slideBox (S.len b), p.2 = 0 → p.1.re ∈ Icc (e b) (S.shift b 0 + 1 / 4) →
      p.1.im ∈ Icc (-1 : ℝ) 2 → P.sign (Γ (S.chart b p)) ≠ 0 := fun b p hp hp0 hr hi => by
    have := hright b p hp0 hr hi
    exact hoff b p hp hp0 ⟨by linarith [this.1, hε b], this.2⟩
  have hoff₂ : ∀ b, ∀ p ∈ C b, p.2 = 0 → p.1.re < e b →
      P.sign (Γ (S.chart b p)) ≠ 0 ∧ P.sign (S.chart b p) ≠ 0 := fun b p hp hp0 hlt => by
    have hmem : g b p ∈ C b := by_contra fun hn => hn (by
      have h' : g b p = p := (g b).injective (hfix b _ hn)
      rwa [h'])
    have h1 := hCB b hp
    have h2 := hCB b hmem
    have := min_le_left (ε b) 1
    refine ⟨hoff b p (hCbox b hp) hp0
      ⟨by linarith [h2.1], (hleft b p hlt).trans (by linarith [hε b])⟩, fun h0 => ?_⟩
    exact hgap b _ (((hc b).suture_iff p (hCbox b hp) hp0).1 h0)
      ⟨by linarith [h1.1], by linarith [hε b]⟩
  have hcl : IsClosed (⋃ b, S.chart b '' C b) := isClosed_iUnion_of_finite fun b =>
    ((hC b).image_of_continuousOn
      ((S.chart b).continuousOn.mono ((hCbox b).trans (hc b).box_subset))).isClosed
  have hid : ∀ x ∉ (⋃ b, S.chart b '' C b), Γ x = x := fun x hx =>
    hΓfix x fun b h' => hx (mem_iUnion.2 ⟨b, h'⟩)
  -- the discs of `F₃` beyond the places
  have hcol : ∀ b, ∀ p ∈ slideBox (S.len b), p.2 = 0 → e b ≤ p.1.re →
      p.1.re ≤ S.shift b 0 + 1 / 2 → S.chart b p ∈ discSet P F₃.core F₃.disc →
        P.sign (Γ (S.chart b p)) ≠ 0 ∧
        connectedComponentIn (discSet P F₃.core F₃.disc) (S.chart b p) ∈ F₃.squares :=
    fun b p hp hp0 hre hre' hd => by
      obtain ⟨⟨h1, h2⟩, Z, hZ, hZc, hpZ, y, hy, j, hj⟩ := h.disc_bottom (he b).1.1 hp hp0 hre
        ((hF.2 _ (hK b p hp hp0 hre hre')).self_of_nhds.1 hd)
      refine ⟨hoff₁ b p hp hp0 ⟨hre, by linarith⟩ h2, mem_image_of_mem _ hd, π.symm j, y, ?_, ?_⟩
      · refine hZc.subset_connectedComponentIn hpZ (fun z hz => ?_) hy
        obtain ⟨hz2, q, ⟨hq, hqe, hqL, hq0⟩, rfl⟩ := hZ hz
        exact (hF.2 _ (hK b q hq hq0 hqe (by linarith))).self_of_nhds.2 hz2
      · have := Set.ext_iff.1 (hπ (π.symm j)).2.1 y
        rw [π.apply_symm_apply] at this
        exact this.2 hj
  have hkey : ∀ x ∈ discSet P F₃.core F₃.disc, P.height x = 0 →
      (P.sign (Γ x) = 0 ↔ P.sign x = 0 ∧ x ∉ S.column e) ∧
        (P.sign (Γ x) = 0 → x ∉ ⋃ b, S.chart b '' C b) := fun x hx hx0 => by
    by_cases hC' : x ∈ S.column e ∪ ⋃ b, S.chart b '' C b
    · obtain ⟨b, p, hp, rfl, hor⟩ : ∃ b p, p ∈ slideBox (S.len b) ∧
          S.chart b p = x ∧ (e b ≤ p.1.re ∧ p.1.re ≤ S.shift b 0 + 1 / 2 ∨ p ∈ C b) := by
        rcases hC' with h' | h' <;> obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 h'
        exacts [⟨b, p, hp.1, rfl, .inl hp.2⟩, ⟨b, p, hCbox b hp, rfl, .inr hp⟩]
      have hp0 := (hsgn b p ((hc b).box_subset hp)).2.1 hx0
      by_cases hre : e b ≤ p.1.re
      · have hre' : p.1.re ≤ S.shift b 0 + 1 / 2 :=
          hor.elim And.right fun hpC => by linarith [(hCB b hpC).2.1]
        have hne := (hcol b p hp hp0 hre hre' hx).1
        exact ⟨iff_of_false hne fun h' =>
          h'.2 (mem_iUnion.2 ⟨b, mem_image_of_mem _ ⟨hp, hre, hre'⟩⟩), fun h' => absurd h' hne⟩
      · obtain ⟨hne, hne'⟩ := hoff₂ b p (hor.resolve_left fun h' => hre h'.1) hp0 (not_le.1 hre)
        exact ⟨iff_of_false hne fun h' => hne' h'.1, fun h' => absurd h' hne⟩
    · rw [mem_union, not_or] at hC'
      rw [hid x hC'.2]
      exact ⟨(and_iff_left hC'.1).symm, fun _ => hC'.2⟩
  have hmeet : ∀ D ∈ F₃.discs, D ∩ Γ ⁻¹' P.sutures = (D ∩ P.sutures) \ S.column e :=
    fun D hD => by
      ext x
      constructor
      · rintro ⟨hxD, hx0, hxs⟩
        have hx0' := (hΓ x).2.1 hx0
        obtain ⟨h1, h2⟩ := (hkey x (F₃.subset_discSet hD hxD) hx0').1.1 hxs
        exact ⟨⟨hxD, hx0', h1⟩, h2⟩
      · rintro ⟨⟨hxD, hx0, hxs⟩, hxc⟩
        exact ⟨hxD, (hΓ x).2.2 hx0,
          (hkey x (F₃.subset_discSet hD hxD) hx0).1.2 ⟨hxs, hxc⟩⟩
  have hmouth : ∀ k x, P.height x = 0 → 0 ≤ F₃.core k x → P.sign (Γ x) ≠ 0 := fun k x hx0 hxk =>
    by
    by_cases hx : x ∈ ⋃ b, S.chart b '' C b
    swap
    · rw [hid x hx]
      exact F₃.mouth_off_sutures k x hx0 hxk
    obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hx
    have hp0 := (hsgn b p ((hc b).box_subset (hCbox b hp))).2.1 hx0
    have hk₂ : 0 ≤ F₂.core (π k) (S.chart b p) := (Set.ext_iff.1 (hπ k).1 _).1 hxk
    obtain ⟨j, -, hj, -, hother, -⟩ := h.box b p (hCbox b hp) hp0.ge
    obtain rfl : π k = j := by_contra fun hne => (hother _ hne).not_ge hk₂
    obtain ⟨h1, h2⟩ := (hc b).core_small _ (hj.1 hk₂)
    rw [hp0] at h1
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
      abs_lt] at h1 h2
    have := (he b).1.2
    exact hoff₁ b p (hCbox b hp) hp0 ⟨by linarith, by linarith⟩ ⟨h2.1.le, by linarith⟩
  obtain ⟨F₄, hl, hci, hrest⟩ := Frame.exists_frame_of_push (F := F₃) Γ hΓ
    hmouth (fun x hx hx0 hxs =>
      eventually_of_mem (hcl.isOpen_compl.mem_nhds ((hkey x hx hx0).2 hxs)) hid)
    fun D hD hns => by
      rw [hmeet D hD, sdiff_eq_left.2]
      refine disjoint_left.2 fun x ⟨hxD, hxs⟩ hxc => hns ?_
      obtain ⟨b, p, ⟨hp, hre, hre'⟩, rfl⟩ := mem_iUnion.1 hxc
      have := (hcol b p hp ((hsgn b p ((hc b).box_subset hp)).2.1 hxs.1) hre hre'
        (F₃.subset_discSet hD hxD)).2
      rwa [F₃.eq_of_mem_discs hD hxD] at this
  refine ⟨F₄, hl, ?_, hrest⟩
  rw [hci, show (⋃₀ F₃.squares ∩ P.sutures) \ S.column e =
    ⋃₀ F₃.squares ∩ (P.sutures \ S.column e) from inter_sdiff_assoc _ _ _,
    ← F₃.finsum_squares_ncard_inter sdiff_subset]
  exact finsum_mem_congr rfl fun D hD => by rw [hmeet D hD.1, inter_sdiff_assoc]

end Canon.Sutured

end
