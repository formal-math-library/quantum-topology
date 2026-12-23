import Canon.Other.Proofs.Lemmas.Analysis.PeriodicExtension
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicWindow
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Push
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Strand
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Splicing arcs over a level into a closed curve with vertical strands

A closed curve in the plane times the line is vertical in a slab about a level. In some windows
of its parameter a piece between two points of the level is given up for an arc of the level.
One push along the vertical lines carries the broken curve onto a smooth one, which in each
window follows the arc at the height of a given profile.

## Main definitions

* `Canon.ThinPosition.Splice`

## Main results

* `Canon.ThinPosition.exists_spliced`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.ThinPosition

/-- A window of the parameter of a vertical curve, the two crossings of the level inside it whose
connecting piece is given up, the arc that replaces it and the height along the new piece. -/
structure Splice (c : ℝ → ℂ) (L : ℝ → ℝ) (y₀ δ : ℝ) where
  /-- The start of the window. -/
  lo : ℝ
  /-- The end of the window. -/
  hi : ℝ
  /-- The crossing before the piece given up. -/
  fst : ℝ
  /-- The crossing after the piece given up. -/
  snd : ℝ
  /-- The start of the arc. -/
  mlo : ℝ
  /-- The end of the arc. -/
  mhi : ℝ
  /-- The plane part of the new piece. -/
  path : ℝ → ℂ
  /-- The height of the new piece. -/
  profile : ℝ → ℝ
  lo_lt_fst : lo < fst
  fst_lt_snd : fst < snd
  snd_lt_hi : snd < hi
  lo_lt_mlo : lo < mlo
  mlo_lt_mhi : mlo < mhi
  mhi_lt_hi : mhi < hi
  hi_lt : hi < lo + 1
  abs_lo : |L lo - y₀| = δ
  abs_hi : |L hi - y₀| = δ
  image_left : L '' Icc lo fst = uIcc (L lo) y₀
  image_right : L '' Icc snd hi = uIcc (L hi) y₀
  const_left : ∀ t ∈ Icc lo fst, c t = c fst
  const_right : ∀ t ∈ Icc snd hi, c t = c snd
  contDiff_path : ContDiff ℝ ∞ path
  contDiff_profile : ContDiff ℝ ∞ profile
  path_left : ∀ t ≤ mlo, path t = c fst
  path_right : ∀ t, mhi ≤ t → path t = c snd
  injOn_path : InjOn path (Icc mlo mhi)
  profile_ends : ∃ e > 0, ∀ t, t ≤ lo + e ∨ hi - e ≤ t → profile t = L t
  profile_left : profile '' Icc lo mlo = uIcc (L lo) (profile mlo)
  profile_right : profile '' Icc mhi hi = uIcc (L hi) (profile mhi)
  injOn_left : InjOn profile (Icc lo mlo)
  injOn_right : InjOn profile (Icc mhi hi)
  abs_profile : ∀ t ∈ Ioo lo hi, |profile t - y₀| < δ
  regular : ∀ t ∈ Icc lo hi, deriv profile t ≠ 0 ∨ deriv path t ≠ 0

namespace Splice

variable {c : ℝ → ℂ} {L : ℝ → ℝ} {y₀ δ : ℝ} (W : Splice c L y₀ δ)

/-- The plane points of the arc. -/
def mid : Set ℂ := W.path '' Icc W.mlo W.mhi

lemma isCompact_mid : IsCompact W.mid := isCompact_Icc.image W.contDiff_path.continuous

lemma lo_lt_hi : W.lo < W.hi := W.lo_lt_fst.trans (W.fst_lt_snd.trans W.snd_lt_hi)

/-- The point of the arc under a parameter of the window. -/
lemma path_clamp (x : ℝ) : W.path x = W.path (max W.mlo (min x W.mhi)) := by
  rcases le_total x W.mlo with h | h
  · rw [max_eq_left ((min_le_left _ _).trans h), W.path_left x h, W.path_left _ le_rfl]
  rcases le_total x W.mhi with h' | h'
  · rw [min_eq_left h', max_eq_right h]
  · rw [min_eq_right h', max_eq_right W.mlo_lt_mhi.le, W.path_right x h',
      W.path_right _ le_rfl]

lemma path_mem_mid (x : ℝ) : W.path x ∈ W.mid :=
  W.path_clamp x ▸ mem_image_of_mem _
    ⟨le_max_left _ _, max_le W.mlo_lt_mhi.le (min_le_right _ _)⟩

/-- The new piece does not return to a point. -/
lemma injOn_pair : InjOn (fun x => (W.path x, W.profile x)) (Icc W.lo W.hi) := by
  intro x hx x' hx' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hp, hs⟩ := h
  rw [W.path_clamp x, W.path_clamp x'] at hp
  have hmem : ∀ y, max W.mlo (min y W.mhi) ∈ Icc W.mlo W.mhi := fun y =>
    ⟨le_max_left _ _, max_le W.mlo_lt_mhi.le (min_le_right _ _)⟩
  have he := W.injOn_path (hmem x) (hmem x') hp
  rcases le_or_gt x W.mlo with h | h
  · refine W.injOn_left ⟨hx.1, h⟩ ⟨hx'.1, ?_⟩ hs
    rw [max_eq_left ((min_le_left _ _).trans h)] at he
    by_contra! hlt
    exact absurd he (lt_max_of_lt_right (lt_min hlt W.mlo_lt_mhi)).ne
  rcases le_or_gt W.mhi x with h' | h'
  · refine W.injOn_right ⟨h', hx.2⟩ ⟨?_, hx'.2⟩ hs
    rw [min_eq_right h', max_eq_right W.mlo_lt_mhi.le] at he
    by_contra! hlt
    exact absurd he.symm (max_lt W.mlo_lt_mhi (min_lt_of_left_lt hlt)).ne
  rw [min_eq_left h'.le, max_eq_right h.le] at he
  rcases le_or_gt x' W.mlo with g | g
  · rw [max_eq_left ((min_le_left _ _).trans g)] at he
    exact absurd he h.ne'
  rcases le_or_gt W.mhi x' with g' | g'
  · rw [min_eq_right g', max_eq_right W.mlo_lt_mhi.le] at he
    exact absurd he h'.ne
  rwa [min_eq_left g'.le, max_eq_right g.le] at he

end Splice

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} [Finite ι] {c : ℝ → ℂ}
  {L : ℝ → ℝ} {y₀ δ : ℝ}

/-- A push of a level plane is the same height on each arc as its profile and none at the other
crossings. -/
lemma exists_pushHeight (hδ : 0 < δ) (hL : Continuous L) (hreg : ∀ t, L t = y₀ → deriv L t ≠ 0)
    (hcp : Periodic c 1) (hLp : Periodic L 1) (W : ι → Splice c L y₀ δ)
    (hmid : Pairwise fun i j => Disjoint (W i).mid (W j).mid)
    (hout : ∀ u : ℝ, L u = y₀ → (∀ i (k : ℤ), u + k ∉ Ioo (W i).lo (W i).hi) →
      ∀ i, c u ∉ (W i).mid) :
    ∃ f : ℂ → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ z, |f z| < δ) ∧
      (∀ i, ∀ x ∈ Icc (W i).mlo (W i).mhi, f ((W i).path x) = (W i).profile x - y₀) ∧
      ∀ u : ℝ, L u = y₀ → (∀ i (k : ℤ), u + k ∉ Ioo (W i).lo (W i).hi) → f (c u) = 0 := by
  classical
  set P : Set ℂ := {z | ∃ u, L u = y₀ ∧ (∀ i (k : ℤ), u + k ∉ Ioo (W i).lo (W i).hi) ∧ c u = z}
  have hP : P.Finite := by
    refine ((finite_crossings hL hreg 0 1).image c).subset ?_
    rintro z ⟨u, hu, -, rfl⟩
    have hL' := hLp.sub_int_mul_eq ⌊u⌋ (x := u)
    have hc' := hcp.sub_int_mul_eq ⌊u⌋ (x := u)
    rw [mul_one] at hL' hc'
    exact ⟨Int.fract u, ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hL'.trans hu⟩, hc'⟩
  let S : Option ι → Set ℂ := fun o => o.elim P fun i => (W i).mid
  let val : Option ι → ℂ → ℝ := fun o => o.elim (fun _ => 0) fun i z =>
    (W i).profile (invFunOn (W i).path (Icc (W i).mlo (W i).mhi) z) - y₀
  have hSc : ∀ o, IsCompact (S o) := fun o => match o with
    | none => hP.isCompact
    | some i => (W i).isCompact_mid
  have hvc : ∀ o, ContinuousOn (val o) (S o) := fun o => match o with
    | none => continuousOn_const
    | some i => ((W i).contDiff_profile.continuous.comp_continuousOn
        (continuousOn_invFunOn isCompact_Icc (W i).contDiff_path.continuous.continuousOn
          (W i).injOn_path)).sub continuousOn_const
  have hdisj : ∀ o o', o ≠ o' → Disjoint (S o) (S o') := fun o o' h => match o, o' with
    | none, none => absurd rfl h
    | some i, some j => hmid fun e => h (congrArg some e)
    | none, some j => disjoint_left.2 fun z ⟨u, hu, hu', hz⟩ hz' => hout u hu hu' j (hz ▸ hz')
    | some i, none => disjoint_right.2 fun z ⟨u, hu, hu', hz⟩ hz' => hout u hu hu' i (hz ▸ hz')
  let g : ℂ → ℝ := fun z => if h : ∃ o, z ∈ S o then val h.choose z else 0
  have hg : ∀ o, EqOn g (val o) (S o) := fun o z hz => by
    have h : ∃ o, z ∈ S o := ⟨o, hz⟩
    simp only [g, dif_pos h]
    by_contra hne
    refine disjoint_left.1 (hdisj h.choose o ?_) h.choose_spec hz
    intro he
    exact hne (by rw [he])
  have hgc : ContinuousOn g (⋃ o, S o) :=
    (locallyFinite_of_finite S).continuousOn_iUnion (fun o => (hSc o).isClosed)
      fun o => (hvc o).congr (hg o)
  have hgb : ∀ z ∈ ⋃ o, S o, g z ∈ Ioo (-δ) δ := by
    intro z hz
    obtain ⟨o, ho⟩ := mem_iUnion.1 hz
    rw [hg o ho]
    match o, ho with
    | none, _ => exact ⟨by simpa [val] using hδ, by simpa [val] using hδ⟩
    | some i, hz' =>
      obtain ⟨x, hx, rfl⟩ := hz'
      simp only [val, Option.elim, (W i).injOn_path.leftInvOn_invFunOn hx]
      exact abs_lt.1 ((W i).abs_profile x
        ⟨(W i).lo_lt_mlo.trans_le hx.1, hx.2.trans_lt (W i).mhi_lt_hi⟩)
  have hSU : IsCompact (⋃ o, S o) := isCompact_iUnion hSc
  obtain ⟨G, hG, hGe⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    ⟨(⋃ o, S o).domRestrict g, hgc.domRestrict⟩ (t := Ioo (-δ) δ) (fun z => hgb z.1 z.2)
    ⟨0, by simpa using hδ, hδ⟩ hSU.isClosed
  obtain ⟨ρ, hρ⟩ := hSU.isBounded.subset_closedBall (0 : ℂ)
  let b : ContDiffBump (0 : ℂ) := ⟨max ρ 1, max ρ 1 + 1, by positivity, lt_add_one _⟩
  have hval : ∀ o, ∀ z ∈ S o, G z * b z = val o z := fun o z hz => by
    have hz' : z ∈ ⋃ o, S o := mem_iUnion.2 ⟨o, hz⟩
    have hGz : G z = g z := DFunLike.congr_fun hGe ⟨z, hz'⟩
    rw [b.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left _ _) (hρ hz')),
      mul_one, hGz, hg o hz]
  refine ⟨fun z => G z * b z, G.continuous.mul b.continuous, b.hasCompactSupport.mul_left,
    fun z => ?_, fun i x hx => ?_, fun u hu hu' => ?_⟩
  · rw [abs_mul, abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) b.le_one).trans_lt (abs_lt.2 (hG z))
  · simp only
    rw [hval (some i) _ (mem_image_of_mem _ hx)]
    simp only [val, Option.elim, (W i).injOn_path.leftInvOn_invFunOn hx]
  · exact hval none _ ⟨u, hu, hu', rfl⟩

/-- One push along the vertical lines carries a vertical curve, broken to arcs of the level in
some windows, onto the smooth curve that has the given profiles over the arcs. -/
theorem exists_spliced {e : ℂ × ℝ → X} (he : IsOpenEmbedding e) (hc : ContDiff ℝ ∞ c)
    (hL : ContDiff ℝ ∞ L) (hcp : Periodic c 1) (hLp : Periodic L 1)
    (hinj : ∀ s t, c s = c t → L s = L t → ∃ k : ℤ, t = s + k)
    (himm : ∀ t, deriv c t ≠ 0 ∨ deriv L t ≠ 0) (hδ : 0 < δ)
    (hvert : ∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c t = 0) (W : ι → Splice c L y₀ δ)
    (hwin : ∀ i j (k : ℤ), ∀ t ∈ Icc (W i).lo (W i).hi,
      t + k ∈ Icc (W j).lo (W j).hi → i = j)
    (hmid : Pairwise fun i j => Disjoint (W i).mid (W j).mid)
    (hout : ∀ u : ℝ, L u = y₀ → (∀ i (k : ℤ), u + k ∉ Ioo (W i).lo (W i).hi) →
      ∀ i, c u ∉ (W i).mid) :
    ∃ (c' : ℝ → ℂ) (L' : ℝ → ℝ), ContDiff ℝ ∞ c' ∧ ContDiff ℝ ∞ L' ∧
      Periodic c' 1 ∧ Periodic L' 1 ∧
      (∀ s t, c' s = c' t → L' s = L' t → ∃ k : ℤ, t = s + k) ∧
      (∀ t, deriv c' t ≠ 0 ∨ deriv L' t ≠ 0) ∧
      (∀ i, ∀ t ∈ Ioo (W i).lo (W i).hi, L' =ᶠ[𝓝 t] (W i).profile) ∧
      (∀ t : ℝ, (∀ i (k : ℤ), t + k ∉ Ioo (W i).lo (W i).hi) → L' =ᶠ[𝓝 t] L) ∧
      ∃ h : X ≃ₜ X, AreIsotopic (Homeomorph.refl X) h ∧
        h '' (e '' ((fun t => (c t, L t)) '' {t : ℝ | ∀ i (k : ℤ), t + k ∉ Ioo (W i).fst (W i).snd} ∪
          ⋃ i, (W i).mid ×ˢ {y₀})) = e '' range fun t => (c' t, L' t) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hconst : ∀ {u v : ℝ}, (∀ x ∈ uIcc u v, deriv c x = 0) → c u = c v := fun {u v} h => by
    have h' := constant_of_has_deriv_right_zero (a := min u v) (b := max u v)
      hc.continuous.continuousOn fun x hx => by
        have := (hc.differentiable (by simp) x).hasDerivAt
        rw [h x (Ico_subset_Icc_self hx)] at this
        exact this.hasDerivWithinAt
    rw [h' u ⟨min_le_left _ _, le_max_left _ _⟩, h' v ⟨min_le_right _ _, le_max_right _ _⟩]
  set base : ℝ → ℂ × ℝ := fun t => (c t, L t)
  have hbper : ∀ (t : ℝ) (k : ℤ), base (t + k) = base t := fun t k =>
    Prod.ext (by simpa using hcp.int_mul k t) (by simpa using hLp.int_mul k t)
  set piece : ι → ℝ → ℂ × ℝ := fun i t => ((W i).path t, (W i).profile t)
  -- margins on which the new pieces are the old ones
  have hmargin : ∀ i, ∃ η > 0, η < (W i).hi - (W i).lo ∧ ∀ t,
      t ∈ Icc (W i).lo ((W i).lo + η) ∨ t ∈ Icc ((W i).hi - η) (W i).hi → piece i t = base t := by
    intro i
    obtain ⟨η₀, hη₀, he₀⟩ := (W i).profile_ends
    set η := min (min η₀ (((W i).hi - (W i).lo) / 2))
      (min (min ((W i).fst - (W i).lo) ((W i).mlo - (W i).lo))
        (min ((W i).hi - (W i).snd) ((W i).hi - (W i).mhi)))
    have h1 : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : η ≤ ((W i).hi - (W i).lo) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : η ≤ (W i).fst - (W i).lo :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h4 : η ≤ (W i).mlo - (W i).lo :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h5 : η ≤ (W i).hi - (W i).snd :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h6 : η ≤ (W i).hi - (W i).mhi :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hlh := (W i).lo_lt_hi
    refine ⟨η, ?_, by linarith, fun t ht => ?_⟩
    · refine lt_min (lt_min hη₀ (by linarith)) (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_))
      all_goals linarith [(W i).lo_lt_fst, (W i).lo_lt_mlo, (W i).snd_lt_hi, (W i).mhi_lt_hi]
    · rcases ht with ht | ht
      · exact Prod.ext (((W i).path_left t (by linarith [ht.2])).trans
          ((W i).const_left t ⟨ht.1, by linarith [ht.2]⟩).symm)
            (he₀ t (Or.inl (by linarith [ht.2])))
      · exact Prod.ext (((W i).path_right t (by linarith [ht.1])).trans
          ((W i).const_right t ⟨by linarith [ht.1], ht.2⟩).symm)
          (he₀ t (Or.inr (by linarith [ht.1])))
  choose η hη0 hη1 hη using hmargin
  -- the periodic corrections
  have hpiece : ∀ i, ContDiff ℝ ∞ (piece i) := fun i =>
    (W i).contDiff_path.prodMk (W i).contDiff_profile
  have hbase : ContDiff ℝ ∞ base := hc.prodMk hL
  let g : ι → ℝ → ℂ × ℝ := fun i t => if t ≤ (W i).lo + η i / 2 then 0 else
    if t ≤ (W i).hi - η i / 2 then piece i t - base t else 0
  have hgsm : ∀ i, ContDiff ℝ ∞ (g i) := fun i => by
    refine contDiff_ite_le contDiff_const
      (contDiff_ite_le ((hpiece i).sub hbase) contDiff_const ?_) ?_
    · filter_upwards [Ioo_mem_nhds (show (W i).hi - η i < (W i).hi - η i / 2 by linarith [hη0 i])
        (show (W i).hi - η i / 2 < (W i).hi by linarith [hη0 i])] with t ht
      rw [hη i t (Or.inr (Ioo_subset_Icc_self ht)), sub_self]
    · filter_upwards [Ioo_mem_nhds (show (W i).lo < (W i).lo + η i / 2 by linarith [hη0 i])
        (show (W i).lo + η i / 2 < (W i).lo + η i by linarith [hη0 i])] with t ht
      rw [hη i t (Or.inl (Ioo_subset_Icc_self ht)), sub_self]
      simp
  have hgval : ∀ i, ∀ t ∈ Icc (W i).lo (W i).hi, g i t = piece i t - base t := fun i t ht => by
    simp only [g]
    split_ifs with h₁ h₂
    · rw [hη i t (Or.inl ⟨ht.1, by linarith [hη0 i]⟩), sub_self]
    · rfl
    · rw [hη i t (Or.inr ⟨by linarith [not_le.1 h₂, hη0 i], ht.2⟩), sub_self]
  have hgzero : ∀ i t, t ∉ Ioo ((W i).lo + η i / 2) ((W i).hi - η i / 4) → g i t = 0 := by
    intro i t ht
    simp only [g]
    split_ifs with h₁ h₂
    · rfl
    · exact absurd ⟨not_le.1 h₁, by linarith [hη0 i]⟩ ht
    · rfl
  choose w hw hwper hwin' hwout using fun i => exists_periodic_window (X := ℝ)
    (show (W i).hi < (W i).lo + 1 from (W i).hi_lt) ((hgsm i).comp contDiff_snd)
    (fun _ t ht => hgzero i t fun h =>
      ht ⟨by linarith [h.1, hη0 i], by linarith [h.2, hη0 i]⟩)
  set N : ℝ → ℂ × ℝ := fun t => base t + ∑ i, w i (0, t)
  have hN : ContDiff ℝ ∞ N :=
    hbase.add (ContDiff.sum fun i _ => (hw i).comp (contDiff_const.prodMk contDiff_id))
  have hNper : ∀ (t : ℝ) (k : ℤ), N (t + k) = N t := fun t k => by
    simp only [N, hbper, hwper]
  have hNin : ∀ i, ∀ x ∈ Icc (W i).lo (W i).hi, N x = piece i x := fun i x hx => by
    show base x + ∑ j, w j (0, x) = _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji =>
      hwout j 0 x fun k hk => hji (hwin i j k x hx (Ioo_subset_Icc_self hk)).symm,
      hwin' i 0 x hx]
    simp [hgval i x hx]
  have hNout : ∀ t : ℝ, (∀ i (k : ℤ), t + k ∉ Ioo (W i).lo (W i).hi) → N t = base t :=
    fun t ht => by
    show base t + ∑ j, w j (0, t) = _
    rw [Finset.sum_eq_zero fun i _ => hwout i 0 t (ht i), add_zero]
  have hnear : ∀ t : ℝ, (∀ i (k : ℤ), t + k ∉ Ioo (W i).lo (W i).hi) → N =ᶠ[𝓝 t] base :=
    fun t ht => by
    have hcl : IsClosed (⋃ i, {s : ℝ | ∃ k : ℤ,
        s + k ∈ Icc ((W i).lo + η i / 2) ((W i).hi - η i / 4)}) :=
      isClosed_iUnion_of_finite fun i => isClosed_setOf_exists_int_mem_Icc _ _
    have hmem : t ∉ ⋃ i, {s : ℝ | ∃ k : ℤ,
        s + k ∈ Icc ((W i).lo + η i / 2) ((W i).hi - η i / 4)} := by
      rw [mem_iUnion]
      rintro ⟨i, k, hk⟩
      exact ht i k ⟨by linarith [hk.1, hη0 i], by linarith [hk.2, hη0 i]⟩
    filter_upwards [hcl.isOpen_compl.mem_nhds hmem] with s hs
    show base s + ∑ j, w j (0, s) = _
    rw [Finset.sum_eq_zero fun i _ => ?_, add_zero]
    set a := (W i).lo
    by_cases hk : ∃ k : ℤ, s + k ∈ Ioo (W i).lo (W i).hi
    · obtain ⟨k, hk⟩ := hk
      rw [← hwper i 0 s k, hwin' i 0 _ (Ioo_subset_Icc_self hk)]
      exact hgzero i _ fun h => hs (mem_iUnion.2 ⟨i, k, Ioo_subset_Icc_self h⟩)
    · exact hwout i 0 s fun k hk' => hk ⟨k, hk'⟩
  have hnearin : ∀ i, ∀ x ∈ Ioo (W i).lo (W i).hi, N =ᶠ[𝓝 x] piece i := fun i x hx =>
    eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => hNin i y (Ioo_subset_Icc_self hy)
  -- the push
  obtain ⟨f, hf, hfs, hfb, hfmid, hfout⟩ := exists_pushHeight hδ hL.continuous
    (fun t ht => (hvert t (by simp [ht, hδ.le])).1) hcp hLp W hmid hout
  obtain ⟨h, hiso, hh⟩ := exists_levelPush (y₀ := y₀) he hf hfs hfb
  let φ : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, levelPush y₀ δ (f q.1) q.2)
  -- points of the old curve outside the windows
  have houtside : ∀ t : ℝ, (∀ i (k : ℤ), t + k ∉ Ioo (W i).lo (W i).hi) → |L t - y₀| < δ →
      ∃ u, L u = y₀ ∧ c u = c t ∧ ∀ i (k : ℤ), u + k ∉ Ioo (W i).lo (W i).hi := by
    intro t ht hlt
    have hband : ∀ x, L x ∈ uIcc (L t) y₀ → |L x - y₀| ≤ |L t - y₀| := fun x hx => by
      rw [abs_sub_comm, abs_sub_comm (L t)]
      exact abs_sub_right_of_mem_uIcc hx
    obtain ⟨u, -, huy, -, hmem⟩ := exists_strand hL hLp (t := t) (v := y₀)
      fun x hx => (hvert x ((hband x hx).trans hlt.le)).1
    refine ⟨u, huy, (hconst fun x hx =>
      (hvert x ((hband x (hmem x hx).1).trans hlt.le)).2).symm, fun i k hk => ?_⟩
    -- the strand from `t` would cross an end of the window
    have hend : ∀ x, x ∈ uIcc t u → |L (x + k) - y₀| < δ := fun x hx => by
      rw [show L (x + k) = L x by simpa using hLp.int_mul k x]
      exact (hband x (hmem x hx).1).trans_lt hlt
    rcases le_or_gt (t + k) (W i).lo with h1 | h1
    · have := hend ((W i).lo - k) (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith [hk.1]⟩))
      rw [sub_add_cancel, (W i).abs_lo] at this
      exact lt_irrefl _ this
    · have h2 : (W i).hi ≤ t + k := not_lt.1 fun h2 => ht i k ⟨h1, h2⟩
      have := hend ((W i).hi - k) (mem_uIcc.2 (Or.inr ⟨by linarith [hk.2], by linarith⟩))
      rw [sub_add_cancel, (W i).abs_hi] at this
      exact lt_irrefl _ this
  have hfix : ∀ t : ℝ, (∀ i (k : ℤ), t + k ∉ Ioo (W i).lo (W i).hi) → φ (base t) = base t := by
    intro t ht
    refine Prod.ext rfl ?_
    show levelPush y₀ δ (f (c t)) (L t) = L t
    rcases lt_or_ge |L t - y₀| δ with hlt | hge
    · obtain ⟨u, hu, hcu, hu'⟩ := houtside t ht hlt
      rw [← hcu, hfout u hu hu', levelPush_zero]
    · exact levelPush_of_le hδ hge
  have hdjo : ∀ t : ℝ, (∀ i (k : ℤ), t + k ∉ Ioo (W i).lo (W i).hi) → |L t - y₀| < δ →
      ∀ i, c t ∉ (W i).mid := fun t ht hlt i => by
    obtain ⟨u, hu, hcu, hu'⟩ := houtside t ht hlt
    exact hcu ▸ hout u hu hu' i
  refine ⟨fun t => (N t).1, fun t => (N t).2, hN.fst, hN.snd, fun t => ?_, fun t => ?_,
    fun s t hc' hL' => ?_, fun t => ?_, fun i x hx => ?_, fun t ht => ?_, h, hiso, ?_⟩
  · show (N (t + 1)).1 = _
    rw [show t + 1 = t + ((1 : ℤ) : ℝ) by simp, hNper]
  · show (N (t + 1)).2 = _
    rw [show t + 1 = t + ((1 : ℤ) : ℝ) by simp, hNper]
  · -- injectivity
    have hst : N s = N t := Prod.ext hc' hL'
    by_cases hs : ∃ i, ∃ k : ℤ, s + k ∈ Ioo (W i).lo (W i).hi <;>
      by_cases ht : ∃ i, ∃ k : ℤ, t + k ∈ Ioo (W i).lo (W i).hi
    · obtain ⟨i, k, hk⟩ := hs
      obtain ⟨j, l, hl⟩ := ht
      rw [← hNper s k, ← hNper t l, hNin i _ (Ioo_subset_Icc_self hk),
        hNin j _ (Ioo_subset_Icc_self hl)] at hst
      have hij : i = j := by
        by_contra hne
        have he : (W i).path (s + k) = (W j).path (t + l) := congrArg Prod.fst hst
        exact disjoint_left.1 (hmid hne) ((W i).path_mem_mid (s + k))
          (he.symm ▸ (W j).path_mem_mid (t + l))
      subst hij
      have := (W i).injOn_pair (Ioo_subset_Icc_self hk) (Ioo_subset_Icc_self hl) hst
      exact ⟨k - l, by push_cast; linarith⟩
    · obtain ⟨i, k, hk⟩ := hs
      simp only [not_exists] at ht
      rw [← hNper s k, hNin i _ (Ioo_subset_Icc_self hk), hNout t ht] at hst
      have h1 : |L t - y₀| < δ := by
        rw [show L t = (W i).profile (s + k) from (congrArg Prod.snd hst).symm]
        exact (W i).abs_profile _ hk
      have he : (W i).path (s + k) = c t := congrArg Prod.fst hst
      exact absurd (he ▸ (W i).path_mem_mid (s + k)) (hdjo t ht h1 i)
    · obtain ⟨i, k, hk⟩ := ht
      simp only [not_exists] at hs
      rw [← hNper t k, hNin i _ (Ioo_subset_Icc_self hk), hNout s hs] at hst
      have h1 : |L s - y₀| < δ := by
        rw [show L s = (W i).profile (t + k) from congrArg Prod.snd hst]
        exact (W i).abs_profile _ hk
      have he : c s = (W i).path (t + k) := congrArg Prod.fst hst
      exact absurd (he.symm ▸ (W i).path_mem_mid (t + k)) (hdjo s hs h1 i)
    · simp only [not_exists] at hs ht
      rw [hNout s hs, hNout t ht] at hst
      exact hinj s t (congrArg Prod.fst hst) (congrArg Prod.snd hst)
  · by_cases ht : ∃ i, ∃ k : ℤ, t + k ∈ Ioo (W i).lo (W i).hi
    · obtain ⟨i, k, hk⟩ := ht
      have hev : N =ᶠ[𝓝 t] fun x => piece i (x + k) := by
        filter_upwards [((continuous_add_const (k : ℝ)).tendsto t).eventually (hnearin i _ hk)]
          with x hx
        rw [← hNper x k]
        exact hx
      have e1 : deriv (fun x => (N x).1) t = deriv (W i).path (t + k) :=
        (hev.fun_comp Prod.fst).deriv_eq.trans (deriv_comp_add_const (W i).path k t)
      have e2 : deriv (fun x => (N x).2) t = deriv (W i).profile (t + k) :=
        (hev.fun_comp Prod.snd).deriv_eq.trans (deriv_comp_add_const (W i).profile k t)
      rw [e1, e2]
      exact ((W i).regular _ (Ioo_subset_Icc_self hk)).symm
    · simp only [not_exists] at ht
      have e1 : deriv (fun x => (N x).1) t = deriv c t := ((hnear t ht).fun_comp Prod.fst).deriv_eq
      have e2 : deriv (fun x => (N x).2) t = deriv L t := ((hnear t ht).fun_comp Prod.snd).deriv_eq
      rw [e1, e2]
      exact himm t
  · exact (hnearin i x hx).fun_comp Prod.snd
  · exact (hnear t ht).fun_comp Prod.snd
  · -- the image of the broken curve
    have hcomp : ∀ A : Set (ℂ × ℝ), h '' (e '' A) = e '' (φ '' A) := fun A => by
      simp only [image_image]
      exact image_congr fun q _ => hh q
    rw [hcomp]
    congr 1
    have hleft : ∀ i, φ '' ({c (W i).fst} ×ˢ uIcc (L (W i).lo) y₀) =
        piece i '' Icc (W i).lo (W i).mlo := fun i => by
      have hp : (W i).path (W i).mlo = c (W i).fst := (W i).path_left _ le_rfl
      have hfp : f (c (W i).fst) = (W i).profile (W i).mlo - y₀ :=
        hp ▸ hfmid i _ (left_mem_Icc.2 (W i).mlo_lt_mhi.le)
      have him := image_levelPush_uIcc (hfb (c (W i).fst)) (W i).abs_lo
      rw [hfp, add_sub_cancel, ← (W i).profile_left, ← hfp] at him
      rw [singleton_prod, image_image]
      refine Eq.trans (b := (fun y => (c (W i).fst, y)) ''
        ((W i).profile '' Icc (W i).lo (W i).mlo)) ?_ ?_
      · rw [← him, image_image]
      · rw [image_image]
        exact image_congr fun x hx => Prod.ext ((W i).path_left x hx.2).symm rfl
    have hright : ∀ i, φ '' ({c (W i).snd} ×ˢ uIcc (L (W i).hi) y₀) =
        piece i '' Icc (W i).mhi (W i).hi := fun i => by
      have hp : (W i).path (W i).mhi = c (W i).snd := (W i).path_right _ le_rfl
      have hfp : f (c (W i).snd) = (W i).profile (W i).mhi - y₀ :=
        hp ▸ hfmid i _ (right_mem_Icc.2 (W i).mlo_lt_mhi.le)
      have him := image_levelPush_uIcc (hfb (c (W i).snd)) (W i).abs_hi
      rw [hfp, add_sub_cancel, ← (W i).profile_right, ← hfp] at him
      rw [singleton_prod, image_image]
      refine Eq.trans (b := (fun y => (c (W i).snd, y)) ''
        ((W i).profile '' Icc (W i).mhi (W i).hi)) ?_ ?_
      · rw [← him, image_image]
      · rw [image_image]
        exact image_congr fun x hx => Prod.ext ((W i).path_right x hx.1).symm rfl
    have hmidφ : ∀ i, ∀ x ∈ Icc (W i).mlo (W i).mhi, φ ((W i).path x, y₀) = piece i x :=
      fun i x hx => Prod.ext rfl (by
        show levelPush y₀ δ (f ((W i).path x)) y₀ = _
        rw [levelPush_self, hfmid i x hx, add_sub_cancel])
    have hsubI : ∀ i, ∀ x ∈ Icc (W i).lo (W i).hi, piece i x ∈ range N := fun i x hx =>
      ⟨x, hNin i x hx⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, (⟨t, ht, rfl⟩ | hq), rfl⟩
      · by_cases hin : ∃ i, ∃ k : ℤ, t + k ∈ Ioo (W i).lo (W i).hi
        · obtain ⟨i, k, hk⟩ := hin
          rw [show base t = base (t + k) from (hbper t k).symm]
          rcases le_or_gt (t + k) (W i).fst with hl | hl
          · have hm : φ (base (t + k)) ∈ φ '' ({c (W i).fst} ×ˢ uIcc (L (W i).lo) y₀) :=
              mem_image_of_mem φ ⟨(W i).const_left _ ⟨hk.1.le, hl⟩,
                (W i).image_left ▸ mem_image_of_mem L ⟨hk.1.le, hl⟩⟩
            rw [hleft] at hm
            obtain ⟨x, hx, hxe⟩ := hm
            rw [← hxe]
            exact hsubI i x ⟨hx.1, hx.2.trans ((W i).mlo_lt_mhi.le.trans (W i).mhi_lt_hi.le)⟩
          · have hr : (W i).snd ≤ t + k := not_lt.1 fun h' => ht i k ⟨hl, h'⟩
            have hm : φ (base (t + k)) ∈ φ '' ({c (W i).snd} ×ˢ uIcc (L (W i).hi) y₀) :=
              mem_image_of_mem φ ⟨(W i).const_right _ ⟨hr, hk.2.le⟩,
                (W i).image_right ▸ mem_image_of_mem L ⟨hr, hk.2.le⟩⟩
            rw [hright] at hm
            obtain ⟨x, hx, hxe⟩ := hm
            rw [← hxe]
            exact hsubI i x ⟨(W i).lo_lt_mlo.le.trans ((W i).mlo_lt_mhi.le.trans hx.1), hx.2⟩
        · simp only [not_exists] at hin
          rw [hfix t hin, ← hNout t hin]
          exact mem_range_self t
      · obtain ⟨i, hqi⟩ := mem_iUnion.1 hq
        obtain ⟨⟨x, hx, hxe⟩, hy⟩ := hqi
        rw [show q = ((W i).path x, y₀) from Prod.ext hxe.symm (mem_singleton_iff.1 hy),
          hmidφ i x hx]
        exact hsubI i x ⟨(W i).lo_lt_mlo.le.trans hx.1, hx.2.trans (W i).mhi_lt_hi.le⟩
    · rintro _ ⟨t, rfl⟩
      by_cases hin : ∃ i, ∃ k : ℤ, t + k ∈ Ioo (W i).lo (W i).hi
      · obtain ⟨i, k, hk⟩ := hin
        show N t ∈ _
        rw [← hNper t k, hNin i _ (Ioo_subset_Icc_self hk)]
        have hkeep : ∀ x ∈ Icc (W i).lo (W i).fst ∪ Icc (W i).snd (W i).hi,
            ∀ j (l : ℤ), x + l ∉ Ioo (W j).fst (W j).snd := fun x hx j l hl => by
          have hxI : x ∈ Icc (W i).lo (W i).hi := by
            rcases hx with hx | hx
            · exact ⟨hx.1, hx.2.trans ((W i).fst_lt_snd.le.trans (W i).snd_lt_hi.le)⟩
            · exact ⟨(W i).lo_lt_fst.le.trans ((W i).fst_lt_snd.le.trans hx.1), hx.2⟩
          have hlI : x + l ∈ Icc (W j).lo (W j).hi :=
            ⟨(W j).lo_lt_fst.le.trans hl.1.le, hl.2.le.trans (W j).snd_lt_hi.le⟩
          obtain rfl := hwin i j l x hxI hlI
          have hl0 : l = 0 := by
            have h1 : ((-1 : ℤ) : ℝ) < l := by push_cast; linarith [hxI.2, hlI.1, (W i).hi_lt]
            have h2 : (l : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hxI.1, hlI.2, (W i).hi_lt]
            have := Int.cast_lt.1 h1
            have := Int.cast_lt.1 h2
            omega
          simp only [hl0, Int.cast_zero, add_zero] at hl
          rcases hx with hx | hx
          · linarith [hl.1, hx.2]
          · linarith [hl.2, hx.1]
        rcases le_or_gt (t + k) (W i).mlo with hl | hl
        · have hm := mem_image_of_mem (piece i) (show t + k ∈ Icc (W i).lo
            (W i).mlo from ⟨hk.1.le, hl⟩)
          rw [← hleft] at hm
          obtain ⟨q, ⟨hq1, hq2⟩, hqe⟩ := hm
          rw [← (W i).image_left] at hq2
          obtain ⟨x, hx, hxy⟩ := hq2
          refine ⟨q, Or.inl ⟨x, hkeep x (Or.inl hx), ?_⟩, hqe⟩
          exact Prod.ext (((W i).const_left x hx).trans (mem_singleton_iff.1 hq1).symm) hxy
        rcases le_or_gt (W i).mhi (t + k) with hr | hr
        · have hm := mem_image_of_mem (piece i) (show t + k ∈ Icc (W i).mhi
            (W i).hi from ⟨hr, hk.2.le⟩)
          rw [← hright] at hm
          obtain ⟨q, ⟨hq1, hq2⟩, hqe⟩ := hm
          rw [← (W i).image_right] at hq2
          obtain ⟨x, hx, hxy⟩ := hq2
          refine ⟨q, Or.inl ⟨x, hkeep x (Or.inr hx), ?_⟩, hqe⟩
          exact Prod.ext (((W i).const_right x hx).trans (mem_singleton_iff.1 hq1).symm) hxy
        exact ⟨((W i).path (t + k), y₀), Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨hl.le, hr.le⟩,
          rfl⟩), hmidφ i _ ⟨hl.le, hr.le⟩⟩
      · simp only [not_exists] at hin
        show N t ∈ _
        rw [hNout t hin, ← hfix t hin]
        refine mem_image_of_mem φ (Or.inl ⟨t, fun i k hk => hin i k ?_, rfl⟩)
        exact ⟨(W i).lo_lt_fst.trans hk.1, hk.2.trans (W i).snd_lt_hi⟩

end Canon.ThinPosition

end
