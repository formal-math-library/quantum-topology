import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Absorb
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Cap
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Region
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Separation.Lemmas

/-!
# Cutting a region along a chord

A chord of a region, given with a strip neighbourhood, separates the region, as every map to the
circle lifts. Closing both parts by caps gives two regions, and if they are discs the whole region
lies in one patch.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric Real

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S Ω C A B : Set V}

/-- A patch in which the region is the strip `0 ≤ im z ≤ 1`: a chord with a strip round it. -/
structure IsChordPatch (Ω C : Set V) (σ : SurfacePatch S) : Prop where
  mem_iff : ∀ z, σ z ∈ Ω ↔ z.im ∈ Icc (0 : ℝ) 1
  mem_boundary_iff : ∀ z, σ z ∈ C ↔ z.im = 0 ∨ z.im = 1

/-- The two closed sides of a chord. -/
structure IsSplit (Ω A B : Set V) (σ : SurfacePatch S) : Prop where
  isClosed_left : IsClosed A
  isClosed_right : IsClosed B
  union_eq : A ∪ B = Ω
  inter_subset : A ∩ B ⊆ σ '' {z | z.re = 0}
  mem_left_iff : ∀ z, σ z ∈ A ↔ z.re ≤ 0 ∧ z.im ∈ Icc (0 : ℝ) 1
  mem_right_iff : ∀ z, σ z ∈ B ↔ 0 ≤ z.re ∧ z.im ∈ Icc (0 : ℝ) 1

/-- The part of a side behind the cap. -/
def capSide (σ : SurfacePatch S) (A : Set V) : Set V := A \ σ '' {z | 0 < capFun z}

/-- The edge of the part of a side behind the cap. -/
def capEdge (σ : SurfacePatch S) (C A : Set V) : Set V :=
  ((C ∩ A) \ range σ) ∪ σ '' {z | capFun z = 0}

/-- The reflection of the strip in the middle line. -/
def stripFlip (z : ℂ) : ℂ := -(starRingEnd ℂ) z

@[simp] lemma stripFlip_re (z : ℂ) : (stripFlip z).re = -z.re := by simp [stripFlip]

@[simp] lemma stripFlip_im (z : ℂ) : (stripFlip z).im = z.im := by simp [stripFlip]

lemma stripFlip_stripFlip (z : ℂ) : stripFlip (stripFlip z) = z :=
  Complex.ext (by simp) (by simp)

lemma isPlaneEmbedding_stripFlip : IsPlaneEmbedding stripFlip := by
  have h : ContDiff ℝ ∞ stripFlip := Complex.conjCLE.contDiff.neg
  exact .of_leftInverse h (g := stripFlip) (fun z => h.differentiable (by simp) _)
    stripFlip_stripFlip

variable {σ : SurfacePatch S}

lemma image_comp_stripFlip (T : Set ℂ) :
    σ.comp isPlaneEmbedding_stripFlip '' T = σ '' (stripFlip ⁻¹' T) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨stripFlip z, by rwa [mem_preimage, stripFlip_stripFlip], rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨stripFlip z, hz, by rw [SurfacePatch.comp_apply, stripFlip_stripFlip]⟩

lemma IsChordPatch.flip (hσ : IsChordPatch Ω C σ) :
    IsChordPatch Ω C (σ.comp isPlaneEmbedding_stripFlip) :=
  ⟨fun z => by simpa using hσ.mem_iff (stripFlip z),
    fun z => by simpa using hσ.mem_boundary_iff (stripFlip z)⟩

lemma IsSplit.flip (hs : IsSplit Ω A B σ) : IsSplit Ω B A (σ.comp isPlaneEmbedding_stripFlip) where
  isClosed_left := hs.isClosed_right
  isClosed_right := hs.isClosed_left
  union_eq := union_comm B A ▸ hs.union_eq
  inter_subset := by
    rw [inter_comm, image_comp_stripFlip]
    exact hs.inter_subset.trans (image_mono fun z hz => by simpa using hz)
  mem_left_iff z := by simpa using hs.mem_right_iff (stripFlip z)
  mem_right_iff z := by simpa using hs.mem_left_iff (stripFlip z)

namespace IsRegion

/-- A chord separates a region. -/
theorem exists_split (h : IsRegion S Ω C) (hσ : IsChordPatch Ω C σ) :
    ∃ A B, IsSplit Ω A B σ := by
  classical
  obtain ⟨O, hO, hOσ⟩ := σ.exists_open_image {z | |z.re| < 2}
    (isOpen_lt (by fun_prop) continuous_const)
  set μ : ℝ → ℝ := fun s => max 0 (min 1 ((s + 1) / 2)) with hμ
  set θ : V → Circle := fun x =>
    if x ∈ range σ then Circle.exp (2 * π * μ (σ.inv x).re) else 1 with hθ
  have hθσ : ∀ z, θ (σ z) = Circle.exp (2 * π * μ z.re) := fun z => by
    simp [hθ, σ.inv_apply]
  have hout : ∀ x ∈ Ω, x ∉ σ '' {z | |z.re| < 1} → θ x = 1 := fun x _ hx => by
    by_cases hr : x ∈ range σ
    · obtain ⟨z, rfl⟩ := hr
      rw [hθσ]
      rcases le_abs.1 (not_lt.1 fun hlt : |z.re| < 1 => hx ⟨z, hlt, rfl⟩) with hz | hz
      · simp only [hμ]
        rw [show max 0 (min 1 ((z.re + 1) / 2)) = 1 by
          rw [min_eq_left (by linarith), max_eq_right zero_le_one], mul_one, Circle.exp_two_pi]
      · simp only [hμ]
        rw [show max 0 (min 1 ((z.re + 1) / 2)) = 0 by
          rw [min_eq_right (by linarith), max_eq_left (by linarith)], mul_zero, Circle.exp_zero]
    · exact if_neg hr
  set P₂ : Set V := σ '' {z | z.re ∈ Icc (-2 : ℝ) 2 ∧ z.im ∈ Icc (0 : ℝ) 1} with hP₂
  have hP₂c : IsClosed P₂ := by
    have hc : IsCompact {z : ℂ | z.re ∈ Icc (-2 : ℝ) 2 ∧ z.im ∈ Icc (0 : ℝ) 1} :=
      isCompact_Icc.reProdIm isCompact_Icc
    exact (hc.image σ.continuous).isClosed
  have hθc : ContinuousOn θ Ω := by
    have hcov : Ω = (Ω ∩ Oᶜ) ∪ P₂ := by
      ext x
      constructor
      · intro hx
        by_cases hxO : x ∈ O
        · obtain ⟨z, hz, rfl⟩ := hOσ.symm.subset ⟨h.subset hx, hxO⟩
          exact .inr ⟨z, ⟨abs_le.1 hz.le, (hσ.mem_iff z).1 hx⟩, rfl⟩
        · exact .inl ⟨hx, hxO⟩
      · rintro (hx | ⟨z, hz, rfl⟩)
        exacts [hx.1, (hσ.mem_iff z).2 hz.2]
    have h1 : ContinuousOn θ (Ω ∩ Oᶜ) := continuousOn_const.congr fun x hx => hout x hx.1
      fun ⟨z, hz, he⟩ => hx.2 (hOσ.subset ⟨z, lt_trans (show |z.re| < 1 from hz) one_lt_two, he⟩).2
    have h2 : ContinuousOn θ P₂ := by
      have hsub : P₂ ⊆ range σ := image_subset_range _ _
      have hc : Continuous fun w : ℂ => Circle.exp (2 * π * μ w.re) := by
        simp only [hμ]
        fun_prop
      refine (hc.comp_continuousOn (σ.continuousOn_inv.mono hsub)).congr fun x hx => ?_
      simp only [hθ, if_pos (hsub hx), Function.comp_apply]
    rw [hcov]
    exact h1.union_of_isClosed h2 (h.isCompact.isClosed.inter hO.isClosed_compl) hP₂c
  obtain ⟨g, hg⟩ := h.exists_lift ⟨Ω.domRestrict θ, hθc.domRestrict⟩
  set g' : V → ℝ := fun x => if hx : x ∈ Ω then g ⟨x, hx⟩ else 0 with hg'
  have hgc : ContinuousOn g' Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr fun x => by simp [hg']
  have hge : ∀ x ∈ Ω, Circle.exp (g' x) = θ x := fun x hx => by
    simp only [hg', dif_pos hx]
    exact hg ⟨x, hx⟩
  set band : Set ℂ := {z | z.im ∈ Icc (0 : ℝ) 1}
  have hband : IsPreconnected band :=
    ((convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le 1)).isPreconnected
  set k : ℂ → ℝ := fun z => (g' (σ z) - 2 * π * μ z.re) / (2 * π) with hk
  have hkc : ContinuousOn k band :=
    ((hgc.comp σ.continuous.continuousOn fun z hz => (hσ.mem_iff z).2 hz).sub
      (by fun_prop : Continuous fun z : ℂ => 2 * π * μ z.re).continuousOn).div_const _
  have hkZ : MapsTo k band (range fun n : ℤ => (n : ℝ)) := fun z hz => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hge _ ((hσ.mem_iff z).2 hz)).trans (hθσ z))
    refine ⟨n, ?_⟩
    simp only [hk, hn]
    field_simp
    ring
  have hdisc : IsTotallyDisconnected (range fun n : ℤ => (n : ℝ)) :=
    Set.Countable.isTotallyDisconnected (Set.countable_range _)
  obtain ⟨c, hc⟩ : ∃ c, ∀ z ∈ band, k z = c :=
    ⟨k 0, fun z hz => hdisc (k '' band) hkZ.image_subset (hband.image k hkc)
      (mem_image_of_mem k hz) (mem_image_of_mem k (by simp [band]))⟩
  have hval : ∀ z ∈ band, g' (σ z) = 2 * π * c + 2 * π * μ z.re := fun z hz => by
    have := hc z hz
    simp only [hk] at this
    field_simp at this
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = c := by
    have h0 : (0 : ℂ) ∈ band := by simp [band]
    rw [← hc 0 h0]
    exact hkZ h0
  refine ⟨Ω ∩ g' ⁻¹' Iic (2 * π * c + π), Ω ∩ g' ⁻¹' Ici (2 * π * c + π),
    hgc.preimage_isClosed_of_isClosed h.isCompact.isClosed isClosed_Iic,
    hgc.preimage_isClosed_of_isClosed h.isCompact.isClosed isClosed_Ici,
    by rw [← inter_union_distrib_left, ← preimage_union, Iic_union_Ici, preimage_univ,
      inter_univ], ?_, fun z => ?_, fun z => ?_⟩
  · rintro x ⟨⟨hx, h1⟩, -, h2⟩
    have hgx : g' x = 2 * π * n + π := hn ▸ le_antisymm h1 h2
    have hθx : θ x ≠ 1 := fun h1' => by
      rw [← hge x hx, hgx, Circle.exp_eq_one] at h1'
      obtain ⟨m, hm⟩ := h1'
      have h2 : ((2 * n + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
        push_cast
        nlinarith [pi_pos]
      exact absurd (Int.cast_injective h2) (by omega)
    obtain ⟨z, -, rfl⟩ := by_contra fun hne => hθx (hout x hx hne)
    have hz := hval z ((hσ.mem_iff z).1 hx)
    refine ⟨z, ?_, rfl⟩
    rw [hgx, hn] at hz
    have hμz : μ z.re = 1 / 2 := by nlinarith [pi_pos]
    simp only [hμ] at hμz
    rcases le_total ((z.re + 1) / 2) 1 with h3 | h3
    · rcases le_total 0 ((z.re + 1) / 2) with h4 | h4
      · rw [min_eq_right h3, max_eq_right h4] at hμz
        show z.re = 0
        linarith
      · rw [min_eq_right h3, max_eq_left h4] at hμz
        norm_num at hμz
    · rw [min_eq_left h3, max_eq_right zero_le_one] at hμz
      norm_num at hμz
  all_goals
    simp only [mem_inter_iff, hσ.mem_iff, mem_preimage, mem_Iic, mem_Ici]
    refine and_comm.trans (and_congr_left fun hz => ?_)
    rw [hval z hz]
    simp only [hμ]
    constructor <;> intro hle
  · by_contra hpos
    have : 1 / 2 < max 0 (min 1 ((z.re + 1) / 2)) :=
      lt_max_of_lt_right (lt_min (by norm_num) (by linarith [not_le.1 hpos]))
    nlinarith [pi_pos]
  · have : max 0 (min 1 ((z.re + 1) / 2)) ≤ 1 / 2 :=
      max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
    nlinarith [pi_pos]
  · by_contra hpos
    have : max 0 (min 1 ((z.re + 1) / 2)) < 1 / 2 :=
      max_lt (by norm_num) (min_lt_of_right_lt (by linarith [not_le.1 hpos]))
    nlinarith [pi_pos]
  · have : 1 / 2 ≤ max 0 (min 1 ((z.re + 1) / 2)) :=
      le_max_of_le_right (le_min (by norm_num) (by linarith))
    nlinarith [pi_pos]

end IsRegion

namespace IsSplit

variable (hs : IsSplit Ω A B σ)
include hs

lemma left_subset : A ⊆ Ω := hs.union_eq ▸ subset_union_left

lemma mem_capSide_iff {z : ℂ} : σ z ∈ capSide σ A ↔ capFun z ≤ 0 := by
  rw [capSide, Set.mem_sdiff, σ.injective.mem_set_image, hs.mem_left_iff, mem_ofPred_eq, not_lt,
    and_iff_right_iff_imp]
  exact fun hle => ⟨by linarith [(mem_of_capFun_nonpos hle).2, capTip_mem.2],
    (mem_of_capFun_nonpos hle).1⟩

omit hs in
lemma mem_capEdge_iff {z : ℂ} : σ z ∈ capEdge σ C A ↔ capFun z = 0 := by
  simp [capEdge, σ.injective.mem_set_image]

lemma isCompact_capSide (h : IsRegion S Ω C) : IsCompact (capSide σ A) := by
  obtain ⟨O, hO, hOσ⟩ := σ.exists_open_image {z | 0 < capFun z}
    (isOpen_lt continuous_const contDiff_capFun.continuous)
  have : capSide σ A = A ∩ Oᶜ := by
    ext x
    refine and_congr_right fun hx => not_congr ⟨fun hx' => (hOσ.subset hx').2, fun hxO => ?_⟩
    exact hOσ.symm.subset ⟨h.subset (hs.left_subset hx), hxO⟩
  rw [this]
  exact h.isCompact.of_isClosed_subset (hs.isClosed_left.inter hO.isClosed_compl)
    (inter_subset_left.trans hs.left_subset)

lemma capEdge_subset : capEdge σ C A ⊆ capSide σ A := by
  rintro x (⟨hx, hr⟩ | ⟨z, hz, rfl⟩)
  · exact ⟨hx.2, fun ⟨w, _, hw⟩ => hr ⟨w, hw⟩⟩
  · exact hs.mem_capSide_iff.2 (le_of_eq hz)

/-- Away from the strip the capped side is the region itself. -/
lemma eventually_capSide_iff (hσ : IsChordPatch Ω C σ) (h : IsRegion S Ω C) {x : V}
    (hxA : x ∈ A) (hxr : x ∉ range σ) :
    ∀ᶠ y in 𝓝[S] x, (y ∈ capSide σ A ↔ y ∈ Ω) ∧ (y ∈ capEdge σ C A ↔ y ∈ C) := by
  set K₃ : Set V := σ '' {z | z.re ∈ Icc (-2 : ℝ) 0 ∧ z.im ∈ Icc (0 : ℝ) 1}
  have hK₃ : IsClosed K₃ := by
    have hc : IsCompact {z : ℂ | z.re ∈ Icc (-2 : ℝ) 0 ∧ z.im ∈ Icc (0 : ℝ) 1} :=
      isCompact_Icc.reProdIm isCompact_Icc
    exact (hc.image σ.continuous).isClosed
  have hx : x ∈ (B ∪ K₃)ᶜ := fun hx => hx.elim
    (fun hB => hxr (image_subset_range _ _ (hs.inter_subset ⟨hxA, hB⟩)))
    fun hK => hxr (image_subset_range _ _ hK)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((hs.isClosed_right.union hK₃).isOpen_compl.mem_nhds hx)] with y hy
  rw [mem_compl_iff, mem_union, not_or] at hy
  have hA : y ∈ Ω → y ∈ A := fun hyΩ => (hs.union_eq.symm.subset hyΩ).resolve_right hy.1
  have hfar : ∀ z, σ z = y → y ∈ A → z.re ≤ -2 ∧ z.im ∈ Icc (0 : ℝ) 1 := by
    rintro z rfl hyA
    obtain ⟨h0, hu⟩ := (hs.mem_left_iff z).1 hyA
    exact ⟨le_of_not_gt fun hlt => hy.2 ⟨z, ⟨⟨hlt.le, h0⟩, hu⟩, rfl⟩, hu⟩
  have hside : y ∈ capSide σ A ↔ y ∈ Ω := by
    refine ⟨fun hyc => hs.left_subset hyc.1, fun hyΩ => ⟨hA hyΩ, ?_⟩⟩
    rintro ⟨z, hz, rfl⟩
    obtain ⟨hre, hu⟩ := hfar z rfl (hA hyΩ)
    exact (capFun_nonpos_of_le hre hu).not_gt hz
  refine ⟨hside, ⟨fun hyE => ?_, fun hyC => ?_⟩⟩
  · rcases hyE with hyE | ⟨z, hz, rfl⟩
    · exact hyE.1.1
    · have hzA := (hs.mem_capSide_iff.2 (le_of_eq (a := capFun z) hz)).1
      exact (hσ.mem_boundary_iff z).2 ((capFun_eq_zero_iff_of_le (hfar z rfl hzA).1).1 hz)
  · by_cases hr : y ∈ range σ
    · obtain ⟨z, rfl⟩ := hr
      obtain ⟨hre, -⟩ := hfar z rfl (hA (h.boundary_subset hyC))
      exact .inr ⟨z, (capFun_eq_zero_iff_of_le hre).2 ((hσ.mem_boundary_iff z).1 hyC), rfl⟩
    · exact .inl ⟨⟨hyC, hA (h.boundary_subset hyC)⟩, hr⟩

/-- The capped side of a chord is a region. -/
theorem isRegion_capSide (hσ : IsChordPatch Ω C σ) (h : IsRegion S Ω C) :
    IsRegion S (capSide σ A) (capEdge σ C A) := by
  classical
  set tip : V := σ ⟨capTip, 1 / 2⟩ with htip
  set R : V → V := fun x => if x ∈ A then σ.moveMap capRetract x else tip with hR
  have hRσ : ∀ z, σ z ∈ A → R (σ z) = σ (capRetract z) := fun z hz => by
    rw [hR]
    simp only [if_pos hz]
    exact σ.moveMap_apply _ z
  have hRB : ∀ x ∈ B, R x = tip := fun x hx => by
    by_cases hA : x ∈ A
    · obtain ⟨z, hz, rfl⟩ := hs.inter_subset ⟨hA, hx⟩
      rw [hRσ z hA,
        capRetract_of_capTip_le (by rw [show z.re = 0 from hz]; linarith [capTip_mem.2])]
    · exact if_neg hA
  have hRid : ∀ x ∈ capSide σ A, R x = x := fun x hx => by
    by_cases hr : x ∈ range σ
    · obtain ⟨z, rfl⟩ := hr
      rw [hRσ z hx.1, capRetract_eq_self (hs.mem_capSide_iff.1 hx)]
    · rw [hR]
      simp only [if_pos hx.1]
      exact σ.moveMap_of_notMem _ hr
  have hRoff : ∀ x ∈ A, x ∉ σ '' {z | -3 < z.re} → R x = x := fun x hx hn => by
    refine hRid x ⟨hx, ?_⟩
    rintro ⟨z, hz, rfl⟩
    have hre : z.re ≤ -3 := le_of_not_gt fun hlt => hn ⟨z, hlt, rfl⟩
    exact (capFun_nonpos_of_le (by linarith) ((hs.mem_left_iff z).1 hx).2).not_gt hz
  have hRside : ∀ x ∈ Ω, R x ∈ capSide σ A := fun x hx => by
    by_cases hA : x ∈ A
    · by_cases hr : x ∈ range σ
      · obtain ⟨z, rfl⟩ := hr
        rw [hRσ z hA]
        exact hs.mem_capSide_iff.2 (capFun_capRetract z)
      · rw [hRoff x hA fun hm => hr (image_subset_range _ _ hm)]
        exact ⟨hA, fun hm => hr (image_subset_range _ _ hm)⟩
    · rw [hR]
      simp only [if_neg hA]
      exact hs.mem_capSide_iff.2 capFun_tip.le
  have hRc : ContinuousOn R Ω := by
    obtain ⟨O, hO, hOσ⟩ := σ.exists_open_image {z | -3 < z.re}
      (isOpen_lt continuous_const Complex.continuous_re)
    set P : Set V := σ '' {z | z.re ∈ Icc (-3 : ℝ) 0 ∧ z.im ∈ Icc (0 : ℝ) 1}
    have hP : IsClosed P := by
      have hc : IsCompact {z : ℂ | z.re ∈ Icc (-3 : ℝ) 0 ∧ z.im ∈ Icc (0 : ℝ) 1} :=
        isCompact_Icc.reProdIm isCompact_Icc
      exact (hc.image σ.continuous).isClosed
    have hcov : Ω = ((A ∩ Oᶜ) ∪ P) ∪ B := by
      refine hs.union_eq.symm.trans ?_
      ext x
      constructor
      · rintro (hx | hx)
        · by_cases hxO : x ∈ O
          · obtain ⟨z, hz, rfl⟩ := hOσ.symm.subset ⟨h.subset (hs.left_subset hx), hxO⟩
            obtain ⟨h0, hu⟩ := (hs.mem_left_iff z).1 hx
            exact .inl (.inr ⟨z, ⟨⟨le_of_lt (show -3 < z.re from hz), h0⟩, hu⟩, rfl⟩)
          · exact .inl (.inl ⟨hx, hxO⟩)
        · exact .inr hx
      · rintro ((hx | ⟨z, ⟨⟨-, h0⟩, hu⟩, rfl⟩) | hx)
        exacts [.inl hx.1, .inl ((hs.mem_left_iff z).2 ⟨h0, hu⟩), .inr hx]
    have h1 : ContinuousOn R (A ∩ Oᶜ) := continuousOn_id.congr fun x hx =>
      hRoff x hx.1 fun hm => hx.2 (hOσ.subset hm).2
    have h2 : ContinuousOn R P := by
      refine ((σ.continuous.comp continuous_capRetract).comp_continuousOn
        (σ.continuousOn_inv.mono (image_subset_range _ _))).congr fun x hx => ?_
      obtain ⟨z, ⟨⟨-, h0⟩, hu⟩, rfl⟩ := hx
      rw [hRσ z ((hs.mem_left_iff z).2 ⟨h0, hu⟩), Function.comp_apply, Function.comp_apply,
        σ.inv_apply]
    rw [hcov]
    exact (h1.union_of_isClosed h2 (hs.isClosed_left.inter hO.isClosed_compl) hP).union_of_isClosed
      (continuousOn_const.congr hRB) ((hs.isClosed_left.inter hO.isClosed_compl).union hP)
      hs.isClosed_right
  have him : R '' Ω = capSide σ A := Subset.antisymm (image_subset_iff.2 hRside)
    fun x hx => ⟨x, hs.left_subset hx.1, hRid x hx⟩
  have himC : R '' C = capEdge σ C A := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hA : x ∈ A
      · by_cases hr : x ∈ range σ
        · obtain ⟨z, rfl⟩ := hr
          rw [hRσ z hA]
          exact .inr ⟨_, capFun_capRetract_eq_zero ((hσ.mem_boundary_iff z).1 hx), rfl⟩
        · rw [hRoff x hA fun hm => hr (image_subset_range _ _ hm)]
          exact .inl ⟨⟨hx, hA⟩, hr⟩
      · rw [hR]
        simp only [if_neg hA]
        exact .inr ⟨_, capFun_tip, rfl⟩
    · rintro x (⟨hx, hr⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨x, hx.1, hRoff x hx.2 fun hm => hr (image_subset_range _ _ hm)⟩
      · obtain ⟨w, hu, hre, hw⟩ := exists_capRetract_eq hz
        have hwA : σ w ∈ A := (hs.mem_left_iff w).2
          ⟨by linarith [(mem_of_capFun_nonpos (le_of_eq (a := capFun z) hz)).2, capTip_mem.2],
            by rcases hu with hu | hu <;> rw [hu] <;> simp⟩
        exact ⟨σ w, (hσ.mem_boundary_iff w).2 hu, by rw [hRσ w hwA, hw]⟩
  refine
    { isCompact := hs.isCompact_capSide h
      subset := fun x hx => h.subset (hs.left_subset hx.1)
      isConnected := him ▸ h.isConnected.image R hRc
      isConnected_boundary := himC ▸ h.isConnected_boundary.image R (hRc.mono h.boundary_subset)
      boundary_subset := hs.capEdge_subset
      exists_lift := fun f => ?_
      mem_nhdsWithin := fun x hx hxC => ?_
      exists_patch := fun x hx => ?_ }
  · obtain ⟨g, hg⟩ := h.exists_lift (f.comp ⟨fun x => ⟨R x, hRside x x.2⟩,
      hRc.domRestrict.subtype_mk _⟩)
    refine ⟨g.comp ⟨fun x => ⟨(x : V), hs.left_subset x.2.1⟩,
      continuous_subtype_val.subtype_mk _⟩, fun x => (hg _).trans ?_⟩
    exact congrArg f (Subtype.ext (hRid x x.2))
  · by_cases hr : x ∈ range σ
    · obtain ⟨z, rfl⟩ := hr
      have hz : capFun z < 0 := lt_of_le_of_ne (hs.mem_capSide_iff.1 hx)
        fun he => hxC (mem_capEdge_iff.2 he)
      obtain ⟨O, hO, hOσ⟩ := σ.exists_open_image {w | capFun w < 0}
        (isOpen_lt contDiff_capFun.continuous continuous_const)
      refine _root_.mem_nhdsWithin.2 ⟨O, hO, (hOσ.subset ⟨z, hz, rfl⟩).2, fun y hy => ?_⟩
      obtain ⟨w, hw, rfl⟩ := hOσ.symm.subset ⟨hy.2, hy.1⟩
      exact hs.mem_capSide_iff.2 (le_of_lt hw)
    · have hev := hs.eventually_capSide_iff hσ h hx.1 hr
      have hC' : x ∉ C := fun hC => hxC (.inl ⟨⟨hC, hx.1⟩, hr⟩)
      filter_upwards [hev, h.mem_nhdsWithin x (hs.left_subset hx.1) hC'] with y hy hyΩ
      exact hy.1.2 hyΩ
  · rcases hx with ⟨hxCA, hr⟩ | ⟨z₀, hz₀, rfl⟩
    · obtain ⟨φ, hφ0, hφ⟩ := h.exists_patch x hxCA.1
      obtain ⟨ε, -, χ, hχ, hχ0, -, hχN, hχc⟩ :=
        φ.exists_shrink (hφ0 ▸ hs.eventually_capSide_iff hσ h hxCA.2 hr)
      refine ⟨φ.comp hχ, by simp [hχ0, hφ0], fun z => ?_⟩
      obtain ⟨h1, h2⟩ := hχN (mem_image_of_mem φ (mem_range_self z))
      obtain ⟨c, hc, hcz⟩ := hχc z
      rw [SurfacePatch.comp_apply, h1, h2, (hφ _).1, (hφ _).2, hcz, Complex.smul_im, smul_eq_mul,
        mul_nonneg_iff_of_pos_left hc, mul_eq_zero, or_iff_right hc.ne']
      exact ⟨Iff.rfl, Iff.rfl⟩
    · obtain ⟨χ, hχ, hχ0, hχc⟩ := exists_straighten (f := fun z => -capFun z)
        (z₀ := z₀) contDiff_capFun.neg (by simp [show capFun z₀ = 0 from hz₀]) (by
          rw [show (fun z => -capFun z) = -capFun from rfl, fderiv_neg]
          exact neg_ne_zero.2 (fderiv_capFun_ne_zero hz₀))
      refine ⟨σ.comp hχ, by simp [hχ0], fun z => ?_⟩
      obtain ⟨c, hc, hcz⟩ := hχc z
      rw [SurfacePatch.comp_apply, hs.mem_capSide_iff, mem_capEdge_iff,
        ← neg_nonneg (a := capFun _),
        ← neg_eq_zero (a := capFun _), hcz, mul_nonneg_iff_of_pos_left hc, mul_eq_zero,
        or_iff_right hc.ne']
      exact ⟨Iff.rfl, Iff.rfl⟩

omit hs in
/-- The edge of a capped side meets a set that crosses the strip on the middle line only where the
old edge met it, off the strip. -/
lemma capEdge_inter_subset {Γ : Set V} (hΓ : ∀ z, σ z ∈ Γ ↔ z.re = 0) :
    capEdge σ C A ∩ Γ ⊆ (C ∩ Γ) \ range σ := by
  rintro x ⟨hx | ⟨z, hz, rfl⟩, hΓx⟩
  · exact ⟨⟨hx.1.1, hΓx⟩, hx.2⟩
  · linarith [(hΓ z).1 hΓx, capTip_mem.2, (mem_of_capFun_nonpos (le_of_eq (a := capFun z) hz)).2]

/-- If both capped sides are discs, the region lies in one patch. -/
theorem exists_patch_of_discs [FiniteDimensional ℝ V] (hS : IsSmoothSurface S)
    (h : IsRegion S Ω C) {C₁ C₂ : Set V}
    (hC₁ : C₁ = capEdge σ C A) (h₁ : IsClosedDisc S (capSide σ A) C₁)
    (h₂ : IsClosedDisc S (capSide (σ.comp isPlaneEmbedding_stripFlip) B) C₂) :
    ∃ θ : SurfacePatch S, Ω ⊆ range θ := by
  subst hC₁
  obtain ⟨φa, hΩa, hCa⟩ := h₁
  obtain ⟨φb, hΩb, -⟩ := h₂
  set τ := σ.comp isPlaneEmbedding_stripFlip with hτ
  set Ω₂ := capSide τ B with hΩ₂
  have hΩ₂mem : ∀ w, σ w ∈ Ω₂ ↔ capFun (stripFlip w) ≤ 0 := fun w => by
    rw [← hs.flip.mem_capSide_iff, SurfacePatch.comp_apply, stripFlip_stripFlip]
  have hK₂ : Ω₂ ⊆ range φb := hΩb ▸ image_subset_range _ _
  set K' : Set ℂ := {z | z.re ∈ Icc (-2 : ℝ) 2 ∧ z.im ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ capFun z} with hK'
  have hRc : IsCompact {z : ℂ | z.re ∈ Icc (-2 : ℝ) 2 ∧ z.im ∈ Icc (0 : ℝ) 1} :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hRW : {z : ℂ | z.re ∈ Icc (-2 : ℝ) 2 ∧ z.im ∈ Icc (0 : ℝ) 1} ⊆ ball 0 4 := fun z hz => by
    rw [mem_ball_zero_iff]
    have := Complex.norm_le_abs_re_add_abs_im z
    have := abs_le.2 hz.1
    have : |z.im| ≤ 1 := abs_le.2 ⟨by linarith [hz.2.1], hz.2.2⟩
    linarith
  -- the middle of the strip is absorbed by the right hand disc
  obtain ⟨θ₁, hθ₁⟩ := SurfacePatch.exists_absorb hS φb σ hK₂ (W := ball 0 4) (K' := K')
    isOpen_ball isBounded_ball (fun z hz => hRW ⟨hz.1, hz.2.1⟩) hRc hRW
    (fun w _ hw t ht _ => hK₂ ((hΩ₂mem _).2 (le_trans (by
      simp only [capFun, stripFlip_re, stripFlip_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, add_zero]
      linarith [capProfile_mono (show -(w.re + t) ≤ -w.re by linarith)])
      ((hΩ₂mem w).1 hw))))
    (fun w hw t ht _ hout τ' hτ' => by
      have hlt : w.re + t < 2 := lt_of_not_ge fun hge => hout (hK₂ ((hΩ₂mem _).2
        (capFun_nonpos_of_le (by simpa using hge) (by simpa using hw.2.1))))
      exact ⟨by simp only [Complex.add_re, Complex.ofReal_re]; exact
        ⟨by linarith [hw.1.1, hτ'.1], by linarith [hτ'.2]⟩, by simpa using hw.2.1⟩)
  set J : Set V := σ '' {z | capFun z = 0 ∧ -2 ≤ z.re} with hJ
  have hJa : J ⊆ capEdge σ C A := fun x ⟨z, hz, hzx⟩ => .inr ⟨z, hz.1, hzx⟩
  set Kall := Ω₂ ∪ σ '' K' with hKall
  have hKc : IsClosed Kall := ((hs.flip.isCompact_capSide h).union
    ((hRc.of_isClosed_subset (((isClosed_Icc.preimage Complex.continuous_re).inter
      ((isClosed_Icc.preimage Complex.continuous_im).inter
        (isClosed_le continuous_const contDiff_capFun.continuous)))) fun z hz => ⟨hz.1,
          hz.2.1⟩).image
      σ.continuous)).isClosed
  have hmeet : ∀ x ∈ Kall, x ∈ capSide σ A → x ∈ J := by
    rintro x (hx | ⟨z, hz, rfl⟩) hxA
    · obtain ⟨z, hz, rfl⟩ := hs.inter_subset ⟨hxA.1, hx.1⟩
      linarith [(mem_of_capFun_nonpos (hs.mem_capSide_iff.1 hxA)).2, capTip_mem.2,
        show z.re = 0 from hz]
    · exact ⟨z, ⟨le_antisymm (hs.mem_capSide_iff.1 hxA) hz.2.2, hz.1.1⟩, rfl⟩
  have hJK : J ⊆ σ '' K' := fun x ⟨z, hz, hzx⟩ => by
    obtain ⟨hu, hre⟩ := mem_of_capFun_nonpos (le_of_eq hz.1)
    exact ⟨z, ⟨⟨hz.2, by linarith [capTip_mem.2]⟩, hu, hz.1.ge⟩, hzx⟩
  -- the part of the cap in the middle of the strip is an arc
  have hJim : J = σ '' (capRetract '' ((fun s : ℝ => (s : ℂ)) '' Icc (-2) 0 ∪
      (fun s : ℝ => (s : ℂ) + Complex.I) '' Icc (-2) 0)) := by
    rw [hJ]
    congr 1
    ext z
    constructor
    · rintro ⟨hz, hre⟩
      obtain ⟨w, hu, hwre, hw⟩ := exists_capRetract_eq hz
      have h0 : z.re ≤ 0 := by linarith [(mem_of_capFun_nonpos hz.le).2, capTip_mem.2]
      refine ⟨w, ?_, hw⟩
      rcases hu with hu | hu
      · exact .inl ⟨z.re, ⟨hre, h0⟩, Complex.ext (by simp [hwre]) (by simp [hu])⟩
      · exact .inr ⟨z.re, ⟨hre, h0⟩, Complex.ext (by simp [hwre]) (by simp [hu])⟩
    · rintro ⟨_, ⟨s, hs', rfl⟩ | ⟨s, hs', rfl⟩, rfl⟩ <;>
        refine ⟨capFun_capRetract_eq_zero (by simp), ?_⟩ <;>
        exact le_min (by simpa using hs'.1) capTip_mem.1.le
  have hJconn : IsConnected J := by
    have hc0 : IsConnected (capRetract '' ((fun s : ℝ => (s : ℂ)) '' Icc (-2) 0)) :=
      ((isConnected_Icc (by norm_num)).image _ Complex.continuous_ofReal.continuousOn).image _
        continuous_capRetract.continuousOn
    have hc1 : IsConnected (capRetract '' ((fun s : ℝ => (s : ℂ) + Complex.I) '' Icc (-2) 0)) :=
      ((isConnected_Icc (by norm_num)).image _ (by fun_prop : Continuous _).continuousOn).image _
        continuous_capRetract.continuousOn
    rw [hJim, image_union capRetract]
    refine (IsConnected.union ?_ hc0 hc1).image _ σ.continuous.continuousOn
    exact ⟨⟨capTip, 1 / 2⟩, ⟨_, ⟨0, by simp, rfl⟩, capRetract_of_capTip_le
      (by simpa using capTip_mem.2.le.trans (by norm_num))⟩, _, ⟨0, by simp, rfl⟩,
      capRetract_of_capTip_le (by simpa using capTip_mem.2.le.trans (by norm_num))⟩
  have hJc : IsCompact J := by
    rw [hJim]
    exact (((isCompact_Icc.image Complex.continuous_ofReal).union
      (isCompact_Icc.image (by fun_prop))).image continuous_capRetract).image σ.continuous
  have hJr : J ⊆ range φa := fun x hx => image_subset_range _ _ (hCa.subset (hJa hx))
  have hne : σ ⟨-5 / 2, 0⟩ ∈ capEdge σ C A :=
    .inr ⟨_, (capFun_eq_zero_iff_of_le (z := ⟨-5 / 2, 0⟩) (by norm_num)).2 (.inl rfl), rfl⟩
  obtain ⟨θ, hθ⟩ := SurfacePatch.exists_absorb_disc hS θ₁ φa hθ₁ hKc (J := φa.inv '' J)
    (hJconn.image _ (φa.continuousOn_inv.mono hJr)).isPreconnected
    (hJc.image_of_continuousOn (φa.continuousOn_inv.mono hJr))
    (hJconn.nonempty.image _)
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hCa.subset (hJa hx)
      rwa [φa.inv_apply])
    (fun hall => by
      obtain ⟨w, hw, hwe⟩ := hCa.subset hne
      obtain ⟨x, hx, hxw⟩ := hall hw
      obtain ⟨z, hz, hzx⟩ := hx
      rw [← hxw, φa.apply_inv (hJr ⟨z, hz, hzx⟩), ← hzx] at hwe
      have := σ.injective hwe
      norm_num [this] at hz)
    (fun w hw hwK => ⟨φa w, hmeet _ hwK (hΩa.symm.subset ⟨w, by simpa using hw, rfl⟩),
      φa.inv_apply w⟩)
    (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [φa.apply_inv (hJr hx)]
      exact hθ₁ (.inr (hJK hx)))
  refine ⟨θ, fun x hx => hθ ?_⟩
  rcases hs.union_eq.symm.subset hx with hA | hB
  · by_cases hr : x ∈ σ '' {z | 0 < capFun z}
    · obtain ⟨z, hz, rfl⟩ := hr
      obtain ⟨h0, hu⟩ := (hs.mem_left_iff z).1 hA
      refine .inl (.inr ⟨z, ⟨⟨le_of_not_gt fun hlt => ?_, by linarith⟩, hu, le_of_lt hz⟩, rfl⟩)
      exact (capFun_nonpos_of_le hlt.le hu).not_gt hz
    · exact .inr (hΩa ▸ ⟨hA, hr⟩)
  · by_cases hr : x ∈ σ '' K'
    · exact .inl (.inr hr)
    · refine .inl (.inl ⟨hB, ?_⟩)
      rintro ⟨z, hz, rfl⟩
      rw [SurfacePatch.comp_apply] at hr hB
      obtain ⟨h0, hu⟩ := (hs.mem_right_iff _).1 hB
      simp only [stripFlip_re, stripFlip_im] at h0 hu
      refine hr ⟨_, ⟨?_, by simpa using hu, ?_⟩, rfl⟩
      · rw [stripFlip_re]
        refine ⟨by linarith, le_of_not_gt fun hlt => ?_⟩
        exact (capFun_nonpos_of_le (by linarith) hu).not_gt hz
      · by_contra hneg
        have := (mem_of_capFun_nonpos (not_le.1 hneg).le).2
        rw [stripFlip_re] at this
        linarith [capTip_mem.2]

end IsSplit

end Canon
