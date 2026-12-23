/-
A regular cut model of a manifold along an adapted surface.
-/
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.ModelEnds
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.RegularModel
import Canon.Lemmas.Sutured.Profile

/-!
# The cut model

The barrier at the compact part of the surface crossed by pieces that are not near the ends,
squashed into an interval, is a height on the complement of the surface that increases along the
field and is near the extreme values at the frontier of the part away from the ends.  With the
function on the pieces it gives a regular cut model.

## Main definitions and results

* `Sutured.squash`: the line squashed into an interval.
* `Sutured.BalancedDiagram.IsEndFunction.exists_regularCutModel`: the model.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured

/-- The line squashed into `(-1, 1)`, at the scale `C`. -/
def squash (C g : ℝ) : ℝ := g / Real.sqrt (C ^ 2 + g ^ 2)

theorem hasDerivAt_squash {C : ℝ} (hC : 0 < C) (g : ℝ) :
    HasDerivAt (squash C) (C ^ 2 / ((C ^ 2 + g ^ 2) * Real.sqrt (C ^ 2 + g ^ 2))) g := by
  have hp : 0 < C ^ 2 + g ^ 2 := by positivity
  refine ((hasDerivAt_id g).fun_div (((hasDerivAt_pow 2 g).const_add (C ^ 2)).sqrt hp.ne')
    (Real.sqrt_pos.2 hp).ne').congr_deriv ?_
  simp only [id]
  field_simp
  rw [Real.sq_sqrt hp.le]
  push_cast
  ring

theorem contDiff_squash {C : ℝ} (hC : 0 < C) : ContDiff ℝ ∞ (squash C) :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun g => by positivity)
    fun g => by positivity

theorem deriv_squash_pos {C : ℝ} (hC : 0 < C) (g : ℝ) : 0 < deriv (squash C) g := by
  rw [(hasDerivAt_squash hC g).deriv]
  positivity

theorem strictMono_squash {C : ℝ} (hC : 0 < C) : StrictMono (squash C) :=
  strictMono_of_deriv_pos (deriv_squash_pos hC)

theorem squash_zero (C : ℝ) : squash C 0 = 0 := by simp [squash]

theorem squash_neg (C g : ℝ) : squash C (-g) = -squash C g := by simp [squash, neg_div]

theorem squash_lt_quarter {C g : ℝ} (hC : 0 < C) (hg : g ≤ C / 5) : squash C g < 1 / 4 := by
  refine ((strictMono_squash hC).monotone hg).trans_lt ?_
  have hs : C ≤ Real.sqrt (C ^ 2 + (C / 5) ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hC.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  refine (div_le_div_of_nonneg_left (by positivity) hC hs).trans_lt ?_
  rw [div_lt_iff₀ hC]
  linarith

theorem three_quarters_lt_squash {C g : ℝ} (hC : 0 < C) (hg : 2 * C < g) :
    3 / 4 < squash C g := by
  have hp : 0 < C ^ 2 + g ^ 2 := by positivity
  rw [squash, lt_div_iff₀ (Real.sqrt_pos.2 hp)]
  nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg (C ^ 2 + g ^ 2)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace BalancedDiagram

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}

/-- A function with positive derivative along the field on an open set increases along the
curves in it. -/
theorem lt_along_curve {U : Set M} (hU : IsOpen U) {G : M → ℝ}
    (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G U) {c : ℝ → M} {r r' : ℝ} (h : r < r')
    (hc : IsMIntegralCurveOn c D.field (Icc r r')) (hcU : ∀ s ∈ Icc r r', c s ∈ U)
    (hpos : ∀ s ∈ Icc r r', 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (c s) (D.field (c s)))) :
    G (c r) < G (c r') := by
  refine strictMonoOn_of_deriv_pos (convex_Icc r r')
    (hG.continuousOn.comp hc.continuousOn hcU) (fun s hs => ?_) (left_mem_Icc.2 h.le)
    (right_mem_Icc.2 h.le) h
  rw [interior_Icc] at hs
  have hd := Manifold.hasDerivAt_comp_of_hasMFDerivAt
    ((hG.contMDiffAt (hU.mem_nhds (hcU s (Ioo_subset_Icc_self hs)))).mdifferentiableAt (by simp))
    (hc.isMIntegralCurveAt (Icc_mem_nhds hs.1 hs.2)).hasMFDerivAt
  rw [show (G ∘ c) = fun u => G (c u) from rfl, hd.deriv]
  exact hpos s (Ioo_subset_Icc_self hs)

namespace IsEndFunction

variable {ρ : C.Decomposed → ℝ} {L : C.Decomposed → ℝ → C.Decomposed} {E : C.Decomposed → M}
  (hE : D.IsEndFunction C ρ L E) (ha : D.IsAdaptedTo C S)

include hE ha

/-- **A regular cut model exists.** -/
theorem exists_regularCutModel :
    ∃ R H δ b, D.IsCutModel C S ρ R H δ b ∧ D.IsRegularCutModel S R H δ b := by
  classical
  have hgl := D.isGradientLike
  obtain ⟨-, -, -, hzero, hlz, huz, ⟨hfb, hfm, hfp, -⟩, -, -⟩ := id hgl
  set U : Set M := (𝓡∂ 3).interior M \ S.carrier
  have hUo : IsOpen U := S.isOpen_interior_diff_carrier
  obtain ⟨R, hRs, hRI, hReq, hRhalf, hRone, hRapply⟩ := hE.exists_pieceFunction ha
  obtain ⟨O, u, hO, hOi, hSO, hu, huO⟩ := ha.exists_tubeHeight
  have hpiece : ∀ z t x, D.IsOnPiece C S z t x → (1 / 32 : ℝ) ≤ R x → (1 / 64 : ℝ) ≤ ρ z :=
    fun z t x h hx => le_of_not_gt fun hlt => by
      have := hReq z t x h (by linarith)
      linarith
  -- the crossings away from the ends
  set Z : Set C.Decomposed := {z | (1 / 64 : ℝ) ≤ ρ z}
  have hZ : IsCompact Z := hE.isCompact_ge _ (by norm_num)
  set ZA : Set C.Decomposed := Z ∩ (range C.liftB)ᶜ
  set ZB : Set C.Decomposed := Z ∩ (range C.liftA)ᶜ
  set XA : Set M := {y | y ∈ S.carrier ∧
    ∃ z ∈ ZA, ∃ T, CurveReaches D.field (D.inclusion (C.proj z)) T y}
  set XB : Set M := {y | y ∈ S.carrier ∧
    ∃ z ∈ ZB, ∃ T, CurveReaches D.field (D.inclusion (C.proj z)) T y}
  have hXA : IsCompact XA := ha.isCompact_crossings
    (hZ.inter_right C.gluing.isOpenEmbedding_inr.isOpen_range.isClosed_compl)
  have hXB : IsCompact XB := ha.isCompact_crossings
    (hZ.inter_right C.gluing.isOpenEmbedding_inl.isOpen_range.isClosed_compl)
  have hfc : Continuous D.height := hgl.2.1.continuous
  have hA1 : ∀ y ∈ XA, -1 < D.height y := by
    rintro y ⟨hy, z, hz, T, hT⟩
    obtain ⟨hzA, hzr⟩ := C.mem_range_liftA_of_notMem_range_liftB hz.2
    exact (ha.height_crossing hzr hy hT).1 hzA
  have hB1 : ∀ y ∈ XB, D.height y < 1 := by
    rintro y ⟨hy, z, hz, T, hT⟩
    obtain ⟨hzB, hzr⟩ := C.mem_range_liftB_of_notMem_range_liftA hz.2
    exact (ha.height_crossing hzr hy hT).2 hzB
  -- the levels
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧
      ∀ p, D.field p = 0 → |heightStretch (D.height p)| ≤ m := by
    obtain ⟨m, hm⟩ :=
      (hgl.finite_zeros.image fun p => |heightStretch (D.height p)|).bddAbove
    exact ⟨max m 0, le_max_right _ _, fun p hp => (hm ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨a, ⟨⟨haA, haB⟩, hφa⟩, ha01⟩ : ∃ a : ℝ, (((∀ y ∈ XA, -a < D.height y) ∧
      ∀ y ∈ XB, D.height y < a) ∧ 11 * (m + 1) < heightStretch a) ∧ a ∈ Ioo (0 : ℝ) 1 := by
    have key : ∀ {X : Set M} {g : M → ℝ}, IsCompact X → Continuous g → (∀ y ∈ X, g y < 1) →
        ∀ᶠ a in 𝓝[<] (1 : ℝ), ∀ y ∈ X, g y < a := fun {X g} hX hg h => by
      rcases X.eq_empty_or_nonempty with rfl | hne
      · exact .of_forall fun a y hy => hy.elim
      · obtain ⟨y₀, hy₀, hmax⟩ := hX.exists_isMaxOn hne hg.continuousOn
        filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (h y₀ hy₀))] with a ha' y hy
        exact (hmax hy).trans_lt ha'
    have hA := key hXA hfc.neg fun y hy => by
      show -D.height y < 1
      linarith [hA1 y hy]
    obtain ⟨a, ha'⟩ := (((hA.and (key hXB hfc hB1)).and
      (tendsto_heightStretch.eventually_gt_atTop (11 * (m + 1)))).and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
    exact ⟨a, ⟨⟨fun y hy => neg_lt.1 (ha'.1.1.1 y hy), ha'.1.1.2⟩, ha'.1.2⟩, ha'.2⟩
  -- the barrier at the part below those levels
  set S₀ : Set M := (XA ∪ XB) ∩ {y | |D.height y| ≤ a}
  have hS₀ : IsCompact S₀ := (hXA.union hXB).inter_right (isClosed_le hfc.abs continuous_const)
  have hS₀O : S₀ ⊆ O ∩ S.carrier := by
    rintro y ⟨hy, hya⟩
    obtain ⟨hyS, z, T, hT⟩ : y ∈ S.carrier ∧ ∃ z : C.Decomposed, ∃ T,
        CurveReaches D.field (D.inclusion (C.proj z)) T y := by
      rcases hy with ⟨h, z, -, T, hT⟩ | ⟨h, z, -, T, hT⟩ <;> exact ⟨h, z, T, hT⟩
    exact ⟨hSO ⟨hyS, (mem_interior_iff_of_reaches hT (D.abs_height_lt_one_of_interior
      (D.inclusion_mem_level _).1) (lt_of_le_of_lt hya ha01.2)).1 (D.inclusion_mem_level _).1⟩,
      hyS⟩
  obtain ⟨G, Λ, hΛ, hGs, hGpos, hGzero, hGbd, hGneg, hGgt, hGS₀⟩ :=
    exists_barrier (S := S) hO hOi hu huO hS₀ hS₀O
  set K : ℝ := 5 * Λ * (m + 1) with hKdef
  have hK : 0 < K := mul_pos (mul_pos (by norm_num) hΛ) (by linarith)
  have htop : ∀ r, a < r → r < 1 → 2 * K < Λ * heightStretch r := fun r h1 h2 => by
    have := strictMonoOn_heightStretch ⟨by linarith [ha01.1], ha01.2⟩
      ⟨by linarith [ha01.1], h2⟩ h1
    nlinarith
  have hbot : ∀ r, r < -a → -1 < r → Λ * heightStretch r < -(2 * K) := fun r h1 h2 => by
    have := htop (-r) (by linarith) (by linarith)
    rw [heightStretch_neg] at this
    linarith
  -- near the extreme levels
  have hext : ∀ x, D.height x = 1 ∨ D.height x = -1 → ∀ᶠ y in 𝓝 x, y ∈ U →
      (D.height x = 1 → 2 * K < G y) ∧ (D.height x = -1 → G y < -(2 * K)) := by
    intro x hx
    have hxb : x ∈ (𝓡∂ 3).boundary M := by
      rw [← ModelWithCorners.compl_interior]
      intro h
      have := D.abs_height_lt_one_of_interior h
      rcases hx with e | e <;> rw [e] at this <;> norm_num at this
    rcases hx with e | e
    · filter_upwards [hGbd x hxb, (hfc.tendsto x).eventually
        (eventually_gt_nhds (show a < D.height x from e ▸ ha01.2))] with y hy hya hyU
      refine ⟨fun _ => ?_, fun h => by rw [e] at h; norm_num at h⟩
      rw [hy]
      exact htop _ hya (abs_lt.1 (D.abs_height_lt_one_of_interior hyU.1)).2
    · filter_upwards [hGbd x hxb, (hfc.tendsto x).eventually
        (eventually_lt_nhds (show D.height x < -a by rw [e]; linarith [ha01.2]))] with y hy hya hyU
      refine ⟨fun h => by rw [e] at h; norm_num at h, fun _ => ?_⟩
      rw [hy]
      exact hbot _ hya (abs_lt.1 (D.abs_height_lt_one_of_interior hyU.1)).1
  -- near the annuli the pieces are near the ends
  have hann : ∀ x ∈ (𝓡∂ 3).boundary M, |D.height x| < 1 →
      ∀ᶠ y in 𝓝 x, y ∈ U → R y < 1 / 32 := by
    intro x hx hx1
    obtain ⟨q₀, T, hq₀, hT⟩ := D.exists_reaches_level_of_boundary hx hx1
    obtain ⟨q, τ, hql, -, hev⟩ := eventually_reaches_level hx1 hq₀ hT
    have hq₀K : q₀ ∉ (fun z => D.inclusion (C.proj z)) '' Z := by
      rintro ⟨z, -, rfl⟩
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1
        ((mem_interior_iff_of_reaches hT (D.abs_height_lt_one_of_interior
          (D.inclusion_mem_level _).1) hx1).1 (D.inclusion_mem_level _).1) hx
    filter_upwards [hev, hql.eventually (((hZ.image (D.contMDiff.continuous.comp
      C.continuous_proj)).isClosed.isOpen_compl).mem_nhds hq₀K)] with y ⟨hy0, hyr⟩ hyZ hyU
    have hqi : q y ∈ (𝓡∂ 3).interior M := (mem_interior_iff_of_reaches hyr
      (by rw [hy0, abs_zero]; exact one_pos) (D.abs_height_lt_one_of_interior hyU.1)).2 hyU.1
    obtain ⟨p, hp⟩ := D.range_inclusion.superset ⟨hqi, hy0⟩
    obtain ⟨z, rfl, hz⟩ := ha.exists_piece (hp.symm ▸ hyr) hyU
    exact lt_of_not_ge fun h => hyZ ⟨z, hpiece z _ y hz h, hp⟩
  -- near the surface
  have hside : ∀ x ∈ S.carrier, x ∈ (𝓡∂ 3).interior M → ∀ᶠ y in 𝓝 x, y ∈ U → 1 / 32 ≤ R y →
      y ∈ O ∧ u y ≠ 0 ∧ (u y < 0 → 2 * K < G y) ∧ (0 < u y → G y < -(2 * K)) := by
    intro x hxS hxi
    have hxO := hSO ⟨hxS, hxi⟩
    have hW : ∃ W ∈ 𝓝 x, (x ∉ XA → W ⊆ XAᶜ) ∧ (x ∉ XB → W ⊆ XBᶜ) := by
      refine ⟨(if x ∈ XA then univ else XAᶜ) ∩ if x ∈ XB then univ else XBᶜ,
        inter_mem ?_ ?_, fun h => ?_, fun h => ?_⟩
      · split_ifs with h
        exacts [univ_mem, hXA.isClosed.isOpen_compl.mem_nhds h]
      · split_ifs with h
        exacts [univ_mem, hXB.isClosed.isOpen_compl.mem_nhds h]
      · rw [if_neg h]; exact inter_subset_left
      · rw [if_neg h]; exact inter_subset_right
    obtain ⟨W, hW, hWA, hWB⟩ := hW
    have hA : x ∈ XA → ∀ᶠ y in 𝓝 x, y ∈ U → y ∈ O → u y < 0 → 2 * K < G y := fun hx => by
      rcases le_or_gt (D.height x) a with hle | hgt
      · filter_upwards [hGS₀ x ⟨Or.inl hx, abs_le.2 ⟨(haA x hx).le, hle⟩⟩ (2 * K)]
          with y hy _ _ h
        exact hy.1 h
      · filter_upwards [(hfc.tendsto x).eventually (eventually_gt_nhds hgt)] with y hy hyU hyO h
        exact (htop _ hy (abs_lt.1 (D.abs_height_lt_one_of_interior hyU.1)).2).trans_le
          (hGneg y hyO h)
    have hB : x ∈ XB → ∀ᶠ y in 𝓝 x, y ∈ U → y ∈ O → 0 < u y → G y < -(2 * K) := fun hx => by
      rcases le_or_gt (-a) (D.height x) with hle | hgt
      · filter_upwards [hGS₀ x ⟨Or.inr hx, abs_le.2 ⟨hle, (haB x hx).le⟩⟩ (2 * K)]
          with y hy _ _ h
        exact hy.2 h
      · filter_upwards [(hfc.tendsto x).eventually (eventually_lt_nhds hgt)] with y hy hyU hyO h
        exact (hGgt y hyO h).trans_lt
          (hbot _ hy (abs_lt.1 (D.abs_height_lt_one_of_interior hyU.1)).1)
    have hA' : ∀ᶠ y in 𝓝 x, x ∈ XA → y ∈ U → y ∈ O → u y < 0 → 2 * K < G y :=
      eventually_imp_distrib_left.2 hA
    have hB' : ∀ᶠ y in 𝓝 x, x ∈ XB → y ∈ U → y ∈ O → 0 < u y → G y < -(2 * K) :=
      eventually_imp_distrib_left.2 hB
    filter_upwards [ha.eventually_side hO hu huO hxS hxO hxi hW, hA', hB'] with y hy hyA hyB hyU hyR
    obtain ⟨z, t, T, y', ⟨hy'S, hy'W⟩, hz, hzr, hT, hyO, hu0, hsA, hsB⟩ := hy hyU
    have hzZ : z ∈ Z := hpiece z t y hz hyR
    refine ⟨hyO, hu0, fun h => hyA (by_contra fun hx => ?_) hyU hyO h,
      fun h => hyB (by_contra fun hx => ?_) hyU hyO h⟩
    · exact hWA hx hy'W ⟨hy'S, z, ⟨hzZ, hsA h⟩, T, hT⟩
    · exact hWB hx hy'W ⟨hy'S, z, ⟨hzZ, hsB h⟩, T, hT⟩
  have hzU : ∀ p, D.field p = 0 → p ∈ U := fun p hp =>
    ⟨D.mem_interior_of_field_eq_zero hp, ((ha.isCrossingSide).of_zero p hp).2.2.2⟩
  have hzG : ∀ p, D.field p = 0 → |G p| < K / 5 := fun p hp => by
    rw [hGzero p hp, abs_mul, abs_of_pos hΛ, hKdef,
      show 5 * Λ * (m + 1) / 5 = Λ * (m + 1) by ring]
    exact mul_lt_mul_of_pos_left (by linarith [hm p hp]) hΛ
  have hconst : ∀ {c : ℝ → M} {r r' : ℝ}, IsMIntegralCurveOn c D.field (Icc r r') →
      (∀ s ∈ Icc r r', c s ∈ U) → ∀ s ∈ Icc r r', R (c s) = R (c r) := fun {c r r'} hc hcU s hs =>
    (hRapply c r s hs.1 (hc.mono (Icc_subset_Icc_right hs.2))
      fun v hv => hcU v ⟨hv.1, hv.2.trans hs.2⟩).symm
  -- the two ends of a point away from the ends
  have hfw : ∀ x ∈ U, (1 / 32 : ℝ) ≤ R x → ∃ (c : ℝ → M) (τ : ℝ), 0 ≤ τ ∧
      IsMIntegralCurveOn c D.field (Icc 0 τ) ∧ c 0 = x ∧ (∀ s ∈ Icc 0 τ, c s ∈ U) ∧
      -(K / 5) ≤ G (c τ) ∧ ∀ z t, D.IsOnPiece C S z t x → 0 < G (c τ) := by
    intro x hx hxR
    rcases D.exists_forward S hx with ⟨c, p, hc, hc0, hcU, hp, hlim⟩ |
      ⟨c, τ, hτ, hc, hc0, hcU, hexit⟩
    · have hGl : Tendsto (G ∘ c) atTop (𝓝 (G p)) :=
        ((hGs.continuousOn.continuousAt (hUo.mem_nhds (hzU p hp))).tendsto).comp hlim
      by_cases hex : ∃ z t, D.IsOnPiece C S z t x
      · obtain ⟨z, t, hz⟩ := hex
        have hfp : 0 < D.height p := by
          set r := max (-t) 0 + 1
          have hr : 0 ≤ r := add_nonneg (le_max_right _ _) zero_le_one
          have h1 : CurveReaches D.field x r (c r) := by
            have := CurveReaches.of_curve hc ordConnected_Ici self_mem_Ici (mem_Ici.2 hr)
            rwa [hc0, sub_zero] at this
          have h2 := height_lt_of_reaches (show 0 < t + r by linarith [le_max_left (-t) 0])
            (field_ne_zero_of_height_eq_zero (D.inclusion_mem_level _).2)
            (hz.1.trans hgl.1 h1)
          rw [(D.inclusion_mem_level _).2] at h2
          exact h2.trans_le (ge_of_tendsto ((hfc.tendsto p).comp hlim)
            ((eventually_ge_atTop r).mono fun s hs => hgl.monotoneOn_height D.tori_eq_empty
              ordConnected_Ici hc (mem_Ici.2 hr) (mem_Ici.2 (hr.trans hs)) hs))
        have hGp : 0 < G p := by
          rw [hGzero p hp]
          exact mul_pos hΛ (heightStretch_pos hfp
            (abs_lt.1 (D.abs_height_lt_one_of_interior (hzU p hp).1)).2)
        obtain ⟨τ, hτ0, hτ⟩ :=
          ((eventually_ge_atTop (0 : ℝ)).and (hGl.eventually (eventually_gt_nhds hGp))).exists
        exact ⟨c, τ, hτ0, hc.mono fun s hs => hs.1, hc0, fun s hs => hcU s hs.1,
          (show 0 < G (c τ) from hτ).le.trans' (by linarith), fun _ _ _ => hτ⟩
      · obtain ⟨τ, hτ0, hτ⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hGl.eventually
          (eventually_gt_nhds (show -(K / 5) < G p from (abs_lt.1 (hzG p hp)).1)))).exists
        exact ⟨c, τ, hτ0, hc.mono fun s hs => hs.1, hc0, fun s hs => hcU s hs.1, hτ.le,
          fun z t h => absurd ⟨z, t, h⟩ hex⟩
    · have hτI : τ ∈ Icc 0 τ := right_mem_Icc.2 hτ.le
      have hRc : ∀ s ∈ Ico 0 τ, R (c s) = R x := fun s hs => hc0 ▸ hconst
        (hc.mono (Icc_subset_Icc_right hs.2.le)) (fun v hv => hcU v ⟨hv.1, hv.2.trans_lt hs.2⟩)
        s (right_mem_Icc.2 hs.1)
      have hlim : Tendsto c (𝓝[<] τ) (𝓝 (c τ)) := (hc.continuousOn τ hτI).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset
          (Ioo_mem_nhdsLT hτ) Ioo_subset_Icc_self)))
      suffices ∃ s ∈ Ico 0 τ, 2 * K < G (c s) by
        obtain ⟨s, hs, hs'⟩ := this
        exact ⟨c, s, hs.1, hc.mono (Icc_subset_Icc_right hs.2.le), hc0,
          fun v hv => hcU v ⟨hv.1, hv.2.trans_lt hs.2⟩, by linarith, fun _ _ _ => by linarith⟩
      have hmem : ∀ᶠ s in 𝓝[<] τ, s ∈ Ico 0 τ :=
        mem_of_superset (Ioo_mem_nhdsLT hτ) Ioo_subset_Ico_self
      by_cases h1 : D.height (c τ) = 1
      · obtain ⟨s, hs, hs'⟩ := (hmem.and (hlim.eventually (hext _ (Or.inl h1)))).exists
        exact ⟨s, hs, (hs' (hcU s hs)).1 h1⟩
      have hyS : c τ ∈ S.carrier := hexit.resolve_right h1
      have hle : D.height x ≤ D.height (c τ) := hc0 ▸
        hgl.monotoneOn_height D.tori_eq_empty ordConnected_Icc hc (left_mem_Icc.2 hτ.le) hτI hτ.le
      have hyi : c τ ∈ (𝓡∂ 3).interior M := by
        refine (hgl.mem_interior_iff_of_abs_lt D.tori_eq_empty hτ.le hc
          (hc0 ▸ D.abs_height_lt_one_of_interior hx.1) (abs_lt.2
            ⟨(abs_lt.1 (D.abs_height_lt_one_of_interior hx.1)).1.trans_le hle,
              lt_of_le_of_ne (hfb _).2 h1⟩)).1 (hc0 ▸ hx.1)
      obtain ⟨s, hs, hs1, hs2⟩ := (hmem.and ((hlim.eventually (hside _ hyS hyi)).and
        (hlim.eventually (ha.eventually_side hO hu huO hyS (hSO ⟨hyS, hyi⟩) hyi univ_mem)))).exists
      have hRs' : (1 / 32 : ℝ) ≤ R (c s) := by rw [hRc s hs]; exact hxR
      obtain ⟨-, hu0, hneg, -⟩ := hs1 (hcU s hs) hRs'
      obtain ⟨z, t, T, y', ⟨hy'S, -⟩, hz, -, hT, -, -, -, hsB⟩ := hs2 (hcU s hs)
      refine ⟨s, hs, hneg (lt_of_le_of_ne (not_lt.1 fun hpos => ?_) hu0)⟩
      obtain ⟨hzB, -⟩ := C.mem_range_liftB_of_notMem_range_liftA (hsB hpos)
      have h2 := hz.1.trans hgl.1
        (CurveReaches.of_curve hc ordConnected_Icc (Ico_subset_Icc_self hs) hτI)
      have h3 := (hz.2.2 T y' hy'S hT).2 hzB
      have := (ha.crossing_unique hy'S hyS hT h2).1
      linarith [hs.2]
  have hbw : ∀ x ∈ U, (1 / 32 : ℝ) ≤ R x → ∃ (c : ℝ → M) (τ : ℝ), τ ≤ 0 ∧
      IsMIntegralCurveOn c D.field (Icc τ 0) ∧ c 0 = x ∧ (∀ s ∈ Icc τ 0, c s ∈ U) ∧
      G (c τ) ≤ K / 5 ∧ ∀ z t, D.IsOnPiece C S z t x → G (c τ) < 0 := by
    intro x hx hxR
    rcases D.exists_backward S hx with ⟨c, p, hc, hc0, hcU, hp, hlim⟩ |
      ⟨c, τ, hτ, hc, hc0, hcU, hexit⟩
    · have hGl : Tendsto (G ∘ c) atBot (𝓝 (G p)) :=
        ((hGs.continuousOn.continuousAt (hUo.mem_nhds (hzU p hp))).tendsto).comp hlim
      by_cases hex : ∃ z t, D.IsOnPiece C S z t x
      · obtain ⟨z, t, hz⟩ := hex
        have hfp : D.height p < 0 := by
          set r := min (-t) 0 - 1
          have hr : r ≤ 0 := by linarith [min_le_right (-t) 0]
          have h1 : CurveReaches D.field x r (c r) := by
            have := CurveReaches.of_curve hc ordConnected_Iic self_mem_Iic (mem_Iic.2 hr)
            rwa [hc0, sub_zero] at this
          have hne : D.field (c r) ≠ 0 := fun h0 => by
            obtain ⟨d, hd, hd0, hdt⟩ := hz.1.trans hgl.1 h1
            have := apply_eq_of_field_eq_zero hgl.1 ordConnected_uIcc hd right_mem_uIcc
              left_mem_uIcc (by rw [hdt]; exact h0)
            rw [hd0, hdt] at this
            exact field_ne_zero_of_height_eq_zero (D.inclusion_mem_level _).2
              (by rw [this]; exact h0)
          have h2 := height_lt_of_reaches (show 0 < -(t + r) by linarith [min_le_left (-t) 0])
            hne (hz.1.trans hgl.1 h1).symm
          rw [(D.inclusion_mem_level _).2] at h2
          exact lt_of_le_of_lt (le_of_tendsto ((hfc.tendsto p).comp hlim)
            ((eventually_le_atBot r).mono fun s hs => hgl.monotoneOn_height D.tori_eq_empty
              ordConnected_Iic hc (mem_Iic.2 (hs.trans hr)) (mem_Iic.2 hr) hs)) h2
        have hGp : G p < 0 := by
          rw [hGzero p hp, ← neg_neg (D.height p), heightStretch_neg, mul_neg, neg_lt_zero]
          exact mul_pos hΛ (heightStretch_pos (neg_pos.2 hfp)
            (by linarith [(abs_lt.1 (D.abs_height_lt_one_of_interior (hzU p hp).1)).1]))
        obtain ⟨τ, hτ0, hτ⟩ :=
          ((eventually_le_atBot (0 : ℝ)).and (hGl.eventually (eventually_lt_nhds hGp))).exists
        exact ⟨c, τ, hτ0, hc.mono fun s hs => hs.2, hc0, fun s hs => hcU s hs.2,
          (show G (c τ) < 0 from hτ).le.trans (by linarith), fun _ _ _ => hτ⟩
      · obtain ⟨τ, hτ0, hτ⟩ := ((eventually_le_atBot (0 : ℝ)).and (hGl.eventually
          (eventually_lt_nhds (show G p < K / 5 from (abs_lt.1 (hzG p hp)).2)))).exists
        exact ⟨c, τ, hτ0, hc.mono fun s hs => hs.2, hc0, fun s hs => hcU s hs.2, hτ.le,
          fun z t h => absurd ⟨z, t, h⟩ hex⟩
    · have hτI : τ ∈ Icc τ 0 := left_mem_Icc.2 hτ.le
      have hRc : ∀ s ∈ Ioc τ 0, R (c s) = R x := fun s hs => by
        rw [← hc0]
        exact (hconst (hc.mono (Icc_subset_Icc_left hs.1.le))
          (fun v hv => hcU v ⟨hs.1.trans_le hv.1, hv.2⟩) 0 (right_mem_Icc.2 hs.2)).symm
      have hlim : Tendsto c (𝓝[>] τ) (𝓝 (c τ)) := (hc.continuousOn τ hτI).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset
          (Ioo_mem_nhdsGT hτ) Ioo_subset_Icc_self)))
      suffices ∃ s ∈ Ioc τ 0, G (c s) < -(2 * K) by
        obtain ⟨s, hs, hs'⟩ := this
        exact ⟨c, s, hs.2, hc.mono (Icc_subset_Icc_left hs.1.le), hc0,
          fun v hv => hcU v ⟨hs.1.trans_le hv.1, hv.2⟩, by linarith, fun _ _ _ => by linarith⟩
      have hmem : ∀ᶠ s in 𝓝[>] τ, s ∈ Ioc τ 0 :=
        mem_of_superset (Ioo_mem_nhdsGT hτ) Ioo_subset_Ioc_self
      by_cases h1 : D.height (c τ) = -1
      · obtain ⟨s, hs, hs'⟩ := (hmem.and (hlim.eventually (hext _ (Or.inr h1)))).exists
        exact ⟨s, hs, (hs' (hcU s hs)).2 h1⟩
      have hyS : c τ ∈ S.carrier := hexit.resolve_right h1
      have hle : D.height (c τ) ≤ D.height x := hc0 ▸
        hgl.monotoneOn_height D.tori_eq_empty ordConnected_Icc hc hτI (right_mem_Icc.2 hτ.le) hτ.le
      have hyi : c τ ∈ (𝓡∂ 3).interior M := by
        refine (hgl.mem_interior_iff_of_abs_lt D.tori_eq_empty hτ.le hc (abs_lt.2
            ⟨lt_of_le_of_ne (hfb _).1 (Ne.symm h1),
              hle.trans_lt (abs_lt.1 (D.abs_height_lt_one_of_interior hx.1)).2⟩)
          (hc0 ▸ D.abs_height_lt_one_of_interior hx.1)).2 (hc0 ▸ hx.1)
      obtain ⟨s, hs, hs1, hs2⟩ := (hmem.and ((hlim.eventually (hside _ hyS hyi)).and
        (hlim.eventually (ha.eventually_side hO hu huO hyS (hSO ⟨hyS, hyi⟩) hyi univ_mem)))).exists
      have hRs' : (1 / 32 : ℝ) ≤ R (c s) := by rw [hRc s hs]; exact hxR
      obtain ⟨-, hu0, -, hpos⟩ := hs1 (hcU s hs) hRs'
      obtain ⟨z, t, T, y', ⟨hy'S, -⟩, hz, -, hT, -, -, hsA, -⟩ := hs2 (hcU s hs)
      refine ⟨s, hs, hpos (lt_of_le_of_ne (not_lt.1 fun hneg => ?_) (Ne.symm hu0))⟩
      obtain ⟨hzA, -⟩ := C.mem_range_liftA_of_notMem_range_liftB (hsA hneg)
      have h2 := hz.1.trans hgl.1
        (CurveReaches.of_curve hc ordConnected_Icc (Ioc_subset_Icc_self hs) hτI)
      have h3 := (hz.2.2 T y' hy'S hT).1 hzA
      have := (ha.crossing_unique hy'S hyS hT h2).1
      linarith [hs.1]
  -- the height and the profile
  set H : M → ℝ := fun x => squash K (G x) with hHdef
  have hsq := strictMono_squash hK
  have hHs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H U :=
    (contDiff_squash hK).contMDiff.comp_contMDiffOn hGs
  have hHpos : ∀ x ∈ U, D.field x ≠ 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x (D.field x)) := fun x hx hw => by
    obtain ⟨c, hc0, hc⟩ := D.exists_curve_through hx.1
    have hG := hasDerivAt_along hc0 hc
      ((hGs.contMDiffAt (hUo.mem_nhds hx)).mdifferentiableAt (by simp))
    have hH := hasDerivAt_along hc0 hc
      ((hHs.contMDiffAt (hUo.mem_nhds hx)).mdifferentiableAt (by simp))
    rw [hH.unique (HasDerivAt.comp (h := G ∘ c) (0 : ℝ) (hasDerivAt_squash hK _) hG)]
    exact mul_pos (by positivity) (hGpos x hx hw)
  have hlt : ∀ (c : ℝ → M) (r r' : ℝ), r < r' → IsMIntegralCurveOn c D.field (Icc r r') →
      (∀ s ∈ Icc r r', c s ∈ U) → D.field (c r) ≠ 0 → H (c r) < H (c r') :=
    fun c r r' h hc hcU h0 => lt_along_curve hUo hHs h hc hcU fun s hs => hHpos _ (hcU s hs)
      fun hz => h0 <| by
        rwa [apply_eq_of_field_eq_zero hgl.1 ordConnected_Icc hc hs (left_mem_Icc.2 h.le) hz]
  have hHpos' : ∀ {y}, 0 < G y → 0 < H y := fun {y} h => squash_zero K ▸ hsq h
  have hHneg' : ∀ {y}, G y < 0 → H y < 0 := fun {y} h => squash_zero K ▸ hsq h
  have hHq : ∀ {y}, G y ≤ K / 5 → H y < 1 / 4 := fun {y} h => squash_lt_quarter hK h
  have hHq' : ∀ {y}, -(K / 5) ≤ G y → -(1 / 4) < H y := fun {y} h => by
    have := squash_lt_quarter hK (g := -G y) (by linarith)
    rw [squash_neg] at this
    exact neg_lt.1 this
  have hHfar : ∀ {y}, (2 * K < G y → 3 / 4 < H y) ∧ (G y < -(2 * K) → H y < -(3 / 4)) :=
    fun {y} => ⟨three_quarters_lt_squash hK, fun h => by
      have := three_quarters_lt_squash hK (g := -G y) (by linarith)
      rw [squash_neg] at this
      exact lt_neg.1 this⟩
  set N : ℝ := (expNegInvGlue (5 / 16))⁻¹
  have hN : 0 < N := inv_pos.2 (expNegInvGlue.pos_of_pos (by norm_num))
  set b : ℝ → ℝ := fun h => 1 / 16 + N * expNegInvGlue (h ^ 2 - 1 / 4) with hb
  have hbs : ContDiff ℝ ∞ b := contDiff_const.add
    (contDiff_const.mul (expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)))
  have hbd' : ∀ h, 1 / 2 < h ∨ h < -(1 / 2) → 0 < deriv b h / h := fun h hh => by
    have hq : 0 < h ^ 2 - 1 / 4 := by rcases hh with h' | h' <;> nlinarith
    have hne : h ≠ 0 := by rcases hh with h' | h' <;> linarith
    have hd : HasDerivAt b _ h := (((Profile.hasDerivAt_expNegInvGlue hq).comp h
      ((hasDerivAt_pow 2 h).sub_const (1 / 4))).const_mul N).const_add (1 / 16)
    rw [hd.deriv, show N * (Real.exp (-(h ^ 2 - 1 / 4)⁻¹) * ((h ^ 2 - 1 / 4) ^ 2)⁻¹ *
      (((2 : ℕ) : ℝ) * h ^ (2 - 1))) / h =
        2 * (N * (Real.exp (-(h ^ 2 - 1 / 4)⁻¹) * ((h ^ 2 - 1 / 4) ^ 2)⁻¹)) by
      field_simp; push_cast; ring]
    positivity
  have hbdp : ∀ h, 1 / 2 < h → 0 < deriv b h := fun h hh =>
    (div_pos_iff_of_pos_right (by linarith)).1 (hbd' h (Or.inl hh))
  have hbdn : ∀ h, h < -(1 / 2) → deriv b h < 0 := fun h hh => by
    have := hbd' h (Or.inr hh)
    rcases div_pos_iff.1 this with ⟨-, h'⟩ | ⟨h', -⟩
    · linarith
    · exact h'
  have hmonoP : StrictMonoOn b (Ici (1 / 2)) := strictMonoOn_of_deriv_pos (convex_Ici _)
    hbs.continuous.continuousOn fun h hh => hbdp h (by rwa [interior_Ici] at hh)
  have hantiP : StrictAntiOn b (Iic (-(1 / 2))) := strictAntiOn_of_deriv_neg (convex_Iic _)
    hbs.continuous.continuousOn fun h hh => hbdn h (by rwa [interior_Iic] at hh)
  have hone : b (3 / 4) = 1 / 16 + 1 ∧ b (-(3 / 4)) = 1 / 16 + 1 := by
    have h1 : N * expNegInvGlue (5 / 16) = 1 :=
      inv_mul_cancel₀ (expNegInvGlue.pos_of_pos (by norm_num)).ne'
    simp only [hb, show ((3 : ℝ) / 4) ^ 2 - 1 / 4 = 5 / 16 by norm_num,
      show (-((3 : ℝ) / 4)) ^ 2 - 1 / 4 = 5 / 16 by norm_num, h1, and_self]
  have hb16 : ∀ h, 1 / 16 ≤ b h := fun h => le_add_of_nonneg_right
    (mul_nonneg hN.le (expNegInvGlue.nonneg _))
  refine ⟨R, H, 1 / 16, b, ⟨⟨by norm_num, by norm_num⟩, hbs.continuous, fun h hh => ?_, hmonoP,
    hantiP, ⟨by linarith [hone.1], by linarith [hone.2]⟩, hRs.continuousOn, hRI, hReq, hRhalf,
    hRone, hRapply, hHs.continuousOn.mono fun x hx => hx.1,
    fun c r r' h hc hcV h0 => hlt c r r' h hc (fun s hs => (hcV s hs).1) h0, ?_, ?_, ?_, ?_, ?_⟩,
    hRs, hHs.mono fun x hx => hx.1, hbs, hbdp, hbdn, fun x hx _ hw => hHpos x hx hw, ?_, ?_,
    fun i => ?_, fun j => ?_⟩
  · show 1 / 16 + N * expNegInvGlue (h ^ 2 - 1 / 4) = 1 / 16
    rw [expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs h, abs_nonneg h]), mul_zero, add_zero]
  · intro p hp
    refine ⟨abs_lt.2 ⟨hHq' (abs_lt.1 (hzG p hp)).1.le, hHq (abs_lt.1 (hzG p hp)).2.le⟩,
      hRone p (hzU p hp) fun z t hz => ?_⟩
    obtain ⟨d, hd, hd0, hdt⟩ := hz.1
    have := apply_eq_of_field_eq_zero hgl.1 ordConnected_uIcc hd right_mem_uIcc
      left_mem_uIcc (by rw [hdt]; exact hp)
    rw [hd0, hdt] at this
    exact field_ne_zero_of_height_eq_zero (D.inclusion_mem_level _).2 (by rw [this]; exact hp)
  · intro z hz
    obtain ⟨t, x, hx⟩ := ha.exists_point_on_piece z
    have hxR : (1 / 32 : ℝ) ≤ R x := by
      rcases le_or_gt (ρ z) (1 / 2) with h | h
      · rw [hReq z t x hx h]; linarith
      · linarith [hRhalf z t x hx h]
    rcases le_total (H x) 0 with h0 | h0
    · obtain ⟨c, τ, hτ, hc, hc0, hcU, -, hpos⟩ := hfw x hx.2.1 hxR
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hτ
        (hHs.continuousOn.comp hc.continuousOn hcU)
        ⟨by simpa [hc0] using h0, (hHpos' (hpos z t hx)).le⟩
      exact ⟨_, c r, IsOnPiece.of_curve ordConnected_Icc hc hcU (left_mem_Icc.2 hτ) hr
        (hc0.symm ▸ hx), hr0⟩
    · obtain ⟨c, τ, hτ, hc, hc0, hcU, -, hneg⟩ := hbw x hx.2.1 hxR
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hτ
        (hHs.continuousOn.comp hc.continuousOn hcU)
        ⟨(hHneg' (hneg z t hx)).le, by simpa [hc0] using h0⟩
      exact ⟨_, c r, IsOnPiece.of_curve ordConnected_Icc hc hcU (right_mem_Icc.2 hτ) hr
        (hc0.symm ▸ hx), hr0⟩
  · intro x hx hxR hxH
    obtain ⟨c, τ, hτ, hc, hc0, hcU, hle, -⟩ := hbw x hx (by linarith)
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hτ
      (hHs.continuousOn.comp hc.continuousOn hcU)
      ⟨(hHq hle).le, by simpa [hc0] using hxH⟩
    exact ⟨c, r, hr.2, hc.mono (Icc_subset_Icc_left hr.1), hc0,
      fun s hs => hcU s ⟨hr.1.trans hs.1, hs.2⟩, hr0⟩
  · intro x hx hxR hxH
    obtain ⟨c, τ, hτ, hc, hc0, hcU, hge, -⟩ := hfw x hx (by linarith)
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hτ
      (hHs.continuousOn.comp hc.continuousOn hcU)
      ⟨by simpa [hc0] using hxH, (hHq' hge).le⟩
    exact ⟨c, r, hr.1, hc.mono (Icc_subset_Icc_right hr.2), hc0,
      fun s hs => hcU s ⟨hs.1, hs.2.trans hr.2⟩, hr0⟩
  · refine IsClosed.isCompact (closure_subset_iff_isClosed.1 fun x hx => ?_)
    have : (𝓝[{x | x ∈ U ∧ b (H x) ≤ R x}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hev : ∀ᶠ y in 𝓝[{x | x ∈ U ∧ b (H x) ≤ R x}] x, y ∈ U ∧ b (H y) ≤ R y :=
      eventually_mem_nhdsWithin
    by_cases hxU : x ∈ U
    · refine ⟨hxU, le_of_tendsto_of_tendsto ?_ ?_ (hev.mono fun y hy => hy.2)⟩
      · exact ((hbs.continuous.continuousAt.comp
          (hHs.continuousOn.continuousAt (hUo.mem_nhds hxU))).tendsto).mono_left nhdsWithin_le_nhds
      · exact ((hRs.continuousOn.continuousAt (hUo.mem_nhds hxU)).tendsto).mono_left
          nhdsWithin_le_nhds
    exfalso
    have hno : ∀ᶠ y in 𝓝 x, y ∈ U → 1 / 32 ≤ R y → 2 * K < G y ∨ G y < -(2 * K) := by
      by_cases hxi : x ∈ (𝓡∂ 3).interior M
      · filter_upwards [hside x (by_contra fun h => hxU ⟨hxi, h⟩) hxi] with y hy hyU hyR
        obtain ⟨-, hu0, h1, h2⟩ := hy hyU hyR
        rcases lt_or_gt_of_ne hu0 with h | h
        exacts [Or.inl (h1 h), Or.inr (h2 h)]
      have hxb : x ∈ (𝓡∂ 3).boundary M := by rwa [← ModelWithCorners.compl_interior]
      by_cases h1 : |D.height x| < 1
      · filter_upwards [hann x hxb h1] with y hy hyU hyR
        exact absurd (hy hyU) (not_lt.2 hyR)
      · have hpm : D.height x = 1 ∨ D.height x = -1 := by
          rcases le_abs.1 (not_lt.1 h1) with h | h
          · exact Or.inl (le_antisymm (hfb x).2 h)
          · exact Or.inr (le_antisymm (by linarith) (hfb x).1)
        filter_upwards [hext x hpm] with y hy hyU _
        exact hpm.imp (hy hyU).1 (hy hyU).2
    obtain ⟨y, ⟨hyU, hyb⟩, hy⟩ := (hev.and (hno.filter_mono nhdsWithin_le_nhds)).exists
    have hy1 := (hRI y hyU).2
    rcases hy hyU (by linarith [hb16 (H y)]) with h | h
    · have := hmonoP (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)
        (show (1 / 2 : ℝ) ≤ H y by linarith [hHfar.1 h]) (hHfar.1 h)
      linarith [hone.1]
    · have := hantiP (show H y ≤ -(1 / 2 : ℝ) by linarith [hHfar.2 h])
        (show -(3 / 4 : ℝ) ≤ -(1 / 2) by norm_num) (hHfar.2 h)
      linarith [hone.2]
  · intro x hx
    by_cases hw : D.field x = 0
    · rw [hw]
      exact (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) R x).map_zero
    obtain ⟨c, hc0, hc⟩ := D.exists_curve_through hx.1
    have hd := hasDerivAt_along hc0 hc ((hRs.contMDiffAt (hUo.mem_nhds hx)).mdifferentiableAt
      (by simp))
    refine hd.unique ((hasDerivAt_const (0 : ℝ) (R x)).congr_of_eventuallyEq ?_)
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (hc.and
      (hc.continuousAt.tendsto.eventually (hUo.mem_nhds (hc0.symm ▸ hx))))
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hε) hε] with r hr
    have hI : IsMIntegralCurveOn c D.field (Icc (min r 0) (max r 0)) := fun s hs =>
      (hε' (by
        rw [Real.dist_eq, sub_zero]
        exact abs_lt.2 ⟨lt_of_lt_of_le (lt_min hr.1 (neg_neg_of_pos hε)) hs.1,
          hs.2.trans_lt (max_lt hr.2 hε)⟩)).1.hasMFDerivWithinAt
    have hIU : ∀ s ∈ Icc (min r 0) (max r 0), c s ∈ U := fun s hs =>
      (hε' (by
        rw [Real.dist_eq, sub_zero]
        exact abs_lt.2 ⟨lt_of_lt_of_le (lt_min hr.1 (neg_neg_of_pos hε)) hs.1,
          hs.2.trans_lt (max_lt hr.2 hε)⟩)).2
    show R (c r) = R x
    rw [← hc0, hconst hI hIU r ⟨min_le_left _ _, le_max_left _ _⟩,
      hconst hI hIU 0 ⟨min_le_right _ _, le_max_right _ _⟩]
  · intro x hx hR2 hd
    obtain ⟨z, t, hz⟩ : ∃ z t, D.IsOnPiece C S z t x := by
      by_contra h
      push Not at h
      rw [hRone x hx h] at hR2
      norm_num at hR2
    have hρ : ρ z ≤ 1 / 2 := le_of_not_gt fun h => by linarith [hRhalf z t x hz h]
    obtain ⟨ζ, hζ, hζ0, hζp⟩ := ha.exists_piece_section hz
    have hz2 : ρ z < 2 := by linarith
    have hrI : ρ z ∈ Ioo (0 : ℝ) 2 := ⟨hE.pos z, hz2⟩
    have hLs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (L z) (ρ z) :=
      ((hE.contMDiffOn_line.contMDiffAt (x := (z, ρ z))
        (((isOpen_lt hE.contMDiff.continuous continuous_const).prod isOpen_Ioo).mem_nhds
          ⟨hz2, hrI⟩)).comp (ρ z) (contMDiffAt_const.prodMk contMDiffAt_id))
    set k : ℝ → M := fun r => ζ (L z r, t)
    have hk : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ k (ρ z) :=
      (hζ.congr_of_eventuallyEq .rfl).comp_of_eq (hLs.prodMk contMDiffAt_const)
        (by rw [hE.line_self z hz2])
    have hk0 : k (ρ z) = x := by simp only [k, hE.line_self z hz2, hζ0]
    have hd' : HasDerivAt (R ∘ k) 0 (ρ z) := by
      have hRd := (hRs.contMDiffAt (hUo.mem_nhds hx)).mdifferentiableAt (n := ∞) (by simp)
      have hkd := hk.mdifferentiableAt (n := ∞) (by simp)
      have hcomp := mfderiv_comp_of_eq hRd hkd hk0
      rw [hk0, hd, mfderiv_eq_fderiv] at hcomp
      have h2 : DifferentiableAt ℝ (R ∘ k) (ρ z) :=
        ((hk0.symm ▸ hRd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) R (k (ρ z))).comp (ρ z)
          hkd).differentiableAt
      refine h2.hasDerivAt.congr_deriv ?_
      rw [← fderiv_apply_one_eq_deriv, hcomp]
      rfl
    have heq : (R ∘ k) =ᶠ[𝓝[Iic (ρ z)] (ρ z)] id := by
      have hLt : Tendsto (fun r => (L z r, t)) (𝓝 (ρ z)) (𝓝 (z, t)) := by
        have h := (hLs.continuousAt.tendsto.prodMk_nhds
          (tendsto_const_nhds (x := t) (f := 𝓝 (ρ z))))
        rwa [hE.line_self z hz2] at h
      filter_upwards [nhdsWithin_le_nhds (hLt.eventually hζp), self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds hrI.1 hrI.2)] with r hr hle hrI'
      have hρr : ρ (L z r) = r := hE.apply_line z hz2 r hrI'
      show R (k r) = r
      rw [hReq _ _ _ hr (by rw [hρr]; exact (mem_Iic.1 hle).trans hρ), hρr]
    have h1 := (hd'.hasDerivWithinAt (s := Iic (ρ z))).congr_of_eventuallyEq heq.symm
      (heq.self_of_nhdsWithin self_mem_Iic).symm
    exact one_ne_zero ((uniqueDiffWithinAt_Iic (ρ z)).eq_deriv _ (hasDerivWithinAt_id _ _) h1)
  · refine hHneg' ?_
    have h1 := (abs_lt.1 (hgl.abs_lt_one_of_zero ((hzero _).2 (Or.inl ⟨i, rfl⟩)))).1
    rw [hGzero _ ((hzero _).2 (Or.inl ⟨i, rfl⟩)), ← neg_neg (D.height _), heightStretch_neg,
      mul_neg, neg_lt_zero]
    exact mul_pos hΛ (heightStretch_pos (neg_pos.2 (hlz i).2) (by linarith))
  · refine hHpos' ?_
    rw [hGzero _ ((hzero _).2 (Or.inr ⟨j, rfl⟩))]
    exact mul_pos hΛ (heightStretch_pos (huz j).2
      (abs_lt.1 (hgl.abs_lt_one_of_zero ((hzero _).2 (Or.inr ⟨j, rfl⟩)))).2)

end IsEndFunction

end BalancedDiagram

end Sutured
