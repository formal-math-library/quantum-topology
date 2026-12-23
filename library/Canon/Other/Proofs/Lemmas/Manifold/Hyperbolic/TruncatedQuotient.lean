import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCongruence
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianIsometry
import Canon.Other.Proofs.Lemmas.Manifold.SubtypeHalfSpaceChart
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A compact manifold with hyperbolic interior

Cutting the quotient by a group of Gaussian isometries with torus cusps off at height three in
each cusp leaves a compact manifold with boundary. Its interior is homeomorphic to the quotient,
so it has finite hyperbolic volume.
-/

noncomputable section

open MeasureTheory Set Topology Filter Real
open scoped MatrixGroups

namespace Canon

namespace UpperHalfSpace3.Gaussian

variable (Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))

/-- The quotient of hyperbolic three-space by `Δ`. -/
abbrev CuspQuotient : Type := MulAction.orbitRel.Quotient Δ UpperHalfSpace3

/-- The projection to the quotient. -/
def proj (p : UpperHalfSpace3) : CuspQuotient Δ := Quotient.mk'' p

theorem proj_surjective : Function.Surjective (proj Δ) := Quotient.mk''_surjective

theorem continuous_proj : Continuous (proj Δ) := continuous_quotient_mk'

theorem isOpenMap_proj : IsOpenMap (proj Δ) := isOpenMap_quotient_mk'_mul

theorem map_nhds_proj (p : UpperHalfSpace3) : map (proj Δ) (𝓝 p) = 𝓝 (proj Δ p) :=
  (isOpenMap_proj Δ).map_nhds_eq (continuous_proj Δ).continuousAt

theorem proj_eq_proj {p q : UpperHalfSpace3} : proj Δ p = proj Δ q ↔ ∃ δ ∈ Δ, δ q = p := by
  refine ⟨fun h => ?_, fun ⟨δ, hδ, hδq⟩ => Quotient.sound' ?_⟩
  · obtain ⟨⟨δ, hδ⟩, hδq⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' h)
    exact ⟨δ, hδ, hδq⟩
  · exact MulAction.orbitRel_apply.2 ⟨⟨δ, hδ⟩, hδq⟩

instance : SecondCountableTopology (CuspQuotient Δ) :=
  ContinuousConstSMul.secondCountableTopology

variable [IsTorusCuspGroup Δ]

theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap (proj Δ) Δ := by
  have : IsCancelSMul Δ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 IsTorusCuspGroup.eq_one_of_smul_eq
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

instance : T2Space (CuspQuotient Δ) := t2Space_of_properlyDiscontinuousSMul_of_t2Space

/-- The points below height `c` in every cusp. -/
def lowSet (c : ℝ) : Set UpperHalfSpace3 :=
  {p | ∀ g : SL(2, GaussianInt), (toSL g • p).height < c}

/-- The points at height at most three in every cusp. -/
def truncatedSet : Set UpperHalfSpace3 :=
  {p | ∀ g : SL(2, GaussianInt), (toSL g • p).height ≤ 3}

theorem smul_mem_lowSet {c : ℝ} {p : UpperHalfSpace3} (hp : p ∈ lowSet c)
    {δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (hδ : IsGaussianIsometry δ) : δ p ∈ lowSet c :=
  fun g => by
    obtain ⟨h, hh⟩ := hδ.exists_height_eq g
    rw [hh]
    exact hp h

theorem smul_mem_truncatedSet {p : UpperHalfSpace3} (hp : p ∈ truncatedSet)
    {δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (hδ : IsGaussianIsometry δ) : δ p ∈ truncatedSet :=
  fun g => by
    obtain ⟨h, hh⟩ := hδ.exists_height_eq g
    rw [hh]
    exact hp h

theorem toSL_smul_mem_truncatedSet {p : UpperHalfSpace3} (hp : p ∈ truncatedSet)
    (k : SL(2, GaussianInt)) : toSL k • p ∈ truncatedSet := fun g => by
  rw [← mul_smul, ← map_mul]
  exact hp _

theorem proj_mem_image_iff {s : Set UpperHalfSpace3}
    (hs : ∀ p ∈ s, ∀ δ, IsGaussianIsometry δ → δ p ∈ s) {p : UpperHalfSpace3} :
    proj Δ p ∈ proj Δ '' s ↔ p ∈ s := by
  refine ⟨fun ⟨q, hq, h⟩ => ?_, fun h => ⟨p, h, rfl⟩⟩
  obtain ⟨δ, hδ, rfl⟩ := (proj_eq_proj Δ).1 h.symm
  exact hs q hq δ (IsTorusCuspGroup.isGaussianIsometry δ hδ)

theorem isClosed_truncatedSet : IsClosed truncatedSet := by
  simp only [truncatedSet, ofPred_forall]
  exact isClosed_iInter fun g =>
    isClosed_le (continuous_height.comp (continuous_const_smul _)) continuous_const

theorem isOpen_lowSet : IsOpen (lowSet 3) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  by_cases h : ∀ g, (toSL g • p).height ≤ 1
  · filter_upwards [Metric.ball_mem_nhds p one_pos] with q hq g
    have h1 := height_le_exp_dist (toSL g • p) (toSL g • q)
    rw [dist_smul] at h1
    rw [Metric.mem_ball, dist_comm] at hq
    have h2 : exp (dist p q) < 3 := (exp_lt_exp.2 hq).trans (exp_one_lt_d9.trans (by norm_num))
    exact (h1.trans (mul_le_of_le_one_right (exp_pos _).le (h g))).trans_lt h2
  · obtain ⟨g, hg⟩ := not_forall.1 h
    rw [not_le] at hg
    have hc : Continuous fun q : UpperHalfSpace3 => (toSL g • q).height :=
      continuous_height.comp (continuous_const_smul _)
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hg,
      (isOpen_lt hc continuous_const).mem_nhds (hp g)] with q hq hq' g'
    rcases le_or_gt (toSL g' • q).height 1 with hle | hlt
    · linarith
    · rwa [height_eq_of_one_lt hq hlt]

theorem mem_truncatedSet_iff {g : SL(2, GaussianInt)} {q : UpperHalfSpace3}
    (hq : 1 < (toSL g • q).height) : q ∈ truncatedSet ↔ (toSL g • q).height ≤ 3 := by
  refine ⟨fun h => h g, fun h g' => ?_⟩
  rcases le_or_gt (toSL g' • q).height 1 with hle | hlt
  · linarith
  · rwa [height_eq_of_one_lt hq hlt]

theorem exists_height_eq_three {p : UpperHalfSpace3} (hp : p ∈ truncatedSet)
    (hlow : p ∉ lowSet 3) : ∃ g : SL(2, GaussianInt), (toSL g • p).height = 3 := by
  simp only [lowSet, mem_ofPred_eq, not_forall, not_lt] at hlow
  obtain ⟨g, hg⟩ := hlow
  exact ⟨g, le_antisymm (hp g) hg⟩

theorem default_mem_truncatedSet : (default : UpperHalfSpace3) ∈ truncatedSet := by
  intro g
  have h : (toSL g • (default : UpperHalfSpace3)).height =
      1 / (Complex.normSq (toSL g 1 1) + Complex.normSq (toSL g 1 0)) := by
    simp [smul_def, poincareExtension, heightFactor, default]
  have hN : 1 ≤ Complex.normSq (toSL g 1 1) + Complex.normSq (toSL g 1 0) := by
    rcases eq_or_ne (g 1 0) 0 with hc | hc
    · linarith [normSq_apply_one_one hc, Complex.normSq_nonneg (toSL g 1 0)]
    · linarith [toSL_apply g 1 0 ▸ one_le_normSq hc, Complex.normSq_nonneg (toSL g 1 1)]
  rw [h, div_le_iff₀ (by linarith)]
  linarith

/-- The quotient cut off at height three in each cusp. -/
abbrev TruncatedQuotient : Type := ↥(proj Δ '' truncatedSet)

/-- The part of the quotient below height three in each cusp. -/
abbrev openPart : Set (CuspQuotient Δ) := proj Δ '' lowSet 3

theorem lowSet_subset_truncatedSet : lowSet 3 ⊆ truncatedSet := fun _ hp g => (hp g).le

omit [IsTorusCuspGroup Δ] in
theorem isOpen_openPart : IsOpen (openPart Δ) := isOpenMap_proj Δ _ isOpen_lowSet

instance : CompactSpace (TruncatedQuotient Δ) := by
  refine isCompact_iff_compactSpace.1 ?_
  obtain ⟨N, hN, hNΔ⟩ := IsTorusCuspGroup.exists_finiteIndex (Δ := Δ)
  set f : ℝ × ℝ × ℝ → UpperHalfSpace3 := fun v =>
    ⟨⟨v.1, v.2.1⟩, max v.2.2 (1 / 2), lt_max_of_lt_right one_half_pos⟩ with hf
  have hfc : Continuous f :=
    continuous_mk (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      ((continuous_snd.comp continuous_snd).max continuous_const) _
  set box := f '' (Icc (-1 / 2) (1 / 2) ×ˢ Icc (-1 / 2) (1 / 2) ×ˢ Icc (1 / 2) 3)
  have hbox : IsCompact box :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hfc
  set K := ⋃ c : SL(2, GaussianInt) ⧸ N,
    (fun p => (toSL c.out)⁻¹ • p) '' (box ∩ truncatedSet)
  have hK : IsCompact K := isCompact_iUnion fun c =>
    (hbox.inter_right isClosed_truncatedSet).image (continuous_const_smul _)
  suffices proj Δ '' truncatedSet = proj Δ '' K by rw [this]; exact hK.image (continuous_proj Δ)
  refine subset_antisymm ?_ (image_mono ?_)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨g, hg⟩ := exists_smul_mem_cuspBox p
    set c : SL(2, GaussianInt) ⧸ N := QuotientGroup.mk g
    have hk : c.out⁻¹ * g ∈ N :=
      QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq'])
    refine ⟨toSL (c.out⁻¹ * g) • p, mem_iUnion.2 ⟨c, toSL g • p,
      ⟨?_, toSL_smul_mem_truncatedSet hp g⟩,
      ?_⟩, (proj_eq_proj Δ).2 ⟨gaussianIsometry _, hNΔ _ hk, rfl⟩⟩
    · exact ⟨((toSL g • p).base.re, (toSL g • p).base.im, (toSL g • p).height),
        ⟨hg.1, hg.2.1, hg.2.2, hp g⟩, UpperHalfSpace3.ext rfl (max_eq_left hg.2.2)⟩
    · rw [map_mul, map_inv, mul_smul]
  · refine iUnion_subset fun c => ?_
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    rw [← map_inv]
    exact toSL_smul_mem_truncatedSet hp _

/-- The coordinates `(3 - t, Re z, Im z)`. -/
def cutCoordinates : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[3 - v 2, v 0, v 1]
  invFun v := !₂[v 1, v 2, 3 - v 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Every point of the quotient has a chart read from a cusp `g` at a chosen lift. -/
theorem exists_chart_above (g : SL(2, GaussianInt)) (p : UpperHalfSpace3)
    (hp : 1 < (toSL g • p).height) :
    ∃ φ : OpenPartialHomeomorph (CuspQuotient Δ) (EuclideanSpace ℝ (Fin 3)),
      proj Δ p ∈ φ.source ∧ φ (proj Δ p) 0 = 3 - (toSL g • p).height ∧
      ∀ y ∈ φ.source, y ∈ proj Δ '' truncatedSet ↔ 0 ≤ φ y 0 := by
  obtain ⟨e, he, hpe⟩ := (isQuotientCoveringMap_proj Δ).isCoveringMap.isLocalHomeomorph p
  set V := {q : UpperHalfSpace3 | 1 < (toSL g • q).height}
  have hV : IsOpen V :=
    isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _))
  set e' := e.restrOpen V hV
  have hp' : p ∈ e'.source := ⟨he, hp⟩
  refine ⟨(e'.symm.trans (Homeomorph.smul (toSL g)).toOpenPartialHomeomorph).trans
    ((isOpenEmbedding_toEuclidean.toOpenPartialHomeomorph _).trans
      cutCoordinates.toOpenPartialHomeomorph), ?_, ?_, ?_⟩
  · rw [hpe]
    change e' p ∈ _
    simp [e'.map_source hp']
  · have : e'.symm (proj Δ p) = p := by rw [hpe]; exact e'.left_inv hp'
    simp [this, cutCoordinates, toEuclidean]
  · intro y hy
    simp at hy
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ e'.source, proj Δ q = y :=
      ⟨e'.symm y, e'.map_target hy, by rw [hpe]; exact e'.right_inv hy⟩
    have h' : e'.symm (proj Δ q) = q := by rw [hpe]; exact e'.left_inv hq
    rw [proj_mem_image_iff Δ fun p hp δ hδ => smul_mem_truncatedSet hp hδ,
      mem_truncatedSet_iff hq.2]
    simp [h', cutCoordinates, toEuclidean]

theorem mem_manifoldInterior_cuspQuotient (x : (CuspQuotient Δ)) :
    x ∈ manifoldInterior 3 (CuspQuotient Δ) := by
  rw [(isUniformizingGroup_of_isTorusCuspGroup Δ).manifoldInterior_eq_univ]
  trivial

open scoped Classical in
/-- The inclusion of the open part of the truncated quotient into the quotient. -/
def openPartInclusion : OpenPartialHomeomorph (TruncatedQuotient Δ) (CuspQuotient Δ) where
  toFun := Subtype.val
  invFun y := if h : y ∈ (openPart Δ) then ⟨y, image_mono lowSet_subset_truncatedSet h⟩ else
    ⟨proj Δ default, mem_image_of_mem _ default_mem_truncatedSet⟩
  source := Subtype.val ⁻¹' (openPart Δ)
  target := (openPart Δ)
  map_source' _ h := h
  map_target' y h := by simp [h]
  left_inv' _ h := (dif_pos h).trans (Subtype.ext rfl)
  right_inv' y h := by simp [h]
  open_source := (isOpen_openPart Δ).preimage continuous_subtype_val
  open_target := (isOpen_openPart Δ)
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 <|
    continuousOn_id.congr fun y h => congrArg Subtype.val (dif_pos h)

omit [IsTorusCuspGroup Δ] in
theorem openPartInclusion_apply (x : (TruncatedQuotient Δ)) : (openPartInclusion Δ) x = x.1 := rfl

theorem mem_manifoldInterior_of_mem_openPart {x : (TruncatedQuotient Δ)}
    (hx : (x : (CuspQuotient Δ)) ∈ (openPart Δ)) : x ∈ manifoldInterior 3 (TruncatedQuotient Δ) :=
  (OpenPartialHomeomorph.mem_manifoldInterior_iff (openPartInclusion Δ) hx).2
    ((mem_manifoldInterior_cuspQuotient Δ) _)

theorem mem_manifoldBoundary_of_height_eq_three {p : UpperHalfSpace3} {g : SL(2, GaussianInt)}
    (hg : (toSL g • p).height = 3) (hp : proj Δ p ∈ proj Δ '' truncatedSet) :
    (⟨proj Δ p, hp⟩ : (TruncatedQuotient Δ)) ∈ manifoldBoundary 3 (TruncatedQuotient Δ) := by
  obtain ⟨φ, hφ, hφp, hS⟩ := exists_chart_above Δ g p (by rw [hg]; norm_num)
  obtain ⟨e, he, hev⟩ := exists_subtype_halfSpace_chart φ hS (x := ⟨proj Δ p, hp⟩) hφ
  refine (OpenPartialHomeomorph.mem_manifoldBoundary_iff e he).2
    (mem_manifoldBoundary_halfSpace_iff.2 ?_)
  rw [hev, hφp, hg, sub_self]

theorem mem_manifoldInterior_iff {x : (TruncatedQuotient Δ)} :
    x ∈ manifoldInterior 3 (TruncatedQuotient Δ) ↔ (x : (CuspQuotient Δ)) ∈ (openPart Δ) := by
  refine ⟨fun hx => ?_, mem_manifoldInterior_of_mem_openPart Δ⟩
  obtain ⟨x, p, hp, rfl⟩ := x
  by_contra hlow
  obtain ⟨g, hg⟩ := exists_height_eq_three hp fun h => hlow ⟨p, h, rfl⟩
  exact mem_manifoldBoundary_of_height_eq_three Δ hg _ hx

theorem isTopologicalManifoldWithBoundary_truncatedQuotient :
    IsTopologicalManifoldWithBoundary 3 (TruncatedQuotient Δ) := by
  refine ⟨inferInstance, inferInstance, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hx
  by_cases hlow : p ∈ lowSet 3
  · exact exists_halfSpace_chart_of_mem_manifoldInterior
      (mem_manifoldInterior_of_mem_openPart Δ ⟨p, hlow, rfl⟩)
  · obtain ⟨g, hg⟩ := exists_height_eq_three hp hlow
    obtain ⟨φ, hφ, -, hS⟩ := exists_chart_above Δ g p (by rw [hg]; norm_num)
    obtain ⟨e, he, -⟩ := exists_subtype_halfSpace_chart φ hS (x := ⟨proj Δ p, ⟨p, hp, rfl⟩⟩) hφ
    exact ⟨e, he⟩

/-- A height change in every cusp, on the congruence quotient. -/
def cuspMapQuotient (f : ℝ → ℝ) : (CuspQuotient Δ) → (CuspQuotient Δ) :=
  Quotient.lift (fun p => proj Δ (cuspMap f p)) fun p q h => by
    obtain ⟨δ, hδ, rfl⟩ := (proj_eq_proj Δ).1 (Quotient.sound' (s₁ := MulAction.orbitRel _ _) h)
    exact (proj_eq_proj Δ).2
      ⟨δ, hδ, ((IsTorusCuspGroup.isGaussianIsometry δ hδ).cuspMap_apply f q).symm⟩

theorem continuousAt_cuspMapQuotient {f : ℝ → ℝ} {p : UpperHalfSpace3}
    (h : ContinuousAt (cuspMap f) p) : ContinuousAt (cuspMapQuotient Δ f) (proj Δ p) := by
  rw [ContinuousAt, ← map_nhds_proj Δ, tendsto_map'_iff]
  exact ((continuous_proj Δ).continuousAt.comp h :)

/-- Stretching heights in `(1, 3)` onto `(1, ∞)`. -/
def stretch (t : ℝ) : ℝ := 2 / (3 - t)

/-- The inverse of `stretch`. -/
def shrink (t : ℝ) : ℝ := 3 - 2 / t

theorem shrink_mem {t : ℝ} (ht : 1 < t) : 1 < shrink t ∧ shrink t < 3 := by
  have h : 2 / t < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have : 0 < 2 / t := by positivity
  exact ⟨by simp only [shrink]; linarith, by simp only [shrink]; linarith⟩

theorem one_lt_stretch {t : ℝ} (h1 : 1 < t) (h3 : t < 3) : 1 < stretch t := by
  rw [stretch, lt_div_iff₀ (by linarith)]
  linarith

theorem cuspMap_shrink_mem (p : UpperHalfSpace3) : cuspMap shrink p ∈ lowSet 3 := by
  intro g
  by_cases h : ∀ g, (toSL g • p).height ≤ 1
  · rw [cuspMap_of_forall shrink h]
    linarith [h g]
  · obtain ⟨g₀, hg₀⟩ := not_forall.1 h
    rw [not_le] at hg₀
    have h0 : (toSL g₀ • cuspMap shrink p).height = shrink (toSL g₀ • p).height := by
      rw [smul_cuspMap_height _ hg₀, max_eq_left (shrink_mem hg₀).1.le]
    rcases le_or_gt (toSL g • cuspMap shrink p).height 1 with hle | hlt
    · linarith
    · rw [height_eq_of_one_lt (by rw [h0]; exact (shrink_mem hg₀).1) hlt, h0]
      exact (shrink_mem hg₀).2

/-- The open part is homeomorphic to the whole quotient, by stretching the cusps. -/
def stretchHomeomorph : (openPart Δ) ≃ₜ (CuspQuotient Δ) where
  toFun x := cuspMapQuotient Δ stretch x
  invFun y := ⟨cuspMapQuotient Δ shrink y, by
    obtain ⟨p, rfl⟩ := (proj_surjective Δ) y
    exact ⟨_, cuspMap_shrink_mem p, rfl⟩⟩
  left_inv := fun ⟨x, hx⟩ => by
    obtain ⟨p, hp, rfl⟩ := hx
    refine Subtype.ext (congrArg (proj Δ) (cuspMap_cuspMap stretch shrink p fun g hg => ?_))
    refine ⟨one_lt_stretch hg (hp g), ?_⟩
    have : 3 - (toSL g • p).height ≠ 0 := by linarith [hp g]
    simp only [stretch, shrink]
    field_simp
    ring
  right_inv y := by
    obtain ⟨p, rfl⟩ := (proj_surjective Δ) y
    refine congrArg (proj Δ) (cuspMap_cuspMap shrink stretch p fun g hg => ⟨(shrink_mem hg).1, ?_⟩)
    have : (toSL g • p).height ≠ 0 := by linarith
    simp only [stretch, shrink]
    field_simp
    ring
  continuous_toFun := continuous_iff_continuousAt.2 fun ⟨x, hx⟩ => by
    obtain ⟨p, hp, rfl⟩ := hx
    refine (continuousAt_cuspMapQuotient Δ (continuousAt_cuspMap p ?_ ?_ fun g _ => ?_)).comp_of_eq
      continuous_subtype_val.continuousAt rfl
    · norm_num [stretch]
    · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith [hp g])
  continuous_invFun := (continuous_iff_continuousAt.2 fun y => by
    obtain ⟨p, rfl⟩ := (proj_surjective Δ) y
    refine continuousAt_cuspMapQuotient Δ (continuousAt_cuspMap p ?_ ?_ fun g hg => ?_)
    · norm_num [shrink]
    · exact continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)
    · exact continuousAt_const.sub (continuousAt_const.div continuousAt_id
        (by linarith))).subtype_mk fun y => by
    obtain ⟨p, rfl⟩ := (proj_surjective Δ) y
    exact ⟨_, cuspMap_shrink_mem p, rfl⟩

/-- The interior of the truncated quotient is homeomorphic to the quotient. -/
def interiorHomeomorph : manifoldInterior 3 (TruncatedQuotient Δ) ≃ₜ (CuspQuotient Δ) :=
  Homeomorph.trans
    { toFun := fun x => ⟨x.1.1, (mem_manifoldInterior_iff Δ).1 x.2⟩
      invFun := fun x => ⟨⟨x.1, image_mono lowSet_subset_truncatedSet x.2⟩,
        (mem_manifoldInterior_iff Δ).2 x.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
    (stretchHomeomorph Δ)

theorem isFiniteVolume_interior_truncatedQuotient :
    IsFiniteVolumeHyperbolicThreeManifold (manifoldInterior 3 (TruncatedQuotient Δ)) :=
  let ⟨K, _, hK⟩ := IsTorusCuspGroup.exists_finiteIndex (Δ := Δ)
  let ⟨v, _, hv⟩ := exists_pos_hasHyperbolicVolume_of_finite_index
    (isUniformizingGroup_of_isTorusCuspGroup Δ) K hK
  ⟨v, hv.congr (interiorHomeomorph Δ).symm⟩

end UpperHalfSpace3.Gaussian

end Canon

end
