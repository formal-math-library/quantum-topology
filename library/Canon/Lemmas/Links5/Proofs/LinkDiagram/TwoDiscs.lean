/-
Two round discs of a surface in standard position in a disc of the surface.
-/
import Canon.Lemmas.FloerAnalysis.BP.BandPants
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps
import Canon.Lemmas.Links5.Proofs.LinkDiagram.CirclePencil
import Canon.Lemmas.Links5.Proofs.LinkDiagram.Crescent

/-!
# Two discs in a disc of a surface

Two closed discs in a chart of a surface whose boundary circles meet in exactly two points are, in a
suitable disc of the surface inside any neighbourhood of the two, the discs of radius one about
`± 1 / 2`.  Three marked points, one in the lens and one in each crescent, can be put at `0`, `-1`
and `1`.

## Main definitions

* `Links5.twoDiscs`, `Links5.lens`, `Links5.lowerCrescent`, `Links5.upperCrescent`: the standard
  picture.
* `Links5.CarriesPicture`: a map carries the two discs of the picture to given discs.

## Main results

* `Links5.exists_isDisc_carriesPicture`: the two discs in standard position.
* `Links5.exists_isDisc_marked`: the marked points.
-/

open Set Metric Complex Function Topology Filter
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Links5

open FloerAnalysis FloerAnalysis.BP

/-- The two closed discs of the standard picture. -/
def twoDiscs : Set ℂ := closedBall (-(1 / 2) : ℂ) 1 ∪ closedBall (1 / 2 : ℂ) 1

/-- The two discs are compact. -/
theorem isCompact_twoDiscs : IsCompact twoDiscs :=
  (isCompact_closedBall _ _).union (isCompact_closedBall _ _)

/-- The two discs are star-shaped about the origin. -/
theorem starConvex_twoDiscs : StarConvex ℝ 0 twoDiscs :=
  ((convex_closedBall _ _).starConvex (by simp; norm_num)).union
    ((convex_closedBall _ _).starConvex (by simp; norm_num))

/-- The disc of radius two is squeezed into any neighbourhood of the two discs. -/
theorem exists_squeeze {V : Set ℂ} (hV : IsOpen V) (hKV : twoDiscs ⊆ V) :
    ∃ θ : ℂ → ℂ, ContDiff ℝ ∞ θ ∧ Injective θ ∧ (∀ z, 0 < (fderiv ℝ θ z).det) ∧
      (∀ z ∈ twoDiscs, θ z = z) ∧ MapsTo θ (closedBall 0 2) V := by
  have h0 : (0 : ℂ) ∈ V := hKV (Or.inl (by simp; norm_num))
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV 0 h0
  set ε : ℝ := min 1 (δ / 3)
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  set r : ℝ → ℝ := fun s => 1 - Real.smoothTransition s * (1 - ε) with hr
  have hr01 : ∀ s, 0 < r s ∧ r s ≤ 1 := fun s => by
    have h2 := mul_le_of_le_one_left (sub_nonneg.2 hε1) (Real.smoothTransition.le_one s)
    have h3 := mul_nonneg (Real.smoothTransition.nonneg s) (sub_nonneg.2 hε1)
    constructor <;> simp only [hr] <;> linarith
  have hrc : ContDiff ℝ ∞ r :=
    contDiff_const.sub (Real.smoothTransition.contDiff.mul contDiff_const)
  have hdε : ∀ (t : ℝ) (y : ℂ), fderiv ℝ (fun y : ℂ => t • y) y = t • ContinuousLinearMap.id ℝ ℂ :=
    fun t y => ((hasFDerivAt_id y).const_smul t).fderiv
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (f := fun s (y : ℂ) => r s • y) (W := univ) (V := ∅) isCompact_twoDiscs
    isOpen_univ (subset_univ _)
    ((hrc.comp contDiff_fst).smul contDiff_snd).contDiffOn
    (fun y _ => by simp [hr, Real.smoothTransition.zero]) hV
    isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ => (smul_right_injective ℂ (hr01 s).1.ne').injOn)
    (fun s _ y _ => by
      rw [hdε]
      exact bijective_of_det_ne_zero (by simp [ContinuousLinearMap.det, (hr01 s).1.ne']))
    (fun s _ y hy => Or.inl (hKV (starConvex_twoDiscs.smul_mem hy (hr01 s).1.le (hr01 s).2)))
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨fun z => Θ' 1 (ε • z), (hΘ'.contDiff 1).comp (contDiff_id.const_smul ε),
    (LeftInverse.injective fun z => (hinv 1 z).2).comp (smul_right_injective ℂ hε0.ne'),
    fun z => ?_, fun z hz => ?_, fun z hz => hΘ'.mapsTo 1 (hδV ?_)⟩
  · have h := fderiv_comp z ((hΘ'.contDiff 1).differentiable (by simp) (ε • z))
      ((differentiable_id.const_smul ε) z)
    refine lt_of_lt_of_eq (mul_pos (hΘ'.det_fderiv_pos 1 (ε • z)) ?_)
      ((congrArg ContinuousLinearMap.det h).trans (det_comp _ _)).symm
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det (hdε ε z)).symm
    rw [det_eq_im_conj_mul]
    simp [hε0]
  · have h := (eventually_nhdsSet_iff_forall.1 hev z hz).self_of_nhds 1
    have h1 : Θ 1 z = ε • z := h.trans (by simp [hτ1, hr, Real.smoothTransition.one])
    show Θ' 1 (ε • z) = z
    rw [← h1, (hinv 1 z).1]
  · rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε0.le]
    nlinarith [min_le_right (1 : ℝ) (δ / 3), norm_nonneg z]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The map `φ` carries the two discs of the standard picture to the discs `A` and `B` with closures
`A'` and `B'`. -/
def CarriesPicture (φ : ℂ → S) (A A' B B' : Set S) : Prop :=
  φ '' ball (-(1 / 2) : ℂ) 1 = A ∧ φ '' closedBall (-(1 / 2) : ℂ) 1 = A' ∧
    φ '' ball (1 / 2 : ℂ) 1 = B ∧ φ '' closedBall (1 / 2 : ℂ) 1 = B'

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The picture does not change when the map is composed with one that fixes the two discs. -/
theorem CarriesPicture.comp {φ : ℂ → S} {A A' B B' : Set S} (h : CarriesPicture φ A A' B B')
    {θ : ℂ → ℂ} (hθ : ∀ z ∈ twoDiscs, θ z = z) : CarriesPicture (φ ∘ θ) A A' B B' := by
  have key : ∀ T ⊆ twoDiscs, (φ ∘ θ) '' T = φ '' T := fun T hT =>
    image_congr fun z hz => congrArg φ (hθ z (hT hz))
  exact ⟨(key _ fun _ hz => Or.inl (ball_subset_closedBall hz)).trans h.1,
    (key _ subset_union_left).trans h.2.1,
    (key _ fun _ hz => Or.inr (ball_subset_closedBall hz)).trans h.2.2.1,
    (key _ subset_union_right).trans h.2.2.2⟩

/-- **Two round discs in a chart.**  Two closed discs in a chart of a surface whose boundary circles
meet in two points are the two discs of the standard picture in a disc of the surface, which lies in
a given neighbourhood of the two. -/
theorem exists_isDisc_carriesPicture [IsManifold 𝓘(ℝ, ℂ) ∞ S] {c : OpenPartialHomeomorph S ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {a b : ℂ} {r s : ℝ}
    (hsub : closedBall a r ∪ closedBall b s ⊆ c.target)
    (h2 : (sphere a r ∩ sphere b s).encard = 2) {W : Set S} (hW : IsOpen W)
    (hKW : c.symm '' (closedBall a r ∪ closedBall b s) ⊆ W) :
    ∃ φ O, IsDisc φ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧ φ '' closedBall (0 : ℂ) 2 ⊆ W ∧
      CarriesPicture φ (c.symm '' ball a r) (c.symm '' closedBall a r) (c.symm '' ball b s)
        (c.symm '' closedBall b s) := by
  obtain ⟨Φ, hΦ⟩ := exists_carriesDiscs h2
  set V₀ : Set ℂ := Φ ⁻¹' (c.target ∩ c.symm ⁻¹' W)
  have hV₀ : IsOpen V₀ :=
    (c.symm.isOpen_inter_preimage hW).preimage Φ.continuous
  have hKV₀ : twoDiscs ⊆ V₀ := by
    rintro z (hz | hz)
    · have := (hΦ.1 z).2.2 hz
      exact ⟨hsub (Or.inl this), hKW (mem_image_of_mem _ (Or.inl this))⟩
    · have := (hΦ.2 z).2.2 hz
      exact ⟨hsub (Or.inr this), hKW (mem_image_of_mem _ (Or.inr this))⟩
  have h0 : (0 : ℂ) ∈ twoDiscs := Or.inl (by simp; norm_num)
  set V : Set ℂ := connectedComponentIn V₀ 0
  have hV : IsOpen V := hV₀.connectedComponentIn
  have hVV₀ : V ⊆ V₀ := connectedComponentIn_subset _ _
  have hKV : twoDiscs ⊆ V :=
    (starConvex_twoDiscs.isPathConnected h0).isConnected.isPreconnected.subset_connectedComponentIn
      h0 hKV₀
  set g : ℂ → S := c.symm ∘ Φ
  have hpic : CarriesPicture g (c.symm '' ball a r) (c.symm '' closedBall a r) (c.symm '' ball b s)
      (c.symm '' closedBall b s) := by
    have key : ∀ T T' : Set ℂ, (∀ z, Φ z ∈ T' ↔ z ∈ T) → g '' T = c.symm '' T' := by
      intro T T' h
      rw [image_comp, show T = Φ ⁻¹' T' from Set.ext fun z => (h z).symm,
        show Φ '' (Φ ⁻¹' T') = T' from image_preimage_eq _ Φ.surjective]
    exact ⟨key _ _ fun z => (hΦ.1 z).1, key _ _ fun z => (hΦ.1 z).2, key _ _ fun z => (hΦ.2 z).1,
      key _ _ fun z => (hΦ.2 z).2⟩
  have hcs : ∀ y ∈ c.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm y := fun y hy =>
    (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds hy)
  have hgV : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g V := fun z hz =>
    ((hcs _ (hVV₀ hz).1).comp z Φ.contMDiff.contMDiffAt).contMDiffWithinAt
  have hgi : InjOn g V := c.symm.injOn.comp Φ.injective.injOn fun z hz => (hVV₀ hz).1
  have hgd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) := by
    intro z hz
    have hcm : c.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩
    rw [mfderiv_comp z (hcm.mdifferentiableAt_symm (hVV₀ hz).1)
      (Φ.contMDiff.mdifferentiable (by simp) z)]
    exact (hcm.symm.mfderiv_injective (hVV₀ hz).1).comp
      (Φ.mfderivToContinuousLinearEquiv (by simp) z).injective
  -- a disc on a neighbourhood of the two discs
  obtain ⟨g', V', hg', hKV', hpic', hgW⟩ : ∃ (g' : ℂ → S) (V' : Set ℂ), IsDisc g' V' ∧
      twoDiscs ⊆ V' ∧ CarriesPicture g' (c.symm '' ball a r) (c.symm '' closedBall a r)
        (c.symm '' ball b s) (c.symm '' closedBall b s) ∧ MapsTo g' V' W := by
    have hgW : MapsTo g V W := fun z hz => (hVV₀ hz).2
    rcases isDisc_or_isDisc_conj hV isPreconnected_connectedComponentIn hgV hgi hgd with h | h
    · exact ⟨g, V, h, hKV, hpic, hgW⟩
    · have hconj : ∀ t : ℝ, (conj '' ball (t : ℂ) 1 = ball (t : ℂ) 1) ∧
          conj '' closedBall (t : ℂ) 1 = closedBall (t : ℂ) 1 := fun t => by
        have h1 := conjLIE.image_ball (t : ℂ) 1
        have h2 := conjLIE.image_closedBall (t : ℂ) 1
        simp only [conjLIE_apply, conj_ofReal] at h1 h2
        exact ⟨h1, h2⟩
      have e1 := hconj (-(1 / 2))
      have e2 := hconj (1 / 2)
      push_cast at e1 e2
      refine ⟨g ∘ conj, conj ⁻¹' V, h, fun z hz => hKV ?_, ?_, fun z hz => hgW hz⟩
      · rcases hz with hz | hz
        · exact Or.inl (e1.2 ▸ mem_image_of_mem _ hz)
        · exact Or.inr (e2.2 ▸ mem_image_of_mem _ hz)
      · simp only [CarriesPicture, image_comp, e1, e2]
        exact hpic
  obtain ⟨θ, hθ, hθi, hθd, hθK, hθV⟩ := exists_squeeze hg'.isOpen hKV'
  refine ⟨g' ∘ θ, θ ⁻¹' V', ⟨hg'.isOpen.preimage hθ.continuous,
    hg'.contMDiffOn.comp hθ.contMDiff.contMDiffOn fun _ hz => hz,
    hg'.injOn.comp hθi.injOn fun _ hz => hz, fun z hz => ?_⟩, hθV, ?_, hpic'.comp hθK⟩
  · refine det_mfderiv_comp_pos (hθ.contMDiff.mdifferentiableAt (by simp))
      (hg'.mdifferentiableAt hz) ?_ (hg'.det_pos _ hz)
    rw [mfderiv_eq_fderiv]
    exact hθd z
  · rintro _ ⟨z, hz, rfl⟩
    exact hgW (hθV hz)

/-- A diffeomorphism which moves only points of `U` preserves every set which contains `U` or
misses it. -/
theorem image_eq_of_forall_notMem {X : Type*} (e : X ≃ X) {U T : Set X} (he : ∀ q ∉ U, e q = q)
    (hT : U ⊆ T ∨ Disjoint U T) : e '' T = T := by
  have hU : ∀ q, e q ∈ U ↔ q ∈ U := fun q => by
    by_cases hq : q ∈ U
    · refine iff_of_true (by_contra fun h => ?_) hq
      have := e.injective (he _ h)
      rw [this] at h
      exact h hq
    · rw [he q hq]
  have hT' : ∀ q, e q ∈ T ↔ q ∈ T := fun q => by
    by_cases hq : q ∈ U
    · rcases hT with h | h
      · exact iff_of_true (h ((hU q).2 hq)) (h hq)
      · exact iff_of_false (disjoint_left.1 h ((hU q).2 hq)) (disjoint_left.1 h hq)
    · rw [he q hq]
  ext q
  rw [e.image_eq_preimage_symm, mem_preimage, ← hT', e.apply_symm_apply]

/-- The point `p` of the disc `φ` can be moved to any point `x` of the image of a connected open set
`U` of the plane which contains `p`. -/
theorem exists_isDisc_apply_eq [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℂ) ω S]
    {φ : ℂ → S} {O U : Set ℂ} (hφ : IsDisc φ O) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUO : U ⊆ O) {p : ℂ} (hp : p ∈ U) {x : S} (hx : x ∈ φ '' U) :
    ∃ φ', IsDisc φ' O ∧ φ' p = x ∧ (∀ z ∈ O, z ∉ U → φ' z = φ z) ∧
      ∀ T ⊆ O, U ⊆ T ∨ Disjoint U T → φ' '' T = φ '' T := by
  obtain ⟨e, he, hfix, hep⟩ := exists_diffeomorph_push (hφ.isOpen_image hU hUO)
    (hUc.image φ (hφ.contMDiffOn.continuousOn.mono hUO)) (mem_image_of_mem φ hp) hx
  refine ⟨e ∘ φ, ⟨hφ.isOpen, e.contMDiff.comp_contMDiffOn hφ.contMDiffOn,
    fun a ha b hb h => hφ.injOn ha hb (e.injective h), fun z hz =>
      det_mfderiv_comp_pos (hφ.mdifferentiableAt hz) (e.contMDiff.mdifferentiable (by simp) _)
        (hφ.det_pos z hz) (he _)⟩, hep, fun z hz hzU => hfix _ fun h => hzU ?_, fun T hTO hT => ?_⟩
  · obtain ⟨w, hw, hwz⟩ := h
    rwa [← hφ.injOn (hUO hw) hz hwz]
  · rw [image_comp]
    refine image_eq_of_forall_notMem e.toEquiv hfix (hT.imp (image_mono ·) fun h => ?_)
    exact h.image hφ.injOn hUO hTO

/-- The lens and the two crescents of the standard picture. -/
def lens : Set ℂ := ball (-(1 / 2) : ℂ) 1 ∩ ball (1 / 2 : ℂ) 1

/-- The lower crescent. -/
def lowerCrescent : Set ℂ := ball (-(1 / 2) : ℂ) 1 \ closedBall (1 / 2 : ℂ) 1

/-- The upper crescent. -/
def upperCrescent : Set ℂ := ball (1 / 2 : ℂ) 1 \ closedBall (-(1 / 2) : ℂ) 1

/-- The two discs lie in the disc of radius two. -/
theorem twoDiscs_subset : twoDiscs ⊆ closedBall (0 : ℂ) 2 :=
  union_subset (closedBall_subset_closedBall' (by simp; norm_num))
    (closedBall_subset_closedBall' (by simp; norm_num))

/-- The lens and the crescents are disjoint. -/
theorem disjoint_crescents : Disjoint lens lowerCrescent ∧ Disjoint lens upperCrescent ∧
    Disjoint lowerCrescent upperCrescent :=
  ⟨disjoint_left.2 fun _ h h' => h'.2 (ball_subset_closedBall h.2),
    disjoint_left.2 fun _ h h' => h'.2 (ball_subset_closedBall h.1),
    disjoint_left.2 fun _ h h' => h'.2 (ball_subset_closedBall h.1)⟩

/-- **Marked points of the picture.**  The points `0`, `-1` and `1` of a disc can be moved to any
points in the image of the lens and of the two crescents. -/
theorem exists_isDisc_marked [IsManifold 𝓘(ℝ, ℂ) ∞ S] {φ : ℂ → S} {O : Set ℂ} (hφ : IsDisc φ O)
    (hO : closedBall (0 : ℂ) 2 ⊆ O) {A A' B B' : Set S} (hpic : CarriesPicture φ A A' B B')
    {x y z : S} (hx : x ∈ φ '' lens) (hy : y ∈ φ '' lowerCrescent) (hz : z ∈ φ '' upperCrescent) :
    ∃ φ', IsDisc φ' O ∧ φ' '' closedBall 0 2 = φ '' closedBall 0 2 ∧
      CarriesPicture φ' A A' B B' ∧ φ' 0 = x ∧ φ' (-1) = y ∧ φ' 1 = z := by
  have hsub := twoDiscs_subset.trans hO
  have hl : lens ⊆ twoDiscs := fun _ h => Or.inl (ball_subset_closedBall h.1)
  have hlc : lowerCrescent ⊆ twoDiscs := fun _ h => Or.inl (ball_subset_closedBall h.1)
  have huc : upperCrescent ⊆ twoDiscs := fun _ h => Or.inr (ball_subset_closedBall h.1)
  obtain ⟨d1, d2, d3⟩ := disjoint_crescents
  obtain ⟨φ₁, h1, h1p, h1f, h1T⟩ := exists_isDisc_apply_eq hφ (isOpen_ball.inter isOpen_ball)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected (hl.trans hsub) (p := 0)
    (by simp; norm_num) hx
  obtain ⟨φ₂, h2, h2p, h2f, h2T⟩ := exists_isDisc_apply_eq h1
    (isOpen_ball.sdiff isClosed_closedBall) isPreconnected_crescent (hlc.trans hsub) (p := -1)
    (by simp [dist_eq_norm]; norm_num) (x := y) (by
      have := h1T lowerCrescent (hlc.trans hsub) (Or.inr d1)
      exact this ▸ hy)
  obtain ⟨φ₃, h3, h3p, h3f, h3T⟩ := exists_isDisc_apply_eq h2
    (isOpen_ball.sdiff isClosed_closedBall) isPreconnected_crescent' (huc.trans hsub) (p := 1)
    (by simp [dist_eq_norm]; norm_num) (x := z) (by
      show z ∈ φ₂ '' upperCrescent
      rw [h2T upperCrescent (huc.trans hsub) (Or.inr d3),
        h1T upperCrescent (huc.trans hsub) (Or.inr d2)]
      exact hz)
  have hT : ∀ T ⊆ O, lens ⊆ T ∨ Disjoint lens T → lowerCrescent ⊆ T ∨ Disjoint lowerCrescent T →
      upperCrescent ⊆ T ∨ Disjoint upperCrescent T → φ₃ '' T = φ '' T := fun T hTO t1 t2 t3 =>
    (h3T T hTO t3).trans ((h2T T hTO t2).trans (h1T T hTO t1))
  have m0 : (0 : ℂ) ∈ lens := by simp [lens]; norm_num
  have m1 : (-1 : ℂ) ∈ lowerCrescent := by simp [lowerCrescent, dist_eq_norm]; norm_num
  refine ⟨φ₃, h3, hT _ hO (Or.inl (hl.trans twoDiscs_subset)) (Or.inl (hlc.trans twoDiscs_subset))
    (Or.inl (huc.trans twoDiscs_subset)), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, h3p⟩
  · rw [← hpic.1]
    exact hT _ (fun _ h => hsub (Or.inl (ball_subset_closedBall h))) (Or.inl inter_subset_left)
      (Or.inl sdiff_subset) (Or.inr (disjoint_left.2 fun _ h h' => h.2 (ball_subset_closedBall h')))
  · rw [← hpic.2.1]
    exact hT _ (subset_union_left.trans hsub) (Or.inl fun _ h => ball_subset_closedBall h.1)
      (Or.inl fun _ h => ball_subset_closedBall h.1) (Or.inr (disjoint_left.2 fun _ h h' => h.2 h'))
  · rw [← hpic.2.2.1]
    exact hT _ (fun _ h => hsub (Or.inr (ball_subset_closedBall h))) (Or.inl inter_subset_right)
      (Or.inr (disjoint_left.2 fun _ h h' => h.2 (ball_subset_closedBall h'))) (Or.inl sdiff_subset)
  · rw [← hpic.2.2.2]
    exact hT _ (subset_union_right.trans hsub) (Or.inl fun _ h => ball_subset_closedBall h.2)
      (Or.inr (disjoint_left.2 fun _ h h' => h.2 h')) (Or.inl fun _ h => ball_subset_closedBall h.1)
  · rw [h3f 0 (hsub (hl m0)) (disjoint_left.1 d2 m0), h2f 0 (hsub (hl m0)) (disjoint_left.1 d1 m0),
      h1p]
  · rw [h3f (-1) (hsub (hlc m1)) (disjoint_left.1 d3 m1), h2p]

end Links5
