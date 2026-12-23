import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Handlebody
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.HandlebodySweep
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SpaceComplementMap
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# The skein module of the exterior comes from the thickened disc

A framed link in the exterior of the model knot is moved by general position off the outer circle
and the segment above the middle of the bottom arc, swept off the band outside the arc and pushed
towards the inner circle. So every skein of the exterior comes from the thickened twice-punctured
disc around the chord.

## Main results

* `Canon.PretzelTwoThree.exists_isIsotopic_map_handlebodyEmbedding`
* `Canon.PretzelTwoThree.surjective_map_handlebodyEmbedding`
-/

noncomputable section

open Real Set Function Module
open scoped Manifold ContDiff Topology
open Canon.Skein (twicePuncturedDisc thickeningOrientation unitLoop_eq)
open Canon.Skein.TwicePuncturedDisc (discModel)

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℤ}

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- The point of the outer circle at the angle `t`. -/
def outerPoint (t : ℝ) : SphereThree :=
  SphereThree.mk' !₂[0, 0, cos (2 * π * t), sin (2 * π * t)] (by simp)

/-- The point at the angle `φ` of the great circle through the middle of the bottom arc and the
point of the outer circle above it. -/
def segmentPoint (φ : ℝ) : SphereThree :=
  SphereThree.mk' !₂[-cos φ, 0, -sin φ, 0] (by simp)

lemma contMDiff_outerPoint : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ outerPoint := by
  refine (contDiff_euclidean.2 fun i => ?_ : ContDiff ℝ ∞ fun t : ℝ =>
    (!₂[0, 0, cos (2 * π * t), sin (2 * π * t)] : EuclideanSpace ℝ (Fin 4))).contMDiff
      |>.codRestrict_sphere _
  fin_cases i <;> simp <;> fun_prop

lemma contMDiff_segmentPoint : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ segmentPoint := by
  refine (contDiff_euclidean.2 fun i => ?_ : ContDiff ℝ ∞ fun φ : ℝ =>
    (!₂[-cos φ, 0, -sin φ, 0] : EuclideanSpace ℝ (Fin 4))).contMDiff.codRestrict_sphere _
  fin_cases i <;> simp <;> fun_prop

lemma le_of_mem_sphereImage {x : SphereThree} (hx : x ∈ (modelKnot n).1.sphereImage) :
    (pairCoord x.1).1 ≠ 0 ∧ ‖(pairCoord x.1).2‖ ≤ 19 / 20 := by
  obtain ⟨q, hq, rfl⟩ := hx
  refine ⟨modelKnot_image_subset_spaceDomain hq, ?_⟩
  obtain ⟨φ, -, e⟩ := mem_image_modelKnot_iff.1 hq
  show ‖(spacePair q).2‖ ≤ _
  rw [e, pairCoord_modelVector]
  simpa [torusPair, Skein.norm_unitLoop] using abs_knotRadius_le φ

lemma outerPoint_notMem (t : ℝ) : outerPoint t ∉ (modelKnot n).1.sphereImage := fun h =>
  (le_of_mem_sphereImage h).1 (by simp [outerPoint, SphereThree.mk', pairCoord])

lemma norm_snd_segmentPoint (φ : ℝ) :
    ‖(pairCoord (segmentPoint φ).1).2‖ = |sin φ| := by
  simp [segmentPoint, SphereThree.mk', pairCoord, Complex.norm_def, Complex.normSq_apply,
    sqrt_mul_self_eq_abs]

/-- A framed link of the exterior is isotopic to one off the outer circle and the segment above
the middle of the bottom arc. -/
lemma exists_isIsotopic_offSegment (L : FramedLink (𝓡 3) (modelKnot n).sphereComplement) :
    ∃ L' : FramedLink (𝓡 3) (modelKnot n).sphereComplement, L.IsIsotopic L' ∧
      ∀ p ∈ L'.image, (pairCoord p.1.1).1 ≠ 0 ∧ (19 / 20 < ‖(pairCoord p.1.1).2‖ →
        pairCoord p.1.1 ≠ torusPair (1 / 2, 1 / 2) ‖(pairCoord p.1.1).2‖) := by
  set φ₀ := arcsin (19 / 20) with hφ₀
  have hφ₀s : sin φ₀ = 19 / 20 := sin_arcsin (by norm_num) (by norm_num)
  have hφ₀0 : 0 ≤ φ₀ := arcsin_nonneg.2 (by norm_num)
  have hφ₀1 : φ₀ < π / 2 := arcsin_lt_pi_div_two.2 (by norm_num)
  set S : Set SphereThree := Subtype.val '' L.image with hS
  have hSc : IsCompact S := (FramedLink.isCompact_image L).image continuous_subtype_val
  have hend : segmentPoint φ₀ ∉ S := by
    rintro ⟨p, -, e⟩
    refine p.2 ⟨pairPoint (capPair (1 / 2) (knotRadius (1 / 2))),
      pairPoint_capPair_mem ⟨by norm_num, by norm_num⟩, ?_⟩
    have hh : knotRadius (1 / 2) ∈ Ico (0 : ℝ) 1 := by
      rw [knotRadius_half]; constructor <;> norm_num
    have hq : 0 ≤ √(1 - knotRadius (1 / 2) ^ 2) := sqrt_nonneg _
    have hz : spacePair (pairPoint (capPair (1 / 2) (knotRadius (1 / 2)))) =
        capPair (1 / 2) (knotRadius (1 / 2)) :=
      spacePair_pairPoint (torusPair_mem hh.1 hh.2 _).1 (by
        simp only [capPair, torusPair, norm_mul, Complex.norm_real, Skein.norm_unitLoop, mul_one,
          norm_of_nonneg hq, norm_of_nonneg hh.1]
        rw [sq_sqrt (by nlinarith [hh.1, hh.2])]
        ring)
    refine Subtype.ext ?_
    rw [← pairVector_pairCoord (toSphereThree _).1, ← spacePair, hz, e]
    have hc : cos φ₀ = √(1 - (19 / 20) ^ 2) := cos_arcsin _
    rw [capPair, capAngle_half, knotRadius_half, pairVector]
    ext i
    fin_cases i <;>
      simp [torusPair, segmentPoint, SphereThree.mk', unitLoop_eq, hc, hφ₀s,
        show 2 * π * (2 : ℝ)⁻¹ = π by ring]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hSc.isClosed.isOpen_compl.preimage contMDiff_segmentPoint.continuous) φ₀ hend
  set φ₁ := min (φ₀ + ε / 2) (π / 2) with hφ₁
  have h01 : φ₀ < φ₁ := lt_min (by linarith) hφ₀1
  set V : Set (modelKnot n).sphereComplement :=
    {p | p.1 ∉ segmentPoint '' Icc φ₀ φ₁} with hV
  have hVo : IsOpen V :=
    ((isCompact_Icc.image contMDiff_segmentPoint.continuous).isClosed.isOpen_compl
    |>.preimage continuous_subtype_val)
  have hLV : L.image ⊆ V := fun p hp => by
    rintro ⟨φ, hφ, e⟩
    refine hball (?_ : φ ∈ Metric.ball φ₀ ε) ⟨p, hp, e.symm⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hφ.1, hφ.2, min_le_left (φ₀ + ε / 2) (π / 2)]
  set sweep : ℝ → ℝ := fun t => (φ₁ + π / 2) / 2 + (π / 2 - φ₁) / 2 * cos (2 * π * t)
  have hsweep : ∀ t, sweep t ∈ Icc φ₁ (π / 2) := fun t => by
    have hle : φ₁ ≤ π / 2 := min_le_right _ _
    have h1 := neg_one_le_cos (2 * π * t)
    have h2 := cos_le_one (2 * π * t)
    constructor <;> simp only [sweep] <;> nlinarith
  have hseg : ∀ t, segmentPoint (sweep t) ∉ (modelKnot n).1.sphereImage := fun t h => by
    have h1 := (le_of_mem_sphereImage h).2
    rw [norm_snd_segmentPoint] at h1
    have h2 : sin φ₀ < sin (sweep t) := sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [pi_pos]) (hsweep t).2 (by linarith [(hsweep t).1])
    linarith [le_abs_self (sin (sweep t))]
  set k : Bool → ℝ → (modelKnot n).sphereComplement := fun b t =>
    if b then ⟨segmentPoint (sweep t), hseg t⟩ else ⟨outerPoint t, outerPoint_notMem t⟩ with hk
  have hks : ∀ b, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k b) := fun b t => by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ t).1 ?_
    cases b
    · exact contMDiff_outerPoint t
    · exact contMDiff_segmentPoint.comp (by
        refine (?_ : ContDiff ℝ ∞ sweep).contMDiff
        simp only [sweep]; fun_prop) t
  have hper : ∀ b, Periodic (k b) 1 := fun b t => by
    cases b <;>
      simp [hk, sweep, outerPoint, mul_add, cos_add_two_pi, sin_add_two_pi]
  obtain ⟨L', hiso, hL'V, hd⟩ :=
    Skein.exists_isotopic_disjoint finrank_euclideanSpace_fin L hks hper hVo hLV
  refine ⟨L', hiso, fun p hp => ?_⟩
  have hne : ∀ b t, k b t ≠ p := fun b t e => disjoint_left.1 (hd b) hp ⟨t, e⟩
  have hS := SphereThree.sq_sum_eq_one p.1
  refine ⟨fun h => ?_, fun hr h => ?_⟩
  · have h0 : p.1.1 0 = 0 := by simpa [pairCoord] using congrArg Complex.re h
    have h1 : p.1.1 1 = 0 := by simpa [pairCoord] using congrArg Complex.im h
    obtain ⟨t, ht⟩ := Skein.exists_unitLoop_eq (w := (pairCoord p.1.1).2) (by
      rw [Complex.norm_def, Complex.normSq_apply, sqrt_eq_one]
      simp [pairCoord]
      rw [h0, h1] at hS
      linarith)
    refine hne false t (Subtype.ext (Subtype.ext ?_))
    have e2 := congrArg Complex.re ht
    have e3 := congrArg Complex.im ht
    simp [unitLoop_eq, Complex.exp_re, Complex.exp_im, pairCoord] at e2 e3
    ext i
    fin_cases i <;> simp [hk, outerPoint, SphereThree.mk', h0, h1, e2, e3]
  · set r := ‖(pairCoord p.1.1).2‖
    have hr1 : r ≤ 1 := by
      have : r ^ 2 ≤ 1 := by
        simp [r, Complex.sq_norm, Complex.normSq_apply, pairCoord]
        nlinarith [sq_nonneg (p.1.1 0), sq_nonneg (p.1.1 1)]
      nlinarith
    set φ := arcsin r
    have hφs : sin φ = r := sin_arcsin (by linarith) hr1
    have hφc : cos φ = √(1 - r ^ 2) := cos_arcsin _
    have hφ : φ₀ ≤ φ ∧ φ ≤ π / 2 := ⟨monotone_arcsin hr.le, arcsin_le_pi_div_two _⟩
    have hp' : segmentPoint φ = p.1 := Subtype.ext <| by
      rw [← pairVector_pairCoord p.1.1, h, pairVector]
      ext i
      fin_cases i <;>
        simp [torusPair, segmentPoint, SphereThree.mk', unitLoop_eq, hφs, hφc,
          show 2 * π * (2 : ℝ)⁻¹ = π by ring]
    rcases le_or_gt φ φ₁ with a | a
    · exact hL'V hp ⟨φ, ⟨hφ.1, a⟩, hp'⟩
    have hpos : 0 < π / 2 - φ₁ := by linarith [hφ.2]
    refine hne true (arccos ((2 * φ - φ₁ - π / 2) / (π / 2 - φ₁)) / (2 * π)) (Subtype.ext ?_)
    rw [← hp']
    show segmentPoint (sweep _) = _
    congr 1
    simp only [sweep]
    rw [mul_div_cancel₀ _ two_pi_pos.ne', cos_arccos (by rw [le_div_iff₀ hpos]; linarith)
      (by rw [div_le_one hpos]; linarith [hφ.2])]
    have key : ∀ d x : ℝ, d ≠ 0 → d / 2 * (x / d) = x / 2 := fun d x h => by field_simp
    rw [key _ _ hpos.ne']
    ring

/-- Every framed link in the exterior of the model knot is isotopic to the image of a link in the
thickened disc around the chord. -/
theorem exists_isIsotopic_map_handlebodyEmbedding (n : ℤ)
    (L : FramedLink (𝓡 3) (modelKnot n).sphereComplement) :
    ∃ L' : FramedLink discModel (twicePuncturedDisc × openUnitInterval),
      L.IsIsotopic (L'.map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
        (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv) := by
  obtain ⟨L₁, hiso₁, hL₁⟩ := exists_isIsotopic_offSegment L
  have hpole : ∀ p ∈ L₁.image, p.1 ≠ SphereThree.northPole := fun p hp e => by
    refine (hL₁ p hp).1 ?_
    rw [e]
    simp [SphereThree.northPole, SphereThree.mk', pairCoord]
  set K := (modelKnot n).1.image with hKdef
  have hKc : IsClosed K := (modelKnot n).1.isCompact_image.isClosed
  set C : Set E := ofSphereThree '' (Subtype.val '' L₁.image)
  have hC : IsCompact C := ((FramedLink.isCompact_image L₁).image
    continuous_subtype_val).image_of_continuousOn (continuousOn_ofSphereThree.mono (by
      rintro _ ⟨p, hp, rfl⟩; exact hpole p hp))
  have hC' : ∀ q ∈ C, ∃ p ∈ L₁.image, toSphereThree q = p.1 := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, toSphereThree_ofSphereThree (hpole p hp)⟩
  obtain ⟨φ, hφK, hφd, hφC⟩ := exists_bandSweep n hC
    (fun q hq => by
      obtain ⟨p, hp, e⟩ := hC' q hq
      show (spacePair q).1 ≠ 0
      rw [spacePair, e]
      exact (hL₁ p hp).1)
    (disjoint_left.2 fun q hq hqK => by
      obtain ⟨p, -, e⟩ := hC' q hq
      exact p.2 ⟨q, hqK, e⟩)
    fun q hq => by
      obtain ⟨p, hp, e⟩ := hC' q hq
      rw [spacePair, e]
      exact (hL₁ p hp).2
  have hfix : ∀ t, MapsTo (φ.toFun t) ((spaceDomain : Set E) \ K) Kᶜ := fun t q hq h => by
    have := congrArg (φ.invFun t) (hφK t _ h)
    rw [φ.left_inv, φ.left_inv] at this
    exact hq.2 (this ▸ h)
  obtain ⟨L₂, hiso₂, hL₂⟩ := Knot.exists_isIsotopic_spaceMap_family (K := modelKnot n)
    (U := ⟨(spaceDomain : Set E) \ K, spaceDomain.2.sdiff hKc⟩) L₁
    (fun p hp => by
      have hq : toSphereThree (ofSphereThree p.1) = p.1 :=
        toSphereThree_ofSphereThree (hpole p hp)
      refine ⟨ofSphereThree p.1, ⟨?_, fun h => p.2 ⟨_, h, hq⟩⟩, hq⟩
      show (spacePair _).1 ≠ 0
      rw [spacePair, hq]
      exact (hL₁ p hp).1)
    hfix φ.smooth.contDiffOn (fun t x _ => (φ.smooth_inv_at t).contDiffAt)
    (fun t x _ => φ.left_inv t x) fun x _ => φ.map_zero x
  have hL₂' : ∀ p ∈ L₂.image, ∃ q ∈ (spaceDomain : Set E) \ (capBand ∪ K),
      toSphereThree q = p.1 := fun p hp => by
    obtain ⟨q, -, ⟨p₀, hp₀, e⟩, hq⟩ := hL₂ p hp
    refine ⟨φ.toFun 1 q, hφC ⟨p₀.1, mem_image_of_mem _ hp₀, ?_⟩, hq⟩
    rw [← e, ofSphereThree_toSphereThree]
  obtain ⟨L₃, hiso₃, hL₃⟩ := Knot.exists_isIsotopic_spaceMap_family (K := modelKnot n)
    (U := ⟨(spaceDomain : Set E) \ (capBand ∪ K), spaceDomain.2.sdiff
      (isClosed_capBand.union hKc)⟩) L₂
    (fun p hp => hL₂' p hp) (h := pushMap n) (g := pullMap n)
    (fun t q hq => pushMap_notMem hq.1 (fun h => hq.2 (.inr h)) (fun h => hq.2 (.inl h)) t)
    (fun x hx => (contDiffAt_pushMap hx.2.1).contDiffWithinAt)
    (fun t x hx => contDiffAt_pullMap t hx.1) (fun t x hx => pullMap_pushMap t hx.1)
    fun x hx => pushMap_zero hx.1
  obtain ⟨L', hL'⟩ := FramedLink.exists_map_eq (contMDiff_handlebodyEmbedding n)
    (injective_handlebodyEmbedding n)
    (fun x => (isOrientationPreserving_handlebodyEmbedding n x).bijective) L₃ (by
      rw [range_handlebodyEmbedding]
      intro p hp
      obtain ⟨q, hq, -, e⟩ := hL₃ p hp
      show p.1.1 2 ^ 2 + p.1.1 3 ^ 2 < _
      rw [← e]
      have hn : (toSphereThree (pushMap n 1 q)).1 2 ^ 2 + (toSphereThree (pushMap n 1 q)).1 3 ^ 2 =
          ‖(spacePair (pushMap n 1 q)).2‖ ^ 2 := by
        simp [spacePair, pairCoord, Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hn, spacePair_pushMap 1 hq.1, (norm_pushPair 1 _).1]
      have h0 := norm_nonneg (spacePair q).2
      have h1 := pushRadius_one_lt (spacePair_mem hq.1).2.le
      have h2 : 0 ≤ pushRadius 1 ‖(spacePair q).2‖ := by
        rw [← (norm_pushPair (n := n) 1 _).1]; exact norm_nonneg _
      nlinarith)
  refine ⟨L', ?_⟩
  rw [hL']
  exact .trans _ _ _ hiso₁ (.trans _ _ _ hiso₂ hiso₃)

/-- Every skein of the exterior of the model knot comes from the thickened disc around the
chord. -/
theorem surjective_map_handlebodyEmbedding (n : ℤ) (R : Type*) [CommRing R] (A : Rˣ) :
    Surjective (SkeinModule.map R A (contMDiff_handlebodyEmbedding n)
      (injective_handlebodyEmbedding n) (isOrientationPreserving_handlebodyEmbedding n)) := by
  intro x
  induction x using SkeinModule.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hadd u v hu hv =>
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    exact ⟨a + b, map_add _ _ _⟩
  | hmk r L =>
    obtain ⟨L', h⟩ := exists_isIsotopic_map_handlebodyEmbedding n L
    exact ⟨r • SkeinModule.mk _ R A L', by
      rw [map_smul, SkeinModule.map_mk, SkeinModule.mk_eq_mk_of_isIsotopic h]⟩

end Canon.PretzelTwoThree

end
