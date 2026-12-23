/-
Lemmas only: the disks of the rounded structure in the two bigons of the crossed diagram.
-/
import Canon.Lemmas.FloerTheory.SuturedShellSigns.EmbeddedBigon
import Canon.Models.FloerTheory.SuturedShellSigns.RoundedData

/-!
# The disks in the bigons

For the structure pulled back by a rounding diffeomorphism each bigon of the crossed diagram is
the image of the bigon of the plane under an embedding that carries `i` to the structure.  A
holomorphic disk whose class avoids the outer regions and the other bigon lies in the closed
bigon, so it is a translate of this image.

## Main results

* `FloerTheory.SuturedShellSigns.RoundedDisks.bigonImage_mem`: the image is a holomorphic disk.
* `FloerTheory.SuturedShellSigns.RoundedDisks.mem_closedBigon_bigonImage`: it lies in the bigon.
* `FloerTheory.SuturedShellSigns.RoundedDisks.isTranslate_bigonImage`: uniqueness.
* `FloerTheory.SuturedShellSigns.RoundedDisks.diskSign_bigonImage`: the sign is `1` or `-1`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer HeegaardFloer.ModuliTransport Sutured Sutured.Shell
open FloerTheory.SuturedShellCount
open FloerTheory.SuturedShellSigns.PointPath (single entry entry_single single_entry mk_eq_single
  symDiffeo symDiffeo_single pullPath)
open FloerTheory.SuturedShellSigns.RoundedRegions (closedBigon isClosed_closedBigon
  mem_closedBigon_iff subset_openBigon radial continuous_radial logRadius_radial cosArg_radial
  radial_self)

noncomputable section

namespace FloerTheory.SuturedShellSigns.RoundedDisks

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

variable {Φ : Equator ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Equator}
  (hdet : ∀ w : Equator, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w : ℂ →L[ℝ] ℂ).det)
  (hcos : ∀ w : Equator, cosArg (Φ w : ℂ) = cosArg (w : ℂ))
  (hround : ∀ (w : Equator) (a : ℝ), a = 1 ∨ a = -1 →
    (logRadius (w : ℂ) = a * cosArg (w : ℂ) ↔ Complex.normSq ((Φ w : ℂ) - a) = 2))
  (hfix : ∀ w : Equator, 5 ≤ logRadius (w : ℂ) ^ 2 → Φ w = w)

include hround in
theorem mem_lowerSet_iff (q : Equator) :
    q ∈ lowerSet 0 ↔ Complex.normSq ((Φ q : ℂ) - (1 : ℝ)) = 2 := by
  rw [lowerSet, mem_range_equatorCircle, add_zero, hround q 1 (Or.inl rfl)]

include hround in
theorem mem_upperSet_iff (q : Equator) :
    q ∈ upperSet 0 ↔ Complex.normSq ((Φ q : ℂ) - ((-1 : ℝ) : ℂ)) = 2 := by
  rw [upperSet_eq]
  show q ∈ range (equatorCircle (-1) 0) ↔ _
  rw [mem_range_equatorCircle, add_zero, hround q (-1) (Or.inr rfl)]

include hcos hround hfix in
/-- **The two corners are fixed.** -/
theorem apply_eq_self {q : Equator} (hc : cosArg (q : ℂ) = 0) (hu : logRadius (q : ℂ) = 0) :
    Φ q = q := by
  have hre : ∀ v : Equator, cosArg (v : ℂ) = 0 → (v : ℂ).re = 0 := fun v hv => by
    rw [cosArg, div_eq_zero_iff] at hv
    exact hv.resolve_right (norm_ne_zero_iff.2 v.ne_zero)
  have hq := hre q hc
  have hw := hre (Φ q) ((hcos q).trans hc)
  have hn := (hround q 1 (Or.inl rfl)).1 (by rw [hu, hc, mul_zero])
  have hn1 : ‖(q : ℂ)‖ = 1 := by
    rw [← Real.exp_log (norm_pos_iff.2 q.ne_zero)]
    rw [show Real.log ‖(q : ℂ)‖ = 0 from hu, Real.exp_zero]
  have hqim : (q : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (q : ℂ)
    rw [hn1, Complex.normSq_apply, hq] at this
    nlinarith
  have hwim : (Φ q : ℂ).im ^ 2 = 1 := by
    rw [Complex.normSq_apply] at hn
    simp [hw] at hn
    nlinarith
  refine Subtype.ext (Complex.ext (hw.trans hq.symm) ?_)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hwim.trans hqim.symm) with h | h
  · exact h
  exfalso
  set g : ℝ → ℝ := fun t => (Φ (radial q t) : ℂ).im * (q : ℂ).im
  have hg : Continuous g := (Complex.continuous_im.comp (continuous_subtype_val.comp
    (Φ.continuous.comp (continuous_radial q)))).mul continuous_const
  have hne : ∀ t, g t ≠ 0 := fun t h0 => by
    refine (Φ (radial q t)).ne_zero (Complex.ext ?_ ?_)
    · exact hre _ (by rw [hcos, cosArg_radial, hc])
    · exact (mul_eq_zero.1 h0).resolve_right fun h1 => by rw [h1] at hqim; simp at hqim
  have h3 : 0 < g 3 := by
    simp only [g]
    rw [hfix _ (by rw [logRadius_radial]; norm_num), radial, Complex.im_ofReal_mul]
    have := Real.exp_pos (3 - logRadius (q : ℂ))
    nlinarith
  have h0 : g 0 < 0 := by
    simp only [g]
    rw [show (0 : ℝ) = logRadius (q : ℂ) from hu.symm, radial_self, h]
    nlinarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num) hg.continuousOn
    (show (0 : ℝ) ∈ Icc (g 0) (g 3) from ⟨h0.le, h3.le⟩)
  exact hne t ht

/-- The open set of the plane holds the bigon. -/
theorem holds (s : Bool) : EmbeddedBigon.Holds (RoundBigons.planeOpens s) := fun z => by
  obtain ⟨h1, h2, -⟩ := FloerAnalysis.Orientation.bigonMap_mem_upperHalfDisc
    (mem_closedBall_zero_iff.1 z.2)
  show RoundBigons.denom s (HeegaardFloer.bigonDisk z) ≠ 0 ∧
    RoundBigons.numer s (HeegaardFloer.bigonDisk z) ≠ 0 ∧
    HeegaardFloer.bigonDisk z ≠ -Complex.I
  rw [bigonDisk_apply]
  obtain ⟨hd, hn⟩ := RoundBigons.ne_zero_of_mem_halfDisc s h1 h2
  refine ⟨hd, hn, fun h => ?_⟩
  rw [h] at h2
  norm_num at h2

variable (Φ) in
/-- The image of the bigon of the plane. -/
def bigonImage (s : Bool) : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1) :=
  FarFloer.Sutured.embDisk (RoundBigons.embedding Φ s) (EmbeddedBigon.disk (holds s))

theorem apply_entry_bigonImage (s : Bool) (z : closedBall (0 : ℂ) 1) :
    (Φ (entry (bigonImage Φ s z)) : ℂ) = RoundBigons.map s (HeegaardFloer.bigonDisk z) := by
  show (Φ (entry (single (Φ.symm _))) : ℂ) = _
  rw [entry_single, Φ.apply_symm_apply]
  rfl

include hround in
/-- The real axis goes to the lower circle. -/
theorem image_realAxis (s : Bool) :
    RoundBigons.embedding Φ s ''
        (((↑) : RoundBigons.planeOpens s → Fin 1 → ℂ) ⁻¹' PlaneModel.realAxisTorus) =
      ((↑) : RoundBigons.targetOpens Φ s → SymmetricProductSpace Equator 1) ⁻¹'
        torus lowerSet := by
  ext x
  obtain ⟨z, rfl⟩ := (RoundBigons.embedding Φ s).surjective x
  rw [← (RoundBigons.embedding Φ s).coe_toEquiv,
    (RoundBigons.embedding Φ s).toEquiv.injective.mem_set_image, mem_preimage, mem_preimage,
    (RoundBigons.embedding Φ s).coe_toEquiv,
    RoundBigons.coe_embedding, PlaneModel.realAxisTorus, PlaneModel.torus_eq, single,
    PointPath.mk_mem_torus, mem_lowerSet_iff hround, Φ.apply_symm_apply]
  exact (RoundBigons.normSq_map_sub_eq_two_iff z.2.1).symm

include hround in
/-- The punctured circle goes to the upper circle. -/
theorem image_puncturedCircle (s : Bool) :
    RoundBigons.embedding Φ s ''
        (((↑) : RoundBigons.planeOpens s → Fin 1 → ℂ) ⁻¹' PlaneModel.puncturedCircleTorus) =
      ((↑) : RoundBigons.targetOpens Φ s → SymmetricProductSpace Equator 1) ⁻¹'
        torus upperSet := by
  ext x
  obtain ⟨z, rfl⟩ := (RoundBigons.embedding Φ s).surjective x
  rw [← (RoundBigons.embedding Φ s).coe_toEquiv,
    (RoundBigons.embedding Φ s).toEquiv.injective.mem_set_image, mem_preimage, mem_preimage,
    (RoundBigons.embedding Φ s).coe_toEquiv,
    RoundBigons.coe_embedding, PlaneModel.puncturedCircleTorus, PlaneModel.torus_eq, single,
    PointPath.mk_mem_torus, mem_upperSet_iff hround, Φ.apply_symm_apply]
  exact (and_iff_left z.2.2.2).trans (RoundBigons.normSq_map_add_eq_two_iff z.2.1).symm

include hcos hround hfix in
/-- The corners of the image. -/
theorem embedding_corners (s : Bool) :
    (RoundBigons.embedding Φ s (EmbeddedBigon.start (holds s) : RoundBigons.planeOpens s) :
        SymmetricProductSpace Equator 1) = startPoint ∧
      (RoundBigons.embedding Φ s (EmbeddedBigon.finish (holds s) : RoundBigons.planeOpens s) :
        SymmetricProductSpace Equator 1) = finishPoint := by
  have key : ∀ (z : RoundBigons.planeOpens s) (v : Equator), RoundBigons.map s (z.1 0) = v →
      cosArg (v : ℂ) = 0 → logRadius (v : ℂ) = 0 →
      (RoundBigons.embedding Φ s z : SymmetricProductSpace Equator 1) = single v :=
    fun z v h hc hu => by
      rw [RoundBigons.coe_embedding, show RoundBigons.annulusMap s z = v from Subtype.ext h]
      congr 1
      exact (congrArg Φ.symm (apply_eq_self hcos hround hfix hc hu).symm).trans
        (Φ.symm_apply_apply v)
  rw [startPoint, point_start, finishPoint, point_finish]
  exact ⟨key _ ⟨-Complex.I, neg_ne_zero.2 Complex.I_ne_zero⟩ (RoundBigons.map_neg_one s)
      (by simp [cosArg]) (by simp [logRadius]),
    key _ ⟨Complex.I, Complex.I_ne_zero⟩ (RoundBigons.map_one s)
      (by simp [cosArg]) (by simp [logRadius])⟩

include hcos hround hfix in
/-- **The image is a holomorphic disk from `-i` to `i`.** -/
theorem bigonImage_mem (s : Bool) :
    ∃ φ : WhitneyClass (torus lowerSet) (torus upperSet) startPoint finishPoint,
      bigonImage Φ s ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (pullPath Φ) (torus lowerSet) (torus upperSet)
        startPoint finishPoint φ := by
  obtain ⟨hac, hW, -, hol⟩ := EmbeddedBigon.embDisk_mem (holds s) (image_realAxis hround s)
    (image_puncturedCircle hround s) (PointPath.isAlmostComplexPath_pullPath Φ)
    (RoundBigons.intertwines_embedding Φ s)
  obtain ⟨hs, hf⟩ := embedding_corners hcos hround hfix s
  have hW' : IsWhitneyDisk (torus lowerSet) (torus upperSet) startPoint finishPoint
      (bigonImage Φ s) :=
    ⟨fun z hz => (hW.1 z hz).trans hs, fun z hz => (hW.2.1 z hz).trans hf, hW.2.2.1, hW.2.2.2⟩
  exact ⟨Quot.mk _ ⟨_, hW'⟩, hac, hW', rfl, hol⟩

include hround hfix in
/-- **The image lies in its closed bigon.** -/
theorem mem_closedBigon_bigonImage (s : Bool) (z : closedBall (0 : ℂ) 1) :
    entry (bigonImage Φ s z) ∈ closedBigon s := by
  obtain ⟨h1, h2, -⟩ := FloerAnalysis.Orientation.bigonMap_mem_upperHalfDisc
    (mem_closedBall_zero_iff.1 z.2)
  have hd : RoundBigons.denom s (HeegaardFloer.bigonDisk z) ≠ 0 := (holds s z).1
  rw [mem_closedBigon_iff hround hfix, apply_entry_bigonImage, RoundBigons.inv_map hd,
    bigonDisk_apply]
  refine ⟨fun h => ?_, h2, h1⟩
  have e : Complex.I * RoundBigons.coeffP s * RoundBigons.denom s (bigonMap z) -
      RoundBigons.coeffQ s * RoundBigons.numer s (bigonMap z) = 0 := by
    rw [← bigonDisk_apply] at h ⊢
    rw [RoundBigons.map, mul_div_assoc', sub_eq_zero, eq_div_iff hd] at h
    rw [h, sub_self]
  refine mul_ne_zero Complex.I_ne_zero (RoundBigons.det_ne_zero s) ?_
  rw [← e, RoundBigons.numer, RoundBigons.denom]
  ring

include hround hfix in
/-- The image has multiplicity zero outside its closed bigon. -/
theorem hasMultiplicity_bigonImage_zero (s : Bool) {q : Equator} (hq : q ∉ closedBigon s) :
    HasMultiplicity SymmetricProductSpace.mk q (bigonImage Φ s) 0 := by
  refine ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (by simp), by simp, by simp⟩
  rintro ⟨p, hp, k, hk⟩
  rw [diskExtension, dif_pos hz] at hp
  refine hq ?_
  rw [← hk, Subsingleton.elim k 0, ← entry_single (p 0), ← mk_eq_single, hp]
  exact mem_closedBigon_bigonImage hround hfix s ⟨z, hz⟩

include hcos hround hfix hdet in
/-- **Uniqueness**: a holomorphic disk whose class has multiplicity zero in the outer regions
and at the centre of the other bigon is a translate of the image. -/
theorem isTranslate_bigonImage (s : Bool)
    {φ : WhitneyClass (torus lowerSet) (torus upperSet) startPoint finishPoint}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (pullPath Φ) (torus lowerSet) (torus upperSet)
      startPoint finishPoint φ)
    {f : Equator → ℤ} (hf : FloerAnalysis.IsDomain lowerSet upperSet φ f)
    (hout : ∀ q : Equator, |cosArg (q : ℂ)| < |logRadius (q : ℂ)| → f q = 0)
    (hs : f (centre !s) = 0) : IsTranslate (bigonImage Φ s) u := by
  obtain ⟨-, hW, rfl, hol⟩ := hu
  -- the image disk is holomorphic for the complex structure
  set v := compEquiv (symDiffeo Φ) u with hv_def
  have hv : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI v :=
    isHolomorphicDisk_comp (PointPath.intertwines_pullPath Φ) hol
  set a' : Fin 1 → Set Equator := fun _ => Φ '' lowerSet 0
  set b' : Fin 1 → Set Equator := fun _ => Φ '' upperSet 0
  have hla : ∀ q, q ∈ lowerSet 0 ↔ Φ q ∈ a' 0 := fun q => Φ.injective.mem_set_image.symm
  have hlb : ∀ q, q ∈ upperSet 0 ↔ Φ q ∈ b' 0 := fun q => Φ.injective.mem_set_image.symm
  have hD := PointPath.isDomain_image Φ hdet hla hlb hf
  set e : ℂ → Equator := fun ζ => entry (diskExtension u ζ)
  have hev : ∀ ζ ∈ closedBall (0 : ℂ) 1, diskExtension v ζ = single (Φ (e ζ)) := fun ζ hζ => by
    simp only [e, diskExtension, dif_pos hζ, hv_def]
    exact (congrArg (symDiffeo Φ) (single_entry (u ⟨ζ, hζ⟩)).symm).trans (symDiffeo_single Φ _)
  have hec : ContinuousOn e (closedBall 0 1) :=
    PointPath.singleDiffeo.symm.continuous.comp_continuousOn
      (MultiplicityUnique.continuousOn_diskExtension u)
  -- it avoids the points of multiplicity zero
  have havoid : ∀ q ∈ FloerAnalysis.offCurves lowerSet upperSet, f q = 0 →
      ∀ ζ ∈ closedBall (0 : ℂ) 1, e ζ ≠ q := by
    intro q hq h0 ζ hζ he
    have hoff : Φ q ∈ FloerAnalysis.offCurves a' b' := by
      intro h
      refine hq (h.imp ?_ ?_) <;> intro h' <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h'
      · exact mem_iUnion.2 ⟨0, (hla q).2 hk⟩
      · exact mem_iUnion.2 ⟨0, (hlb q).2 hk⟩
    have hWv : IsWhitneyDisk (torus a') (torus b') (symDiffeo Φ startPoint)
        (symDiffeo Φ finishPoint) v :=
      MaslovTransport.isWhitneyDisk_comp
        ((symDiffeo Φ).toHomeomorph :
          C(SymmetricProductSpace Equator 1, SymmetricProductSpace Equator 1))
        (mapsTo_iff_image_subset.2 (PointPath.image_torus Φ hla).le)
        (mapsTo_iff_image_subset.2 (PointPath.image_torus Φ hlb).le) rfl rfl hW
    have hmult := (hD (Φ q) hoff 0).2 (by simp [h0])
    refine (FloerAnalysis.NICE.hasClassMultiplicity_zero_iff hv hWv hoff).1 hmult ⟨ζ, hζ⟩ ?_
    rw [← show diskExtension v ζ = v ⟨ζ, hζ⟩ from dif_pos hζ, hev ζ hζ, he]
    exact SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩
  -- in round coordinates it is holomorphic
  set h : ℂ → ℂ := fun ζ => (Φ (e ζ) : ℂ)
  have hhd : DifferentiableOn ℂ h (ball 0 1) := fun ζ₀ hζ₀ => by
    have hp := FloerAnalysis.NICE.differentiableAt_sum_points hv hζ₀ isOpen_univ
      (g := (Subtype.val : Equator → ℂ))
      ((contMDiff_subtype_val (n := ω)).contMDiffOn.mdifferentiableOn (by simp))
      fun _ _ => mem_univ _
    refine (hp.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hζ₀] with ζ hζ
    rw [hev ζ (ball_subset_closedBall hζ), single, SymmetricProductSpace.points_mk]
    simp [h]
  have hhc : ContinuousOn h (closedBall 0 1) :=
    continuous_subtype_val.comp_continuousOn (Φ.continuous.comp_continuousOn hec)
  have hcorner : h (-Complex.I) ≠ h Complex.I := fun he => by
    refine SuturedShellCount.startGenerator_ne (Subtype.ext ?_)
    have h1 := hW.1 ⟨-Complex.I, by simp⟩ rfl
    have h2 := hW.2.1 ⟨Complex.I, by simp⟩ rfl
    show startPoint = finishPoint
    rw [← h1, ← h2, ← single_entry (u ⟨-Complex.I, _⟩), ← single_entry (u ⟨Complex.I, _⟩)]
    refine congrArg single (Φ.injective (Subtype.ext ?_))
    simpa [h, e, diskExtension] using he
  have hopen : IsOpen (h '' ball 0 1) := by
    rcases (hhd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨k, hk⟩ | ho
    · have hall : ∀ ζ ∈ closedBall (0 : ℂ) 1, h ζ = k := by
        rw [← closure_ball (0 : ℂ) one_ne_zero]
        exact fun ζ hζ => Set.EqOn.of_subset_closure (fun ζ hζ => hk ζ hζ)
          (hhc.mono (closure_ball (0 : ℂ) one_ne_zero).le) continuousOn_const
          subset_closure Subset.rfl hζ
      exact absurd ((hall _ (by simp)).trans (hall _ (by simp)).symm) hcorner
    · exact ho _ subset_rfl isOpen_ball
  have hUo : IsOpen (Φ ⁻¹' ((Subtype.val : Equator → ℂ) ⁻¹' (h '' ball 0 1))) :=
    (hopen.preimage continuous_subtype_val).preimage Φ.continuous
  have hmemU : ∀ q ∈ Φ ⁻¹' ((Subtype.val : Equator → ℂ) ⁻¹' (h '' ball 0 1)),
      ∃ ζ ∈ ball (0 : ℂ) 1, e ζ = q := fun q ⟨ζ, hζ, he⟩ =>
    ⟨ζ, hζ, Φ.injective (Subtype.ext he)⟩
  have hin : ∀ ζ ∈ closedBall (0 : ℂ) 1, e ζ ∈ closedBigon s := by
    have hball : ∀ ζ ∈ ball (0 : ℂ) 1, e ζ ∈ closedBigon s := fun ζ hζ => by
      refine le_of_lt (subset_openBigon s hUo (fun q hq hlt => ?_) (fun q hq hlt => ?_) (e ζ)
        ⟨ζ, hζ, rfl⟩)
      · obtain ⟨η, hη, he⟩ := hmemU q hq
        exact havoid q (mem_offCurves_of_ne hlt.ne') (hout q hlt) η (ball_subset_closedBall hη) he
      · obtain ⟨η, hη, he⟩ := hmemU q hq
        have hlt' : |logRadius (q : ℂ)| < bigonSign (!s) * cosArg (q : ℂ) := by
          cases s <;> simpa [bigonSign] using hlt
        refine havoid q (mem_offCurves_of_ne (ne_of_lt (lt_of_lt_of_le hlt' ?_)))
          ((domain_eq_centre hf hlt').trans hs) η (ball_subset_closedBall hη) he
        cases s <;> simp [bigonSign, le_abs_self, neg_le_abs]
    intro ζ hζ
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hζ
    exact (isClosed_closedBigon s).closure_subset_iff.2 (image_subset_iff.2 hball)
      ((hec.mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure (mem_image_of_mem e hζ))
  -- so it is a holomorphic disk of the model
  have hden : ∀ ζ ∈ closedBall (0 : ℂ) 1, _ := fun ζ hζ =>
    (mem_closedBigon_iff hround hfix s (e ζ)).1 (hin ζ hζ)
  have hwc : ContinuousOn (fun ζ => RoundBigons.inv s (h ζ)) (closedBall 0 1) :=
    ((continuousOn_const.mul hhc).sub continuousOn_const).div
      (continuousOn_const.sub (continuousOn_const.mul hhc)) fun ζ hζ => (hden ζ hζ).1
  set w : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z => RoundBigons.inv s (h z), hwc.domRestrict⟩
  have hwd : DifferentiableOn ℂ (diskExtension w) (ball 0 1) := by
    refine DifferentiableOn.congr (((hhd.const_mul (RoundBigons.coeffP s)).sub_const
      (Complex.I * RoundBigons.coeffQ s)).div
      ((hhd.const_mul (RoundBigons.coeffQ s)).const_sub (Complex.I * RoundBigons.coeffP s))
      fun ζ hζ => (hden ζ (ball_subset_closedBall hζ)).1) ?_
    intro ζ hζ
    rw [diskExtension, dif_pos (ball_subset_closedBall hζ)]
    rfl
  have hent : ∀ z : closedBall (0 : ℂ) 1, e z = entry (u z) := fun z => by
    simp only [e, diskExtension, dif_pos z.2]
  have hbd : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I} (-1) 1 w := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun z hn hre => ?_⟩
    · show RoundBigons.inv s (Φ (e z) : ℂ) = -1
      rw [hent, hW.1 z hz, startPoint, point_start]
      show RoundBigons.inv s (Φ (entry (SymmetricProductSpace.mk _)) : ℂ) = -1
      rw [mk_eq_single, entry_single, apply_eq_self hcos hround hfix]
      · show RoundBigons.inv s (-Complex.I) = -1
        rw [← RoundBigons.map_neg_one s,
          RoundBigons.inv_map (RoundBigons.ne_zero_of_mem_halfDisc s (by simp) (by simp)).1]
      · simp [cosArg, Sutured.Shell.bigonStart]
      · simp [logRadius, Sutured.Shell.bigonStart]
    · show RoundBigons.inv s (Φ (e z) : ℂ) = 1
      rw [hent, hW.2.1 z hz, finishPoint, point_finish]
      show RoundBigons.inv s (Φ (entry (SymmetricProductSpace.mk _)) : ℂ) = 1
      rw [mk_eq_single, entry_single, apply_eq_self hcos hround hfix]
      · show RoundBigons.inv s Complex.I = 1
        rw [← RoundBigons.map_one s,
          RoundBigons.inv_map (RoundBigons.ne_zero_of_mem_halfDisc s (by simp) (by simp)).1]
      · simp [cosArg, Sutured.Shell.bigonEnd]
      · simp [logRadius, Sutured.Shell.bigonEnd]
    all_goals
      obtain ⟨hd, him, hle⟩ := hden z z.2
      have hz : RoundBigons.denom s (RoundBigons.inv s (h z)) ≠ 0 := by
        rw [RoundBigons.denom_inv hd]
        exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (RoundBigons.det_ne_zero s)) hd
    · refine (RoundBigons.normSq_map_sub_eq_two_iff hz).1 ?_
      rw [RoundBigons.map_inv hd]
      refine (mem_lowerSet_iff hround _).1 ?_
      rw [hent, ← PointPath.mk_mem_torus (a := lowerSet) (p := fun _ => entry (u z))]
      show single (entry (u z)) ∈ torus lowerSet
      rw [single_entry]
      exact hW.2.2.1 z hn hre
    · refine ⟨(RoundBigons.normSq_map_add_eq_two_iff hz).1 ?_, fun h' => ?_⟩
      · rw [RoundBigons.map_inv hd]
        refine (mem_upperSet_iff hround _).1 ?_
        rw [hent, ← PointPath.mk_mem_torus (a := upperSet) (p := fun _ => entry (u z))]
        show single (entry (u z)) ∈ torus upperSet
        rw [single_entry]
        exact hW.2.2.2 z hn hre
      · have him' : 0 ≤ (w z).im := him
        rw [h'] at him'
        norm_num at him'
  obtain ⟨c, hc, hcw⟩ := PlaneModel.isTranslate_bigonDisk_of_differentiableOn hbd hwd
  refine ⟨c, hc, fun z z' hzz' => ?_⟩
  have hw := hcw z z' hzz'
  have h1 : Φ (entry (u z)) = Φ (entry (bigonImage Φ s z')) := Subtype.ext (by
    rw [apply_entry_bigonImage, ← hw, ← hent]
    exact (RoundBigons.map_inv (hden z z.2).1).symm)
  rw [← single_entry (u z), Φ.injective h1, single_entry]

include hcos hround hfix in
/-- **The orbit of the image has the sign `1` or `-1`** in every system. -/
theorem diskSign_bigonImage (s : Bool)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace Equator 1))}
    (hJ : pullPath Φ ∈ 𝒥) (o : CoherentOrientation 𝒥 (torus lowerSet) (torus upperSet))
    {x y : ↥(torus lowerSet ∩ torus upperSet)}
    (hx : (x : SymmetricProductSpace Equator 1) = startPoint)
    (hy : (y : SymmetricProductSpace Equator 1) = finishPoint)
    {φ : WhitneyClass (torus lowerSet) (torus upperSet) (x : SymmetricProductSpace Equator 1) y}
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace Equator 1)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) (pullPath Φ) (torus lowerSet) (torus upperSet)
      (x : SymmetricProductSpace Equator 1) y φ)
    (hu : bigonImage Φ s ∈ O) :
    o.diskSign (pullPath Φ) φ O = 1 ∨ o.diskSign (pullPath Φ) φ O = -1 := by
  obtain ⟨h1, h2⟩ := embedding_corners hcos hround hfix s
  exact EmbeddedBigon.diskSign_eq_one_or (holds s) (image_realAxis hround s)
    (image_puncturedCircle hround s) hJ (PointPath.isAlmostComplexPath_pullPath Φ)
    (RoundBigons.intertwines_embedding Φ s) o (hx.trans h1.symm) (hy.trans h2.symm) hO hu

end FloerTheory.SuturedShellSigns.RoundedDisks
