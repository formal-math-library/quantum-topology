/-
The class of bands of a framed link over a plane region.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.ClosedCurves
import Canon.Lemmas.Skein.OrientedBandIsotopy
import Canon.Lemmas.SkeinStructure.PlacedSkein.Bands

/-!
# The class of bands of a framed link over a plane region

An oriented manifold without boundary is placed onto the thickening of a plane region.  Isotopic
framed links over the region are given by bands of one class in the manifold.

## Main definitions and results

* `SkeinStructure.PlacedSkein.exists_isBandsOf`: every framed link over the region has bands.
* `SkeinStructure.PlacedSkein.mk_eq_of_isotopic`: bands of isotopic links have one class.
* `SkeinStructure.PlacedSkein.linkClass`: the class of bands of an isotopy class of links.
-/

open Set Function Filter Homfly Skein SkeinStructure.BandBridge ComparisonTheorems.AnnulusClosure
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.PlacedSkein

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3} {n m : ℕ}

/-- A bounded function with the germ of the identity at zero. -/
def damp (δ x : ℝ) : ℝ := δ ^ 2 * x / (δ ^ 2 + x ^ 2)

theorem contDiff_damp {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (damp δ) :=
  (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2)) fun x =>
    (by positivity : 0 < δ ^ 2 + x ^ 2).ne'

theorem hasDerivAt_damp {δ : ℝ} (hδ : 0 < δ) : HasDerivAt (damp δ) 1 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (δ ^ 2)).div
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_add (δ ^ 2)) (by simp [hδ.ne'])
  refine h.congr_deriv ?_
  have : δ ≠ 0 := hδ.ne'
  simp
  field_simp

theorem damp_zero (δ : ℝ) : damp δ 0 = 0 := by simp [damp]

theorem abs_damp_lt {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : |damp δ x| < δ := by
  rw [damp, abs_div, abs_mul, abs_of_pos (by positivity : 0 < δ ^ 2),
    abs_of_pos (by positivity : 0 < δ ^ 2 + x ^ 2), div_lt_iff₀ (by positivity), pow_two δ,
    mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hδ
  nlinarith [sq_nonneg (δ - |x|), sq_abs x, mul_pos hδ hδ, sq_nonneg x]

/-- **A family of framed links over the region gives one class of bands.** -/
theorem mk_eq_of_family [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    (hj : IsPlacement F o j) (hF : thickening F ⊆ range j) (hE : Module.finrank ℝ E = 3)
    {C V : ℝ → Fin m → ℝ → R3} (hC : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 i p.2)
    (hV : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 i p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsCurvesIn F (C u) (V u)) {n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h0 : IsBandsOf j b (closedCurves (C 0) (V 0)))
    (h1 : IsBandsOf j b' (closedCurves (C 1) (V 1))) :
    OrientedLinkClass.mk b hb = OrientedLinkClass.mk b' hb' := by
  -- near the centre lines the fields stay over the region
  have hmem : ∀ i, ∀ᶠ x in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      C p.1 i p.2 + x • V p.1 i p.2 ∈ thickening F := fun i =>
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hp =>
      (((((hC i).continuous.comp continuous_snd).add
        (continuous_fst.smul ((hV i).continuous.comp continuous_snd))).tendsto (0, p))).eventually
          ((isOpen_thickening F).mem_nhds (by simpa using (h p.1 hp.1).2 i p.2))
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hmem)
  set σ := Real.smoothTransition with hσ
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set P : ℝ → Fin m → ℝ × ℝ → R3 := fun u i p => fieldBand (C (σ u)) (V (σ u)) i (p.1, damp δ p.2)
    with hP
  have hPF : ∀ u i p, P u i p ∈ thickening F := fun u i p => by
    have hper : Periodic (fun s => fieldBand (C (σ u)) (V (σ u)) i (s, damp δ p.2)) 1 := fun s =>
      (isBandGerm_fieldBand (h _ (hσI u))).2.1 i s _
    obtain ⟨s', hs', he⟩ := hper.exists_mem_Ico₀ one_pos p.1
    show fieldBand (C (σ u)) (V (σ u)) i (p.1, damp δ p.2) ∈ thickening F
    exact he ▸ hδF (by simpa using abs_damp_lt hδ p.2) i (σ u, s') ⟨hσI u, Ico_subset_Icc_self hs'⟩
  choose Φ hΦ using fun u i p => hF (hPF u i p)
  have hPs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => P p.1 i p.2 := fun i => by
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((σ p.1, p.2.1) : ℝ × ℝ) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)
    exact ((hC i).comp hu).add (((contDiff_damp hδ).comp (contDiff_snd.comp contDiff_snd)).smul
      ((hV i).comp hu))
  have hΦs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2 := fun i =>
    contMDiff_of_placed hj (by simpa only [hΦ] using hPs i)
  have hΦu : ∀ u i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (Φ u i) := fun u i =>
    (hΦs i).comp (contDiff_const.prodMk contDiff_id).contMDiff
  -- the derivative of the placed bands at the centre lines
  have hd : ∀ u i s w, HasFDerivAt (fun p : ℝ × ℝ => P u i (p.1, w * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (C (σ u) i) s) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (w • V (σ u) i s)) (s, 0) := fun u i s w => by
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => w * p.2) (w • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, (0 : ℝ)) := hasFDerivAt_snd.const_mul w
    have h3 : HasDerivAt (damp δ) 1 ((fun p : ℝ × ℝ => w * p.2) (s, 0)) := by
      simpa using hasDerivAt_damp hδ
    have h4 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, (0 : ℝ)))).prodMk
      (h3.comp_hasFDerivAt (s, (0 : ℝ)) h2)
    have h5 := hasFDerivAt_fieldBand (h _ (hσI u)) i s
    rw [show (s, (0 : ℝ)) = (fun p : ℝ × ℝ => (p.1, damp δ (w * p.2))) (s, 0) by
      simp [damp_zero]] at h5
    refine (h5.comp (s, (0 : ℝ)) h4).congr_fderiv ?_
    ext <;> simp
  have hgerm : ∀ u, IsBandGerm I (Φ u) := fun u => by
    have hg := isBandGerm_fieldBand (h _ (hσI u))
    refine ⟨hΦu u, fun i s t => hj.injective ?_, fun i s => ?_, fun i k s s' e => ?_,
      fun _ _ => BoundarylessManifold.isInteriorPoint⟩
    · rw [hΦ, hΦ]
      exact hg.2.1 i s _
    · have h1 := mfderiv_comp (s, (0 : ℝ)) (hj.smooth.mdifferentiable (by simp) _)
        ((hΦu u i).mdifferentiable (by simp) (s, 0))
      have h2 : j ∘ Φ u i = fun p : ℝ × ℝ => P u i (p.1, 1 * p.2) := funext fun p => by
        rw [one_mul]; exact hΦ u i p
      rw [h2, mfderiv_eq_fderiv, (hd u i s 1).fderiv] at h1
      have h3 : Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (C (σ u) i) s) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((1 : ℝ) • V (σ u) i s)) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        exact Prod.ext_iff.2 (LinearIndependent.pair_iff.1 ((h _ (hσI u)).1.indep i s) v.1 v.2
          (by simpa using hv))
      rw [h1] at h3
      exact Injective.of_comp h3
    · have e' := congrArg j e
      rw [hΦ, hΦ] at e'
      exact hg.2.2.2.1 i k s s' (by simpa [hP, damp_zero] using e')
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand hΦs fun u _ => hgerm u
  have hB : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (thinBand ε (Φ u)) := fun u hu =>
    hfam u hu ε hε le_rfl
  have hBP : ∀ u i p, j (thinBand ε (Φ u) i p) = P u i (p.1, ε * p.2) := fun u i p =>
    (congrArg j (thinBand_apply ε (Φ u) i p.1 p.2)).trans (hΦ u i _)
  have hBT : ∀ u, IsBandsOf j (thinBand ε (Φ u)) (closedCurves (C (σ u)) (V (σ u))) := fun u => by
    have hl : level (fun i p => j (thinBand ε (Φ u) i p)) 0 = C (σ u) := funext₂ fun i s => by
      rw [level, hBP]
      simp [hP, fieldBand, damp_zero]
    have hs : side (fun i p => j (thinBand ε (Φ u) i p)) 0 = fun i s => ε • V (σ u) i s :=
      funext₂ fun i s => by
        rw [side, funext (hBP u i), (hd u i s ε).fderiv]
        simp
    rw [IsBandsOf, hl, hs, points_closedCurves, points_closedCurves]
    exact iUnion_congr fun i => framedPointsOn_smul_field _ _ (fun _ => hε) univ
  have h01 : OrientedLinkClass.mk _ (hB 0 (left_mem_Icc.2 zero_le_one)) =
      OrientedLinkClass.mk _ (hB 1 (right_mem_Icc.2 zero_le_one)) :=
    Quotient.sound (OrientedFramedLink.isotopic_of_family _ _ (F := fun u => thinBand ε (Φ u))
      (fun i => by
        have e : (fun p : ℝ × ℝ × ℝ => thinBand ε (Φ p.1) i p.2) =
            (fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2) ∘ fun p => (p.1, (p.2.1, ε * p.2.2)) :=
          funext fun p => thinBand_apply ε (Φ p.1) i p.2.1 p.2.2
        rw [e]
        exact (hΦs i).comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
          (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))).contMDiff) hB rfl rfl)
  have hT0 := hBT 0
  have hT1 := hBT 1
  rw [hσ, Real.smoothTransition.zero] at hT0
  rw [hσ, Real.smoothTransition.one] at hT1
  exact (mk_eq_of_isBandsOf hj hE hb _ h0 hT0).trans (h01.trans
    (mk_eq_of_isBandsOf hj hE _ hb' hT1 h1))

/-- **Every framed link over the region is given by bands.** -/
theorem exists_isBandsOf [FiniteDimensional ℝ E] [I.Boundaryless] (hj : IsPlacement F o j)
    (hF : thickening F ⊆ range j) (T : ClosedLink F) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ IsBandsOf j b T.1 := by
  obtain ⟨⟨⟨m, γ, f⟩, h⟩, rfl⟩ := (Published2.Links.Homfly.closedLinkEquiv _).surjective T
  obtain ⟨b, hb, -, hT⟩ := exists_bands hj hF h
  exact ⟨m, b, hb, hT⟩

/-- **Bands of isotopic links have one class.** -/
theorem mk_eq_of_isotopic [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    (hj : IsPlacement F o j) (hF : thickening F ⊆ range j) (hE : Module.finrank ℝ E = 3)
    {T T' : ClosedLink F} (h : FramedCurves.Isotopic _ T T') {b : Fin n → ℝ × ℝ → M}
    {b' : Fin m → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hT : IsBandsOf j b T.1) (hT' : IsBandsOf j b' T'.1) :
    OrientedLinkClass.mk b hb = OrientedLinkClass.mk b' hb' := by
  obtain ⟨k, l, a, af, C, V, -, hCV, hu, h0, h1⟩ := h
  obtain rfl : k = 0 := Nat.eq_zero_of_not_pos fun hk => by
    simpa using (hu 0 (left_mem_Icc.2 zero_le_one)).2.2.2.2.2.2.2.1.subset (mem_range_self ⟨0, hk⟩)
  have e : ∀ u, (⟨0, l, fun i => (a u i, af u i), fun i => (C u i, V u i)⟩ : FramedCurves) =
      closedCurves (C u) (V u) := fun u =>
    congrArg (fun g => (⟨0, l, g, fun i => (C u i, V u i)⟩ : FramedCurves)) (Subsingleton.elim _ _)
  refine mk_eq_of_family hj hF hE (fun i => (hCV i).1) (fun i => (hCV i).2)
    (fun u hu' => Published2.Links.Homfly.isCurvesIn_iff.2 (e u ▸ hu u hu')) hb hb' ?_ ?_
  · rw [IsBandsOf, ← e 0, h0]
    exact hT
  · rw [IsBandsOf, ← e 1, h1]
    exact hT'

/-- The class of bands of a framed link over the region. -/
def linkClass [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] (hj : IsPlacement F o j)
    (hF : thickening F ⊆ range j) (hE : Module.finrank ℝ E = 3) :
    Quot (α := ClosedLink F) (FramedCurves.Isotopic _) → OrientedLinkClass I M :=
  Quot.lift (fun T => OrientedLinkClass.mk _ (exists_isBandsOf hj hF T).choose_spec.choose_spec.1)
    fun _ _ h => mk_eq_of_isotopic hj hF hE h _ _
      (exists_isBandsOf hj hF _).choose_spec.choose_spec.2
      (exists_isBandsOf hj hF _).choose_spec.choose_spec.2

/-- The class is that of all bands through the framed points. -/
theorem linkClass_mk [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    (hj : IsPlacement F o j) (hF : thickening F ⊆ range j) (hE : Module.finrank ℝ E = 3)
    {T : ClosedLink F} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hT : IsBandsOf j b T.1) :
    linkClass hj hF hE (Quot.mk _ T) = OrientedLinkClass.mk b hb :=
  mk_eq_of_isBandsOf hj hE _ hb (exists_isBandsOf hj hF T).choose_spec.choose_spec.2 hT

end SkeinStructure.PlacedSkein
