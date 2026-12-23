import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Column
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.RadialPath
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereCritical
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Flow
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# A finger from a bowl past the origin

The bottom of a bowl with a descent to the origin is pulled along the descent past the origin.
The distance from the origin keeps its critical points on the sphere, the minimum of the bowl
becoming the least, and the place above the bowl descends to the origin afterwards.

## Main statements

* `Canon.BridgeSphere.exists_pushedGraph`;
* `Canon.BridgeSphere.exists_finger`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Real

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The graph of a bowl pushed down over a disc to the constant `-η`: along the rays the squared
distance still rises, and it is the squared radius and `η ^ 2` near the centre. -/
theorem exists_pushedGraph {P : ℝ × ℝ → ℝ} {δ δ' μ C B : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hδ' : 0 < δ') (hδδ : 3 * δ' ^ 2 < δ ^ 2) (hP : ContDiffOn ℝ ∞ P {u | footSq u < δ ^ 2})
    (hPB : ∀ u, footSq u < δ ^ 2 → 0 < P u ∧ P u ≤ B)
    (hrises : ∀ u, footSq u < δ ^ 2 → μ * footSq u ≤ footSq u + P u * fderiv ℝ P u u)
    (hbound : ∀ u, footSq u < δ ^ 2 → |fderiv ℝ P u u| ≤ C * footSq u) :
    ∃ ε > 0, ∀ η ∈ Ioc 0 ε, ∃ s : ℝ × ℝ → ℝ, ContDiff ℝ ∞ s ∧ HasCompactSupport s ∧
      (∀ u, s u ≠ 0 → footSq u < 2 * δ' ^ 2) ∧
      (∀ u, footSq u < δ ^ 2 → P u + s u ∈ Icc (-η) (P u)) ∧ P 0 + s 0 = -η ∧
      (∀ u, footSq u < δ ^ 2 → u ≠ 0 →
        0 < fderiv ℝ (fun v => footSq v + (P v + s v) ^ 2) u u) ∧
      (fun v => footSq v + (P v + s v) ^ 2) =ᶠ[𝓝 0] fun v => footSq v + η ^ 2 := by
  obtain ⟨c₀, hc₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    ((smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).continuousOn
  set c := |c₀|
  have hst : ∀ z : ℝ, z ≤ 2 → 0 ≤ deriv smoothTransition z ∧ deriv smoothTransition z ≤ c :=
    fun z hz => ⟨smoothTransition.monotone.deriv_nonneg, by
      rcases lt_or_ge z 0 with h | h
      · have : smoothTransition =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds h] with w hw
          exact smoothTransition.zero_of_nonpos (le_of_lt hw)
        rw [this.deriv_eq, deriv_const]
        exact abs_nonneg c₀
      · exact (le_abs_self _).trans ((hc₀ z ⟨h, hz⟩).trans (le_abs_self c₀))⟩
  set D := C + (B + 1) * (2 * c / δ' ^ 2) with hD
  have hD0 : 0 ≤ D := add_nonneg hC (mul_nonneg (by linarith) (div_nonneg
    (mul_nonneg zero_le_two (abs_nonneg c₀)) (sq_nonneg δ')))
  refine ⟨min 1 (1 / (D + 1)), lt_min one_pos (by positivity), fun η hη => ?_⟩
  have hη1 : η ≤ 1 := hη.2.trans (min_le_left _ _)
  have hηD : η * D < 1 := by
    have h := (le_div_iff₀ (by linarith)).1 (hη.2.trans (min_le_right _ _))
    nlinarith [hη.1]
  set b : ℝ × ℝ → ℝ := fun u => smoothTransition (2 - footSq u / δ' ^ 2)
  have hb : ContDiff ℝ ∞ b :=
    smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_footSq.div_const _))
  have hb0 : ∀ u, 2 * δ' ^ 2 ≤ footSq u → b u = 0 := fun u hu =>
    smoothTransition.zero_of_nonpos (sub_nonpos.2 ((le_div_iff₀ (pow_pos hδ' 2)).2 hu))
  have hb1 : ∀ u, footSq u ≤ δ' ^ 2 → b u = 1 := fun u hu =>
    smoothTransition.one_of_one_le (by
      linarith [(div_le_one (pow_pos hδ' 2)).2 hu])
  set s : ℝ × ℝ → ℝ := fun u => -(P u + η) * b u with hsdef
  have hsupp : ∀ u, s u ≠ 0 → footSq u < 2 * δ' ^ 2 := fun u hu => by
    by_contra h
    exact hu (by simp [s, hb0 u (not_lt.1 h)])
  have hs : ContDiff ℝ ∞ s := contDiff_iff_contDiffAt.2 fun u => by
    by_cases h : footSq u < δ ^ 2
    · exact ((hP.contDiffAt ((isOpen_disc δ).mem_nhds h)).add contDiffAt_const).neg.mul hb.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const contDiff_footSq.continuous).mem_nhds
        (show 2 * δ' ^ 2 < footSq u by nlinarith [not_lt.1 h])] with v hv
      simp [s, hb0 v (le_of_lt hv)]
  have hscpt : HasCompactSupport s := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (2 * δ')) fun u hu => ?_
    by_contra h
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu
    have h1 := pow_lt_pow_left₀ hu (by positivity) two_ne_zero
    nlinarith [sq_norm_le_footSq u, hsupp u h]
  have hQ : ∀ u, footSq u < δ ^ 2 → P u + s u ∈ Icc (-η) (P u) := fun u hu => by
    have h1 := (hPB u hu).1
    have h2 : 0 ≤ b u := smoothTransition.nonneg _
    have h3 : b u ≤ 1 := smoothTransition.le_one _
    constructor <;> simp only [s] <;> nlinarith [hη.1]
  refine ⟨s, hs, hscpt, hsupp, hQ, ?_, fun u hu hu0 => ?_, ?_⟩
  · simp [s, hb1 0 (by simp [footSq]; positivity)]
  · have hP' : DifferentiableAt ℝ P u :=
      (hP.contDiffAt ((isOpen_disc δ).mem_nhds hu)).differentiableAt (by simp)
    have hfs := (contDiff_footSq.differentiable (by simp) u).hasFDerivAt
    set z := 2 - footSq u / δ' ^ 2 with hz
    have hz2 : z ≤ 2 := by
      rw [hz, sub_le_self_iff]
      exact div_nonneg (footSq_nonneg u) (sq_nonneg δ')
    have hbd : HasFDerivAt b (deriv smoothTransition z •
        -((δ' ^ 2)⁻¹ • fderiv ℝ footSq u)) u :=
      (((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
        ).comp_hasFDerivAt u (((hfs.mul_const (δ' ^ 2)⁻¹).const_sub 2).congr_of_eventuallyEq
          (Eventually.of_forall fun v => by simp [div_eq_mul_inv]))
    have hd : HasFDerivAt (fun v => footSq v + (P v + s v) ^ 2) _ u :=
      hfs.add ((hP'.hasFDerivAt.add ((hP'.hasFDerivAt.add_const η).neg.mul hbd)).pow 2)
    rw [hd.fderiv]
    simp [fderiv_footSq]
    set p := fderiv ℝ P u u
    set T := deriv smoothTransition z
    have hT := hst z hz2
    have hρ : 0 < footSq u := footSq_pos hu0
    have h1 := hrises u hu
    have h2 := abs_le.1 (hbound u hu)
    obtain ⟨hP0, hPB'⟩ := hPB u hu
    have hb2 : 0 ≤ b u := smoothTransition.nonneg _
    have hb3 : b u ≤ 1 := smoothTransition.le_one _
    set W := (P u + η) * (T * (2 * footSq u / δ' ^ 2))
    have hW0 : 0 ≤ W := mul_nonneg (by linarith [hη.1]) (mul_nonneg hT.1 (by positivity))
    have hW : W ≤ (B + 1) * (2 * c / δ' ^ 2) * footSq u := by
      calc W ≤ (B + 1) * (c * (2 * footSq u / δ' ^ 2)) := by
            refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hT.2 (by positivity))
              (mul_nonneg hT.1 (by positivity)) (by linarith)
        _ = _ := by ring
    have key : 0 < footSq u + (P u + s u) * ((1 - b u) * p + W) := by
      rcases le_or_gt 0 (P u + s u) with hq | hq
      · have hle : (P u + s u) * (1 - b u) ≤ P u := by
          nlinarith [(hQ u hu).2, mul_nonneg hq hb2]
        set t := (P u + s u) * (1 - b u)
        have ht : 0 ≤ t := mul_nonneg hq (by linarith)
        have : 0 < (footSq u + t * p) * P u := by
          rcases eq_or_lt_of_le ht with he | hlt
          · rw [← he]; nlinarith
          · nlinarith [mul_nonneg (sub_nonneg.2 hle) hρ.le, mul_le_mul_of_nonneg_left h1 ht,
              mul_pos (mul_pos hlt hμ) hρ]
        have := pos_of_mul_pos_left this hP0.le
        nlinarith [mul_nonneg hq hW0]
      · have hq' : -(P u + s u) ≤ η := by linarith [(hQ u hu).1]
        have hX : (1 - b u) * p + W ≤ D * footSq u := by
          rw [hD]
          nlinarith [mul_le_mul_of_nonneg_left h2.2 (by linarith : 0 ≤ 1 - b u),
            mul_nonneg hb2 (mul_nonneg hC hρ.le)]
        have hρD : 0 < (1 - η * D) * footSq u := mul_pos (by linarith) hρ
        nlinarith [mul_le_mul_of_nonneg_left hX (neg_nonneg.2 hq.le),
          mul_le_mul_of_nonneg_right hq' (mul_nonneg hD0 hρ.le)]
    rw [show W = (P u + η) * (T * (2 * footSq u / δ' ^ 2)) from rfl] at key
    simp only [s, footSq] at key ⊢
    ring_nf at key ⊢
    linarith
  · filter_upwards [(isOpen_lt contDiff_footSq.continuous continuous_const).mem_nhds
      (show footSq (0 : ℝ × ℝ) < δ' ^ 2 by simp [footSq]; positivity)] with v hv
    simp [s, hb1 v (le_of_lt hv)]

/-- A compact set off a segment of the third axis is off a thin tube round it. -/
lemma exists_tube_disjoint {K : Set E} (hK : IsCompact K) {l u : ℝ}
    (h : ∀ z ∈ Icc l u, (!₂[0, 0, z] : E) ∉ K) :
    ∃ r > 0, ∀ p : E, footSq (foot p) < r ^ 2 → p 2 ∈ Icc l u → p ∉ K := by
  obtain ⟨r, hr, hr'⟩ := (isCompact_Icc.image
    (by fun_prop : Continuous fun z : ℝ => (!₂[0, 0, z] : E))).exists_cthickening_subset_open
      hK.isClosed.isOpen_compl (image_subset_iff.2 fun z (hz : z ∈ Icc l u) => h z hz)
  refine ⟨r, hr, fun p hp hp2 => hr'
    (Metric.mem_cthickening_of_dist_le p (!₂[0, 0, p 2]) _ _ ⟨_, hp2, rfl⟩ ?_)⟩
  refine (pow_le_pow_iff_left₀ dist_nonneg hr.le two_ne_zero).1 ?_
  rw [dist_eq_norm, norm_sq_eq_foot]
  have : foot (p - !₂[0, 0, p 2]) = foot p := by simp [foot]
  simp [this]
  exact hp.le

/-- A move of a position fixing the knot, fixing the placed sphere off a closed part of the box
of a bowl and carrying its graph to that of a pushed graph with value `-η'` at the centre keeps
the critical points on the sphere and gives a position, if the new minimum is below the sphere. -/
theorem IsBowl.isPosition_of_push {M : Knot} {φ θ : AmbientIsotopy} (hpos : IsPosition M φ)
    {x : E} {e : E ≃ₗᵢ[ℝ] E} {a δ η μ C : ℝ} {P : ℝ × ℝ → ℝ} (hb : IsBowl φ x e a δ η μ C P)
    (hx : x ∈ sphereCritical (radialHeight φ)) {s : ℝ × ℝ → ℝ} {η' : ℝ} (hη' : 0 < η')
    (hs : ContDiff ℝ ∞ s) (hQ0 : P 0 + s 0 = -η')
    (hray : ∀ u, footSq u < δ ^ 2 → u ≠ 0 →
      0 < fderiv ℝ (fun v => footSq v + (P v + s v) ^ 2) u u)
    (hgerm : (fun v => footSq v + (P v + s v) ^ 2) =ᶠ[𝓝 0] fun v => footSq v + η' ^ 2)
    (hlow : ∀ z, ‖z‖ = 1 → η' ^ 2 < radialHeight φ z)
    (hknotfix : ∀ t, θ.toFun 1 (φ.toFun 1 (M.curve t)) = φ.toFun 1 (M.curve t))
    {core : Set E} (hcore : IsClosed core)
    (hcorebox : ∀ p ∈ core, footSq (foot (e p)) < δ ^ 2 ∧ |e p 2 - a| < η)
    (hgraph : ∀ p ∈ φ.toFun 1 '' Metric.sphere 0 1, footSq (foot (e p)) < δ ^ 2 →
      |e p 2 - a| < η → ‖θ.toFun 1 p‖ ^ 2 =
        footSq (foot (e p)) + (P (foot (e p)) + s (foot (e p))) ^ 2)
    (hfixed : ∀ p ∈ φ.toFun 1 '' Metric.sphere 0 1, p ∉ core → θ.toFun 1 p = p) :
    IsPosition M (φ.trans θ) ∧
      sphereCritical (radialHeight (φ.trans θ)) = sphereCritical (radialHeight φ) := by
  set φ' := φ.trans θ
  set G : ℝ × ℝ → ℝ := fun v => footSq v + (P v + s v) ^ 2
  have hT : ∀ z, φ'.toFun 1 z = θ.toFun 1 (φ.toFun 1 z) := fun _ => rfl
  set box : Set E := {p | footSq (foot (e p)) < δ ^ 2 ∧ |e p 2 - a| < η}
  have hbox : IsOpen box :=
    (isOpen_lt (contDiff_footSq.continuous.comp (foot.continuous.comp e.continuous))
      continuous_const).inter (isOpen_lt ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        e.continuous).sub continuous_const).abs) continuous_const)
  have hX' : ∀ z, ‖z‖ = 1 → φ.toFun 1 z ∈ φ.toFun 1 '' Metric.sphere 0 1 := fun z hz =>
    mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)
  have hxG : radialHeight φ' x = η' ^ 2 := by
    rw [radialHeight, hT, hgraph _ (hX' x hb.norm_eq)
      (by simpa [hb.apply_eq, foot, footSq] using pow_pos hb.radius_pos 2)
      (by simpa [hb.apply_eq] using hb.height_pos),
      show foot (e (φ.toFun 1 x)) = 0 by simp [hb.apply_eq, foot]]
    simp [hQ0, footSq]
  -- critical points in the charts
  have hchart : ∀ sd y, (fderiv ℝ (radialHeight φ' ∘ sphereChart sd) y = 0 ↔
      fderiv ℝ (radialHeight φ ∘ sphereChart sd) y = 0) ∧
      (fderiv ℝ (radialHeight φ' ∘ sphereChart sd) y = 0 → ∀ v,
        (∀ w, fderiv ℝ (fderiv ℝ (radialHeight φ' ∘ sphereChart sd)) y v w = 0) → v = 0) ∧
      (fderiv ℝ (radialHeight φ ∘ sphereChart sd) y = 0 → sphereChart sd y ≠ x →
        φ.toFun 1 (sphereChart sd y) ∉ core) := by
    intro sd y
    set F : ℝ × ℝ → E := fun w => φ.toFun 1 (sphereChart sd w)
    have hF : Continuous F :=
      (φ.smooth_at 1).continuous.comp (contDiff_sphereChart sd).continuous
    by_cases hp : F y ∈ box
    · obtain ⟨hev, hbij⟩ := hb.germ_graph hp.1 hp.2
      set pr : ℝ × ℝ → ℝ × ℝ := fun w => foot (e (F w))
      have hpr : ContDiff ℝ ∞ pr := foot.contDiff.comp
        (e.contDiff.comp ((φ.smooth_at 1).comp (contDiff_sphereChart sd)))
      have hmem : ∀ w, F w ∈ φ.toFun 1 '' Metric.sphere 0 1 :=
        fun w => hX' _ (norm_sphereChart sd w)
      have h' : radialHeight φ' ∘ sphereChart sd =ᶠ[𝓝 y] G ∘ pr := by
        filter_upwards [hev, hF.continuousAt.preimage_mem_nhds (hbox.mem_nhds hp)] with w _ hw
        exact hgraph _ (hmem w) hw.1 hw.2
      set g : ℝ × ℝ → ℝ := fun v => footSq v + P v ^ 2
      have h₀ : radialHeight φ ∘ sphereChart sd =ᶠ[𝓝 y] g ∘ pr := by
        filter_upwards [hev] with w hw
        show ‖F w‖ ^ 2 = _
        rw [← e.norm_map, norm_sq_eq_foot, hw.2]
        rfl
      have hu : footSq (pr y) < δ ^ 2 := hp.1
      have hPs := hb.smooth.contDiffAt ((isOpen_disc δ).mem_nhds hu)
      have hGs : ContDiffAt ℝ ∞ G (pr y) :=
        contDiff_footSq.contDiffAt.add ((hPs.add hs.contDiffAt).pow 2)
      have hgs : ContDiffAt ℝ ∞ g (pr y) := contDiff_footSq.contDiffAt.add (hPs.pow 2)
      have hzero : ∀ (f : ℝ × ℝ → ℝ) (k : ℝ × ℝ → ℝ), ContDiffAt ℝ ∞ f (pr y) →
          k =ᶠ[𝓝 y] f ∘ pr → (fderiv ℝ k y = 0 ↔ fderiv ℝ f (pr y) = 0) := fun f k hf hk => by
        rw [hk.fderiv_eq, fderiv_comp y (hf.differentiableAt (by simp))
          (hpr.differentiable (by simp) y)]
        refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => by simp [h]⟩
        obtain ⟨w, rfl⟩ := hbij.2 v
        simpa using DFunLike.congr_fun h w
      -- only the centre is critical
      have hG0 : fderiv ℝ G 0 = 0 := by
        rw [hgerm.fderiv_eq, fderiv_add_const]
        ext <;> simp [fderiv_footSq]
      have hGiff : fderiv ℝ G (pr y) = 0 ↔ pr y = 0 := by
        refine ⟨fun h => ?_, fun h => by rw [h, hG0]⟩
        by_contra hne
        have := hray _ hu hne
        rw [h] at this
        exact lt_irrefl _ this
      have hgonly : fderiv ℝ g (pr y) = 0 → pr y = 0 := fun h => by
        by_contra hne
        have hd' : HasFDerivAt g _ (pr y) :=
          ((contDiff_footSq.differentiable (by simp) _).hasFDerivAt).add
            ((hPs.differentiableAt (by simp)).hasFDerivAt.pow 2)
        rw [hd'.fderiv] at h
        have h1 := DFunLike.congr_fun h (pr y)
        simp [fderiv_footSq] at h1
        have h2 := hb.rises _ hu
        have h3 : 0 < μ * footSq (pr y) := mul_pos hb.slope_pos (footSq_pos hne)
        simp only [footSq] at h1 h2 h3
        linarith
      have hcentre : pr y = 0 → sphereChart sd y = x := fun h => φ.injective_at 1 <| e.injective <| by
        rw [hb.apply_eq]
        have hz : e (F y) 2 = a := by rw [hev.self_of_nhds.2]; show P (pr y) = a; rw [h, hb.apply_zero]
        have h0 := Prod.ext_iff.1 h
        ext j
        fin_cases j
        exacts [by simpa [pr, foot] using h0.1, by simpa [pr, foot] using h0.2, by simpa using hz]
      refine ⟨?_, fun hcrit v hv => ?_, fun hcrit hne => absurd (hcentre (hgonly
        ((hzero g _ hgs h₀).1 hcrit))) hne⟩
      · rw [hzero G _ hGs h', hGiff]
        refine ⟨fun h => ?_, fun h => hgonly ((hzero g _ hgs h₀).1 h)⟩
        rw [fderiv_comp_sphereChart_eq_zero_iff_mem
          ((contDiff_radialHeight φ).differentiable (by simp)), hcentre h]
        exact hx
      · have hpr0 := hGiff.1 ((hzero G _ hGs h').1 hcrit)
        have h2 := hv v
        rw [h'.fderiv.fderiv_eq, fderiv_fderiv_comp_apply
          (hGs.of_le (WithTop.coe_le_coe.2 le_top)) (hpr.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
          (hGiff.2 hpr0), hpr0, hgerm.fderiv.fderiv_eq] at h2
        set w := fderiv ℝ pr y v with hw
        have hsecond : fderiv ℝ (fderiv ℝ fun v => footSq v + η' ^ 2) 0 w w = 2 * footSq w := by
          have h1 : fderiv ℝ (fun v => footSq v + η' ^ 2) = fun z =>
              (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := funext fun z => by
            rw [fderiv_add_const]
            ext <;> simp [fderiv_footSq]
          have hf₁ : HasFDerivAt (fun z : ℝ × ℝ => 2 * z.1)
              ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (2 : ℝ)
          have hf₂ : HasFDerivAt (fun z : ℝ × ℝ => 2 * z.2)
              ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (2 : ℝ)
          have hf : HasFDerivAt (fun z : ℝ × ℝ => (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) _ 0 :=
            (hf₁.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
              (hf₂.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
          rw [h1, hf.fderiv]
          simp [footSq]
          ring
        have hw0 : w = 0 := by
          by_contra hne
          linarith [footSq_pos hne]
        exact hbij.1 (hw0.trans (map_zero _).symm)
    · have hpc : F y ∉ core := fun h => hp (hcorebox _ h)
      have h' : radialHeight φ' ∘ sphereChart sd =ᶠ[𝓝 y] radialHeight φ ∘ sphereChart sd := by
        filter_upwards [hF.continuousAt.preimage_mem_nhds (hcore.isOpen_compl.mem_nhds hpc)] with w hw
        show ‖θ.toFun 1 (F w)‖ ^ 2 = ‖F w‖ ^ 2
        rw [hfixed _ (hX' _ (norm_sphereChart sd w)) hw]
      refine ⟨by rw [h'.fderiv_eq], fun hcrit v hv => ?_, fun _ _ => hpc⟩
      rw [h'.fderiv_eq] at hcrit
      refine hpos.morse sd y hcrit v fun w => ?_
      have := hv w
      rwa [h'.fderiv.fderiv_eq] at this
  have hcrit : sphereCritical (radialHeight φ') = sphereCritical (radialHeight φ) := by
    unfold sphereCritical
    exact iUnion_congr fun sd => congrArg _ (Set.ext fun y => (hchart sd y).1)
  have hothers : ∀ z ∈ sphereCritical (radialHeight φ), z ≠ x →
      radialHeight φ' z = radialHeight φ z := by
    intro z hz hne
    obtain ⟨sd, y, hy, rfl⟩ := mem_iUnion.1 hz
    show ‖θ.toFun 1 _‖ ^ 2 = _
    rw [hfixed _ (hX' _ (norm_sphereChart sd y)) ((hchart sd y).2.2 hy hne)]
    rfl
  have hcurve : (fun t => radialHeight φ' (M.curve t)) = fun t => radialHeight φ (M.curve t) :=
    funext fun t => by
      show ‖θ.toFun 1 (φ.toFun 1 (M.curve t))‖ ^ 2 = _
      rw [hknotfix]
      rfl
  refine ⟨⟨⟨⟨fun t => ?_, ?_⟩, fun z hz => ?_,
    fun sd y => (hchart sd y).2.1, fun t ht => ?_⟩, ?_, ?_, ?_⟩, hcrit⟩
  · show θ.toFun 1 (φ.toFun 1 (M.curve t)) ≠ 0
    rw [hknotfix]
    have := hpos.knot.ne_zero t
    rwa [Knot.move_curve_apply] at this
  · rw [← radialHeight_curve, hcurve, radialHeight_curve]
    exact hpos.knot.simple
  · intro h0
    have h0' : θ.toFun 1 (φ.toFun 1 z) = 0 := h0
    by_cases hpc : φ.toFun 1 z ∈ core
    · have := hgraph _ (hX' z hz) (hcorebox _ hpc).1 (hcorebox _ hpc).2
      rw [h0', norm_zero] at this
      rcases eq_or_ne (foot (e (φ.toFun 1 z))) 0 with hu | hu
      · simp [hu, hQ0, footSq] at this
        nlinarith [pow_pos hη' 2]
      · nlinarith [footSq_pos hu]
    · rw [hfixed _ (hX' z hz) hpc] at h0'
      exact hpos.ne_zero z hz h0'
  · rw [hcurve]
    exact hpos.deriv_ne_zero t ht
  · rw [hcrit]
    intro z hz w hw hzw
    rcases eq_or_ne z x with rfl | hne <;> rcases eq_or_ne w z with rfl | hne'
    · rfl
    · rw [hxG, hothers w hw hne'] at hzw
      exact absurd hzw (hlow w (norm_of_mem_sphereCritical hw)).ne
    · rfl
    · rcases eq_or_ne w x with rfl | hne''
      · rw [hxG, hothers z hz hne] at hzw
        exact absurd hzw.symm (hlow z (norm_of_mem_sphereCritical hz)).ne
      · rw [hothers z hz hne, hothers w hw hne''] at hzw
        exact hpos.injOn hz hw hzw
  · intro t ht z hz
    rw [hcrit] at hz
    rw [show radialHeight φ' (M.curve t) = radialHeight φ (M.curve t) from congrFun hcurve t]
    rcases eq_or_ne z x with rfl | hne
    · rw [hxG]
      exact (hlow _ ht).ne
    · rw [hothers z hz hne]
      exact hpos.regular t ht z hz
  · rintro _ ⟨⟨t, rfl⟩, ht⟩ _ ⟨⟨t', rfl⟩, ht'⟩ h
    exact hpos.injOn_punctures ⟨mem_range_self t, ht⟩ ⟨mem_range_self t', ht'⟩
      ((congrFun hcurve t).symm.trans (h.trans (congrFun hcurve t')))

/-- A bowl whose box the knot misses and below which a descent reaches the origin off the placed
sphere has a finger: a move fixing the knot and the points not within `a + ζ` of the origin, after
which the critical points on the sphere are the same and the place at height `a + ζ` over the bowl
descends to the origin. -/
theorem exists_finger {M : Knot} {φ : AmbientIsotopy} (hpos : IsPosition M φ) {x : E}
    {e : E ≃ₗᵢ[ℝ] E} {a δ η μ C : ℝ} {P : ℝ × ℝ → ℝ} (hb : IsBowl φ x e a δ η μ C P)
    (hx : x ∈ sphereCritical (radialHeight φ))
    (hknot : ∀ p : E, footSq (foot (e p)) < δ ^ 2 → |e p 2 - a| < η →
      p ∉ range fun t => φ.toFun 1 (M.curve t))
    {b : ℝ} (hb0 : 0 < b) (hba : b < a)
    (hfree : ∀ r ∈ Ico b a, e.symm !₂[0, 0, r] ∉
      φ.toFun 1 '' Metric.sphere 0 1 ∪ range fun t => φ.toFun 1 (M.curve t))
    (hd : Descends (φ.toFun 1 '' Metric.sphere 0 1) (e.symm !₂[0, 0, b]) 0)
    {ζ : ℝ} (hζ : 0 < ζ) (hζη : ζ < η) :
    ∃ θ : AmbientIsotopy, (∀ t, θ.toFun 1 (φ.toFun 1 (M.curve t)) = φ.toFun 1 (M.curve t)) ∧
      (∀ p : E, a + ζ ≤ ‖p‖ → θ.toFun 1 p = p) ∧ IsPosition M (φ.trans θ) ∧
      sphereCritical (radialHeight (φ.trans θ)) = sphereCritical (radialHeight φ) ∧
      Descends ((φ.trans θ).toFun 1 '' Metric.sphere 0 1) (e.symm !₂[0, 0, a + ζ]) 0 := by
  set X := φ.toFun 1 '' Metric.sphere 0 1 with hXdef
  set γ : ℝ → E := fun t => φ.toFun 1 (M.curve t) with hγdef
  have hXcpt : IsCompact X := (isCompact_sphere 0 1).image (φ.smooth_at 1).continuous
  have hγs : ContDiff ℝ ∞ γ := (φ.smooth_at 1).comp M.contDiff_curve
  have hγc : IsCompact (range γ) := by
    rw [show range γ = φ.toFun 1 '' range M.curve from range_comp _ _]
    exact (M.1.isCompact_range_curve _).image (φ.smooth_at 1).continuous
  have hγ0 : ∀ t, γ t ≠ 0 := fun t => by
    have := hpos.knot.ne_zero t
    rwa [Knot.move_curve_apply] at this
  have ha0 : 0 < a := hb.height_pos.trans hb.height_lt
  set n : E := e.symm !₂[0, 0, 1] with hndef
  have hrn : ∀ r : ℝ, r • n = e.symm !₂[0, 0, r] := fun r => by
    rw [hndef, ← map_smul]
    congr 1
    ext j; fin_cases j <;> simp
  have hen : ∀ r : ℝ, e (r • n) = !₂[0, 0, r] := fun r => by rw [hrn, e.apply_symm_apply]
  have hn : ‖n‖ = 1 := by
    rw [hndef, LinearIsometryEquiv.norm_map, ← pow_left_inj₀ (norm_nonneg _) zero_le_one
      two_ne_zero, norm_vec_sq (0, 0)]
    simp [footSq]
  -- radii: the straightening moves nothing from `A` on
  set m := (max b (a - η) + a) / 2 with hmdef
  have hma : m < a := by linarith [max_lt hba (by linarith [hb.height_pos] : a - η < a)]
  have hbm : b < m := by linarith [le_max_left b (a - η)]
  have hmη : a - η < m := by linarith [le_max_right b (a - η)]
  set A := (m + a) / 2 with hAdef
  set η₂ := a - A with hη₂def
  have hη₂ : 0 < η₂ := by linarith
  have hη₂η : η₂ < η := by linarith
  obtain ⟨d, hds, hd1, hdn, hdoff⟩ := exists_smooth_radialPath hXcpt.isClosed hγs hγc hγ0 hn hb0 hbm
    (fun r hr => by rw [hrn]; exact hfree r ⟨hr.1, hr.2.trans_lt hma⟩) (by rwa [hrn])
  obtain ⟨ρ₀, hρ₀, hρ₀off⟩ := Metric.mem_nhds_iff.1
    (((hXcpt.union hγc).isClosed.isOpen_compl).mem_nhds (show (0 : E) ∈ (X ∪ range γ)ᶜ by
      rintro (⟨z, hz, hz0⟩ | ⟨t, ht⟩)
      · exact hpos.ne_zero z (mem_sphere_zero_iff_norm.1 hz) hz0
      · exact hγ0 t ht))
  set ρ := min (ρ₀ / 2) b
  have hρ : 0 < ρ := lt_min (half_pos hρ₀) hb0
  have hρb : ρ ≤ b := min_le_right _ _
  have hρ₀' : ρ < ρ₀ := (min_le_left _ _).trans_lt (half_lt_self hρ₀)
  have hball : ∀ p : E, ‖p‖ ≤ ρ → p ∉ X ∪ range γ := fun p hp =>
    hρ₀off (mem_ball_zero_iff.2 (hp.trans_lt hρ₀'))
  obtain ⟨ψ, hψn, hψfix, hψpath⟩ := exists_straighten_radialPath hds hd1 hρ
    (hρb.trans hbm.le) (by linarith : m < A) hdn
  have hψfix' : ∀ p : E, A ≤ ‖p‖ → ψ.invFun 1 p = p := fun p hp => by
    conv_lhs => rw [← hψfix 1 p hp]
    exact ψ.left_inv 1 p
  -- the small disc round the centre
  set κ := min ζ η₂ / 4 with hκdef
  have hκ : 0 < κ := by positivity
  have hκζ : 4 * κ ≤ ζ := by linarith [min_le_left ζ η₂]
  have hκη : 4 * κ ≤ η₂ := by linarith [min_le_right ζ η₂]
  obtain ⟨δ₂, hδ₂, hδ₂δ, hδ₂P⟩ : ∃ δ₂ > 0, δ₂ ≤ δ ∧
      ∀ u, footSq u < δ₂ ^ 2 → |P u - a| < κ := by
    have h0 : (0 : ℝ × ℝ) ∈ {u | footSq u < δ ^ 2} := by
      simpa [footSq] using pow_pos hb.radius_pos 2
    have hc := ((hb.smooth.continuousOn.continuousAt ((isOpen_disc δ).mem_nhds h0)).sub
      (continuousAt_const (y := a))).abs.preimage_mem_nhds
        (Iio_mem_nhds (by simp [hb.apply_zero, hκ] : |P 0 - a| < κ))
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 hc
    refine ⟨min r δ, lt_min hr hb.radius_pos, min_le_right _ _, fun u hu => hr' ?_⟩
    rw [mem_ball_zero_iff]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1
      ((sq_norm_le_footSq u).trans_lt (hu.trans_le
        (pow_le_pow_left₀ (le_min hr.le hb.radius_pos.le) (min_le_left _ _) 2)))
  have hsub : ∀ u, footSq u < δ₂ ^ 2 → footSq u < δ ^ 2 := fun u hu =>
    hu.trans_le (pow_le_pow_left₀ hδ₂.le hδ₂δ 2)
  have hb₂ : IsBowl φ x e a δ₂ η₂ μ C P :=
    { hb with
      radius_pos := hδ₂
      height_pos := hη₂
      height_lt := hη₂η.trans hb.height_lt
      smooth := hb.smooth.mono hsub
      window := fun u hu => (hδ₂P u hu).trans (by linarith)
      graph := fun p hp hp' => hb.graph p (hsub _ hp) (hp'.trans hη₂η)
      rises := fun u hu => hb.rises u (hsub u hu)
      bound := fun u hu => hb.bound u (hsub u hu) }
  set box : Set E := {p | footSq (foot (e p)) < δ₂ ^ 2 ∧ |e p 2 - a| < η₂}
  have hbox : IsOpen box :=
    (isOpen_lt (contDiff_footSq.continuous.comp (foot.continuous.comp e.continuous))
      continuous_const).inter (isOpen_lt ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        e.continuous).sub continuous_const).abs) continuous_const)
  have hboxA : ∀ p ∈ box, A < ‖p‖ := fun p hp => by
    have h1 : |e p 2| ≤ ‖p‖ := by
      rw [← e.norm_map p]
      exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (e p) 2)
    linarith [(abs_lt.1 hp.2).1, le_abs_self (e p 2)]
  -- the tube round the segment
  set K : Set E := (fun p => e (ψ.invFun 1 p)) '' (range γ ∪ X \ box)
  have hK : IsCompact K := (hγc.union (hXcpt.diff hbox)).image
    (e.continuous.comp (ψ.smooth_inv_at 1).continuous)
  set u₀ := a + 2 * κ with hu₀
  have haxisK : ∀ z ∈ Icc (-ρ) u₀, (!₂[0, 0, z] : E) ∉ K := by
    rintro z hz ⟨q, hq, hqz⟩
    have hq' : q = ψ.toFun 1 (z • n) := by
      rw [hrn, ← hqz, e.symm_apply_apply, ψ.right_inv]
    have hnz : ‖z • n‖ = |z| := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
    rcases le_or_gt |z| ρ with h | h
    · exact hball q (by rw [hq', hψn, hnz]; exact h) (hq.imp id fun hh => hh.1).symm
    have hz0 : 0 < z := by
      by_contra h0
      rw [abs_of_nonpos (not_lt.1 h0)] at h
      linarith [hz.1]
    rw [abs_of_pos hz0] at h hnz
    rcases le_or_gt z m with hzm | hzm
    · rw [hq', hψpath z ⟨h.le, by linarith⟩] at hq
      exact hdoff z ⟨hz0.le, hzm⟩ (hq.imp id fun hh => hh.1).symm
    have hqn : q = z • n := by
      rcases le_or_gt z A with hzA | hzA
      · rw [hq', hψpath z ⟨h.le, hzA⟩, hdn z hzm.le]
      · rw [hq', hψfix 1 _ (by rw [hnz]; exact hzA.le)]
    have hfoot : foot (e q) = 0 := by rw [hqn, hen]; simp [foot]
    have he2 : e q 2 = z := by rw [hqn, hen]; simp
    have hzη : |e q 2 - a| < η := by
      rw [he2, abs_lt]
      constructor <;> linarith [hz.2]
    rcases hq with hq | ⟨hqX, hqb⟩
    · exact hknot q (by simpa [hfoot, footSq] using pow_pos hb.radius_pos 2) hzη hq
    · rcases lt_or_ge z a with hza | hza
      · exact hfree z ⟨by linarith, hza⟩ (by rw [← hrn, ← hqn]; exact .inl hqX)
      · exact hqb ⟨by simpa [hfoot, footSq] using pow_pos hδ₂ 2, by
          rw [he2, abs_lt]
          constructor <;> linarith [hz.2]⟩
  obtain ⟨δ₃, hδ₃, hδ₃δ, hδ₃u, htube⟩ : ∃ δ₃ > 0, δ₃ ≤ δ₂ ∧ δ₃ ^ 2 + u₀ ^ 2 < (a + ζ) ^ 2 ∧
      ∀ p : E, footSq (foot p) < δ₃ ^ 2 → p 2 ∈ Icc (-ρ) u₀ → p ∉ K := by
    obtain ⟨r, hr, hr'⟩ := exists_tube_disjoint hK haxisK
    set g := (a + ζ) ^ 2 - u₀ ^ 2 with hg
    have hg0 : 0 < g := sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
    set r' := min (min r δ₂) (Real.sqrt g / 2)
    have hr0 : 0 < r' := lt_min (lt_min hr hδ₂) (by positivity)
    have hrg : r' ^ 2 < g := by
      calc r' ^ 2 ≤ (Real.sqrt g / 2) ^ 2 := pow_le_pow_left₀ hr0.le (min_le_right _ _) 2
        _ < g := by rw [div_pow, Real.sq_sqrt hg0.le]; linarith
    refine ⟨r', hr0, (min_le_left _ _).trans (min_le_right _ _), by linarith, fun p hp hp2 => ?_⟩
    exact hr' p (hp.trans_le (pow_le_pow_left₀ hr0.le ((min_le_left _ _).trans (min_le_left _ _)) 2)) hp2
  set δ' := δ₃ / 2 with hδ'def
  have hδ' : 0 < δ' := half_pos hδ₃
  have hδ'2 : 2 * δ' ^ 2 < δ₃ ^ 2 := by rw [hδ'def]; nlinarith
  have hδ'3 : 3 * δ' ^ 2 < δ₂ ^ 2 := by
    rw [hδ'def]; nlinarith [pow_le_pow_left₀ hδ₃.le hδ₃δ 2]
  -- the push
  obtain ⟨ε, hε, hpush⟩ := exists_pushedGraph hb.slope_pos hb.const_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * a) hδ' hδ'3 hb₂.smooth
    (fun u hu => by constructor <;> linarith [(abs_lt.1 (hδ₂P u hu)).1, (abs_lt.1 (hδ₂P u hu)).2])
    hb₂.rises hb₂.bound
  set η' := min ε (ρ / 4)
  have hη' : 0 < η' := lt_min hε (by positivity)
  obtain ⟨s, hs, hsc, hsupp, hQ, hQ0, hray, hgerm⟩ := hpush η' ⟨hη', min_le_left _ _⟩
  have hη'ρ : η' ≤ ρ / 4 := min_le_right _ _
  obtain ⟨S, hSfoot, hSfix, hSmove⟩ := exists_columnShift hs hsc (l := -ρ) (a := -(2 * η'))
    (b := a + κ) (u := u₀) (by linarith) (by linarith)
  set H : AmbientIsotopy :=
    { toFun := fun t p => e.symm (S.toFun t (e p))
      invFun := fun t p => e.symm (S.invFun t (e p))
      smooth := e.symm.contDiff.comp
        (S.smooth.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)))
      smooth_inv := e.symm.contDiff.comp
        (S.smooth_inv.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)))
      left_inv := fun t p => by simp [S.left_inv]
      right_inv := fun t p => by simp [S.right_inv]
      map_zero := fun p => by simp [S.map_zero] }
  set θ := ψ.conjEnd H with hθdef
  set tube : Set E := {q | footSq (foot (e q)) < 2 * δ' ^ 2 ∧ e q 2 ∈ Ioo (-ρ) u₀}
  have hH : ∀ q ∉ tube, H.toFun 1 q = q := fun q hq => by
    show e.symm (S.toFun 1 (e q)) = q
    rw [hSfix 1 _ ?_, e.symm_apply_apply]
    by_contra h
    rw [not_or, not_not] at h
    exact hq ⟨hsupp _ h.1, h.2⟩
  have hθfix : ∀ p, ψ.invFun 1 p ∉ tube → θ.toFun 1 p = p := fun p hp =>
    AmbientIsotopy.conjEnd_toFun_of_notMem hH
      (by rintro ⟨q, hq, rfl⟩; exact hp (by rwa [ψ.left_inv]))
  have hθK : ∀ p ∈ range γ ∪ X \ box, θ.toFun 1 p = p := fun p hp => hθfix p fun ht =>
    htube (e (ψ.invFun 1 p)) (ht.1.trans hδ'2) (Ioo_subset_Icc_self ht.2) ⟨p, hp, rfl⟩
  have hknotfix : ∀ t, θ.toFun 1 (γ t) = γ t := fun t => hθK _ (.inl (mem_range_self t))
  have hfar : ∀ p : E, a + ζ ≤ ‖p‖ → θ.toFun 1 p = p := fun p hp => hθfix p fun ht => by
    have hn' : ‖ψ.invFun 1 p‖ = ‖p‖ := by
      have := hψn 1 (ψ.invFun 1 p); rwa [ψ.right_inv, eq_comm] at this
    have h1 : ‖p‖ ^ 2 < (a + ζ) ^ 2 := by
      rw [← hn', ← e.norm_map, norm_sq_eq_foot]
      have : e (ψ.invFun 1 p) 2 ^ 2 ≤ u₀ ^ 2 := sq_le_sq'
        (by linarith [ht.2.1, hb.height_lt]) ht.2.2.le
      linarith [ht.1]
    linarith [pow_le_pow_left₀ (by linarith) hp 2]
  -- the graph after the push
  set G : ℝ × ℝ → ℝ := fun v => footSq v + (P v + s v) ^ 2
  have hgraph : ∀ p ∈ X, p ∈ box →
      θ.toFun 1 p = ψ.toFun 1 (e.symm !₂[(foot (e p)).1, (foot (e p)).2,
        P (foot (e p)) + s (foot (e p))]) ∧ ‖θ.toFun 1 p‖ ^ 2 = G (foot (e p)) := by
    intro p hpX hp
    set u := foot (e p) with hu
    have hz : e p 2 = P u := (hb₂.graph p hp.1 hp.2).1 hpX
    have hep : e p = !₂[u.1, u.2, P u] := by
      rw [← hz]; ext j; fin_cases j <;> simp [hu, foot]
    have hu' : ((e p) 0, (e p) 1) = u := by simp [hu, foot]
    have hmv : S.toFun 1 (e p) = !₂[u.1, u.2, P u + s u] := by
      rw [hSmove 1 _ fun v hv => ?_, hu', hep]
      · ext j; fin_cases j <;> simp
      rw [uIcc_of_le zero_le_one] at hv
      rw [hu', hz]
      have h1 := hQ u hp.1
      have h2 := (abs_lt.1 (hδ₂P u hp.1))
      exact ⟨by linarith only [h1.1, hη', mul_nonneg (sub_nonneg.2 hv.2) (sub_nonneg.2 h1.2)],
        by linarith only [h2.2, mul_nonneg hv.1 (sub_nonneg.2 h1.2)]⟩
    have e1 : θ.toFun 1 p = ψ.toFun 1 (e.symm !₂[u.1, u.2, P u + s u]) := by
      show ψ.toFun 1 (e.symm (S.toFun 1 (e (ψ.invFun 1 p)))) = _
      rw [hψfix' p (hboxA p hp).le, hmv]
    refine ⟨e1, ?_⟩
    rw [e1, hψn, LinearIsometryEquiv.norm_map, norm_vec_sq]
  set φ' := φ.trans θ
  have hT : ∀ z, φ'.toFun 1 z = θ.toFun 1 (φ.toFun 1 z) := fun _ => rfl
  -- outside a closed part of the box nothing on the sphere moves
  set core : Set E := {p | footSq (foot (e p)) ≤ 2 * δ' ^ 2 ∧ |e p 2 - a| ≤ κ}
  have hcore : IsClosed core :=
    (isClosed_le (contDiff_footSq.continuous.comp (foot.continuous.comp e.continuous))
      continuous_const).inter (isClosed_le ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        e.continuous).sub continuous_const).abs) continuous_const)
  have hcorebox : core ⊆ box := fun p hp => ⟨hp.1.trans_lt (by linarith [pow_pos hδ' 2]),
    hp.2.trans_lt (by linarith)⟩
  have hθX : ∀ p ∈ X, p ∉ core → θ.toFun 1 p = p := fun p hp hpc => by
    by_cases hpb : p ∈ box
    · refine hθfix p fun ht => hpc ?_
      simp only [tube, mem_ofPred_eq, hψfix' p (hboxA p hpb).le] at ht
      refine ⟨ht.1.le, ?_⟩
      rw [(hb₂.graph p hpb.1 hpb.2).1 hp]
      exact (hδ₂P _ hpb.1).le
    · exact hθK p (.inr ⟨hp, hpb⟩)
  have hlow : ∀ z, ‖z‖ = 1 → η' ^ 2 < radialHeight φ z := fun z hz => by
    refine pow_lt_pow_left₀ (lt_of_not_ge fun h => ?_) hη'.le two_ne_zero
    exact hball _ (by linarith) (.inl (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)))
  obtain ⟨hnew, hcrit⟩ := hb₂.isPosition_of_push hpos hx hη' hs hQ0 hray hgerm hlow hknotfix hcore
    hcorebox (fun p hp h₁ h₂ => (hgraph p hp ⟨h₁, h₂⟩).2) hθX
  refine ⟨θ, hknotfix, hfar, hnew, hcrit, ?_⟩
  have hnorm : ∀ r, 0 ≤ r → ‖ψ.toFun 1 (r • n)‖ = r := fun r hr => by
    rw [hψn, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  have htop : ‖e.symm !₂[0, 0, a + ζ]‖ = a + ζ := by
    rw [← hrn, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  refine ⟨by rw [norm_zero]; exact norm_nonneg _, fun r => ψ.toFun 1 (r • n),
    ((ψ.smooth_at 1).continuous.comp (continuous_id.smul continuous_const)).continuousOn,
    norm_eq_zero.1 (by rw [norm_zero]; exact hnorm 0 le_rfl), ?_, fun r hr => ?_⟩
  · show ψ.toFun 1 _ = _
    rw [htop, hψfix 1 _ (by rw [hrn, htop]; linarith), hrn]
  rw [norm_zero, htop] at hr
  refine ⟨hnorm r hr.1, ?_⟩
  rintro ⟨z, hz, hzr⟩
  rw [hT] at hzr
  simp only at hzr
  by_cases hpc : φ.toFun 1 z ∈ core
  · rw [(hgraph _ (mem_image_of_mem _ hz) (hcorebox hpc)).1] at hzr
    have h1 := congrArg e (ψ.injective_at 1 hzr)
    rw [e.apply_symm_apply, hen] at h1
    have hu : foot (e (φ.toFun 1 z)) = 0 := by
      simpa [foot] using congrArg foot h1
    have h2 := congrArg (fun q : E => q 2) h1
    simp [hu, hQ0] at h2
    linarith [hr.1]
  rw [hθX _ (mem_image_of_mem _ hz) hpc] at hzr
  set p := φ.toFun 1 z
  have hpX : p ∈ X := mem_image_of_mem _ hz
  rcases le_or_gt r ρ with h | h
  · exact hball p (by rw [hzr, hnorm r hr.1]; exact h) (.inl hpX)
  rcases le_or_gt r m with hm | hm
  · rw [hψpath r ⟨h.le, by linarith⟩] at hzr
    exact hdoff r ⟨hr.1, hm⟩ (.inl (hzr ▸ hpX))
  have hrn' : ψ.toFun 1 (r • n) = r • n := by
    rcases le_or_gt r A with hA | hA
    · rw [hψpath r ⟨h.le, hA⟩, hdn r hm.le]
    · exact hψfix 1 _ (by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hA.le)
  rw [hrn'] at hzr
  rcases lt_or_ge r a with hra | hra
  · exact hfree r ⟨by linarith, hra⟩ (by rw [← hrn, ← hzr]; exact .inl hpX)
  have hfoot : foot (e p) = 0 := by rw [hzr, hen]; simp [foot]
  have he2 : e p 2 = r := by rw [hzr, hen]; simp
  have hra' : r = a := by
    have := (hb.graph p (by simpa [hfoot, footSq] using pow_pos hb.radius_pos 2)
      (by rw [he2, abs_lt]; constructor <;> linarith [hr.2, hb.height_pos])).1 hpX
    rwa [he2, hfoot, hb.apply_zero] at this
  refine hpc ⟨by simp [hfoot, footSq]; positivity, ?_⟩
  simp [he2, hra', hκ.le]

end Canon.BridgeSphere
