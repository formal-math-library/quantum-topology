/-
Functions of the places of the points of a holomorphic curve.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.NearCores
import Canon.Lemmas.SeibergWitten.VortexSurface.CentreIntegrals
import Canon.Lemmas.SeibergWitten.VortexSurface.LateZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.StripLift

/-!
# Functions of the places

The points of a holomorphic curve lie over places of a strip. Where the normal fields of functions
on the strip are not zero, the places depend continuously on the points, and functions of the places
are bounded over tubes about the curve by functions on the plane.

## Main definition

* `SeibergWitten.VortexSurface.IsSpreadOut`: parts of a curve with these bounds.

## Main results

* `SeibergWitten.VortexSurface.IsStripLift.continuousWithinAt`: the places are continuous.
* `SeibergWitten.VortexSurface.IsStripLift.exists_isSpreadOut`: late zeros near a point.
-/

open Complex Filter FloerAnalysis Manifold MeasureTheory SeibergWitten.DiscSurface Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {n : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  [MeasurableSpace Y] [BorelSpace Y] {K : ℝ} {W : Fin n → Set ℂ} {π : ℝ × Y → ℂ}
  {L L' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)}

/-- Multiples of one component are test functions. -/
theorem isPlaneTest_smul_single {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {j : Fin n} (hfW : tsupport f ⊆ W j) (b : ℂ) (i : Fin n) :
    IsPlaneTest (W i) fun z => (f z • EuclideanSpace.single j b) i := by
  have h1 (z : ℂ) : (f z • EuclideanSpace.single j b) i = f z • if i = j then b else 0 := by
    rw [PiLp.smul_apply, PiLp.single_apply]
  simp only [h1]
  refine ⟨hf.smul contDiff_const, hfc.smul_right, ?_⟩
  by_cases hi : i = j
  · subst hi
    exact (tsupport_smul_subset_left f _).trans hfW
  · simp [hi]

/-- The places of the points of a curve are continuous where a field is not zero. -/
theorem IsStripLift.continuousWithinAt (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    {p : ℝ × Y} {j : Fin n} (h0 : σ p.1 p.2 = 0) (hj : W j ∈ 𝓝 (π p)) {b : ℂ}
    (hb : L p (EuclideanSpace.single j b) ≠ 0) :
    ContinuousWithinAt π {p | σ p.1 p.2 = 0} p := by
  refine fun U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hj hU)
  let f : ContDiffBump (π p) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have h1 : tsupport f = Metric.closedBall (π p) ε := f.tsupport_eq
  obtain ⟨η, w, hη, -, -, h2, -⟩ := h.exists_field _ (isPlaneTest_smul_single f.contDiff
    f.hasCompactSupport (h1.trans_subset (hεU.trans inter_subset_left)) b)
  have h3 : η p.1 p.2 ≠ 0 := by
    rw [(h2 p.1 p.2 h0).1, f.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
      one_smul]
    exact hb
  rw [mem_map, mem_nhdsWithin_iff_eventually]
  filter_upwards [(hη.1.continuous.tendsto p).eventually_ne h3] with q hq hq0
  rw [(h2 q.1 q.2 hq0).1] at hq
  have h4 : f (π q) ≠ 0 := fun h4 => hq (by rw [h4, zero_smul, map_zero])
  exact (hεU (h1 ▸ subset_tsupport _ h4)).2

/-- Functions of the places over a part `S` of a curve are bounded over tubes by functions on the
plane. -/
def IsSpreadOut (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (π : ℝ × Y → ℂ) (S : Set (ℝ × Y)) : Prop :=
  (∀ p ∈ S, ContinuousWithinAt π {p | σ p.1 p.2 = 0} p) ∧
    ∃ K, 0 ≤ K ∧ ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → ∀ r ∈ Ioc 0 d,
      AEStronglyMeasurable (fun p => f (π (foot p))) ((volume.prod (frameVolume e)).restrict
        {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S}) ∧
      ∫⁻ p in {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S}, ‖f (π (foot p))‖ₑ ^ 2
        ∂(volume.prod (frameVolume e)) ≤ ENNReal.ofReal (K * r ^ 2) * ∫⁻ z, ‖f z‖ₑ ^ 2

theorem isSpreadOut_empty : IsSpreadOut e σ d foot π ∅ :=
  ⟨fun p hp => hp.elim, 0, le_rfl, fun f _ _ r _ => by simp⟩

theorem IsSpreadOut.union {S S' : Set (ℝ × Y)} (h : IsSpreadOut e σ d foot π S)
    (h' : IsSpreadOut e σ d foot π S') : IsSpreadOut e σ d foot π (S ∪ S') := by
  obtain ⟨h1, K, hK, h2⟩ := h
  obtain ⟨h1', K', hK', h2'⟩ := h'
  refine ⟨fun p hp => hp.elim (h1 p) (h1' p), K + K', add_nonneg hK hK', fun f hf hfc r hr => ?_⟩
  have h3 : {p : ℝ × Y | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S ∪ S'} =
      {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S} ∪ {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S'} := by
    ext p
    exact and_or_left
  rw [h3]
  refine ⟨(aestronglyMeasurable_union_iff).2 ⟨(h2 f hf hfc r hr).1, (h2' f hf hfc r hr).1⟩,
    (lintegral_union_le _ _ _).trans ?_⟩
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  exact add_le_add (h2 f hf hfc r hr).2 (h2' f hf hfc r hr).2

/-- The bound for integrals of real functions. -/
theorem IsSpreadOut.exists_integral_le {S : Set (ℝ × Y)} (h : IsSpreadOut e σ d foot π S) :
    ∃ K, 0 ≤ K ∧ ∀ r ∈ Ioc 0 d, ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      IntegrableOn (fun p => f (π (foot p))) {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S}
        (volume.prod (frameVolume e)) ∧
      ∫ p in {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S}, f (π (foot p)) ∂(volume.prod (frameVolume e)) ≤
        K * r ^ 2 * ∫ z, f z := by
  obtain ⟨-, K, hK, h1⟩ := h
  refine ⟨K, hK, fun r hr f hf hfc hf0 => ?_⟩
  obtain ⟨-, h2⟩ := h1 (fun z => √(f z)) hf.sqrt (hfc.comp_left Real.sqrt_zero) r hr
  have h3 (x : ℝ) (hx : 0 ≤ x) : ‖√x‖ₑ ^ 2 = ENNReal.ofReal x := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]
  simp only [h3 _ (hf0 _)] at h2
  have h4 := hf.integrable_of_hasCompactSupport hfc (μ := volume)
  rw [← ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ hf0),
    ← ENNReal.ofReal_mul (by positivity)] at h2
  have h5 : IntegrableOn (fun p => f (π (foot p))) {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S}
      (volume.prod (frameVolume e)) :=
    ⟨(h1 f hf hfc r hr).1, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => hf0 _)).2
      (h2.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨h5, ?_⟩
  rwa [← ofReal_integral_eq_lintegral_ofReal h5 (ae_of_all _ fun p => hf0 _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg hf0))] at h2

/-- Late places near the point `s`. -/
theorem exists_isClosed_subset_interior {ς s : ℝ} {U : Set ℂ}
    (hU : U ∈ comap (fun z : ℂ => ς * z.im) atTop ⊓ comap re (𝓝 s)) :
    ∃ V ⊆ interior U, IsClosed V ∧ V ∈ comap (fun z : ℂ => ς * z.im) atTop ⊓ comap re (𝓝 s) := by
  obtain ⟨⟨T, ε⟩, ⟨-, hε⟩, h1⟩ := ((atTop_basis.comap fun z : ℂ => ς * z.im).inf
    (Metric.nhds_basis_ball.comap re)).mem_iff.1 hU
  have hε : 0 < ε := hε
  refine ⟨{z | T + 1 ≤ ς * z.im ∧ z.re ∈ Metric.closedBall s (ε / 2)}, fun z hz => ?_, ?_,
    inter_mem_inf (preimage_mem_comap (Ici_mem_atTop _))
      (preimage_mem_comap (Metric.closedBall_mem_nhds s (by positivity)))⟩
  · refine interior_mono h1 (mem_interior_iff_mem_nhds.2 (inter_mem ?_ ?_))
    · filter_upwards [(continuous_const.mul continuous_im).continuousAt.eventually_const_lt
        (show T < ς * z.im by linarith [hz.1])] with w hw using le_of_lt hw
    · exact continuous_re.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (by linarith) hz.2))
  · exact (isClosed_le continuous_const (continuous_const.mul continuous_im)).inter
      (Metric.isClosed_closedBall.preimage continuous_re)

variable [T2Space Y] [CompactSpace Y]

omit [T2Space Y] in
/-- Parts of tubes over closed parts of a curve. -/
theorem IsCurveSetting.measurableSet_foot_mem (hd : IsCurveSetting he u v Ω σ P B d foot R)
    {S : Set (ℝ × Y)} (hS : IsClosed S) {r : ℝ} (hr : r ≤ d) :
    MeasurableSet {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S} := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have h1 : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < r} :=
    isOpen_lt hd.isNormalSection.contMDiff.continuous.norm continuous_const
  have h2 : {p : ℝ × Y | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S} = {p : ℝ × Y | ‖σ p.1 p.2‖ < r} \
      ({p : ℝ × Y | ‖σ p.1 p.2‖ < r} ∩ foot ⁻¹' Sᶜ) := by
    ext p
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff]
    tauto
  rw [h2]
  exact h1.measurableSet.diff (((hd.isRetraction.contMDiffOn.continuousOn.mono fun p hp =>
    lt_of_lt_of_le hp hr).isOpen_inter_preimage h1 hS.isOpen_compl).measurableSet)

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- A smooth function that is one on a closed set, with its support in a given part. -/
private theorem exists_cutoff {V U : Set ℂ} (hV : IsClosed V) (hVU : V ⊆ interior U) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ U ∧ (∀ z ∈ V, χ z = 1) ∧ ∀ z, χ z ∈ Icc 0 1 := by
  obtain ⟨O, hO, hVO, hOU⟩ := normal_exists_closure_subset hV isOpen_interior hVU
  obtain ⟨χ, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℂ)
    hO.isClosed_compl hV (disjoint_compl_left_iff_subset.2 hVO)
  refine ⟨χ, χ.contMDiff.contDiff, ?_, fun z hz => h1 hz, h2⟩
  refine (closure_mono fun z hz => ?_).trans (hOU.trans interior_subset)
  by_contra h3
  exact hz (h0 h3)

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- Fields of test functions have their supports in the region of the curve. -/
private theorem closure_support_subset (hd : IsCurveSetting he u v Ω σ P B d foot R)
    {η : ℝ → Y → ℍ[ℝ]} {V : Set ℂ} (hV : ∀ p : ℝ × Y, σ p.1 p.2 = 0 → π p ∈ V → p ∈ interior Ω)
    (h : ∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → π (foot p) ∈ V → p ∈ Ω') →
      IsTestField Ω' (spread σ d foot η)) :
    closure ({p | σ p.1 p.2 = 0} ∩ Function.support fun p : ℝ × Y => ‖η p.1 p.2‖ ^ 2) ⊆ Ω := by
  intro p hp
  have k1 : σ p.1 p.2 = 0 := closure_minimal inter_subset_left
    (isClosed_eq hd.isNormalSection.contMDiff.continuous continuous_const) hp
  have k2 := (h {p | ‖σ p.1 p.2‖ < d → foot p ∈ interior Ω} fun p hp hp' _ =>
    hV _ (hd.isRetraction.eq_zero p hp) hp').2.2
  have k3 : p ∈ tsupport fun p : ℝ × Y => spread σ d foot η p.1 p.2 :=
    closure_mono (fun p hp => by
      show spread σ d foot η p.1 p.2 ≠ 0
      rw [spread, show foot (p.1, p.2) = p from hd.isRetraction.eq_self p hp.1, tubeCutoff,
        show σ p.1 p.2 = 0 from hp.1, norm_zero, mul_zero, zero_div, sub_zero,
        Real.smoothTransition.one_of_one_le one_le_two, one_smul]
      exact fun k => hp.2 (by simp [k])) hp
  have k4 := k2 k3 (by rw [k1, norm_zero]; exact hd.isRetraction.pos)
  rw [hd.isRetraction.eq_self p k1] at k4
  exact interior_subset k4

omit [T2Space Y] [CompactSpace Y] in
/-- A field along a curve that is bounded below by a function of the places. -/
private theorem exists_field_ge (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hd : IsCurveSetting he u v Ω σ P B d foot R) {S : Set (ℝ × Y)}
    (hS0 : ∀ p ∈ S, σ p.1 p.2 = 0) {V : Set ℂ} {j : Fin n} {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχW : tsupport χ ⊆ W j) (hχ1 : ∀ z ∈ V, χ z = 1) (hχ01 : ∀ z, χ z ∈ Icc 0 1)
    (hSV : MapsTo π S V) {b : ℂ} {c : ℝ}
    (hL : ∀ p ∈ S, c ≤ ‖L p (EuclideanSpace.single j b)‖) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : ∃ η : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧
      closure ({p | σ p.1 p.2 = 0} ∩ Function.support fun p : ℝ × Y => ‖η p.1 p.2‖ ^ 2) ⊆ Ω ∧
      curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤ |K| * (‖b‖ ^ 2 * ∫ z, ‖f z‖ ^ 2) ∧
      ∀ p ∈ S, c * ‖f (π p)‖ ≤ ‖η p.1 p.2‖ := by
  have h1 := isPlaneTest_smul_single (hχ.mul hf) hfc.mul_left (j := j) (W := W)
    ((tsupport_mul_subset_left).trans hχW) b
  obtain ⟨η, w, hη, -, -, h2, h3⟩ := h.exists_field _ h1
  have h6 := h.curveIntegral_le η hη.1.continuous _ h1 (.inl fun t y h0 => (h2 t y h0).1)
  have h8 : ∫ z, ‖(χ z * f z) • EuclideanSpace.single j b‖ ^ 2 ≤ ‖b‖ ^ 2 * ∫ z, ‖f z‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
      (((hf.continuous.memLp_of_hasCompactSupport (p := 2) hfc).integrable_norm_pow
        two_ne_zero).const_mul _) (ae_of_all _ fun z => ?_)
    simp only
    rw [norm_smul, norm_mul, PiLp.norm_single, mul_comm, mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ?_) (sq_nonneg _)
    rw [Real.norm_of_nonneg (hχ01 z).1]
    exact pow_le_one₀ (hχ01 z).1 (hχ01 z).2
  refine ⟨η, hη, closure_support_subset hd (fun p hp hp' => h.mem_interior j p.1 p.2 hp (hχW
    (closure_mono (fun z hz => left_ne_zero_of_mul (left_ne_zero_of_smul hz)) hp'))) h3,
      h6.trans ((mul_le_mul_of_nonneg_right (le_abs_self K)
      (integral_nonneg fun z => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left h8 (abs_nonneg K))),
        fun p hp => ?_⟩
  rw [(h2 _ _ (hS0 _ hp)).1, hχ1 _ (hSV hp), one_mul, map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hL _ hp) (norm_nonneg _)

/-- The case of smooth functions and smaller tubes. -/
private theorem exists_lintegral_le_of_contDiff
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hd : IsCurveSetting he u v Ω σ P B d foot R) {S : Set (ℝ × Y)} (hS : IsClosed S)
    (hS0 : ∀ p ∈ S, σ p.1 p.2 = 0) {V : Set ℂ} (hV : IsClosed V) {j : Fin n}
    (hVW : V ⊆ interior (W j)) (hSV : MapsTo π S V) {b : ℂ} {c : ℝ} (hc : 0 < c)
    (hL : ∀ p ∈ S, c ≤ ‖L p (EuclideanSpace.single j b)‖) :
    ∃ K', 0 ≤ K' ∧ ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ t ∈ Ioo 0 d,
      ∫⁻ p in {p | ‖σ p.1 p.2‖ < t ∧ foot p ∈ S}, ‖f (π (foot p))‖ₑ ^ 2
        ∂(volume.prod (frameVolume e)) ≤ ENNReal.ofReal (K' * t ^ 2) * ∫⁻ z, ‖f z‖ₑ ^ 2 := by
  obtain ⟨χ, hχ, hχW, hχ1, hχ01⟩ := exists_cutoff hV hVW
  obtain ⟨K₁, hK₁, H⟩ := hd.exists_integral_foot_le
  refine ⟨K₁ * |K| * (‖b‖ / c) ^ 2, by positivity, fun f hf hfc t ht => ?_⟩
  obtain ⟨η, hη, h1, h2, h3⟩ := exists_field_ge h hd hS0 hχ hχW hχ1 hχ01 hSV hL hf hfc
  have h4 : HasCompactSupport fun p : ℝ × Y => ‖η p.1 p.2‖ ^ 2 :=
    hη.2.1.norm.comp_left (g := fun x => x ^ 2) (by simp)
  have h5 := H (fun p => ‖η p.1 p.2‖ ^ 2) (hη.1.continuous.norm.pow 2) h4 (fun p => sq_nonneg _) h1
    t ht
  have h7 : IntegrableOn (fun p => ‖η (foot p).1 (foot p).2‖ ^ 2) {p | ‖σ p.1 p.2‖ < t}
      (volume.prod (frameVolume e)) :=
    hd.integrableOn_foot (hη.1.continuous.norm.pow 2) h4 (fun p => sq_nonneg _) h1 ht
  have hf2 : Integrable fun z => ‖f z‖ ^ 2 :=
    (hf.continuous.memLp_of_hasCompactSupport (p := 2) hfc).integrable_norm_pow two_ne_zero
  have h9 : ∫ p in {p | ‖σ p.1 p.2‖ < t}, ‖η (foot p).1 (foot p).2‖ ^ 2
      ∂(volume.prod (frameVolume e)) ≤ K₁ * t ^ 2 * (|K| * (‖b‖ ^ 2 * ∫ z, ‖f z‖ ^ 2)) :=
    h5.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h10 (p : ℝ × Y) (hp : foot p ∈ S) : ‖f (π (foot p))‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c ^ 2)⁻¹ * ‖η (foot p).1 (foot p).2‖ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ (by positivity)).2 ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (h3 _ hp) 2
  refine (setLIntegral_mono' (hd.measurableSet_foot_mem hS ht.2.le) fun p hp => h10 p hp.2).trans ?_
  have h11 : {p | ‖σ p.1 p.2‖ < t ∧ foot p ∈ S} ⊆ {p | ‖σ p.1 p.2‖ < t} := fun p hp => hp.1
  refine (lintegral_mono_set h11).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (h7.const_mul _) (ae_of_all _ fun p => by positivity),
    lintegral_enorm_sq_eq hf2, ← ENNReal.ofReal_mul (by positivity), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h9 (by positivity)).trans_eq ?_)
  field_simp

/-- **Functions of the places** over a closed part of a curve: if a normal field of functions on the
strip is not small there, then their norms over tubes are bounded by those in the plane. -/
theorem IsStripLift.exists_lintegral_le (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hd : IsCurveSetting he u v Ω σ P B d foot R) {S : Set (ℝ × Y)} (hS : IsClosed S)
    (hS0 : ∀ p ∈ S, σ p.1 p.2 = 0) (hπ : ContinuousOn π S) {V : Set ℂ} (hV : IsClosed V)
    {j : Fin n} (hVW : V ⊆ interior (W j)) (hSV : MapsTo π S V) {b : ℂ} {c : ℝ} (hc : 0 < c)
    (hL : ∀ p ∈ S, c ≤ ‖L p (EuclideanSpace.single j b)‖) :
    ∃ K', 0 ≤ K' ∧ ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → ∀ r ∈ Ioc 0 d,
      AEStronglyMeasurable (fun p => f (π (foot p))) ((volume.prod (frameVolume e)).restrict
        {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S}) ∧
      ∫⁻ p in {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S}, ‖f (π (foot p))‖ₑ ^ 2
        ∂(volume.prod (frameVolume e)) ≤ ENNReal.ofReal (K' * r ^ 2) * ∫⁻ z, ‖f z‖ₑ ^ 2 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨K', hK', H⟩ := exists_lintegral_le_of_contDiff h hd hS hS0 hV hVW hSV hc hL
  refine ⟨K', hK', fun f hf hfc r hr => lintegral_comp_le_of_contDiff (h := fun p => π (foot p))
    (M := fun _ => .id ℝ ℝ) (fun f hf hfc => ⟨?_, ?_⟩) hf hfc⟩
  · refine ContinuousOn.aestronglyMeasurable (hf.continuous.comp_continuousOn (hπ.comp
      (hd.isRetraction.contMDiffOn.continuousOn.mono fun p hp => hp.1.trans_le hr.2)
        fun p hp => hp.2)) (hd.measurableSet_foot_mem hS hr.2)
  · obtain ⟨t, ht, ht0, htr⟩ := exists_seq_strictMono_tendsto' hr.1
    have h2 : {p : ℝ × Y | ‖σ p.1 p.2‖ < r ∧ foot p ∈ S} =
        ⋃ k, {p : ℝ × Y | ‖σ p.1 p.2‖ < t k ∧ foot p ∈ S} := by
      refine subset_antisymm (fun p hp => mem_iUnion.2 ?_) (iUnion_subset fun k p hp =>
        ⟨hp.1.trans (ht0 k).2, hp.2⟩)
      exact (htr.eventually_const_lt hp.1).exists.imp fun k hk => ⟨hk, hp.2⟩
    have h3 : Monotone fun k => {p : ℝ × Y | ‖σ p.1 p.2‖ < t k ∧ foot p ∈ S} :=
      fun k l hkl p hp => ⟨hp.1.trans_le (ht.monotone hkl), hp.2⟩
    rw [h2, setLIntegral_iUnion_of_directed _ h3.directed_le]
    refine iSup_le fun k => (H f hf hfc (t k) ⟨(ht0 k).1, (ht0 k).2.trans_le hr.2⟩).trans ?_
    have h4 := (ht0 k).1
    have h5 := (ht0 k).2.le
    gcongr

/-- **Late zeros near a point** at which a field of functions on the strip is not zero. -/
theorem IsStripLift.exists_isSpreadOut (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hd : IsCurveSetting he u v Ω σ P B d foot R) {c ς s : ℝ} (hc : 0 < c) (hς : |ς| = 1)
    {x : Y → ℍ[ℝ]} (hxc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x) (hx : HasEnd e x fun t => σ (ς * t))
    {y : Y} (hs : Tendsto (fun p => π p - (p.1 / c : ℝ) * I) (lateZeros σ ς y) (𝓝 s)) {j : Fin n}
    (hj : W j ∈ comap (fun z : ℂ => ς * z.im) atTop ⊓ comap re (𝓝 s))
    {X : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]} {E : EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]}
    (hX : Tendsto X (lateZeros σ ς y) (𝓝 E))
    (hL : ∀ᶠ p in lateZeros σ ς y, ∀ b, L p b = pathDeriv e σ p.1 p.2 (X p b)) {b : ℂ}
    (hb : pathDeriv e (fun _ => x) 0 y (E (EuclideanSpace.single j b)) ≠ 0) :
    ∃ U ∈ lateZeros σ ς y, ∀ S ⊆ U, IsClosed S → (∀ p ∈ S, σ p.1 p.2 = 0) →
      IsSpreadOut e σ d foot π S := by
  have hl : Tendsto (fun p : ℝ × Y => ς * p.1) (lateZeros σ ς y) atTop :=
    tendsto_iff_comap.2 (inf_le_left.trans inf_le_left)
  have hy : Tendsto Prod.snd (lateZeros σ ς y) (𝓝 y) :=
    tendsto_iff_comap.2 (inf_le_left.trans inf_le_right)
  obtain ⟨V, hVW, hV, hV'⟩ := exists_isClosed_subset_interior hj
  have h1 : Tendsto (fun p => L p (EuclideanSpace.single j b)) (lateZeros σ ς y)
      (𝓝 (pathDeriv e (fun _ => x) 0 y (E (EuclideanSpace.single j b)))) :=
    (hx.tendsto_pathDeriv_late (he := he) hς hl hy hd.isNormalSection.contMDiff hxc
      (((ContinuousLinearMap.apply ℝ ℍ[ℝ] (EuclideanSpace.single j b)).continuous.tendsto E).comp
        hX)).congr' (hL.mono fun p hp => (hp _).symm)
  set c₀ := ‖pathDeriv e (fun _ => x) 0 y (E (EuclideanSpace.single j b))‖ / 2 with hc₀
  have hc0 : 0 < c₀ := half_pos (norm_pos_iff.2 hb)
  have h2 : ∀ᶠ p in lateZeros σ ς y, c₀ < ‖L p (EuclideanSpace.single j b)‖ :=
    h1.norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 hb))
  have h3 : Tendsto π (lateZeros σ ς y) (comap (fun z : ℂ => ς * z.im) atTop ⊓ comap re (𝓝 s)) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_comap_iff.2 ?_⟩
    · have h3 := ((continuous_im.tendsto (s : ℂ)).comp hs).const_mul ς
      refine ((hl.atTop_div_const hc).atTop_add h3).congr fun p => ?_
      simp
      ring
    · exact ((continuous_re.tendsto (s : ℂ)).comp hs).congr fun p => by simp
  refine ⟨{p | π p ∈ V ∧ c₀ < ‖L p (EuclideanSpace.single j b)‖}, (h3.eventually hV').and h2,
    fun S hS hSc hS0 => ?_⟩
  have h4 (p : ℝ × Y) (hp : p ∈ S) : ContinuousWithinAt π {p | σ p.1 p.2 = 0} p :=
    h.continuousWithinAt (hS0 p hp) (mem_interior_iff_mem_nhds.1 (hVW (hS hp).1))
      (norm_pos_iff.1 (hc0.trans (hS hp).2))
  exact ⟨h4, h.exists_lintegral_le hd hSc hS0 (fun p hp => (h4 p hp).mono hS0) hV hVW
    (fun p hp => (hS hp).1) hc0 fun p hp => (hS hp).2.le⟩

end SeibergWitten.VortexSurface
