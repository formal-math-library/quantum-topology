/-
Lifts to the coordinates of a collar.
-/
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedCollar

/-!
# Lifts to a collar

The first coordinate of a collar is given up to multiples of a period. For a map of a simply
connected space to the collar we can choose it continuously. Thin collars of disjoint curves are
disjoint.

## Main results

* `SeibergWitten.HeegaardPlug.IsCollar.isLocalDiffeomorphAt`: the coordinates are smooth.
* `SeibergWitten.HeegaardPlug.IsCollar.exists_lift`: continuous coordinates.
* `SeibergWitten.HeegaardPlug.eventually_pairwise_disjoint_collar`: disjoint collars.
-/

open Complex Filter Function Manifold Metric Set Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {C : Set S} {w δ : ℝ} {P : ℂ → S}

/-- The coordinates of a map to a collar are given by their values at one point. -/
theorem IsCollar.eq_of_comp_eq (h : IsCollar C w δ P) (hw : w ≠ 0) {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {f g : A → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfδ : ∀ a, |(f a).im| < δ) (hgδ : ∀ a, |(g a).im| < δ) (hfg : ∀ a, P (f a) = P (g a)) {a : A}
    (ha : f a = g a) : f = g := by
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
  have h0 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have h1 : (fun a => 2 * π * I / w * f a) = fun a => 2 * π * I / w * g a := by
    refine Complex.eq_of_forall_exp_eq_exp (by fun_prop) (by fun_prop) (fun a => ?_) (x₀ := a)
      (by rw [ha])
    obtain ⟨n, h1⟩ := (h.eq_iff _ _ (hfδ a) (hgδ a)).1 (hfg a)
    refine (exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩).symm
    rw [h1]
    field_simp
  ext1 a
  exact mul_left_cancel₀ (div_ne_zero h0 hw') (congrFun h1 a)

/-- Thin collars of a curve are near the curve. -/
theorem IsCollar.eventually_image_subset (h : IsCollar C w δ P) (hw : 0 < w) (hδ : 0 < δ)
    {U : Set S} (hU : U ∈ 𝓝ˢ C) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P '' {z | |z.im| < ε} ⊆ U := by
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨V, hV, hCV, hVU⟩ := mem_nhdsSet_iff_exists.1 hU
  have h1 : ofReal '' Icc 0 w ⊆ {z | |z.im| < δ} ∩ P ⁻¹' V := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨by simpa using hδ, hCV ((h.mem_iff x (by simpa using hδ)).2 (ofReal_im x))⟩
  obtain ⟨r, hr, h2⟩ := (isCompact_Icc.image continuous_ofReal).exists_thickening_subset_open
    (h.contMDiffOn.continuousOn.isOpen_inter_preimage hO hV) h1
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hδ)] with ε hε
  rintro _ ⟨z, hz, rfl⟩
  have h3 : |z.im| < min r δ := lt_trans hz hε.2
  set n := ⌊z.re / w⌋
  have h4 : z - n * w ∈ thickening r (ofReal '' Icc 0 w) := by
    refine mem_thickening_iff.2 ⟨(z.re - n * w : ℝ), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · have h4 := Int.floor_le (z.re / w)
      rw [le_div_iff₀ hw] at h4
      linarith
    · have h4 := (Int.lt_floor_add_one (z.re / w)).le
      rw [div_le_iff₀ hw] at h4
      linarith
    · have h4 : z - n * w - (z.re - n * w : ℝ) = z.im * I := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, h4, norm_mul, norm_I, mul_one, norm_real]
      exact h3.trans_le (min_le_left _ _)
  have h5 : P (z - n * w) = P z := by
    refine (h.eq_iff _ _ ?_ (h3.trans_le (min_le_right _ _))).2 ⟨n, by ring⟩
    simpa using h3.trans_le (min_le_right _ _)
  rw [← h5]
  exact hVU (h2 h4).2

/-- Thin collars of disjoint curves are disjoint. -/
theorem eventually_pairwise_disjoint_collar [T2Space S] {ι : Type*} [Finite ι] {C : ι → Set S}
    {P : ι → ℂ → S} (h : ∀ i, IsCollar (C i) w δ (P i)) (hw : 0 < w) (hδ : 0 < δ)
    (hC : ∀ i, IsCompact (C i)) (hd : Pairwise (Disjoint on C)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Pairwise (Disjoint on fun i => P i '' {z | |z.im| < ε}) := by
  obtain ⟨U, hU, h1⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝ˢ (C i))
    fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (hC i) (hC j) (hd hij))
  filter_upwards [eventually_all.2 fun i => (h i).eventually_image_subset hw hδ (hU i)] with ε hε
  exact fun i j hij => (h1 hij).mono (hε i) (hε j)

variable [RiemannSurface S]

/-- The coordinates of a collar are smooth. -/
theorem IsCollar.isLocalDiffeomorphAt (h : IsCollar C w δ P) {z : ℂ} (hz : |z.im| < δ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z := by
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z
  have h1 : Injective L := h.injective_mfderiv z hz
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    ?_ ⟨h1, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h1⟩
  filter_upwards [hO.mem_nhds hz] with y hy
  exact h.contMDiffOn.contMDiffAt (hO.mem_nhds hy)

/-- The coordinates of the points near a point of a collar. -/
theorem IsCollar.exists_leftInvOn (h : IsCollar C w δ P) {z : ℂ} (hz : |z.im| < δ) :
    ∃ (f : S → ℂ) (U : Set ℂ) (V : Set S), IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ MapsTo P U V ∧
      LeftInvOn f P U ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f V := by
  obtain ⟨φ, h1, h2⟩ := h.isLocalDiffeomorphAt hz
  refine ⟨φ.symm, φ.source, φ.target, φ.open_source, φ.open_target, h1, fun y hy => ?_,
    fun y hy => ?_, φ.contMDiffOn_invFun⟩
  · rw [h2 hy]
    exact φ.map_source hy
  · rw [h2 hy]
    exact φ.left_inv hy

/-- A collar is open. -/
theorem IsCollar.isOpen_image (h : IsCollar C w δ P) : IsOpen (P '' {z | |z.im| < δ}) := by
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← (h.isLocalDiffeomorphAt hz).map_nhds_eq']
  exact image_mem_map (hO.mem_nhds hz)

/-- **The coordinates of a map to a collar**, if its domain is simply connected. -/
theorem IsCollar.exists_lift (h : IsCollar C w δ P) (hw : w ≠ 0) {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {q : A → S} (hq : Continuous q)
    (hqP : ∀ a, q a ∈ P '' {z | |z.im| < δ}) {a : A} {z : ℂ} (hz : |z.im| < δ) (ha : P z = q a) :
    ∃ f : A → ℂ, Continuous f ∧ f a = z ∧ ∀ a, |(f a).im| < δ ∧ P (f a) = q a := by
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
  let e (z : ℂ) : ℂ := 2 * π * I * z / w
  have he (z z' : ℂ) (k : ℤ) (h1 : e z = e z' + k * (2 * π * I)) : z = z' + k * w := by
    have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    simp only [e] at h1
    field_simp at h1
    linear_combination h1
  let α (p : S) : ℂ := exp (e (invFunOn P {z : ℂ | |z.im| < δ} p))
  have h1 (z : ℂ) (hz : |z.im| < δ) : α (P z) = exp (e z) := by
    have h1 : P z ∈ P '' {z | |z.im| < δ} := ⟨z, hz, rfl⟩
    obtain ⟨k, h2⟩ := (h.eq_iff _ _ (invFunOn_mem h1) hz).1 (invFunOn_eq h1)
    have h3 : e z = e (invFunOn P {z | |z.im| < δ} (P z)) + k * (2 * π * I) := by
      conv_lhs => rw [h2]
      simp only [e]
      field_simp
    exact (exp_eq_exp_iff_exists_int.2 ⟨k, h3⟩).symm
  have h2 (a : A) : ContinuousAt α (q a) := by
    obtain ⟨z, hz, h2⟩ := hqP a
    rw [← h2, ContinuousAt, ← (h.isLocalDiffeomorphAt hz).map_nhds_eq', Filter.tendsto_map'_iff,
      h1 z hz]
    have h3 : ContinuousAt (fun z => exp (e z)) z := by
      simp only [e]
      fun_prop
    refine h3.tendsto.congr' ?_
    filter_upwards [hO.mem_nhds hz] with y hy
    exact (h1 y hy).symm
  have h3 : Continuous (α ∘ q) := continuous_iff_continuousAt.2 fun a => (h2 a).comp hq.continuousAt
  obtain ⟨F, ⟨h4, h5⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨α ∘ q, h3⟩
    (a₀ := a) (e₀ := e z) (by rw [← h1 z hz, ha]; rfl) fun a => exp_ne_zero _
  have h6 (a : A) : e (w / (2 * π * I) * F a) = F a := by
    simp only [e]
    field_simp
  refine ⟨fun a => w / (2 * π * I) * F a, by fun_prop, ?_, fun a => ?_⟩
  · have h7 := he (w / (2 * π * I) * F a) z 0 (by rw [h6, h4]; simp)
    simpa using h7
  · obtain ⟨z, hz, h7⟩ := hqP a
    have h8 : exp (F a) = α (q a) := congrFun h5 a
    rw [← h7, h1 z hz, exp_eq_exp_iff_exists_int] at h8
    obtain ⟨k, h8⟩ := h8
    have h9 := he (w / (2 * π * I) * F a) z k (by rw [h6, h8])
    have h10 : |(w / (2 * π * I) * F a).im| < δ := by
      rw [h9]
      simpa using hz
    refine ⟨h10, ?_⟩
    rw [← h7]
    exact ((h.eq_iff _ _ hz h10).2 ⟨k, h9⟩).symm

end SeibergWitten.HeegaardPlug
