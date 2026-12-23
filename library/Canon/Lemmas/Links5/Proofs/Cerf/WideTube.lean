/-
A wide tube about the core over which a handle is slid.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.RealMaps
import Canon.Lemmas.Links5.Proofs.Cerf.ArcInterval
import Canon.Lemmas.Links5.Proofs.Cerf.LevelCoord
import Canon.Lemmas.Links5.Proofs.Cerf.Retime
import Canon.Lemmas.Links5.Proofs.Cerf.SlideChart

/-!
# A wide tube about the second core of a slide

In suitable coordinates of the annulus of the parallels of the core `j` of a slide chart, the new
core runs over the upper part of the circle of radius `20`, and the rest of the annulus between the
radii `1` and `20` lies in the chart.  The annulus thickens to a tube which meets the new core only
there.

## Main definitions

* `Links5.Cerf.wideTube T φ p η`: the tube with the angle `φ` and the distance `p`.
* `Links5.Cerf.IsWide`: it suits the slide chart.

## Main results

* `Links5.Cerf.exists_isWide`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

/-- The sum of an increasing linear function and a monotone one has a positive derivative. -/
theorem deriv_mul_add_pos {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hm : Monotone g) (t : ℝ) : 0 < deriv (fun t => a * t + g t) t := by
  have h : HasDerivAt (fun t => a * t + g t) (a * 1 + deriv g t) t :=
    ((hasDerivAt_id t).const_mul a).add (hg t).hasDerivAt
  rw [h.deriv]
  linarith [hm.deriv_nonneg (x := t)]

/-- A change of the angle of the circle which carries one arc into a given arc and a smaller one
over a given smaller arc. -/
theorem exists_angle {lo lo' hi' hi A A' : ℝ} (h1 : lo < lo') (h2 : lo' ≤ hi') (h3 : hi' < hi)
    (h4 : hi - lo < 2 * π) (hA' : 0 < A') (hA : A' < A) (hπ : A < π) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, φ (t + 2 * π) = φ t + 2 * π) ∧
      MapsTo φ (Icc (-A) A) (Icc lo hi) ∧ φ (-A') < lo' ∧ hi' < φ A' := by
  obtain ⟨ν, hν, hν1, hν2⟩ : ∃ ν : ℝ, 0 < ν ∧ 2 * ν * A < lo' - lo ∧ 2 * ν * A < hi - hi' := by
    have h0 : 0 < min (lo' - lo) (hi - hi') := lt_min (by linarith) (by linarith)
    have hA0 : 0 < A := hA'.trans hA
    refine ⟨min (lo' - lo) (hi - hi') / (4 * A), by positivity, ?_, ?_⟩
    · have : 2 * (min (lo' - lo) (hi - hi') / (4 * A)) * A = min (lo' - lo) (hi - hi') / 2 := by
        field_simp; norm_num
      rw [this]
      linarith [min_le_left (lo' - lo) (hi - hi')]
    · have : 2 * (min (lo' - lo) (hi - hi') / (4 * A)) * A = min (lo' - lo) (hi - hi') / 2 := by
        field_simp; norm_num
      rw [this]
      linarith [min_le_right (lo' - lo) (hi - hi')]
  set B : ℝ := hi - lo - 2 * ν * A with hB
  have hB0 : 0 < B := by linarith
  let g : ℝ → ℝ := fun t => lo + ν * A + B * Real.smoothTransition ((t + A') / (2 * A'))
  let v : ℝ → ℝ := fun t => ν * t + g t
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)))
  have hv : ContDiff ℝ ∞ v := (contDiff_const.mul contDiff_id).add hg
  have hv' : ∀ t, 0 < deriv v t := deriv_mul_add_pos hν (hg.differentiable (by simp))
    fun s t hst => add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone (by gcongr)) hB0.le) _
  have vA : v (-A) = lo := by
    have : (-A + A') / (2 * A') ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp only [v, g, Real.smoothTransition.zero_of_nonpos this]
    ring
  have vA' : v A = hi := by
    have : 1 ≤ (A + A') / (2 * A') := by rw [le_div_iff₀ (by linarith)]; linarith
    simp only [v, g, Real.smoothTransition.one_of_one_le this]
    ring
  obtain ⟨φ, hφ, hφ', hp, he⟩ := FloerTheory.TorsionNonvanishing.exists_circleLift (v := v)
    (p := -A - 1) (q := A + 1) (a := -A) (b := A) hv.contDiffOn (fun t _ => hv' t) (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [vA, vA']; linarith)
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφ'
  refine ⟨φ, hφ, hφ', hp, fun t ht => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← vA, ← he ⟨le_rfl, by linarith⟩]
    exact hmono.monotone ht.1
  · rw [← vA', ← he ⟨by linarith, le_rfl⟩]
    exact hmono.monotone ht.2
  · rw [he ⟨by linarith, by linarith⟩]
    simp only [v, g, neg_add_cancel, zero_div, Real.smoothTransition.zero]
    nlinarith
  · rw [he ⟨by linarith, by linarith⟩]
    have : (A' + A') / (2 * A') = 1 := by field_simp; norm_num
    simp only [v, g, this, Real.smoothTransition.one]
    nlinarith

variable {M : Type*}

/-- The tube `T` with the angle `φ` and the distance `p` from the core in the direction `1`. -/
def wideTube (T : ℝ × ℂ → M) (φ p : ℝ → ℝ) (η : ℝ) (q : ℝ × ℂ) : M :=
  T (φ q.1, ⟨p q.2.re, η * q.2.im⟩)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The wide tube with the angle `φ` and the distance `p` about the core `j` of a slide chart with
the new core `V`.  The angle is measured from the middle of the band. -/
structure IsWide (h : M → ℝ) (T : ℝ × ℂ → M) (V : ℝ × ℂ → M) (β : ℝ × ℝ × ℝ → M) (δ ζ : ℝ)
    (φ p : ℝ → ℝ) (η : ℝ) : Prop where
  /-- The angle is smooth. -/
  contDiff_angle : ContDiff ℝ ∞ φ
  /-- The angle grows. -/
  deriv_angle_pos : ∀ t, 0 < deriv φ t
  /-- The angle runs round once. -/
  angle_add : ∀ t, φ (t + 2 * π) = φ t + 2 * π
  /-- The distance is smooth. -/
  contDiff_dist : ContDiff ℝ ∞ p
  /-- The distance grows. -/
  deriv_dist_pos : ∀ r, 0 < deriv p r
  /-- The core stays. -/
  dist_zero : p 0 = 0
  /-- The circle of radius `20` is the parallel at the distance `5/6`. -/
  dist_twenty : p 20 = 5 / 6
  /-- The tube is thick. -/
  thick : 0 < η
  /-- It is a tube in the level. -/
  isTubeSystem : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => wideTube T φ p η
  /-- The lower part of the annulus lies in the chart. -/
  low : ∀ s, -(77 / 100) ≤ Real.cos s → ∀ r ∈ Icc (1 : ℝ) 20, ∃ τ ∈ Ioo (-ζ) (1 + ζ),
    (3 * p r - 2, 1, τ) ∈ squareBox (1 / 2) δ ∧ T (φ s, (p r : ℂ)) = β (3 * p r - 2, 1, τ)
  /-- The upper part of the circle of radius `20` belongs to the new core. -/
  high : ∀ s, Real.cos s ≤ -(71 / 100) → ∃ t, V (t, 0) = T (φ s, (5 / 6 : ℝ))
  /-- It is outside the square. -/
  high_ne : ∀ s, Real.cos s ≤ -(71 / 100) → ∀ x ∈ Icc (0 : ℝ × ℝ) 1,
    T (φ s, (5 / 6 : ℝ)) ≠ β (1 / 2, x)
  /-- The new core is outside the tube of radius `12`. -/
  ne : ∀ t s w, ‖w‖ ≤ 12 → V (t, 0) ≠ wideTube T φ p η (s, w)

/-- A tube whose radius is changed in the two directions. -/
theorem isTubeSystem_flat {S : Set M} {m : ℕ} {T : Fin m → ℝ × ℂ → M} (hT : IsTubeSystem S T)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp' : ∀ r, 0 < deriv p r) {η : ℝ} (hη : 0 < η) :
    IsTubeSystem S fun i q => T i (q.1, ⟨p q.2.re, η * q.2.im⟩) := by
  have hpi := (strictMono_of_deriv_pos hp').injective
  let e := Complex.equivRealProdCLM.symm
  refine hT.comp (G := fun _ q => (q.1, e (p q.2.re, η * q.2.im))) (fun _ => ?_) (fun _ q => ?_)
    (fun _ t w => ⟨rfl, 1, by simp⟩) fun _ s t w w' h hk => ⟨?_, hk⟩
  · exact contDiff_fst.prodMk (e.contDiff.comp ((hp.comp (Complex.reCLM.contDiff.comp
      contDiff_snd)).prodMk (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd))))
  · have h2 : HasFDerivAt (fun q : ℝ × ℂ => (p q.2.re, η * q.2.im))
        ((deriv p q.2.re • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).prod
          (η • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) q :=
      ((hp.differentiable (by simp) q.2.re).hasDerivAt.comp_hasFDerivAt q
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt).prodMk
        ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.const_mul η)
    have h : HasFDerivAt (fun q : ℝ × ℂ => (q.1, e (p q.2.re, η * q.2.im))) _ q :=
      hasFDerivAt_fst.prodMk (e.hasFDerivAt.comp q h2)
    rw [h.fderiv]
    intro u v huv
    have h1 : (u.1, e (deriv p q.2.re * u.2.re, η * u.2.im)) =
        (v.1, e (deriv p q.2.re * v.2.re, η * v.2.im)) := huv
    have h3 := e.injective (Prod.mk.inj h1).2
    rw [Prod.mk.injEq] at h3
    exact Prod.ext (Prod.mk.inj h1).1 (Complex.ext (mul_left_cancel₀ (hp' _).ne' h3.1)
      (mul_left_cancel₀ hη.ne' h3.2))
  · have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact Complex.ext (hpi h'.1) (mul_left_cancel₀ hη.ne' h'.2)

/-- Every point of a tube has an angle in a given period. -/
theorem exists_angle_mem {S : Set M} {m : ℕ} {T : Fin m → ℝ × ℂ → M} (hT : IsTubeSystem S T)
    (j : Fin m) (s : ℝ) : ∃ s' ∈ Icc (0 : ℝ) (2 * π), ∀ w, T j (s, w) = T j (s', w) := by
  have hp : Periodic (fun s w => T j (s, w)) (2 * π) := fun s => funext fun w => hT.periodic j s w
  obtain ⟨s', h, e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos s
  exact ⟨s', Ico_subset_Icc_self h, congrFun e⟩

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] {h : M → ℝ} {m : ℕ}

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- The square lies in the box. -/
theorem IsSlideChart.mem_box {T : Fin m → ℝ × ℂ → M} {i j : Fin m} {V : ℝ × ℂ → M}
    {β : ℝ × ℝ × ℝ → M} {δ : ℝ} (hS : IsSlideChart h T i j V β δ) {x : ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ × ℝ) 1) : ((1 / 2, x) : ℝ × ℝ × ℝ) ∈ squareBox (1 / 2) δ := by
  have h0 := hS.pos
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
  exact ⟨⟨by simp only; linarith, by simp only; linarith⟩,
    ⟨by simp only; linarith, by simp only; linarith⟩,
    ⟨by simp only; linarith, by simp only; linarith⟩⟩

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- The new core of a slide chart does not meet the parallels of the core `j` inside. -/
theorem IsSlideChart.ne_inner {T : Fin m → ℝ × ℂ → M} (hT : IsTubeSystem {x | h x = 0} T)
    {i j : Fin m} (hij : i ≠ j) {V : ℝ × ℂ → M} {β : ℝ × ℝ × ℝ → M} {δ : ℝ}
    (hS : IsSlideChart h T i j V β δ) (t s : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) (5 / 6)) :
    V (t, 0) ≠ T j (s, (r : ℂ)) := by
  intro e
  have key : ∀ s' : ℝ, T j (s', ((5 / 6 : ℝ) : ℂ)) ≠ T j (s, (r : ℂ)) := fun s' e =>
    hr.2.ne' (Complex.ofReal_injective (hT.injective j j _ _ _ _ e).2.1)
  rcases hS.core t with ⟨s', h⟩ | ⟨x, hx, h⟩ | ⟨s', h⟩
  · exact hij (hT.injective i j _ _ _ _ (h.symm.trans e)).1
  · have hb := hS.mem_box hx
    obtain ⟨t', ht'⟩ := hS.right _ hb (hS.eq_right _ hb s r ⟨hr.1, by linarith [hr.2]⟩
      (h.symm.trans e))
    refine key t' (Eq.trans ?_ (ht'.symm.trans (h.symm.trans e)))
    norm_num
  · exact key s' (h.symm.trans e)

omit [T2Space M] in
/-- The annulus of the parallels of the core `j` lies in the chart near the side of the square. -/
theorem IsSlideChart.eventually_right (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) {i j : Fin m} {V : ℝ × ℂ → M} {β : ℝ × ℝ × ℝ → M} {δ : ℝ}
    (hS : IsSlideChart h T i j V β δ) {ζ : ℝ} (hζδ : ζ < δ) {θ x : ℝ} (hx : x ∈ Ioo (-ζ) (1 + ζ))
    (e : T j (θ, ((5 / 6 : ℝ) : ℂ)) = β (1 / 2, 1, x)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (5 / 6, θ), ∃ τ ∈ Ioo (-ζ) (1 + ζ),
      (3 * z.1 - 2, 1, τ) ∈ squareBox (1 / 2) δ ∧ T j (z.2, (z.1 : ℂ)) = β (3 * z.1 - 2, 1, τ) := by
  have h0 := hS.pos
  have hO : IsOpen (squareBox (1 / 2) δ) := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hq : ((1 / 2, 1, x) : ℝ × ℝ × ℝ) ∈ squareBox (1 / 2) δ :=
    ⟨⟨by simp only; linarith, by simp only; linarith⟩,
      ⟨by simp only; linarith, by simp only; linarith⟩,
      ⟨by simp only; linarith [hx.1], by simp only; linarith [hx.2]⟩⟩
  obtain ⟨c, hc, hc0, hev⟩ := exists_level_coord hh hreg (by simp) (β := β)
    (by filter_upwards [hO.mem_nhds hq] with p hp using
      ⟨hS.contMDiffOn.contMDiffAt (hO.mem_nhds hp), hS.level p hp⟩) (hS.mfderiv_injective _ hq)
    (G := T j) (Eventually.of_forall fun p => ⟨contMDiff_prod_iff.1 (hT.contMDiff j) p,
      hT.mem j p⟩) e
  have hlim : Tendsto (fun z : ℝ × ℝ => (z.2, (z.1 : ℂ))) (𝓝 (5 / 6, θ))
      (𝓝 (θ, ((5 / 6 : ℝ) : ℂ))) :=
    (continuous_snd.prodMk (Complex.continuous_ofReal.comp continuous_fst)).tendsto _
  have hW : squareBox (1 / 2) δ ∩ {q | q.2.2 ∈ Ioo (-ζ) (1 + ζ)} ∈ 𝓝 (c (θ, ((5 / 6 : ℝ) : ℂ))) :=
    hc0 ▸ (hO.inter (isOpen_Ioo.preimage (by fun_prop))).mem_nhds ⟨hq, hx⟩
  have hr : ∀ᶠ z : ℝ × ℝ in 𝓝 (5 / 6, θ), z.1 ∈ Icc (0 : ℝ) 1 :=
    continuous_fst.continuousAt.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hlim.eventually hev, hlim.eventually (hc.continuousAt.preimage_mem_nhds hW), hr]
    with z hz1 hz2 hz3
  have h1 := hS.eq_right _ hz2.1 z.2 z.1 hz3 hz1
  obtain ⟨t, ht⟩ := hS.right _ hz2.1 h1
  have h2 := (hT.injective j j _ _ _ _ (ht.symm.trans hz1)).2.1
  have h3 : c (z.2, (z.1 : ℂ)) = (3 * z.1 - 2, 1, (c (z.2, (z.1 : ℂ))).2.2) := by
    refine Prod.ext ?_ (Prod.ext h1 rfl)
    have h4 : (2 + (c (z.2, (z.1 : ℂ))).1) / 3 = z.1 := by exact_mod_cast h2
    simp only
    linarith
  exact ⟨(c (z.2, (z.1 : ℂ))).2.2, hz2.2, h3 ▸ hz2.1, h3 ▸ hz1.symm⟩

/-- **There is a wide tube about the second core of a slide chart.** -/
theorem exists_isWide (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T U : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (hU : IsTubeSystem {x | h x = 0} U) {i j : Fin m}
    (hij : i ≠ j) {β : ℝ × ℝ × ℝ → M} {δ : ℝ} (hS : IsSlideChart h T i j (U i) β δ) {ζ : ℝ}
    (hζ : 0 < ζ) (hζδ : ζ < δ) :
    ∃ (φ p : ℝ → ℝ) (η : ℝ), IsWide h (T j) (U i) β δ ζ φ p η := by
  have hδ := hS.pos
  have hπ := Real.pi_pos
  -- the side of the square on the parallel of the core `j`
  have hbox : ∀ x ∈ Icc (-(ζ / 2)) (1 + ζ / 2),
      ((1 / 2, 1, x) : ℝ × ℝ × ℝ) ∈ squareBox (1 / 2) δ := fun x hx =>
    ⟨⟨by simp only; linarith, by simp only; linarith⟩,
      ⟨by simp only; linarith, by simp only; linarith⟩,
      ⟨by simp only; linarith [hx.1], by simp only; linarith [hx.2]⟩⟩
  obtain ⟨F, hF, hFσ, hFm, hFl⟩ := exists_arc_parameter
    (κ := fun t => T j (t, ((5 / 6 : ℝ) : ℂ))) (σ := fun x => β (1 / 2, 1, x))
    (p := -(ζ / 2)) (q := 1 + ζ / 2)
    ((hT.contMDiff j).continuous.comp (continuous_id.prodMk continuous_const))
    (fun t => hT.periodic j t _) (fun s t e => (hT.injective j j _ _ _ _ e).2.2) (by linarith)
    (hS.contMDiffOn.continuousOn.comp (f := fun x : ℝ => ((1 / 2, 1, x) : ℝ × ℝ × ℝ))
      (by fun_prop) hbox)
    (fun x hx y hy e => congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hS.injOn (hbox x hx) (hbox y hy) e))
    (fun x hx => by
      obtain ⟨t, ht⟩ := hS.right _ (hbox x hx) rfl
      exact ⟨t, Eq.trans (by norm_num) ht.symm⟩)
  obtain ⟨lo, lo', hi', hi, h1, h2, h3, h4, hsurj, hside⟩ : ∃ lo lo' hi' hi : ℝ, lo < lo' ∧
      lo' ≤ hi' ∧ hi' < hi ∧ hi - lo < 2 * π ∧
      (∀ θ ∈ Icc lo hi, ∃ x ∈ Icc (-(ζ / 2)) (1 + ζ / 2), F x = θ) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, F x ∈ Icc lo' hi' := by
    have m0 : (0 : ℝ) ∈ Icc (-(ζ / 2)) (1 + ζ / 2) := ⟨by linarith, by linarith⟩
    have m1 : (1 : ℝ) ∈ Icc (-(ζ / 2)) (1 + ζ / 2) := ⟨by linarith, by linarith⟩
    have ml : -(ζ / 2) ∈ Icc (-(ζ / 2)) (1 + ζ / 2) := ⟨le_rfl, by linarith⟩
    have mr : 1 + ζ / 2 ∈ Icc (-(ζ / 2)) (1 + ζ / 2) := ⟨by linarith, le_rfl⟩
    have mx : ∀ x ∈ Icc (0 : ℝ) 1, x ∈ Icc (-(ζ / 2)) (1 + ζ / 2) := fun x hx =>
      ⟨m0.1.trans hx.1, hx.2.trans m1.2⟩
    rcases hFm with hFm | hFm
    · exact ⟨_, _, _, _, hFm ml m0 (by linarith), (hFm m0 m1 one_pos).le, hFm m1 mr (by linarith),
        (le_abs_self _).trans_lt hFl,
        fun θ hθ => intermediate_value_Icc (by linarith) hF.continuousOn hθ, fun x hx =>
          ⟨hFm.monotoneOn m0 (mx x hx) hx.1, hFm.monotoneOn (mx x hx) m1 hx.2⟩⟩
    · exact ⟨_, _, _, _, hFm m1 mr (by linarith), (hFm m0 m1 one_pos).le, hFm ml m0 (by linarith),
        by rw [abs_sub_comm] at hFl; exact (le_abs_self _).trans_lt hFl,
        fun θ hθ => intermediate_value_Icc' (by linarith) hF.continuousOn hθ, fun x hx =>
          ⟨hFm.antitoneOn (mx x hx) m1 hx.2, hFm.antitoneOn m0 (mx x hx) hx.1⟩⟩
  set A := Real.arccos (-(77 / 100)) with hA
  set A' := Real.arccos (-(71 / 100)) with hA'
  have hA0 : 0 < A' := Real.arccos_pos.2 (by norm_num)
  have hAπ : A < π := (Real.arccos_le_pi _).lt_of_ne fun e => by
    norm_num [hA, Real.arccos_eq_pi] at e
  obtain ⟨φ, hφ, hφ', hφp, hφm, hφ1, hφ2⟩ := exists_angle h1 h2 h3 h4 hA0
    (Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)) hAπ
  -- the numbers
  have hκ : ∀ᶠ r : ℝ in 𝓝 (5 / 6), ∀ θ ∈ Icc lo hi, ∃ τ ∈ Ioo (-ζ) (1 + ζ),
      (3 * r - 2, 1, τ) ∈ squareBox (1 / 2) δ ∧ T j (θ, (r : ℂ)) = β (3 * r - 2, 1, τ) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => by
      obtain ⟨x, hx, rfl⟩ := hsurj θ hθ
      exact hS.eventually_right hh hreg hT hζδ ⟨by linarith [hx.1], by linarith [hx.2]⟩ (hFσ x hx)
  have cU : Continuous (U i) := (hU.contMDiff i).continuous
  have cT : Continuous (T j) := (hT.contMDiff j).continuous
  have hε : ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π),
      U i (q.1, 0) ≠ T j (q.2, (r : ℂ)) :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q _ =>
      (isOpen_ne_fun (cU.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.2.1, (0 : ℂ))))
        (cT.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.2.2, (z.1 : ℂ))))).mem_nhds
          (hS.ne_inner hT hij _ _ ⟨le_rfl, by norm_num⟩)
  obtain ⟨κ, hκ0, hκ⟩ := Metric.eventually_nhds_iff.1 hκ
  obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.1 hε
  obtain ⟨a, ha, haκ, haε, ha1⟩ : ∃ a : ℝ, 0 < a ∧ 20 * a < κ ∧ 20 * a < ε ∧ 40 * a < 1 := by
    have h0 : 0 < min (min κ ε) 1 := lt_min (lt_min hκ0 hε0) one_pos
    have h1 := (min_le_left (min κ ε) 1).trans (min_le_left κ ε)
    have h2 := (min_le_left (min κ ε) 1).trans (min_le_right κ ε)
    have h3 := min_le_right (min κ ε) 1
    exact ⟨min (min κ ε) 1 / 50, by positivity, by linarith, by linarith, by linarith⟩
  -- the radii
  let p : ℝ → ℝ := fun r => a * r + (5 / 6 - 20 * a) * Real.smoothTransition r
  have hB : 0 ≤ 5 / 6 - 20 * a := by linarith
  have hg : ContDiff ℝ ∞ fun r => (5 / 6 - 20 * a) * Real.smoothTransition r :=
    contDiff_const.mul Real.smoothTransition.contDiff
  have hp : ContDiff ℝ ∞ p := (contDiff_const.mul contDiff_id).add hg
  have hp' : ∀ r, 0 < deriv p r := deriv_mul_add_pos ha (hg.differentiable (by simp))
    fun s t hst => mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone hst) hB
  have hp1 : ∀ r, 1 ≤ r → p r = a * r + (5 / 6 - 20 * a) := fun r hr => by
    simp only [p, Real.smoothTransition.one_of_one_le hr, mul_one]
  have hfree : ∀ t s : ℝ, ∀ x ∈ Icc (-12 : ℝ) 12, U i (t, 0) ≠ T j (s, (p x : ℂ)) := by
    intro t s x hx
    rcases le_or_gt 0 x with h0 | h0
    · have h1 := mul_nonneg hB (Real.smoothTransition.nonneg x)
      have h2 := mul_le_of_le_one_right hB (Real.smoothTransition.le_one x)
      refine hS.ne_inner hT hij t s ⟨?_, ?_⟩
      · show 0 ≤ a * x + _
        positivity
      · show a * x + (5 / 6 - 20 * a) * Real.smoothTransition x < 5 / 6
        nlinarith [hx.2]
    · obtain ⟨t', ht', et⟩ := exists_angle_mem hU i t
      obtain ⟨s', hs', es⟩ := exists_angle_mem hT j s
      have hpx : p x = a * x := by
        simp only [p, Real.smoothTransition.zero_of_nonpos h0.le, mul_zero, add_zero]
      rw [et, es, hpx]
      refine hε ?_ (t', s') ⟨ht', hs'⟩
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> nlinarith [hx.1]
  have hη : ∀ᶠ z : ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) ×ˢ Icc (-12 : ℝ) 12,
      U i (q.1, 0) ≠ T j (q.2.1, ⟨p q.2.2, z⟩) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
      fun q hq => (isOpen_ne_fun
        (cU.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, (0 : ℂ))))
        (cT.comp ((by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1).prodMk
          (Complex.equivRealProdCLM.symm.continuous.comp ((hp.continuous.comp
            (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2)).prodMk
              continuous_fst))))).mem_nhds (hfree _ _ _ hq.2.2)
  obtain ⟨η, hη0, hη⟩ := Metric.eventually_nhds_iff.1 hη
  have hT1 : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => T j :=
    ⟨fun _ => hT.contMDiff j, fun _ => hT.periodic j, fun _ => hT.mfderiv_injective j,
      fun _ _ s t w w' e => ⟨Subsingleton.elim _ _, (hT.injective j j s t w w' e).2⟩,
      fun _ => hT.mem j⟩
  have hφk : ∀ (t : ℝ) (k : ℤ), φ (t + k * (2 * π)) = φ t + k * (2 * π) := fun t k => by
    have h : Periodic (fun t => φ t - t) (2 * π) := fun t => by
      show φ (t + 2 * π) - (t + 2 * π) = φ t - t
      rw [hφp]
      ring
    have h' : φ (t + k * (2 * π)) - (t + k * (2 * π)) = φ t - t := (h.int_mul k) t
    linarith
  have hne : ∀ s, Real.cos s ≤ -(71 / 100) → ∀ x ∈ Icc (0 : ℝ × ℝ) 1,
      T j (φ s, ((5 / 6 : ℝ) : ℂ)) ≠ β (1 / 2, x) := fun s hs x hx e => by
    have hx2 : x.2 ∈ Icc (0 : ℝ) 1 := ⟨hx.1.2, hx.2.2⟩
    have h5 : x.1 = 1 :=
      hS.eq_right _ (hS.mem_box hx) (φ s) (5 / 6) ⟨by norm_num, by norm_num⟩ e.symm
    have e' : T j (F x.2, ((5 / 6 : ℝ) : ℂ)) = β (1 / 2, x) := by
      rw [show x = (1, x.2) from Prod.ext h5 rfl]
      exact hFσ x.2 ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
    obtain ⟨k, hk⟩ := (hT.injective j j _ _ _ _ (e.trans e'.symm)).2.2
    have hy : φ (s + (-k : ℤ) * (2 * π)) = F x.2 := by
      rw [hφk]
      push_cast
      linarith
    have hmono : StrictMono φ := strictMono_of_deriv_pos hφ'
    have h6 := hmono.lt_iff_lt.1 (hφ1.trans_le ((hside _ hx2).1.trans_eq hy.symm))
    have h7 := hmono.lt_iff_lt.1 ((hy.trans_le (hside _ hx2).2).trans_lt hφ2)
    have h8 := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (Real.arccos_le_pi _)
      (abs_lt.2 ⟨h6, h7⟩)
    rw [Real.cos_abs, Real.cos_add_int_mul_two_pi, Real.cos_arccos (by norm_num) (by norm_num)]
      at h8
    linarith
  exact ⟨φ, p, η / 13, {
    contDiff_angle := hφ
    deriv_angle_pos := hφ'
    angle_add := hφp
    contDiff_dist := hp
    deriv_dist_pos := hp'
    dist_zero := by simp [p]
    dist_twenty := by
      rw [hp1 20 (by norm_num)]
      ring
    thick := by positivity
    isTubeSystem := isTubeSystem_flat (isTubeSystem_retime hT1 (θ := fun _ => φ) (fun _ => hφ)
      (fun _ => hφ') fun _ => hφp) hp hp' (by positivity)
    low := fun s hs r hr => by
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos s (-π)
      rw [zsmul_eq_mul] at hk
      have hy : |s + k * (2 * π)| ≤ A := by
        have h1 : |s + k * (2 * π)| ≤ π := abs_le.2 ⟨hk.1.le, by linarith [hk.2]⟩
        rw [← Real.arccos_cos (abs_nonneg _) h1, Real.cos_abs, Real.cos_add_int_mul_two_pi]
        exact Real.arccos_le_arccos hs
      obtain ⟨τ, hτ, hm, e⟩ := hκ (y := p r) (by
        rw [hp1 r hr.1, Real.dist_eq, abs_lt]
        constructor <;> nlinarith [hr.1, hr.2]) _ (hφm (abs_le.1 hy))
      exact ⟨τ, hτ, hm, by rw [← e, hφk, apply_add_int (hT.periodic j)]⟩
    high := fun s hs => (hS.exists_right (φ s)).resolve_right fun ⟨τ, hτ, e⟩ =>
      hne s hs (1, τ) ⟨⟨zero_le_one, hτ.1.le⟩, ⟨le_rfl, hτ.2.le⟩⟩ e
    high_ne := hne
    ne := fun t s w hw => by
      obtain ⟨t', ht', et⟩ := exists_angle_mem hU i t
      obtain ⟨s', hs', es⟩ := exists_angle_mem hT j (φ s)
      have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
      have h2 := (Complex.abs_im_le_norm w).trans hw
      rw [wideTube, et, es]
      refine hη ?_ (t', s', w.re) ⟨ht', hs', h1⟩
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      nlinarith }⟩

end Links5.Cerf
