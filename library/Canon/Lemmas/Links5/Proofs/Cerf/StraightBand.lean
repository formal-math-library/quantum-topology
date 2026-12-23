/-
The core which runs back near the band is moved to the given one.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Slide
import Canon.Lemmas.Links5.Proofs.Cerf.Normals
import Canon.Lemmas.Links5.Proofs.Cerf.OuterArc
import Canon.Lemmas.Links5.Proofs.Cerf.SameCores
import Canon.Lemmas.Links5.Proofs.Cerf.SlideFlip
import Canon.Lemmas.Links5.Proofs.Cerf.TurnArc

/-!
# The short way round

A core which follows the new core of a slide chart, but returns near the band on the short way
instead of running round the core `j`, is isotopic to the core `i`.

## Main results

* `Links5.Cerf.eqvGen_isProofIsotopy_of_short`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {h : M → ℝ} {m : ℕ} {T T' : Fin m → ℝ × ℂ → M} {i j : Fin m} {V : ℝ × ℂ → M}
  {β : ℝ × ℝ × ℝ → M} {δ r : ℝ}

/-- The parallel of the core `i` along which the band of a slide chart is attached. -/
def parallelHalf (T : ℝ × ℂ → M) (s : ℝ) : M := T (s, ((1 / 2 : ℝ) : ℂ))

/-- The core of `V` runs over the parallel of the core of `T` outside the line of the chart `β` at
which the band is attached. -/
abbrev IsSlideArc (T V : ℝ × ℂ → M) (β : ℝ × ℝ × ℝ → M) (r : ℝ) (a b : ℝ → ℝ) : Prop :=
  IsOuterArc (fun t => V (t, 0)) (fun τ => β (1 / 2, 0, τ)) (range (parallelHalf T)) r a b

/-- The core of the tube `K` follows the core of the tube `V`, which runs round the core of the tube
`L`.  There the core of `K` stays near the band instead, in the plane `s = 1` of the chart `β`. -/
def IsShortWay (K V L : ℝ × ℂ → M) (β : ℝ × ℝ × ℝ → M) (δ ζ : ℝ) : Prop :=
  ∀ t, (K (t, 0) = V (t, 0) ∧ (∀ v, IsFramed V t v → IsFramed K t v) ∧
      ∀ s : ℝ, V (t, 0) = L (s, (5 / 6 : ℝ)) → ∃ τ ∈ Ioo (-ζ) (1 + ζ), V (t, 0) = β (1 / 2, 1, τ)) ∨
    (∃ s : ℝ, V (t, 0) = L (s, (5 / 6 : ℝ))) ∧
      ∃ u ∈ Ioc (1 / 2 - δ) (1 / 2), ∃ τ ∈ Ioo (-ζ) (1 + ζ), K (t, 0) = β (u, 1, τ) ∧
        ∃ v : ℝ × ℝ × ℝ, IsFramed K t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (u, 1, τ) v) ∧
          (u = 1 / 2 ∧ 0 < v.1 ∨ u < 1 / 2 ∧ v.2.1 = 0)

/-- The new core of a slide chart runs over the parallel of the core `i` outside the band. -/
theorem IsSlideChart.isSlideArc_or [T2Space M] (hT : IsTubeSystem {x | h x = 0} T)
    (hV : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => V) (hS : IsSlideChart h T i j V β δ)
    (hr : 0 < r) (hrδ : r < δ) :
    (∃ a b, IsSlideArc (T i) V β r a b) ∨
      ∃ a b, IsSlideArc (T i) V (fun q => β (flipBand q)) r a b := by
  have hm : ∀ u ∈ Icc (-r) (1 + r), (1 / 2, 0, u) ∈ squareBox (1 / 2) δ := fun u hu =>
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith [hu.1], by linarith [hu.2]⟩
  refine exists_isOuterArc
    ((hT.contMDiff i).continuous.comp (continuous_id.prodMk continuous_const))
    (fun t => hT.periodic i t _) (fun s t e => (hT.injective i i s t _ _ e).2.2)
    ((hV.contMDiff 0).continuous.comp (continuous_id.prodMk continuous_const))
    (fun t => hV.periodic 0 t _)
    (fun s t e => (hV.injective 0 0 s t _ _ e).2.2) hr
    (hS.contMDiffOn.continuousOn.comp (by fun_prop) hm) (fun u hu v hv e => ?_) (fun u hu => ?_)
    fun s => ?_
  · simpa using hS.injOn (hm u hu) (hm v hv) e
  · obtain ⟨t, e⟩ := hS.left _ (hm u hu) rfl
    exact ⟨t, e.symm⟩
  · exact hS.exists_left s

/-- The points of the line at which the band is attached lie in the box. -/
theorem line_mem_squareBox (hδ : 0 < δ) {τ : ℝ} (h0 : -δ < τ) (h1 : τ < 1 + δ) :
    ((1 / 2, 0, τ) : ℝ × ℝ × ℝ) ∈ squareBox (1 / 2) δ :=
  ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h0, h1⟩

/-- The half-planes of the core `i` meet the plane of the band in the line at which it is attached.
-/
theorem IsSlideChart.eq_of_left (hT : IsTubeSystem {x | h x = 0} T)
    (hS : IsSlideChart h T i j V β δ) {q : ℝ × ℝ × ℝ} (hq : q ∈ squareBox (1 / 2) δ) {s u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (e : β q = T i (s, (u : ℂ))) : q = (u, 0, q.2.2) := by
  have h0 := hS.eq_left q hq s u hu e
  obtain ⟨t, e'⟩ := hS.left q hq h0
  have := Complex.ofReal_injective (hT.injective i i _ _ _ _ (e.symm.trans e')).2.1
  exact Prod.ext this.symm (Prod.ext h0 rfl)

/-- The cores of the other tubes do not meet the box. -/
theorem IsSlideChart.ne_tube (hT : IsTubeSystem {x | h x = 0} T) (hS : IsSlideChart h T i j V β δ)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ squareBox (1 / 2) δ) {k : Fin m} (hk : k ≠ i) (s : ℝ) :
    β q ≠ T k (s, 0) := by
  rcases eq_or_ne k j with rfl | hkj
  · intro e
    rw [← Complex.ofReal_zero] at e
    obtain ⟨t, e'⟩ := hS.right q hq (hS.eq_right q hq s 0 ⟨le_rfl, zero_le_one⟩ e)
    have h0 := (hT.injective _ _ _ _ _ _ (e.symm.trans e')).2.1
    have h1 : (0 : ℝ) = (2 + q.1) / 3 := by exact_mod_cast h0
    linarith [hq.1.1, hS.lt_half]
  · exact hS.ne_core q hq k hk hkj s

variable [IsManifold (𝓡 4) ∞ M]

/-- The derivative of the tube `i` in a slide chart: the half-planes of the tube are the plane
`s = 0`, with the distance from the core as the depth. -/
theorem IsSlideChart.exists_mfderiv_left (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hT : IsTubeSystem {x | h x = 0} T)
    (hS : IsSlideChart h T i j V β δ) {x s : ℝ} (hx : (1 / 2, 0, x) ∈ squareBox (1 / 2) δ)
    (e : parallelHalf (T i) s = β (1 / 2, 0, x)) : ∃ c : ℝ,
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (s, ((1 / 2 : ℝ) : ℂ)) ((0 : ℝ), (1 : ℂ)) :
        EuclideanSpace ℝ (Fin 4)) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, 0, x) (1, 0, c) := by
  have hO := (isOpen_squareBox (1 / 2) δ).mem_nhds hx
  have hT' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (T i) := contMDiff_prod_iff.1 (hT.contMDiff i)
  obtain ⟨c, hc, hc0, hev⟩ := exists_level_coord hh hreg (by simp [Module.finrank_prod])
    (by filter_upwards [(isOpen_squareBox (1 / 2) δ).mem_nhds hx] with p hp using
      ⟨hS.contMDiffOn.contMDiffAt ((isOpen_squareBox (1 / 2) δ).mem_nhds hp), hS.level p hp⟩)
    (hS.mfderiv_injective _ hx) (Eventually.of_forall fun p => ⟨hT' p, hT.mem i p⟩) e
  have hder : HasDerivAt (fun u : ℝ => c (s, (u : ℂ))) (fderiv ℝ c (s, ((1 / 2 : ℝ) : ℂ)) (0, 1))
      (1 / 2) := HasFDerivAt.comp_hasDerivAt (l := c) (1 / 2 : ℝ)
    (hc.differentiableAt (by simp)).hasFDerivAt
    ((hasDerivAt_const (1 / 2 : ℝ) s).prodMk (hasDerivAt_id (1 / 2 : ℝ)).ofReal_comp)
  -- the coordinates of the half-plane
  have hline : ∀ᶠ u : ℝ in 𝓝 (1 / 2), (c (s, (u : ℂ))).1 = u ∧ (c (s, (u : ℂ))).2.1 = 0 := by
    have h1 : ContinuousAt (fun u : ℝ => ((s, (u : ℂ)) : ℝ × ℂ)) (1 / 2) :=
      (continuous_const.prodMk Complex.continuous_ofReal).continuousAt
    filter_upwards [h1.eventually hev, hder.continuousAt.preimage_mem_nhds (by rwa [hc0]),
      Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)]
      with u hu hu' hu2
    have := hS.eq_of_left hT hu' hu2 hu
    exact ⟨congrArg Prod.fst this, congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) this⟩
  have h1 := (hasFDerivAt_fst.comp_hasDerivAt _ hder).unique
    ((hasDerivAt_id _).congr_of_eventuallyEq (hline.mono fun u h => h.1))
  have h2 := ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).comp_hasDerivAt _ hder).unique
    ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (hline.mono fun u h => h.2))
  refine ⟨(fderiv ℝ c (s, ((1 / 2 : ℝ) : ℂ)) (0, 1)).2.2, ?_⟩
  rw [mfderiv_prod_eq, (show T i =ᶠ[𝓝 (s, ((1 / 2 : ℝ) : ℂ))] β ∘ c from
    hev.mono fun p hp => hp.symm).mfderiv_eq, mfderiv_comp _ (by
      rw [hc0]
      exact (hS.contMDiffOn.contMDiffAt hO).mdifferentiableAt (by simp))
    (hc.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hc0]
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, 0, x)) (Prod.ext h1 (Prod.ext h2 rfl))

/-- A core which runs along the line at which the band is attached is framed by the direction of
growing depth if it is framed by such a direction which is inclined to the line. -/
theorem IsSlideChart.isFramed_iff (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hS : IsSlideChart h T i j V β δ) {n : ℕ}
    {K : Fin n → ℝ × ℂ → M} (hK : IsTubeSystem {x | h x = 0} K) {k : Fin n} {t x : ℝ}
    (hx : (1 / 2, 0, x) ∈ squareBox (1 / 2) δ) (e : K k (t, 0) = β (1 / 2, 0, x))
    (hev : ∀ᶠ s in 𝓝 t, ∃ y, (1 / 2, 0, y) ∈ squareBox (1 / 2) δ ∧ K k (s, 0) = β (1 / 2, 0, y))
    (c c' : ℝ) (hc : IsFramed (K k) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, 0, x) (1, 0, c))) :
    IsFramed (K k) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, 0, x) (1, 0, c')) := by
  obtain ⟨γ, f, hγ⟩ := exists_core_coordinates hh hreg (by simp [Module.finrank_prod])
    (isOpen_squareBox (1 / 2) δ) hS.contMDiffOn hS.injOn hS.mfderiv_injective hS.level
    (hK.contMDiff k) (hK.mem k) (J := {t | ∃ q ∈ squareBox (1 / 2) δ, β q = K k (t, 0)})
    fun t ht => ht
  obtain ⟨hγs, -, hm, e', h1, h2⟩ := hγ t ⟨_, hx, e.symm⟩
  obtain hx0 : γ t = (1 / 2, 0, x) := hS.injOn hm hx (e'.symm.trans e)
  have hder := (hγs.differentiableAt (by simp)).hasDerivAt
  have hline : ∀ᶠ s in 𝓝 t, (γ s).1 = 1 / 2 ∧ (γ s).2.1 = 0 := hev.mono fun s ⟨y, hy, hs⟩ => by
    obtain ⟨-, -, hm, e', -⟩ := hγ s ⟨_, hy, hs.symm⟩
    rw [hS.injOn hm hy (e'.symm.trans hs)]
    exact ⟨rfl, rfl⟩
  have h3 := (hasFDerivAt_fst.comp_hasDerivAt _ hder).unique
    ((hasDerivAt_const _ (1 / 2 : ℝ)).congr_of_eventuallyEq (hline.mono fun u h => h.1))
  have h4 := ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).comp_hasDerivAt _ hder).unique
    ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (hline.mono fun u h => h.2))
  have h5 : deriv γ t = (0, 0, (deriv γ t).2.2) := Prod.ext h3 (Prod.ext h4 rfl)
  have h6 : (deriv γ t).2.2 ≠ 0 := fun h0 => by
    have := eq_zero_of_chart (hK.mfderiv_injective k (t, 0)) h1 h2 (a := 1) (b := 0) (by
      rw [h5, h0]
      simp)
    exact one_ne_zero this.1
  rw [hx0] at h1 h2
  obtain ⟨a, b, ha, hab⟩ := (isFramed_chart_iff (hS.mfderiv_injective _ hx) h1 h2).1 hc
  refine (isFramed_chart_iff (hS.mfderiv_injective _ hx) h1 h2).2
    ⟨a, b + (c' - c) / (deriv γ t).2.2, ha, ?_⟩
  rw [add_smul, ← add_assoc, ← hab, h5]
  simp [h6]

omit [IsManifold (𝓡 4) ∞ M] in
/-- Outside the band the new core is framed as the core `i`. -/
theorem IsSlideChart.exists_isFramed_outside (hT : IsTubeSystem {x | h x = 0} T)
    (hS : IsSlideChart h T i j V β δ) {a b : ℝ → ℝ}
    (ha : IsSlideArc (T i) V β r a b)
    {z t : ℝ} (hz0 : 0 < z) (hzr : z ≤ r) (ht : t ∈ Icc (b z) (a z + 2 * π)) :
    ∃ s, V (t, 0) = parallelHalf (T i) s ∧ IsFramed V t
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (s, ((1 / 2 : ℝ) : ℂ)) ((0 : ℝ), (1 : ℂ))) := by
  obtain ⟨⟨s, h4⟩, h5⟩ := ha.outside z ⟨hz0.le, hzr⟩ t ht
  refine ⟨s, h4.symm, hS.framed_left t s h4.symm fun x hx e => ?_⟩
  have hδ := hS.pos
  have h9 : 0 ≤ x.1 := hx.1.1
  have h10 : 0 ≤ x.2 := hx.1.2
  have h11 : x.1 ≤ 1 := hx.2.1
  have h12 : x.2 ≤ 1 := hx.2.2
  have h13 := hS.eq_of_left hT (q := (1 / 2, x)) ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by linarith, by linarith⟩ (u := 1 / 2) (by constructor <;> norm_num)
    (e.symm.trans h4.symm)
  exact h5 x.2 ⟨by linarith, by linarith⟩ (e.trans (congrArg β h13))

variable [T2Space M] [CompactSpace M]

/-- **The short way round the core `j` is turned into the plane of the band.** -/
theorem exists_turned_core (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hT : IsTubeSystem {x | h x = 0} T) (hT' : IsTubeSystem {x | h x = 0} T') (hij : i ≠ j)
    (hV : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => V) (hS : IsSlideChart h T i j V β δ) {ζ : ℝ}
    (hζ : 0 < ζ) (hζr : ζ < r) (hrδ : r < δ)
    (hk : ∀ k, k ≠ i → ∀ t, ∃ s, T' k (t, 0) = T k (s, 0))
    (hi : IsShortWay (T' i) V (T j) β δ ζ) {a b : ℝ → ℝ}
    (ha : IsSlideArc (T i) V β r a b) :
    ∃ U : Fin m → ℝ × ℂ → M, AreIsotopicTubes {x | h x = 0} T' U ∧
      (∀ k, k ≠ i → ∀ t, U k =ᶠ[𝓝 (t, 0)] T' k) ∧
      (∀ t ∈ Icc (b ζ) (a ζ + 2 * π), U i (t, 0) = V (t, 0) ∧
        ∀ v, IsFramed V t v → IsFramed (U i) t v) ∧
      ∀ t ∈ Ioo (a ζ) (b ζ), ∃ x ∈ Ioo (-δ) (1 + δ) ×ˢ Ioo (-ζ) (1 + ζ),
        U i (t, 0) = β (1 / 2, x) ∧ ∃ v : ℝ × ℝ × ℝ, 0 < v.1 ∧
          IsFramed (U i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, x) v) := by
  have hζ' : ζ ∈ Icc 0 r := ⟨hζ.le, hζr.le⟩
  have h0r : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hζ.le.trans hζr.le⟩
  have hrr : r ∈ Icc 0 r := ⟨hζ.le.trans hζr.le, le_rfl⟩
  have hab : a ζ < b ζ := by
    linarith [ha.strictAntiOn h0r hζ' hζ, ha.strictMonoOn h0r hζ' hζ, ha.lt]
  have hba : b ζ < a ζ + 2 * π := by
    linarith [ha.strictAntiOn hζ' hrr hζr, ha.strictMonoOn hζ' hrr hζr, ha.lt_add]
  -- outside the arc the core follows the new core
  have hout : ∀ t ∈ Icc (b ζ) (a ζ + 2 * π), T' i (t, 0) = V (t, 0) ∧
      ∀ v, IsFramed V t v → IsFramed (T' i) t v := fun t ht => by
    obtain ⟨⟨s, e⟩, -⟩ := ha.outside ζ hζ' t ht
    rcases hi t with h | ⟨⟨s', e'⟩, -⟩
    · exact ⟨h.1, h.2.1⟩
    · exact absurd (hT.injective _ _ _ _ _ _ (e.trans e')).1 hij
  -- inside it is in the plane of the band, unless it takes the short way
  have hin : ∀ t ∈ Ioo (a ζ) (b ζ), T' i (t, 0) = V (t, 0) →
      (∀ v, IsFramed V t v → IsFramed (T' i) t v) → (∀ s : ℝ, V (t, 0) = T j (s, (5 / 6 : ℝ)) →
        ∃ τ ∈ Ioo (-ζ) (1 + ζ), V (t, 0) = β (1 / 2, 1, τ)) →
      ∃ x : ℝ × ℝ, (1 / 2, x) ∈ squareBox (1 / 2) δ ∧ x.2 ∈ Ioo (-ζ) (1 + ζ) ∧ x.1 ≤ 1 ∧
        T' i (t, 0) = β (1 / 2, x) ∧ ∃ v : ℝ × ℝ × ℝ, 0 < v.1 ∧
          IsFramed (T' i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, x) v) := fun t ht e hf hj => by
    have hδ := hS.pos
    obtain ⟨x, hx, hx2, hx1, e'⟩ : ∃ x : ℝ × ℝ, (1 / 2, x) ∈ squareBox (1 / 2) δ ∧
        x.2 ∈ Ioo (-ζ) (1 + ζ) ∧ x.1 ≤ 1 ∧ V (t, 0) = β (1 / 2, x) := by
      rcases hS.core t with ⟨s, e1⟩ | ⟨x, hx, e1⟩ | ⟨s, e1⟩
      · obtain ⟨u, hu, e2⟩ := ha.inside ζ hζ' t ht ⟨s, e1.symm⟩
        exact ⟨(0, u), line_mem_squareBox hδ (by linarith [hu.1]) (by linarith [hu.2]), hu,
          zero_le_one, e2⟩
      · have h1 : 0 ≤ x.1 := hx.1.1
        have h2 : 0 ≤ x.2 := hx.1.2
        have h3 : x.1 ≤ 1 := hx.2.1
        have h4 : x.2 ≤ 1 := hx.2.2
        exact ⟨x, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩, ⟨by linarith, by linarith⟩, h3, e1⟩
      · obtain ⟨τ, hτ, e2⟩ := hj s e1
        exact ⟨(1, τ), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith [hτ.1],
          by linarith [hτ.2]⟩, hτ, le_rfl, e2⟩
    obtain ⟨v, hv, h1⟩ := hS.framed t x hx e'
    exact ⟨x, hx, hx2, hx1, e.trans e', v, hv, hf _ h1⟩
  -- near its ends the arc does not take the short way
  have hnear : ∀ t₀, V (t₀, 0) ∈ range (parallelHalf (T i)) → ∃ ε > (0 : ℝ), ∀ t, |t - t₀| < ε →
      ∀ s, V (t, 0) ≠ T j (s, (5 / 6 : ℝ)) := fun t₀ ⟨s₀, e₀⟩ => by
    have hc : Continuous fun t : ℝ => V (t, 0) :=
      (hV.contMDiff 0).continuous.comp (continuous_id.prodMk continuous_const)
    have hcl := (hT.isCompact_tube_image j 1).isClosed
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
      (hcl.isOpen_compl.mem_nhds (x := V (t₀, 0)) fun ⟨p, _, e⟩ =>
        hij (hT.injective _ _ _ _ _ _ (e₀.trans e.symm)).1))
    refine ⟨ε, hε, fun t ht s e => h1 (by rwa [Real.dist_eq]) ⟨_, ⟨mem_univ _, ?_⟩, e.symm⟩⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg] <;> norm_num
  have hbp : V (b ζ, 0) ∈ range (parallelHalf (T i)) := (ha.outside ζ hζ' _ ⟨le_rfl, hba.le⟩).1
  have hap : V (a ζ, 0) ∈ range (parallelHalf (T i)) := by
    have := (ha.outside ζ hζ' _ ⟨hba.le, le_rfl⟩).1
    rwa [hV.periodic 0] at this
  obtain ⟨ε₁, hε₁, h1⟩ := hnear _ hap
  obtain ⟨ε₂, hε₂, h2⟩ := hnear _ hbp
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε < (b ζ - a ζ) / 2 := by
    obtain ⟨ε, h⟩ := exists_between (lt_min (lt_min hε₁ hε₂) (half_pos (sub_pos.2 hab)))
    have h3 := h.2.trans_le (min_le_left _ _)
    exact ⟨ε, h.1, (h3.trans_le (min_le_left _ _)).le, (h3.trans_le (min_le_right _ _)).le,
      h.2.trans_le (min_le_right _ _)⟩
  have key := exists_areIsotopicTubes_of_turn hh hreg hT' i hS.contMDiffOn
    hS.injOn hS.mfderiv_injective hS.level (t₀ := a ζ) (t₁ := b ζ) (ζ := ζ) hε (by linarith) hba
    (fun t ht => ?_) (fun t ht hte => ?_) (fun q hq hq' t ht e => ?_) fun q hq k hki t e => ?_
  · obtain ⟨U, hU, hUk, hUo, hUi⟩ := key
    refine ⟨U, hU, hUk, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨h3, h4⟩ := hout t ht
      exact ⟨(hUo t ht).self_of_nhds.trans h3, fun v hv => (isFramed_congr (hUo t ht)).2 (h4 v hv)⟩
    · have hδ := hS.pos
      rcases hi t with ⟨e, hf, hj⟩ | ⟨-, u, hu, τ, hτ, e, -⟩
      · obtain ⟨x, hx, hx2, -, e', -⟩ := hin t ht e hf hj
        have h3 := hUi t ht _ hx e'
        have h4 : ((1 / 2, x.1 + (1 / 2 - 1 / 2), x.2) : ℝ × ℝ × ℝ) = (1 / 2, x) := by simp
        exact ⟨x, ⟨hx.2.1, hx2⟩, h4 ▸ h3⟩
      · exact ⟨(1 + (1 / 2 - u), τ), ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, hτ⟩,
          hUi t ht (u, 1, τ) ⟨⟨hu.1, by linarith [hu.2]⟩, ⟨by linarith, by linarith⟩,
            by linarith [hτ.1], by linarith [hτ.2]⟩ e⟩
  · rcases hi t with ⟨e, hf, hj⟩ | ⟨-, u, hu, τ, hτ, e, v, hv, hv'⟩
    · obtain ⟨x, hx, hx2, hx1, e', v, hv, hv'⟩ := hin t ht e hf hj
      exact ⟨(1 / 2, x), hx, hx2, e', hx1, .inl ⟨rfl, v, hv, hv'⟩⟩
    · have hδ := hS.pos
      refine ⟨(u, 1, τ), ⟨⟨hu.1, by linarith [hu.2]⟩, ⟨by linarith, by linarith⟩,
        by linarith [hτ.1], by linarith [hτ.2]⟩, hτ, e, le_rfl, ?_⟩
      rcases hv' with ⟨rfl, hv'⟩ | ⟨hu', hv'⟩
      · exact .inl ⟨rfl, v, hv', hv⟩
      · exact .inr ⟨hu', rfl, v, hv', hv⟩
  · rcases hi t with ⟨e, hf, hj⟩ | ⟨⟨s, e⟩, -⟩
    · obtain ⟨x, hx, -, -, e', -⟩ := hin t ht e hf hj
      exact ⟨x, hx, e'⟩
    · exfalso
      rcases hte with h | h
      · exact h1 t (by rw [abs_of_pos] <;> linarith [ht.1]) s e
      · exact h2 t (by rw [abs_of_neg] <;> linarith [ht.2]) s e
  · obtain ⟨⟨s, e1⟩, h3⟩ := ha.outside ζ hζ' t ht
    rw [(hout t ht).1] at e
    have := hS.eq_of_left hT hq (u := 1 / 2) (by constructor <;> norm_num) (e.trans e1.symm)
    exact h3 _ hq' (by rw [← e, this])
  · obtain ⟨s, e'⟩ := hk k hki t
    exact hS.ne_tube hT hq hki s (e.trans e')

/-- **The core in the plane of the band is made straight.** -/
theorem exists_straight_core (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hT : IsTubeSystem {x | h x = 0} T) {U : Fin m → ℝ × ℂ → M} (hU : IsTubeSystem {x | h x = 0} U)
    (hV : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => V) (hS : IsSlideChart h T i j V β δ)
    {ζ ζ₁ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < ζ₁) (hζr : ζ₁ < r) (hrδ : r < δ)
    (hk : ∀ k, k ≠ i → ∀ t, ∃ s, U k (t, 0) = T k (s, 0)) {a b : ℝ → ℝ}
    (ha : IsSlideArc (T i) V β r a b)
    (hout : ∀ t ∈ Icc (b ζ) (a ζ + 2 * π), U i (t, 0) = V (t, 0) ∧
      ∀ v, IsFramed V t v → IsFramed (U i) t v)
    (hin : ∀ t ∈ Ioo (a ζ) (b ζ), ∃ x ∈ Ioo (-δ) (1 + δ) ×ˢ Ioo (-ζ) (1 + ζ),
      U i (t, 0) = β (1 / 2, x) ∧ ∃ v : ℝ × ℝ × ℝ, 0 < v.1 ∧
        IsFramed (U i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, x) v)) :
    ∃ W : Fin m → ℝ × ℂ → M, AreIsotopicTubes {x | h x = 0} U W ∧
      (∀ k, k ≠ i → ∀ t, W k (t, 0) = U k (t, 0) ∧ IsFramed (W k) t (frameVec (U k) t)) ∧
      (∀ t ∈ Icc (b ζ₁) (a ζ₁ + 2 * π), W i (t, 0) = U i (t, 0) ∧
        IsFramed (W i) t (frameVec (U i) t)) ∧
      ∀ t ∈ Icc (a ζ₁) (b ζ₁), ∃ x ∈ Icc (-ζ₁) (1 + ζ₁), W i (t, 0) = β (1 / 2, 0, x) ∧
        IsFramed (W i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, 0, x) (1, 0, 0)) := by
  have hδ := hS.pos
  have h0r : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, by linarith⟩
  have hζ' : ζ ∈ Icc 0 r := ⟨hζ.le, by linarith⟩
  have hζ1' : ζ₁ ∈ Icc 0 r := ⟨by linarith, by linarith⟩
  have hrr : r ∈ Icc 0 r := ⟨by linarith, le_rfl⟩
  have hlt := ha.lt
  have hltr := ha.lt_add
  have ha0 := ha.strictAntiOn h0r hζ' hζ
  have ha1 := ha.strictAntiOn hζ' hζ1' hζ1
  have ha2 := ha.strictAntiOn hζ1' hrr hζr
  have hb0 := ha.strictMonoOn h0r hζ' hζ
  have hb1 := ha.strictMonoOn hζ' hζ1' hζ1
  have hb2 := ha.strictMonoOn hζ1' hrr hζr
  -- outside the inner part of the arc the core is the new one
  have hper : ∀ t ∈ Icc (b ζ - 2 * π) (a ζ), U i (t, 0) = V (t, 0) ∧
      ∀ v, IsFramed V t v → IsFramed (U i) t v := fun t ht => by
    obtain ⟨h1, h2⟩ := hout (t + 2 * π) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hU.periodic, hV.periodic 0] at h1
    exact ⟨h1, fun v hv => (isFramed_add_period (hU.contMDiff i) (hU.periodic i)).1
      (h2 v ((isFramed_add_period (hV.contMDiff 0) (hV.periodic 0)).2 hv))⟩
  have hleft : ∀ t ∈ Icc (a r) (a ζ), ∃ y ∈ Icc ζ r, U i (t, 0) = β (1 / 2, 0, -y) := fun t ht => by
    obtain ⟨y, hy, e⟩ := ha.exists_left hζ.le (by linarith) le_rfl ht
    exact ⟨y, hy, (hper t ⟨by linarith [ht.1], ht.2⟩).1.trans e⟩
  have hright : ∀ t ∈ Icc (b ζ) (b r), ∃ y ∈ Icc ζ r, U i (t, 0) = β (1 / 2, 0, 1 + y) := by
    intro t ht
    obtain ⟨y, hy, e⟩ := ha.exists_right hζ.le (by linarith) le_rfl ht
    exact ⟨y, hy, (hout t ⟨ht.1, by linarith [ht.2]⟩).1.trans e⟩
  -- there it is framed by the direction of growing depth
  have hframe : ∀ {t x}, (1 / 2, 0, x) ∈ squareBox (1 / 2) δ → U i (t, 0) = β (1 / 2, 0, x) →
      (∀ᶠ s in 𝓝 t, ∃ y, (1 / 2, 0, y) ∈ squareBox (1 / 2) δ ∧ U i (s, 0) = β (1 / 2, 0, y)) →
      (∃ s, parallelHalf (T i) s = U i (t, 0) ∧ IsFramed (U i) t
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (s, ((1 / 2 : ℝ) : ℂ)) ((0 : ℝ), (1 : ℂ)))) →
      IsFramed (U i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, 0, x) (1, 0, 0)) := by
    rintro t x hx e hev ⟨s, e', hs⟩
    obtain ⟨c, hc⟩ := hS.exists_mfderiv_left hh hreg hT hx (e'.trans e)
    exact hS.isFramed_iff hh hreg hU hx e hev c 0 (hc ▸ hs)
  have hendl : ∀ t ∈ Ioo (a r) (a ζ), ∃ x, (1 / 2, 0, x) ∈ squareBox (1 / 2) δ ∧
      U i (t, 0) = β (1 / 2, 0, x) ∧
        IsFramed (U i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, 0, x) (1, 0, 0)) := fun t ht => by
    have h1 : ∀ t ∈ Ioo (a r) (a ζ), ∃ x, (1 / 2, 0, x) ∈ squareBox (1 / 2) δ ∧
        U i (t, 0) = β (1 / 2, 0, x) := fun t ht => by
      obtain ⟨y, hy, e⟩ := hleft t (Ioo_subset_Icc_self ht)
      exact ⟨-y, line_mem_squareBox hδ (by linarith [hy.2]) (by linarith [hy.1]), e⟩
    obtain ⟨x, hx, e⟩ := h1 t ht
    obtain ⟨h2, h3⟩ := hper t ⟨by linarith [ht.1], ht.2.le⟩
    obtain ⟨s, h4, h5⟩ := hS.exists_isFramed_outside hT ha hζ hζ'.2 (t := t + 2 * π)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hV.periodic 0] at h4
    exact ⟨x, hx, e, hframe hx e (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using h1 s hs) ⟨s, h4.symm.trans h2.symm,
        h3 _ ((isFramed_add_period (hV.contMDiff 0) (hV.periodic 0)).1 h5)⟩⟩
  have hendr : ∀ t ∈ Ioo (b ζ) (b r), ∃ x, (1 / 2, 0, x) ∈ squareBox (1 / 2) δ ∧
      U i (t, 0) = β (1 / 2, 0, x) ∧
        IsFramed (U i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, 0, x) (1, 0, 0)) := fun t ht => by
    have h1 : ∀ t ∈ Ioo (b ζ) (b r), ∃ x, (1 / 2, 0, x) ∈ squareBox (1 / 2) δ ∧
        U i (t, 0) = β (1 / 2, 0, x) := fun t ht => by
      obtain ⟨y, hy, e⟩ := hright t (Ioo_subset_Icc_self ht)
      exact ⟨1 + y, line_mem_squareBox hδ (by linarith [hy.1]) (by linarith [hy.2]), e⟩
    obtain ⟨x, hx, e⟩ := h1 t ht
    obtain ⟨h2, h3⟩ := hout t ⟨ht.1.le, by linarith [ht.2]⟩
    obtain ⟨s, h4, h5⟩ := hS.exists_isFramed_outside hT ha hζ hζ'.2 (t := t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨x, hx, e, hframe hx e (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using h1 s hs) ⟨s, h4.symm.trans h2.symm,
        h3 _ h5⟩⟩
  refine exists_areIsotopicTubes_of_planar hh hreg hU i hS.contMDiffOn hS.injOn
    hS.mfderiv_injective hS.level (t₀ := a ζ₁) (t₁ := b ζ₁) (ζ := ζ₁) (by linarith) (by linarith)
    (by linarith) (by linarith)
    ((hper _ ⟨by linarith, by linarith⟩).1.trans (ha.apply_left ζ₁ hζ1'))
    ((hout _ ⟨by linarith, by linarith⟩).1.trans (ha.apply_right ζ₁ hζ1')) ?_ ?_ (fun t ht => ?_)
    (fun q hq hq' t ht e => ?_) fun q hq k hki t e => ?_
  · filter_upwards [Ioo_mem_nhds ha2 ha1] with t ht
    obtain ⟨x, hx, h⟩ := hendl t ht
    exact ⟨x, hx.2.2, h⟩
  · filter_upwards [Ioo_mem_nhds hb1 hb2] with t ht
    obtain ⟨x, hx, h⟩ := hendr t ht
    exact ⟨x, hx.2.2, h⟩
  · by_cases h1 : t ∈ Ioo (a ζ) (b ζ)
    · obtain ⟨x, hx, h⟩ := hin t h1
      exact ⟨x, ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩, h⟩
    · obtain ⟨h2, h3, h4⟩ : U i (t, 0) = V (t, 0) ∧ (∀ v, IsFramed V t v → IsFramed (U i) t v) ∧
          V (t, 0) ∈ range (parallelHalf (T i)) := by
        by_cases h2 : a ζ < t
        · have h3 := not_lt.1 fun h3 => h1 ⟨h2, h3⟩
          obtain ⟨h4, h5⟩ := hout t ⟨h3, by linarith [ht.2]⟩
          exact ⟨h4, h5, (ha.outside ζ hζ' t ⟨h3, by linarith [ht.2]⟩).1⟩
        · obtain ⟨h4, h5⟩ := hper t ⟨by linarith [ht.1], not_lt.1 h2⟩
          have h6 := (ha.outside ζ hζ' (t + 2 * π) ⟨by linarith [ht.1], by linarith⟩).1
          rw [hV.periodic 0] at h6
          exact ⟨h4, h5, h6⟩
      obtain ⟨u, hu, e⟩ := ha.inside ζ₁ hζ1' t ht h4
      obtain ⟨v, hv, h5⟩ := hS.framed t (0, u) (line_mem_squareBox hδ (by linarith [hu.1])
        (by linarith [hu.2])) e
      exact ⟨(0, u), ⟨⟨by linarith, by linarith⟩, hu⟩, h2.trans e, v, hv, h3 _ h5⟩
  · obtain ⟨⟨s, e1⟩, h3⟩ := ha.outside ζ₁ hζ1' t ht
    rw [(hout t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1] at e
    have := hS.eq_of_left hT hq (u := 1 / 2) (by constructor <;> norm_num) (e.trans e1.symm)
    exact h3 _ hq' (by rw [← e, this])
  · obtain ⟨s, e'⟩ := hk k hki t
    exact hS.ne_tube hT hq hki s (e.trans e')

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] in
/-- Isotopic tubes in a regular level give isotopic nodes. -/
theorem eqvGen_of_areIsotopicTubes (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hT : IsTubeSystem {x | h x = 0} T)
    (hTT' : AreIsotopicTubes {x | h x = 0} T T') :
    Relation.EqvGen IsProofIsotopy ⟨h, m, T⟩ ⟨h, m, T'⟩ :=
  .rel _ _ ⟨⟨hh, hreg, hT⟩, ⟨hh, hreg, hTT'.right⟩, .inr (.inl (isTubeIsotopy_of_areIsotopicTubes
    rfl rfl (Equiv.refl _) (Equiv.refl _) hTT'))⟩

theorem eqvGen_of_short_of_isSlideArc (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hT : IsTubeSystem {x | h x = 0} T) (hT' : IsTubeSystem {x | h x = 0} T') (hij : i ≠ j)
    (hV : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => V) (hS : IsSlideChart h T i j V β δ) {ζ : ℝ}
    (hζ : 0 < ζ) (hζr : ζ < r) (hrδ : r < δ)
    (hk : ∀ k, k ≠ i → ∀ t, ∃ s, T' k (t, 0) = T k (s, 0) ∧ IsFramed (T' k) t (frameVec (T k) s))
    (hi : IsShortWay (T' i) V (T j) β δ ζ) {a b : ℝ → ℝ}
    (ha : IsSlideArc (T i) V β r a b) :
    Relation.EqvGen IsProofIsotopy ⟨h, m, T⟩ ⟨h, m, T'⟩ := by
  have hδ := hS.pos
  obtain ⟨ζ₁, hζ1, hζr1⟩ := exists_between hζr
  have hζ1' : ζ₁ ∈ Icc 0 r := ⟨by linarith, hζr1.le⟩
  have hlt : a ζ₁ < b ζ₁ := by
    have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, by linarith⟩
    linarith [ha.strictAntiOn h0 hζ1' (by linarith), ha.strictMonoOn h0 hζ1' (by linarith), ha.lt]
  obtain ⟨U, hTU, hUk, hUo, hUi⟩ := exists_turned_core hh hreg hT hT' hij hV hS hζ hζr hrδ
    (fun k hki t => (hk k hki t).imp fun _ h => h.1) hi ha
  obtain ⟨W, hUW, hWk, hWo, hWi⟩ := exists_straight_core hh hreg hT hTU.right hV hS hζ hζ1 hζr1 hrδ
    (fun k hki t => (hk k hki t).imp fun _ h => (hUk k hki t).self_of_nhds.trans h.1) ha hUo hUi
  -- the parallel of the core `i`
  have hshift := areIsotopicTubes_comp_affine hT (a := fun _ => 1) (fun _ => one_ne_zero)
    fun k => if k = i then ((1 / 2 : ℝ) : ℂ) else 0
  set S : Fin m → ℝ × ℂ → M := fun k p =>
    T k (p.1, 1 * p.2 + if k = i then ((1 / 2 : ℝ) : ℂ) else 0)
  refine (eqvGen_of_areIsotopicTubes hh hreg hT hshift).trans _ _ _ (.trans _ _ _
    (eqvGen_isProofIsotopy_of_core_mem hh hreg hshift.right hUW.right fun k t => ?_)
    (.symm _ _ (eqvGen_of_areIsotopicTubes hh hreg hT' (hTU.trans hUW))))
  by_cases hki : k = i
  swap
  · have e : S k = T k := funext fun p => by simp [S, hki]
    obtain ⟨s, h1, h2⟩ := hk k hki t
    refine ⟨s, by rw [e, (hWk k hki t).1, (hUk k hki t).self_of_nhds, h1], ?_⟩
    rw [e]
    exact ((isFramed_congr (hUk k hki t)).2 h2).of_core_eq (hTU.right.contMDiff k)
      (hUW.right.contMDiff k) (lt_add_one t) (left_mem_Icc.2 (lt_add_one t).le)
      fun s _ => hWk k hki s
  subst hki
  have hSk : ∀ s, S k (s, 0) = parallelHalf (T k) s := fun s => by simp [S, parallelHalf]
  have hSf : ∀ s, frameVec (S k) s = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T k)
      (s, ((1 / 2 : ℝ) : ℂ)) ((0 : ℝ), (1 : ℂ)) := fun s => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, p.2 + ((1 / 2 : ℝ) : ℂ)) := by fun_prop
    have h2 := mfderiv_tube_comp (hT.contMDiff k) h1 (p := (s, 0))
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add_const _)) (0, 1)
    have e : S k = fun p => T k (p.1, p.2 + ((1 / 2 : ℝ) : ℂ)) := funext fun p => by simp [S]
    rw [frameVec, e]
    refine h2.trans (Eq.trans (by simp) (congrArg (fun w : ℂ =>
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T k) (s, w) ((0 : ℝ), (1 : ℂ)) :
        EuclideanSpace ℝ (Fin 4))) (zero_add _)))
  have hQ : Periodic (fun t => ∃ s, W k (t, 0) = S k (s, 0) ∧ IsFramed (W k) t (frameVec (S k) s))
      (2 * π) := fun t => propext (exists_congr fun s => by
    rw [hUW.right.periodic, isFramed_add_period (hUW.right.contMDiff k) (hUW.right.periodic k)])
  obtain ⟨t', ⟨h1, h2⟩, e⟩ := hQ.exists_mem_Ioc Real.two_pi_pos t (a ζ₁)
  refine e.symm ▸ ?_
  rcases lt_or_ge t' (b ζ₁) with h3 | h3
  · have hline : ∀ t ∈ Icc (a ζ₁) (b ζ₁), ∃ x, (1 / 2, 0, x) ∈ squareBox (1 / 2) δ ∧
        W k (t, 0) = β (1 / 2, 0, x) ∧ IsFramed (W k) t
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, 0, x) (1, 0, 0)) := fun t ht => by
      obtain ⟨x, hx, h⟩ := hWi t ht
      exact ⟨x, line_mem_squareBox hδ (by linarith [hx.1]) (by linarith [hx.2]), h⟩
    obtain ⟨x, hx, h4, h5⟩ := hline t' ⟨h1.le, h3.le⟩
    obtain ⟨s, h6⟩ := hS.left _ hx rfl
    obtain ⟨c, h7⟩ := hS.exists_mfderiv_left hh hreg hT hx h6.symm
    refine ⟨s, by rw [h4, h6, hSk]; rfl, ?_⟩
    rw [hSf, h7]
    refine hS.isFramed_iff hh hreg hUW.right hx h4 ?_ 0 c h5
    filter_upwards [Ioo_mem_nhds h1 h3] with t ht
    obtain ⟨x, hx, h, -⟩ := hline t (Ioo_subset_Icc_self ht)
    exact ⟨x, hx, h⟩
  · obtain ⟨s, h4, h5⟩ := hS.exists_isFramed_outside hT ha (hζ.trans hζ1) hζr1.le ⟨h3, h2⟩
    have h0 : ζ ∈ Icc 0 r := ⟨hζ.le, hζr.le⟩
    have hrr : r ∈ Icc 0 r := ⟨by linarith, le_rfl⟩
    obtain ⟨h7, h8⟩ := hUo t' ⟨by linarith [ha.strictMonoOn h0 hζ1' hζ1],
      by linarith [ha.strictAntiOn h0 hζ1' hζ1]⟩
    refine ⟨s, by rw [(hWo t' ⟨h3, h2⟩).1, h7, hSk, h4], ?_⟩
    rw [hSf]
    exact (h8 _ h5).of_core_eq (hTU.right.contMDiff k) (hUW.right.contMDiff k)
      (by linarith [ha.strictMonoOn hζ1' hrr hζr1, ha.strictAntiOn hζ1' hrr hζr1, ha.lt_add])
      ⟨h3, h2⟩ hWo

/-- **The short way round the core `j` is isotopic to the core `i`.** -/
theorem eqvGen_isProofIsotopy_of_short (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T T' : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (hT' : IsTubeSystem {x | h x = 0} T') {i j : Fin m}
    (hij : i ≠ j) {V : ℝ × ℂ → M} (hV : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => V)
    {β : ℝ × ℝ × ℝ → M} {δ : ℝ} (hS : IsSlideChart h T i j V β δ) {ζ : ℝ} (hζ : 0 < ζ) (hζδ : ζ < δ)
    -- the other cores are the given ones
    (hk : ∀ k, k ≠ i → ∀ t, ∃ s, T' k (t, 0) = T k (s, 0) ∧ IsFramed (T' k) t (frameVec (T k) s))
    -- the core `i` follows the new core; where this runs round the core `j`, it stays near the band
    (hi : IsShortWay (T' i) V (T j) β δ ζ) :
    Relation.EqvGen IsProofIsotopy ⟨h, m, T⟩ ⟨h, m, T'⟩ := by
  obtain ⟨r, hζr, hrδ⟩ := exists_between hζδ
  rcases hS.isSlideArc_or hT hV (hζ.trans hζr) hrδ with ⟨a, b, ha⟩ | ⟨a, b, ha⟩
  · exact eqvGen_of_short_of_isSlideArc hh hreg hT hT' hij hV hS hζ hζr hrδ hk hi ha
  · refine eqvGen_of_short_of_isSlideArc hh hreg hT hT' hij hV hS.flip hζ hζr hrδ hk (fun t => ?_)
      ha
    refine (hi t).imp (fun h => ⟨h.1, h.2.1, fun s hs => ?_⟩) fun h => ⟨h.1, ?_⟩
    · obtain ⟨τ, hτ, e⟩ := h.2.2 s hs
      exact ⟨1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by simpa [flipBand] using e⟩
    · obtain ⟨-, u, hu, τ, hτ, e, v, hv, hv'⟩ := h
      have h1 : (u, 1, τ) ∈ squareBox (1 / 2) δ := ⟨⟨hu.1, by linarith [hu.2, hS.pos]⟩,
        ⟨by linarith, by linarith⟩, by linarith [hτ.1], by linarith [hτ.2]⟩
      refine ⟨u, hu, 1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by simpa [flipBand] using e,
        flipVec v, ?_, hv'⟩
      have h2 := mfderiv_comp_flipBand hS.contMDiffOn (flipBand_mem h1) (flipVec v)
      rw [flipVec_flipVec, flipBand_flipBand] at h2
      exact h2.symm ▸ hv

end Links5.Cerf
