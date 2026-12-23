/-
The ends of wide curves that consist of strips.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WidePassages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsStripCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCurveCoefficients
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.PersistentZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticStrips

/-!
# The ends of curves that consist of strips

The strips of a line that slides in a neck do not move at the ends of the time. We show that their
last places are a static wide curve, which is the end of the curve of the slide.

## Main result

* `SeibergWitten.HeegaardPlug.IsStripCurve.exists_isEnd`: **the end of a curve of strips**.
-/

open Complex Filter SeibergWitten.LargeField SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} [T2Space Y] [CompactSpace Y]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A weight for a compact set in an open one. -/
private theorem exists_weight [IsManifold (𝓡 3) ∞ Y] {D U : Set Y} (hD : IsCompact D)
    (hU : IsOpen U) (h : D ⊆ U) : ∃ w : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w ∧
      (∀ y ∈ D, w y = 5) ∧ ∀ y, 0 < w y → y ∈ U := by
  obtain ⟨f, h1, h2, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    hU.isClosed_compl hD.isClosed (disjoint_compl_left_iff_subset.2 h)
  refine ⟨fun y => 5 * f y, contMDiff_const.mul f.contMDiff, fun y hy => by simp [h2 hy],
    fun y hy => by_contra fun h3 => ?_⟩
  simp [h1 h3] at hy

include he in
/-- The limit of the strength of the vortices. -/
private theorem exists_strength {μ : ℝ → Y → ℝ} (hμ : IsSteady e μ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    {σ : ℝ → Y → ℍ[ℝ]} {s : Y → ℍ[ℝ]} (hσ : HasEnd e s fun t => σ (ς * t)) {Ω : Set (ℝ × Y)}
    {U : Set Y} (hU : ∀ y ∈ U, ∀ᶠ t in atTop, (ς * t, y) ∈ Ω) (h0 : ∃ m₀ > 0, ∀ t y, m₀ ≤ μ t y)
    (h1 : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) :
    ∃ μ₀ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ μ₀ ∧
      HasEnd e (fun y => (μ₀ y : ℍ[ℝ])) (fun t y => (μ (ς * t) y : ℍ[ℝ])) ∧
      (∃ m₀ > 0, ∀ y, m₀ ≤ μ₀ y) ∧ ∃ M, ∀ y ∈ U, |μ₀ y - 1| ≤ M * ‖s y‖ ^ 2 := by
  obtain ⟨f, hf, h2⟩ := (hμ.clm he (algebraMapCLM ℝ ℍ[ℝ])).exists_hasEnd_mul (he := he) hς
  have h3 (y : Y) : Tendsto (fun t => μ (ς * t) y) atTop (𝓝 (f y).re) :=
    (Quaternion.continuous_re.tendsto _).comp (h2.tendsto y)
  have h4 : (fun y => ((f y).re : ℍ[ℝ])) = f := funext fun y => tendsto_nhds_unique
    (((algebraMapCLM ℝ ℍ[ℝ]).continuous.tendsto _).comp (h3 y)) (h2.tendsto y)
  refine ⟨fun y => (f y).re, ?_, by rw [h4]; exact h2, ?_, ?_⟩
  · exact (innerSL ℝ (1 : ℍ[ℝ])).contMDiff.comp hf |>.congr fun y => by
      simp [Quaternion.inner_def]
  · obtain ⟨m₀, hm, h5⟩ := h0
    exact ⟨m₀, hm, fun y => ge_of_tendsto' (h3 y) fun t => h5 _ y⟩
  · obtain ⟨M, hM⟩ := h1
    refine ⟨M, fun y hy => le_of_tendsto_of_tendsto ((h3 y).sub_const 1).abs
      (((hσ.tendsto y).norm.pow 2).const_mul M) ((hU y hy).mono fun t ht => hM _ ht)⟩

variable [MeasurableSpace Y] [BorelSpace Y] {g : ℕ} {u : (y : Y) → TangentSpace (𝓡 3) y}
  {K κ h₀ K₁ ς T : ℝ} {τ : Fin g ≃ Fin g} {p : Fin g → ℂ} {a : Fin g → Bool → ℂ}
  {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {F : Fin g → ℂ → ℝ × Y}
  {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B : Fin g → Set ℝ} {m c : Fin g → ℂ → ℝ}
  {A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ} {π₀ : ℝ × Y → ℂ}
  {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {n n' : Fin g → ℂ → ℂ} {S : Fin g → ℂ → ℂ →L[ℝ] ℂ} {Z : StripSize g} {X : WideCurve Y g}

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The factors of the frame at the edges. -/
private theorem _root_.SeibergWitten.VortexSurface.IsPageFrame.factor_ne_zero {ℓ : ℝ}
    (hG : IsPageFrame τ p ℓ K₁ a G) (i : Fin g) (s : Bool) : a i s ≠ 0 := by
  intro h0
  cases s
  · obtain ⟨b, hb⟩ := (hG.bijective (min ℓ 0)).2 (EuclideanSpace.single i 1)
    have h1 := hG.left (min ℓ 0) (min_le_left _ _) b i
    simp [hb, h0] at h1
  · obtain ⟨b, hb⟩ := (hG.bijective (1 - ℓ)).2 (EuclideanSpace.single i 1)
    have h1 := hG.right (1 - ℓ) le_rfl b i
    simp [hb, h0] at h1

/-- **The end of a curve of strips.** From the time `T` on the strips do not move, and neither does
the unit field near them. Their places at this time are a static curve `X₀`, which is the end `ς` of
the curve. -/
theorem IsStripCurve.exists_isEnd
    (h : IsStripCurve he u Z.K Z.r (4 * Z.ℓ) τ a G Z.p Z.q' F E m c A A' C π₀ L₀ L₀' k' n n' S X)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hZ : X.Z = ∅)
    (hF : AreStrips he X.v K κ h₀ Z.r τ p Z.p Z.q Z.q' F E B m c A A' C)
    (hC : ∀ i z, z.re ∈ Icc 0 1 → C i z = 0) (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hr : Z.r ≤ 1)
    (hℓ : Z.ℓ ≤ 1 / 8) (hc : Z.c ≤ 1) (hK₁ : 1 ≤ K₁) (hG : IsPageFrame τ p (4 * Z.ℓ) K₁ a G)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t b, G s (X.S (s, t) b) = -(I • deriv G s b))
    (hKK : 4 * K₁ ^ 2 * K ^ 6 ≤ Z.K) (hκκ : 3 * κ ≤ Z.κ) (hh : Z.h ≤ h₀)
    -- the fields and the region
    (hσ : ∀ i, IsSteady e (![X.σ, X.P, X.B, fun t y => imQ (X.v t y)] i)) (hμ : IsSteady e X.μ)
    (hς : ς = 1 ∨ ς = -1) {U : Set Y} (hU : IsOpen U) (hUΩ : univ ×ˢ U ⊆ X.Ω)
    (hFU : ∀ i z, z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r) →
      (F i z).2 ∈ U ∧ X.σ (F i z).1 (F i z).2 = 0 ∧ (F i z).1 = Z.c * z.im)
    -- the late times
    (hT : ∀ i, ∀ z : ℂ, z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r) →
      T ≤ ς * z.im → let z₀ : ℂ := ⟨z.re, ς * T⟩
      (F i z).2 = (F i z₀).2 ∧ E i z = E i z₀ ∧ m i z = m i z₀ ∧ c i z = c i z₀ ∧ A i z = A i z₀ ∧
        A' i z = A' i z₀ ∧ C i z = C i z₀ ∧
        ∀ᶠ y in 𝓝 (F i z), ∀ᶠ t in atTop, X.v (ς * t) y.2 = X.v y.1 y.2) :
    ∃ (X₀ : WideCurve Y g) (π₁ : ℝ × Y → ℂ)
      (L₁ L₁' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]) (k₁' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ])
      (n₁ n₁' : Fin g → ℂ → ℂ) (S₁ : Fin g → ℂ → ℂ →L[ℝ] ℂ), let z₀ (z : ℂ) : ℂ := ⟨z.re, ς * T⟩
      X.IsEnd he u Z ς X₀ ∧ X₀.Ω = univ ×ˢ U ∧ X₀.S = X.S ∧
      (∀ i z, z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r) → T ≤ ς * z.im →
        X₀.v 0 (F i z).2 = X.v (F i z).1 (F i z).2) ∧
      AreStrips he X₀.v K κ h₀ Z.r τ p Z.p Z.q Z.q' (fun i z => (Z.c * z.im, (F i (z₀ z)).2))
        (fun i z => E i (z₀ z)) B (fun i z => m i (z₀ z)) (fun i z => c i (z₀ z))
        (fun i z => A i (z₀ z)) (fun i z => A' i (z₀ z)) (fun i z => C i (z₀ z)) ∧
      IsStripCurve he u Z.K Z.r (4 * Z.ℓ) τ a G Z.p Z.q' (fun i z => (Z.c * z.im, (F i (z₀ z)).2))
        (fun i z => E i (z₀ z)) (fun i z => m i (z₀ z)) (fun i z => c i (z₀ z))
        (fun i z => A i (z₀ z)) (fun i z => A' i (z₀ z)) (fun i z => C i (z₀ z)) π₁ L₁ L₁' k₁' n₁
        n₁' S₁ X₀ := by
  have hς' : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  have hςς : ς * ς = 1 := by rcases hς with rfl | rfl <;> simp
  have hr0 := Z.r_pos
  have hc0 := Z.c_pos
  have hℓ0 := Z.ℓ_pos
  have hq (i : Fin g) : Z.q' i false ≤ 0 ∧ 1 ≤ Z.q' i true := by
    obtain ⟨-, h1, h2, h3⟩ := hX.hasBarriers.left i
    obtain ⟨h4, h5, h6, -⟩ := hX.hasBarriers.right i
    exact ⟨by linarith, by linarith⟩
  let z₀ (z : ℂ) : ℂ := ⟨z.re, ς * T⟩
  have hlate (z : ℂ) : T ≤ ς * (z₀ z).im := by
    change T ≤ ς * (ς * T)
    rw [← mul_assoc, hςς, one_mul]
  have hz₀ {z z' : ℂ} (h : z'.re = z.re) : z₀ z' = z₀ z := by simp [z₀, h]
  -- the limits of the fields
  have hx (i : Fin 4) : ∃ x : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x ∧
      HasEnd e x fun t => ![X.σ, X.P, X.B, fun t y => imQ (X.v t y)] i (ς * t) :=
    (hσ i).exists_hasEnd_mul (he := he) hς
  choose x hx using hx
  have hv₀ (y : Y) : ∃ w, imQ w = x 3 y := by
    have h1 : IsClosed (range imQ) :=
      (LinearMap.range (imQCLM : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ])).closed_of_finiteDimensional
    exact h1.mem_of_tendsto ((hx 3).2.tendsto y) (.of_forall fun t => ⟨_, rfl⟩)
  choose v₀ hv₀ using hv₀
  obtain ⟨d₀, foot₀, R₀, hset, htr⟩ := hX.isCurveSetting.exists_static hX.isTransverseSection hς' hx
    hv₀ (U := U) fun y hy => .of_forall fun t => hUΩ ⟨trivial, hy⟩
  obtain ⟨μ₀, hμ₀, hμ1, hμ2, hμ3⟩ := exists_strength (he := he) hμ hς (hx 0).2 (U := U) (Ω := X.Ω)
    (fun y hy => .of_forall fun t => hUΩ ⟨trivial, hy⟩) hX.exists_le_strength
    hX.exists_strength_sub_le
  -- the strips at rest
  have hfield (i : Fin g) (z : ℂ)
      (hz : z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r)) (hzT : T ≤ ς * z.im) :
      ∀ᶠ y in 𝓝 (F i z), v₀ y.2 = X.v y.1 y.2 := by
    filter_upwards [(hT i z hz hzT).2.2.2.2.2.2.2] with y hy
    refine (coe_add_imQ_inj (c := 0) (d := 0) (congrArg _ ?_)).2
    rw [hv₀]
    exact tendsto_nhds_unique ((hx 3).2.tendsto y.2)
      (tendsto_const_nhds.congr' (hy.mono fun t ht => (congrArg imQ ht).symm))
  have hrest := hF.static (s := T) (t := Z.c) (v₀ := v₀) (by linarith) hκ hr0 hc0.ne' hς'
    (fun i z hz hzT => by
      obtain ⟨h1, h2, -, -, h3, h4, h5, -⟩ := hT i z hz hzT
      exact ⟨Prod.ext (hFU i z hz).2.2 h1, h2, h3, h4, h5⟩) hfield
  have hzero (i : Fin g) (z : ℂ)
      (hz : z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r)) :
      x 0 (F i (z₀ z)).2 = 0 := by
    refine tendsto_nhds_unique ((hx 0).2.tendsto _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (Z.c * T)] with t ht
    let z' : ℂ := ⟨z.re, ς * (t / Z.c)⟩
    have h1 : T ≤ ς * z'.im := by
      change T ≤ ς * (ς * (t / Z.c))
      rw [← mul_assoc, hςς, one_mul, le_div_iff₀ hc0, mul_comm]
      exact ht
    obtain ⟨-, h2, h3⟩ := hFU i z' hz
    have h4 : (F i z').2 = (F i (z₀ z')).2 := (hT i z' hz h1).1
    have h5 : (F i z').1 = ς * t := by
      rw [h3]
      change Z.c * (ς * (t / Z.c)) = _
      field_simp
    rw [h5, h4, hz₀ rfl] at h2
    exact h2.symm
  have hKK' : 2 * K ≤ Z.K := by
    have h1 : K ≤ K ^ 6 := le_self_pow₀ hK (by norm_num)
    have h2 : 1 ≤ K₁ ^ 2 := one_le_pow₀ hK₁
    nlinarith
  -- the walls, the pages and the sheets
  obtain ⟨D, W, W', V, V', -, -, hwall, hatlas⟩ := hrest.exists_isStripCurve (a := a) (G := G)
    (S₁ := X.S) (K₁ := Z.K) (fun i z hz => hC i _ hz) hK hκ ⟨hr0, hr⟩ ⟨by positivity, by linarith⟩
    hK₁ hG hS hKK
  obtain ⟨hbar, hwall⟩ := hwall Z.α Z.β fun i =>
    ⟨(hX.hasBarriers.left i).1, (hX.hasBarriers.right i).2.2.2⟩
  obtain ⟨π₁, L₁, L₁', k₁', n₁, n₁', S₁, hA, hπ, -, hcurve⟩ := hatlas hset fun i z hz =>
    ⟨mem_interior.2 ⟨univ ×ˢ U, subset_rfl, isOpen_univ.prod hU, trivial, (hFU i (z₀ z) hz).1⟩,
      hzero i z hz⟩
  obtain ⟨π', L, L', hj⟩ := hA.exists_isJoined
  obtain ⟨A₂, C₂, hL⟩ := hA.exists_isWideLift hset hj (by linarith) ⟨by positivity, by linarith⟩ hr0
    hq isClosed_empty
  rw [mul_div_cancel_left₀ Z.ℓ (by norm_num : (4 : ℝ) ≠ 0)] at hL
  -- the weight
  let Q (i : Fin g) (s : ℝ) : Y := (F i ⟨s, ς * T⟩).2
  have hJ (i : Fin g) {s : ℝ} (hs : s ∈ Icc (Z.q' (τ i) false - Z.r) (Z.q' i true + Z.r)) :
      s ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hQ (i : Fin g) : ContinuousOn (Q i) (Icc (Z.q' (τ i) false - Z.r) (Z.q' i true + Z.r)) := by
    have h1 := (hF.isWalledStrip i).isSurfaceChart.contMDiffOn.continuousOn
    rw [sub_sub_cancel] at h1
    have h2 : Continuous fun s : ℝ => (⟨s, ς * T⟩ : ℂ) := by
      simp only [mk_eq_add_mul_I]
      fun_prop
    exact continuous_snd.comp_continuousOn (h1.comp h2.continuousOn fun s hs => hJ i hs)
  obtain ⟨w, hw, hw1, hw2⟩ := exists_weight (isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (hQ i)) hU (iUnion_subset fun i => image_subset_iff.2
      fun s hs => (hFU i ⟨s, ς * T⟩ (hJ i hs)).1)
  let X₀ : WideCurve Y g :=
    { v := fun _ => v₀, Ω := univ ×ˢ U, σ := fun _ => x 0, P := fun _ => x 1, B := fun _ => x 2,
      d := d₀, foot := fun p => (p.1, foot₀ p.2), R := R₀, μ := fun _ => μ₀, w := fun _ => w,
      Z := ∅, π := π', L := L, L' := L', S := X.S, m := W, c := V, A := A₂, C := C₂ }
  have h₀ := hcurve X₀ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hj
  suffices hX₀ : X₀.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' by
    have hI (i : Fin g) {s : ℝ} (hs : s ∈ stripInterval τ Z.r Z.q' i) :
        s ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r) :=
      hJ i (Ioo_subset_Icc_self hs)
    have hchart {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
        {A A' C : ℂ → ℂ →L[ℝ] ℂ} {i : Fin g} (h : IsSurfaceChart he v K {z | z.re ∈
          Ioo (Z.q' (τ i) false - 2 * Z.r) (1 - (1 - Z.q' i true) + 2 * Z.r)} F E A A' C) :
        IsSurfaceChart he v K {z | z.re ∈ stripInterval τ Z.r Z.q' i} F E A A' C :=
      h.mono (isOpen_Ioo.preimage continuous_re) (fun z hz => by
        rw [sub_sub_cancel]
        exact hI i hz) le_rfl
    have hres : AreRestingStrips he Z.c ς T Z.r τ Z.q' Q (fun i s => E i ⟨s, ς * T⟩) F E A A' C X :=
      { exists_isSurfaceChart := fun i => ⟨K, hchart (hF.isWalledStrip i).isSurfaceChart⟩
        mem_interior := fun i z hz => by
          obtain ⟨h1, h2, h3⟩ := hFU i z (hI i hz)
          exact ⟨⟨mem_interior.2 ⟨univ ×ˢ U, hUΩ, isOpen_univ.prod hU, trivial, h1⟩, h2⟩, h3⟩
        eq_of_le := fun i z hz hzT => by
          obtain ⟨h1, h2, -⟩ := hT i z (hI i hz) hzT
          exact ⟨Prod.ext (hFU i z (hI i hz)).2.2 h1, h2⟩ }
    have hres₀ : AreRestingStrips he Z.c ς T Z.r τ Z.q' Q (fun i s => E i ⟨s, ς * T⟩)
        (fun i z => (Z.c * z.im, (F i (z₀ z)).2)) (fun i z => E i (z₀ z)) (fun i z => A i (z₀ z))
        (fun i z => A' i (z₀ z)) (fun i z => C i (z₀ z)) X₀ :=
      { exists_isSurfaceChart := fun i => ⟨K, hchart (hrest.isWalledStrip i).isSurfaceChart⟩
        mem_interior := fun i z hz => ⟨⟨mem_interior.2 ⟨univ ×ˢ U, subset_rfl, isOpen_univ.prod hU,
          trivial, (hFU i (z₀ z) (hI i hz)).1⟩, hzero i z (hI i hz)⟩, rfl⟩
        eq_of_le := fun i z hz _ => ⟨rfl, rfl⟩ }
    have ha := hG.factor_ne_zero
    have hpage {X : WideCurve Y g}
        (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (i : Fin g) {s : ℝ}
        (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) : X.m i (s, t) = 0 ∧ X.c i (s, t) = 0 := by
      obtain ⟨D, m', c', h1⟩ := hX.exists_isSlowWall
      exact ((h1 i).1.isThinWall t).page hs
    have hSt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) : X.S (s, t) = X.S (s, 0) :=
      ContinuousLinearMap.ext fun b => (hG.bijective s).1 ((hS s hs t b).trans (hS s hs 0 b).symm)
    have hend (f : Y → ℍ[ℝ]) : HasEnd e f fun _ => f :=
      ⟨1, one_pos, fun l => ⟨0, fun t _ y => by simp [pathDerivs_zero]⟩⟩
    have hℓ' : 4 * Z.ℓ ∈ Ioc 0 (1 / 2) := ⟨by positivity, by linarith⟩
    have hwall' {t : ℝ} (ht : T ≤ ς * t) (i : Fin g) (s : ℝ) :
        X.m i (s, t) = W i (s, t) ∧ X.c i (s, t) = V i (s, t) :=
      h.wall_eq h₀ hr0 hq (fun i s hs => ⟨(hpage hX i hs t).1.trans (hpage hX₀ i hs t).1.symm,
        (hpage hX i hs t).2.trans (hpage hX₀ i hs t).2.symm⟩) (fun i s hs => by
          obtain ⟨-, -, h1, h2, -⟩ := hT i ⟨s, t⟩ (hI i hs) ht
          exact ⟨h1, h2⟩) i s
    refine ⟨X₀, π₁, L₁, L₁', k₁', n₁, n₁', S₁,
      { isWide := hX₀
        isStatic := h₀.isStatic hr0 hℓ'.2 hq hc0.ne' (fun _ => rfl) (fun _ => rfl)
          (fun _ _ _ => rfl) hres₀.exists_isSurfaceChart fun i z hz => ⟨rfl, rfl, rfl, rfl⟩
        eq_empty := rfl
        connection_eq := fun _ => rfl
        spinor_eq := fun _ => rfl
        strength_eq := fun _ => rfl
        mem_iff := fun t y => ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨trivial, h.2⟩⟩
        stripTerm_eq := WideCurve.stripTerm_eq (fun i s _ t => h₀.wall_eq h₀ hr0 hq
          (fun i s hs => ⟨(hpage hX₀ i hs t).1.trans (hpage hX₀ i hs 0).1.symm,
            (hpage hX₀ i hs t).2.trans (hpage hX₀ i hs 0).2.symm⟩)
              (fun i s hs => ⟨rfl, rfl⟩) i s) hSt
        hasEnd_field := by
          have h1 : (fun y => imQ (v₀ y)) = x 3 := funext hv₀
          exact h1 ▸ (hx 3).2
        hasEnd_section := (hx 0).2
        hasEnd_connection := (hx 1).2
        hasEnd_spinor := (hx 2).2
        hasEnd_strength := hμ1
        eventually_mem := fun y hy => .of_forall fun t => hUΩ ⟨trivial, hy.2⟩
        exists_liftEnd := ?_
        exists_norm_coefficient_le := fun {ε} hε => ⟨T, fun z hz => ⟨fun _ => ?_, fun j =>
          ⟨fun _ => ?_, fun hz' b => ?_⟩⟩⟩ }, rfl, rfl,
      fun i z hz hzT => (hfield i z hz hzT).self_of_nhds, hrest, h₀⟩
    · have hinj (i : Fin g) : InjOn (Q i) (stripInterval τ Z.r Z.q' i) := fun s hs s' hs' hss =>
        congrArg re (hF.eq_of_eq i i ⟨s, ς * T⟩ ⟨s', ς * T⟩ (hI i hs) (hI i hs') (Prod.ext
          ((hFU i ⟨s, ς * T⟩ (hI i hs)).2.2.trans (hFU i ⟨s', ς * T⟩ (hI i hs')).2.2.symm) hss)).2
      have hv₁ : HasEnd e (x 3) fun _ y => imQ (v₀ y) := by
        simp only [hv₀]
        exact hend _
      obtain ⟨A₃, h1, h2, h3, h4⟩ := h.exists_liftEnd h₀ hX.isCurveSetting hset hres hres₀
        (by linarith) (by linarith) hℓ' hr0 hq ⟨hc0, hc⟩ hς' hG.contDiff.continuous hG.bijective ha
        hinj hZ rfl (hx 0).1 (hx 3).1.continuous (hx 0).2 (hx 3).2 (hend _) hv₁
      refine ⟨A₃, h1, h2, ?_⟩
      rintro _ (rfl | rfl)
      exacts [h3, h4]
    · change ‖X.S _ - X.S _‖ ≤ ε
      rw [sub_self, norm_zero]
      exact hε.le
    · obtain ⟨h1, h2⟩ := hwall' hz j z.re
      change |X.m j _ - W j _| ≤ ε ∧ |X.c j _ - V j _| ≤ ε
      rw [h1, h2, sub_self, sub_self, abs_zero]
      exact ⟨hε.le, hε.le⟩
    · obtain ⟨-, h1, h2, h3⟩ := hX.hasBarriers.left j
      obtain ⟨h4, h5, h6, -⟩ := hX.hasBarriers.right j
      rw [PiLp.sub_apply, h.coefficient_eq h₀ hX.isCurveSetting hset hres hres₀ ha ha hX.isWideLift
        hL hZ rfl hr0 hℓ' hq (fun i hi => ?_)
          ⟨⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩, hz'.2⟩ b, sub_self, norm_zero]
      · positivity
      · obtain ⟨-, -, -, -, h7, h8, -⟩ := hT i z (hI i hi) hz
        exact ⟨h7, h8⟩
  refine
    { isCurveSetting := hset
      isTransverseSection := htr
      isWideLift := hL
      exists_isSlowWall := ⟨D, W', V', fun j => ⟨(hwall j).2.mono hr0
        (by rwa [abs_of_nonneg (by linarith)]) (by rwa [abs_of_nonneg (by linarith)]), (hwall j).1⟩⟩
      hasBarriers := { hbar with
        exists_left := fun j => (hbar.exists_left j).imp fun w h =>
          ⟨h.1, h.2.1, hh.trans h.2.2.1, h.2.2.2⟩
        exists_right := fun j => (hbar.exists_right j).imp fun w h =>
          ⟨h.1, h.2.1, hh.trans h.2.2.1, h.2.2.2⟩ }
      norm_le := hX.norm_le
      strength := hasBoundedDerivs_const he hμ₀
      exists_le_strength := hμ2.imp fun m₀ h => ⟨h.1, fun _ => h.2⟩
      exists_strength_sub_le := hμ3.imp fun M h p hp => h p.2 hp.2
      weight := hasBoundedDerivs_const he hw
      mem_of_weight_pos := fun t y h1 => ⟨trivial, hw2 y h1⟩
      le_weight := fun t y h1 j h2 => (hw1 y ?_).ge }
  -- the points of the strip
  replace h2 : (π' (t, y)).re ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r) := h2.2
  have key {i : Fin g} {z : ℂ} (hz : z.re ∈ stripInterval τ Z.r Z.q' i)
      (h3 : ((Z.c * z.im, (F i (z₀ z)).2) : ℝ × Y) = (t, y)) :
      y ∈ ⋃ i, Q i '' Icc (Z.q' (τ i) false - Z.r) (Z.q' i true + Z.r) :=
    mem_iUnion.2 ⟨i, z.re, Ioo_subset_Icc_self hz, congrArg Prod.snd h3⟩
  obtain h3 | ⟨i, s, z, hz, -, h3⟩ | ⟨h3, h4, -⟩ := hj.cases (t, y)
  · obtain ⟨i, h4⟩ := hπ (t, y) (Ioo_subset_Icc_self h3)
    exact key ⟨by linarith [h3.1, (hq (τ i)).1], by linarith [h3.2, (hq i).2]⟩ h4
  · exact key (edgeInterval_subset_stripInterval hr0 hq (by linarith) (i, s) hz) h3
  · exfalso
    rcases not_and_or.1 h3 with h5 | h5
    · exact h4 j false ⟨h2.1, by linarith⟩
    · exact h4 j true ⟨by linarith, h2.2⟩

end SeibergWitten.HeegaardPlug
