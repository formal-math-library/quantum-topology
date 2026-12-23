/-
Limits of the sections with zeros along a moving surface.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.SeibergWitten.MovingPath.LimitSection
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSection
import Canon.Lemmas.SeibergWitten.VortexSurface.PersistentZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol
import Canon.Lemmas.SeibergWitten.VortexSurface.Vacuum

/-!
# Limits of sections with zeros along moving surfaces

A section with zeros along a surface comes to rest at both ends. If the slices of the surface have a
limit there, it is the set of zeros of the limit of the section, off the tubes about closed orbits.

## Main results

* `SeibergWitten.VortexEnd.IsSurfaceSection.eventually_exists_mem`
* `SeibergWitten.VortexEnd.IsSurfaceSection.exists_isSectionAt_limit`
-/

open Complex Filter Manifold SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

section Slices

variable {Y : Type*} [TopologicalSpace Y] {V Z₁ : Set Y} {Z : Set (ℝ × Y)} {ς : ℝ} {y : Y}

/-- Points of the limit of the slices are limits of points of the surface. -/
private theorem frequently_mem_of_mem [T1Space Y] (hV : IsClosed V)
    (hZ : ∀ O ∈ 𝓝ˢ (diagonal Y), ∀ᶠ t in atTop, ∀ y' ∈ Z₁ \ V, ∃ y, (ς * t, y) ∈ Z ∧ (y, y') ∈ O)
    (hy : y ∈ Z₁) (hyV : y ∉ V) : ∃ᶠ p in atTop ×ˢ 𝓝 y, p.2 ∉ V ∧ (ς * p.1, p.2) ∈ Z := by
  intro hne
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hne
  have hO : {q : Y × Y | q.2 = y → q.1 ∉ V ∧ B q.1} ∈ 𝓝ˢ (diagonal Y) := by
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨x, x'⟩ (rfl : x = x')
    by_cases hxy : x = y
    · subst hxy
      filter_upwards [continuous_fst.continuousAt.eventually
        (Eventually.and (hV.isOpen_compl.mem_nhds hyV) hB)] with q hq _ using hq
    · filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ne.mem_nhds hxy)] with q hq h
        using absurd h hq
  obtain ⟨t, ht, h⟩ := (hA.and (hZ _ hO)).exists
  obtain ⟨z, hz, h1⟩ := h y ⟨hy, hyV⟩
  exact hAB ht (h1 rfl).2 ⟨(h1 rfl).1, hz⟩

/-- Limits of points of the surface with a property `P` are in the limit of the slices. -/
private theorem mem_of_frequently_mem [RegularSpace Y] (hZ₁ : IsClosed Z₁) {P : Y → Prop}
    (hZ : ∀ O ∈ 𝓝ˢ (diagonal Y), ∀ᶠ t in atTop, ∀ y, P y → (ς * t, y) ∈ Z →
      ∃ y' ∈ Z₁, (y, y') ∈ O)
    (hy : ∃ᶠ p in atTop ×ˢ 𝓝 y, P p.2 ∧ (ς * p.1, p.2) ∈ Z) : y ∈ Z₁ := by
  by_contra hyZ
  obtain ⟨K, hK, hKc, hKZ⟩ := exists_mem_nhds_isClosed_subset (hZ₁.isOpen_compl.mem_nhds hyZ)
  have hO : {q : Y × Y | q.1 ∈ K → q.2 ∉ Z₁} ∈ 𝓝ˢ (diagonal Y) := by
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨x, x'⟩ (rfl : x = x')
    by_cases hx : x ∈ K
    · filter_upwards [continuous_snd.continuousAt.eventually (hZ₁.isOpen_compl.mem_nhds (hKZ hx))]
        with q hq _ using hq
    · filter_upwards [continuous_fst.continuousAt.eventually (hKc.isOpen_compl.mem_nhds hx)]
        with q hq h using absurd h hq
  obtain ⟨p, ⟨hpP, hp⟩, hpK, h⟩ := (hy.and_eventually ((tendsto_snd.eventually hK).and
    (tendsto_fst.eventually (hZ _ hO)))).exists
  obtain ⟨z, hz, h1⟩ := h p.2 hpP hp
  exact h1 hpK hz

end Slices

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e} {n : ι → ℕ}
  {ν : ι → ℝ} {ς : ℝ} {σ : ℝ → Y → ℍ[ℝ]} {s : Y → ℍ[ℝ]}

/-- The limits in the tubes. -/
private theorem IsSheetedEnd.exists_limit_eq {b : (i : ι) → Fin (n i) → ℂ → ℂ}
    (h : IsSheetedEnd T ν ς b σ) (hs : ∀ y, Tendsto (fun t => σ (ς * t) y) atTop (𝓝 (s y)))
    (i : ι) : ∃ d : ℤ, ∀ p, ‖p.2‖ < (T i).radius / 2 → s (T i p) =
      orbitSpinor (exp (2 * Real.pi * I * d * p.1 / (T i).period) * p.2 ^ n i) := by
  obtain ⟨c, d, S, h⟩ := h
  obtain ⟨h1, -, h2⟩ := h i
  refine ⟨d i, fun p hp => tendsto_nhds_unique (hs _) (Tendsto.congr'
    ((eventually_gt_atTop S).mono fun t ht => (h2 t p ht hp).symm)
      ((contDiff_orbitSpinor.continuous.tendsto _).comp (Tendsto.const_mul _ ?_)))⟩
  have h3 (j : Fin (n i)) : Tendsto (fun t => c i j (t, p.1)) atTop (𝓝 0) := by
    obtain ⟨δ, hδ, h⟩ := h1 j
    exact (h.tendsto hδ).comp (tendsto_comap_iff.2 tendsto_id)
  simpa [endPolynomial] using! (tendsto_const_nhds (x := p.2 ^ n i)).add ((tendsto_finsetSum
    Finset.univ fun j _ => (h3 j).mul_const (p.2 ^ (j : ℕ))).const_smul ((T i).cutoff (2 * p.2)))

/-- The zeros in the tubes are the cores. -/
private theorem eq_zero_iff_of_tubes
    (hTT : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {f : ι → ℝ × ℂ → ℂ} (hf : ∀ i p, f i p ≠ 0)
    (hs : ∀ i p, ‖p.2‖ < (T i).radius / 2 → s (T i p) = orbitSpinor (f i p * p.2 ^ n i))
    (hs0 : ∀ i p, (T i).radius / 2 ≤ ‖p.2‖ → ‖p.2‖ < (T i).radius → s (T i p) ≠ 0) (i : ι)
    {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) :
    s (T i p) = 0 ↔ ∃ j t, n j ≠ 0 ∧ T i p = T j (t, 0) := by
  have h0 (j : ι) (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ < (T j).radius := by
    simpa using (T j).radius_pos
  have h1 : (∃ j t, n j ≠ 0 ∧ T i p = T j (t, 0)) ↔ p.2 = 0 ∧ n i ≠ 0 := by
    refine ⟨fun ⟨j, t, hj, h⟩ => ?_, fun h => ⟨i, p.1, h.2, by rw [← h.1]⟩⟩
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hTT hij) ⟨p, hp, rfl⟩ (h ▸ ⟨(t, 0), h0 j t, rfl⟩)
    exact ⟨(((T i).eq_iff _ _ hp (h0 i t)).1 h).1, hj⟩
  rw [h1]
  by_cases h2 : ‖p.2‖ < (T i).radius / 2
  · rw [hs i p h2, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero, mul_eq_zero, pow_eq_zero_iff']
    exact or_iff_right (hf i p)
  · refine iff_of_false (hs0 i p (not_lt.1 h2) hp) fun h => h2 ?_
    rw [h.1, norm_zero]
    exact half_pos (T i).radius_pos

variable [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {k m m' : ι → ℕ} {V : Set Y} {Z : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {v : ℝ → Y → Fin 3 → ℝ}
  {v₁ : Y → Fin 3 → ℝ} {y : Y}

namespace IsSurfaceSection

/-- Near zeros of the limit off the tubes there are points of the surface at all large times. -/
theorem eventually_exists_mem [Finite ι]
    (h : IsSurfaceSection he u v T k m m' ν V Z a a' σ) (hς : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) = ς)
    (hs : ∀ y, Tendsto (fun t => σ (ς * t) y) atTop (𝓝 (s y))) (hV : IsClosed V) (hy : y ∉ V)
    (hyT : ∀ i, y ∉ (T i).image (T i).radius) (h0 : s y = 0) {O : Set Y} (hO : O ∈ 𝓝 y) :
    ∀ᶠ t in atTop, ∃ z ∈ O,
      (z ∉ V ∧ ∀ i, z ∉ (T i).image ((T i).radius / 2)) ∧ (ς * t, z) ∈ Z := by
  obtain ⟨ς, rfl⟩ := hς
  obtain ⟨c, hc, hle⟩ := h.exists_le
  have hOT : ∀ᶠ z in 𝓝 y, z ∉ V ∧ ∀ i, z ∉ (T i).image ((T i).radius / 2) := by
    refine Eventually.and (hV.isOpen_compl.mem_nhds hy) (eventually_all.2 fun i => ?_)
    have h1 := half_lt_self (T i).radius_pos
    filter_upwards [((T i).isClosed_image_le h1).isOpen_compl.mem_nhds
      fun ⟨p, hp, h2⟩ => hyT i ⟨p, h1.trans_le' hp, h2⟩] with z hz ⟨p, hp, h2⟩
    exact hz ⟨p, (le_of_lt hp : ‖p.2‖ ≤ (T i).radius / 2), h2⟩
  have hD : ∀ᶠ p in atTop ×ˢ 𝓝 y, ‖pathDeriv e σ (ς * p.1) p.2 (unit 0)‖ < c / 2 := by
    have h1 := (h.isSteady.tendsto_pathDeriv (he := he) (.of_forall hs)
      (tendsto_const_nhds (x := unit 0) (f := atTop ×ˢ 𝓝 y))).norm
    rw [pathDeriv_unit_zero, deriv_const, norm_zero] at h1
    exact h1.eventually_lt_const (half_pos hc)
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hD
  have h1 := eventually_exists_eq_zero (he := he) (f := fun t => σ (ς * t)) (fun t =>
    h.isSteady.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      (h0 ▸ hs y) (hB.and (hOT.and hO)) (half_pos hc)
        (hA.mono fun t ht z ⟨hzB, ⟨hz, hzT⟩, _⟩ h2 => ?_)
  · filter_upwards [h1] with t ⟨z, ⟨_, ⟨hz, hzT⟩, hzO⟩, h2⟩
    refine ⟨z, hzO, ⟨hz, hzT⟩, ((h.isMovingSectionAt (ς * t, z)
      hz).eventually_eq_zero_iff.self_of_nhds.1 h2).resolve_right ?_⟩
    rintro ⟨i, r, -, rfl⟩
    exact hzT i ⟨(r, 0), by simpa using (T i).radius_pos, rfl⟩
  · have h3 := hle (ς * t) z (fun i ⟨p, hp, h4⟩ => hzT i ⟨p, hp.trans (div_lt_div_of_pos_left
      (T i).radius_pos two_pos (by norm_num)), h4⟩) (h2.trans (half_lt_self hc)) _ (h.imQ_mul _ _)
    have h4 : ‖normalVector e σ (ς * t) z (σ (ς * t) z)‖ ≤
        ‖pathDeriv e σ (ς * t) z (unit 0)‖ * ‖σ (ς * t) z‖ +
          ∑ j, |⟪frameDeriv e j (σ (ς * t)) z, σ (ς * t) z⟫| := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_smul, norm_unit, mul_one, Real.norm_eq_abs, Fin.sum_univ_succ (n := 3),
        pathDeriv_unit_succ]
      gcongr
      exact abs_real_inner_le_norm _ _
    nlinarith [hAB ht hzB, norm_nonneg (σ (ς * t) z)]

/-- The zeros of the limit off the tubes are limits of points of the surface. -/
private theorem frequently_mem [Finite ι]
    (h : IsSurfaceSection he u v T k m m' ν V Z a a' σ) (hς : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) = ς)
    (hs : ∀ y, Tendsto (fun t => σ (ς * t) y) atTop (𝓝 (s y))) (hV : IsClosed V) (hy : y ∉ V)
    (hyT : ∀ i, y ∉ (T i).image (T i).radius) (h0 : s y = 0) : ∃ᶠ p in atTop ×ˢ 𝓝 y,
      (p.2 ∉ V ∧ ∀ i, p.2 ∉ (T i).image ((T i).radius / 2)) ∧ (ς * p.1, p.2) ∈ Z := by
  intro hne
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hne
  obtain ⟨t, ht, z, hz, h1⟩ := (hA.and (h.eventually_exists_mem hς hs hV hy hyT h0 hB)).exists
  exact hAB ht hz h1

/-- The limits of points of the surface are zeros of the limit, where its derivative is complex
linear. -/
private theorem defect_limit_eq_zero (h : IsSurfaceSection he u v T k m m' ν V Z a a' σ)
    (hς : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) = ς) (hs : TendstoUniformly (fun t => σ (ς * t)) s atTop)
    (hs' : Continuous s)
    (hv : TendstoUniformly (fun t y => imQ (v (ς * t) y)) (fun y => imQ (v₁ y)) atTop)
    (hv' : Continuous fun y => imQ (v₁ y))
    (hy : ∃ᶠ p in atTop ×ˢ 𝓝 y, p.2 ∉ V ∧ (ς * p.1, p.2) ∈ Z) :
    s y = 0 ∧ ∀ q, defect e v₁ (fun _ => s) 0 y q = 0 := by
  obtain ⟨ς, rfl⟩ := hς
  have hu {τ : ℝ → Y → ℍ[ℝ]} {x : Y → ℍ[ℝ]} (hτ : TendstoUniformly τ x atTop)
      (hx : Continuous x) : Tendsto (fun p : ℝ × Y => τ p.1 p.2) (atTop ×ˢ 𝓝 y) (𝓝 (x y)) :=
    TendstoUniformly.tendsto_comp (F := fun p : ℝ × Y => τ p.1)
      (fun u hu => tendsto_fst.eventually (hτ u hu)) hx.continuousAt tendsto_snd
  have h1 := hu hv hv'
  have h2 {a : ℝ × Y → ℍ[ℝ]} {b : ℍ[ℝ]} (ha : Tendsto a (atTop ×ˢ 𝓝 y) (𝓝 b)) :=
    h.isSteady.tendsto_pathDeriv (he := he) (.of_forall fun z => hs.tendsto_at z) ha
  refine ⟨isClosed_singleton.mem_of_frequently_of_tendsto (hy.mono fun p hp => ?_) (hu hs hs'),
    fun q => isClosed_singleton.mem_of_frequently_of_tendsto (hy.mono fun p hp => ?_)
      ((h2 (h1.mul_const q)).add (h1.mul (h2 tendsto_const_nhds)))⟩
  · exact (h.isMovingSectionAt ((ς : ℤ) * p.1, p.2) hp.1).eventually_eq_zero_iff.self_of_nhds.2
      (.inl hp.2)
  · exact (h.isMovingSectionAt ((ς : ℤ) * p.1, p.2) hp.1).eventually_defect.self_of_nhds hp.2 q

/-- The zeros of the limit off the tubes are transverse. -/
private theorem exists_pathDeriv_limit_ne_zero
    (h : IsSurfaceSection he u v T k m m' ν V Z a a' σ) (hς : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) = ς)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hs : ∀ y, Tendsto (fun t => σ (ς * t) y) atTop (𝓝 (s y)))
    (hv : Tendsto (fun t => imQ (v (ς * t) y)) atTop (𝓝 (imQ (v₁ y))))
    (hyT : ∀ i, y ∉ (T i).image ((T i).radius / 3)) (h0 : s y = 0) :
    ∃ q, pathDeriv e (fun _ => s) 0 y q ≠ 0 := by
  obtain ⟨ς, rfl⟩ := hς
  obtain ⟨c, hc, hle⟩ := h.exists_le
  obtain ⟨q, hq⟩ := VortexSurface.exists_alphaPart_ne_zero (v₁ y) (direction he u y)
  by_contra! H
  have h1 : Tendsto (fun t => alphaPart (v ((ς : ℤ) * t) y) (direction he u y) q) atTop
      (𝓝 (alphaPart (v₁ y) (direction he u y) q)) :=
    (tendsto_const_nhds.sub ((hv.mul_const q).mul_const _)).const_smul _
  have h2 : Tendsto (fun t => normalVector e σ ((ς : ℤ) * t) y
      (alphaPart (v ((ς : ℤ) * t) y) (direction he u y) q)) atTop (𝓝 0) := by
    have h3 := tendsto_finsetSum Finset.univ fun k _ => (((h.isSteady.tendsto_pathDeriv (he := he)
      (.of_forall hs) (tendsto_const_nhds (x := unit k))).comp (tendsto_id.prodMk
        (tendsto_const_nhds (x := y)))).inner (𝕜 := ℝ) h1).smul_const (unit k)
    simp only [H, inner_zero_left, zero_smul, Finset.sum_const_zero] at h3
    exact h3
  have h3 : ∀ᶠ t in atTop, ‖σ ((ς : ℤ) * t) y‖ < c := by
    have h4 := (hs y).norm
    rw [h0, norm_zero] at h4
    exact h4.eventually_lt_const hc
  have h4 := le_of_tendsto_of_tendsto (h1.norm.const_mul c) h2.norm (h3.mono fun t ht =>
    hle _ y hyT ht _ (imQ_mul_alphaPart (h.dotProduct_self _ _) (hn1 y)))
  rw [norm_zero] at h4
  exact (mul_pos hc (norm_pos_iff.2 hq)).not_ge h4

/-- **The limits of the section of a surface** are sections of the limits of the bundle. Their zeros
are the limit of the slices of the surface, and the cores of the tubes. -/
theorem exists_isSectionAt_limit [Finite ι] (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h : IsSurfaceSection he u v T k m m' ν V Z a a' σ)
    (hTT : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hV : IsClosed V) (hς : ς = 1 ∧ n = m' ∨ ς = -1 ∧ n = m)
    (hv₁ : ∀ y, Tendsto (fun t => v (ς * t) y) atTop (𝓝 (v₁ y))) {Z₁ : Set Y} (hZ₁ : IsClosed Z₁)
    (hZ₁T : ∀ i, Disjoint Z₁ ((T i).image (T i).radius))
    (hZ : ∀ O ∈ 𝓝ˢ (diagonal Y), ∀ᶠ t in atTop, (∀ y ∉ V,
      (∀ i, y ∉ (T i).image ((T i).radius / 2)) → (ς * t, y) ∈ Z → ∃ y' ∈ Z₁, (y, y') ∈ O) ∧
        ∀ y' ∈ Z₁ \ V, ∃ y, (ς * t, y) ∈ Z ∧ (y, y') ∈ O) :
    ∃ s : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s ∧
      TendstoUniformly (fun t y => σ (ς * t) y) s atTop ∧
      (∀ y, imQ (v₁ y) * s y = s y * imQ (direction he u y)) ∧
      (∀ i, ∃ d : ℤ, ∀ p, ‖p.2‖ < (T i).radius / 2 → s (T i p) =
        orbitSpinor (exp (2 * Real.pi * I * d * p.1 / (T i).period) * p.2 ^ n i)) ∧
      ∀ y ∉ V, IsSectionAt he u v₁ T n (univ ×ˢ Z₁) (fun _ => s) (0, y) := by
  have hς1 : ς = 1 ∨ ς = -1 := hς.imp And.left And.left
  have hς' : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) = ς := by
    rcases hς1 with rfl | rfl
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  obtain ⟨b, hb⟩ : ∃ b : (i : ι) → Fin (n i) → ℂ → ℂ, IsSheetedEnd T ν ς b σ := by
    rcases hς with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨a', h.isSheetedEnd_right⟩, ⟨a, h.isSheetedEnd_left⟩]
  -- the limits of the section and of the bundle
  obtain ⟨s, hs', hs⟩ := h.isSteady.exists_hasEnd_mul (he := he) hς1
  have hv (y : Y) := (imQCLM.continuous.tendsto _).comp (hv₁ y)
  obtain ⟨hv', hvu⟩ : Continuous (fun y => imQ (v₁ y)) ∧
      TendstoUniformly (fun t y => imQ (v (ς * t) y)) (fun y => imQ (v₁ y)) atTop := by
    obtain ⟨w, hw', hw⟩ := (h.isSteady_field.clm he imQCLM).exists_hasEnd_mul (he := he) hς1
    obtain rfl : w = fun y => imQ (v₁ y) :=
      funext fun y => tendsto_nhds_unique (hw.tendsto y) (hv y)
    exact ⟨hw'.continuous, hw.tendstoUniformly⟩
  have hline (y : Y) : imQ (v₁ y) * s y = s y * imQ (direction he u y) :=
    tendsto_nhds_unique ((hv y).mul (hs.tendsto y))
      (((hs.tendsto y).mul_const _).congr fun t => (h.imQ_mul _ _).symm)
  choose d hd using hb.exists_limit_eq hs.tendsto
  -- the zeros
  have hZs {z : Y} (hz : z ∈ Z₁) (hzV : z ∉ V) :=
    h.defect_limit_eq_zero hς' hs.tendstoUniformly hs'.continuous hvu hv' (frequently_mem_of_mem hV
      (fun O hO => (hZ O hO).mono fun t ht => ht.2) hz hzV)
  have h0 {z : Y} (hz : z ∉ V) : s z = 0 ↔ z ∈ Z₁ ∨ ∃ i t, n i ≠ 0 ∧ z = T i (t, 0) := by
    by_cases hzT : ∀ i, z ∉ (T i).image (T i).radius
    · refine ⟨fun h1 => .inl (mem_of_frequently_mem hZ₁ (P := fun z => z ∉ V ∧
        ∀ i, z ∉ (T i).image ((T i).radius / 2)) (fun O hO => (hZ O hO).mono fun t ht z hz =>
          ht.1 z hz.1 hz.2) (h.frequently_mem hς' hs.tendsto hV hz hzT h1)), ?_⟩
      rintro (h1 | ⟨i, t, -, rfl⟩)
      · exact (hZs h1 hz).1
      · exact absurd ⟨(t, 0), by simpa using (T i).radius_pos, rfl⟩ (hzT i)
    · push Not at hzT
      obtain ⟨i, p, hp, rfl⟩ := hzT
      rw [or_iff_right fun h1 => disjoint_left.1 (hZ₁T i) h1 ⟨p, hp, rfl⟩]
      refine eq_zero_iff_of_tubes hTT (fun i p => exp_ne_zero _) (fun i p => hd i p)
        (fun i p h1 h2 h3 => ?_) i hp
      obtain ⟨c, S, hc, h4⟩ := h.exists_le_norm i _ h2
      refine hc.not_ge (ge_of_tendsto (by simpa [h3] using (hs.tendsto (T i p)).norm)
        ((eventually_gt_atTop S).mono fun t ht => h4 (ς * t) p (ht.trans_le ?_) h1 le_rfl))
      rcases hς1 with rfl | rfl <;> simpa using le_abs_self t
  refine ⟨s, hs', hs.tendstoUniformly, hline, fun i => ⟨d i, hd i⟩, fun y hy => ?_⟩
  have hyV : ∀ᶠ q : ℝ × Y in 𝓝 (0, y), q.2 ∉ V :=
    (continuous_snd.tendsto (0, y)).eventually (hV.isOpen_compl.mem_nhds hy)
  exact {
    eventually_contMDiffAt := .of_forall fun p => (hs'.comp contMDiff_snd) p
    eventually_imQ_mul := .of_forall fun q => hline q.2
    eventually_eq_zero_iff := hyV.mono fun q hq => by simpa using h0 hq
    eventually_defect := hyV.mono fun q hq hqZ k => by
      simpa [defect, pathDeriv] using (hZs hqZ.2 hq).2 k
    exists_ne_zero := fun hyZ => h.exists_pathDeriv_limit_ne_zero hς' hn1 hs.tendsto (hv y)
      (fun i ⟨p, hp, hpy⟩ => disjoint_left.1 (hZ₁T i) hyZ.2 ⟨p, hp.trans (div_lt_self
        (T i).radius_pos (by norm_num)), hpy⟩) (hZs hyZ.2 hy).1
    exists_eq := fun i t hi hyt => ⟨fun q => exp (2 * Real.pi * I * d i * q.2.1 / (T i).period),
      exp_ne_zero _, by
        have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ =>
            exp (2 * Real.pi * I * d i * q.2.1 / (T i).period) :=
          ((contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd.fst)).div_const _).cexp
        filter_upwards [(isOpen_lt (f := fun q : ℝ × ℝ × ℂ => ‖q.2.2‖) (by fun_prop)
          continuous_const).mem_nhds (show ‖(0 : ℂ)‖ < (T i).radius / 2 by
            simpa using (T i).radius_pos)] with q hq
        exact ⟨h1.contDiffAt, hd i q.2 hq⟩⟩ }

end IsSurfaceSection

end SeibergWitten.VortexEnd
