/-
Sections that do not move are sections of surfaces.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSection
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseZeros

/-!
# Sections that do not move

A section of a line bundle on a three-manifold is also a section over the product with the line,
whose zeros do not move.

## Main results

* `SeibergWitten.VortexSurface.isSectionAt_const`: the conditions at one time hold at all times.
* `SeibergWitten.VortexEnd.isSurfaceSection_of_le`,
  `SeibergWitten.VortexEnd.isSurfaceSection_const`: the section of a surface that does not move.
-/

open Complex Filter Manifold Set SeibergWitten.VortexLine Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k : ι → ℕ} {Z : Set Y} {s : Y → ℍ[ℝ]}

/-- **Sections that do not move** satisfy the same conditions at all times. -/
theorem isSectionAt_const {t : ℝ} {y : Y}
    (h : IsSectionAt he u v T k (univ ×ˢ Z) (fun _ => s) (t, y)) (t' : ℝ) :
    IsSectionAt he u v T k (univ ×ˢ Z) (fun _ => s) (t', y) := by
  have h0 : Tendsto (fun q : ℝ × Y => (t, q.2)) (𝓝 (t', y)) (𝓝 (t, y)) :=
    (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
  have hp (t₁ : ℝ) : pathDeriv e (fun _ => s) t₁ = pathDeriv e (fun _ => s) t := by
    funext y h
    simp [pathDeriv]
  refine ⟨?_, h0.eventually h.eventually_imQ_mul, h0.eventually h.eventually_eq_zero_iff, ?_, ?_,
    fun i r hi hr => ?_⟩
  · filter_upwards [h0.eventually h.eventually_contMDiffAt] with q hq
    exact hq.comp (f := fun q : ℝ × Y => (t, q.2)) q (contMDiffAt_const.prodMk contMDiffAt_snd)
  · filter_upwards [h0.eventually h.eventually_defect] with q hq hqZ a
    rw [defect, hp]
    exact hq hqZ a
  · rw [hp]
    exact h.exists_ne_zero
  · obtain ⟨f, h1, h2⟩ := h.exists_eq i r hi hr
    have h3 : Tendsto (fun q : ℝ × ℝ × ℂ => (t, q.2)) (𝓝 (t', r, 0)) (𝓝 (t, r, 0)) :=
      (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
    refine ⟨fun q => f (t, q.2), h1, ?_⟩
    filter_upwards [h3.eventually h2] with q hq
    exact ⟨hq.1.comp q (contDiffAt_const.prodMk contDiffAt_snd), hq.2⟩

end SeibergWitten.VortexSurface

namespace SeibergWitten.VortexEnd

open VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Powers of the coordinate in the tubes are ends of surfaces that do not move. -/
theorem isSheetedEnd_const {ι : Type*} {T : ι → LinearTube e} {k : ι → ℕ} {ν : ι → ℝ}
    {s : Y → ℍ[ℝ]} (hT : ∀ i, ∃ d : ℤ, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 → s (T i p) =
      orbitSpinor (exp (2 * Real.pi * I * d * p.1 / (T i).period) * p.2 ^ k i)) (ς : ℝ) :
    IsSheetedEnd T ν ς (m := k) (fun _ _ _ => 0) fun _ => s := by
  choose d hd using hT
  refine ⟨fun _ _ _ => 0, d, 0, fun i => ⟨fun j => ⟨1, one_pos, ⟨0, contDiffOn_const⟩, fun n => ?_⟩,
    fun _ => ⟨⟨fun _ => differentiableOn_const 0, ⟨1, by simp⟩, fun _ => tendsto_const_nhds, 1,
      one_pos, by simp⟩, fun s t z _ => ?_⟩, fun s p _ hp => ?_⟩⟩
  · rw [iteratedFDeriv_fun_zero]
    exact Asymptotics.isBigO_zero _ _
  · simp only [sheetPolynomial, mul_zero, map_zero, sub_zero, zero_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.sum_const_zero, add_zero, Polynomial.eval_pow,
      Polynomial.eval_X, mul_pow, ← exp_nat_mul]
    congr 2
    ring
  · exact (hd i p hp).trans (by simp [endPolynomial])

variable [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **A static section** is the section of a surface that does not move, if in the inner half of
each tube it is a power of the coordinate, and it has no zeros in the outer half. -/
theorem isSurfaceSection_of_le {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k : ι → ℕ}
    {ν : ι → ℝ} {V Z : Set Y} {v : Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {s : Y → ℍ[ℝ]}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hsv : ∀ y, imQ (v y) * s y = s y * imQ (direction he u y))
    (hS : ∀ y ∉ V, IsSectionAt he u v T k (univ ×ˢ Z) (fun _ => s) (0, y))
    (h0 : ∀ y ∈ V, s y = 0 → ∀ w : ℍ[ℝ], imQ (v y) * w = w * imQ (direction he u y) →
      normalVector e (fun _ => s) 0 y w = 0 → w = 0)
    (hZ : ∀ y ∈ Z, ∀ i t, k i ≠ 0 → y ≠ T i (t, 0))
    (hT : ∀ i, ∃ d : ℤ, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 → s (T i p) =
      orbitSpinor (exp (2 * Real.pi * I * d * p.1 / (T i).period) * p.2 ^ k i))
    (hT' : ∀ i, ∀ r < (T i).radius, ∃ c > 0, ∀ p : ℝ × ℂ, (T i).radius / 2 ≤ ‖p.2‖ → ‖p.2‖ ≤ r →
      c ≤ ‖s (T i p)‖)
    (hν : ∀ i, 1 < k i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0) :
    IsSurfaceSection he u (fun _ => v) T k k k ν V (univ ×ˢ Z) (fun _ _ _ => 0) (fun _ _ _ => 0)
      fun _ => s := by
  have hr (i : ι) := (T i).radius_pos
  have h1 : IsCompact (({0} : Set ℝ) ×ˢ {y | ∀ i, y ∉ (T i).image ((T i).radius / 3)}) := by
    refine isCompact_singleton.prod (IsClosed.isCompact ?_)
    have h1 : IsOpen (⋃ i, (T i).image ((T i).radius / 3)) :=
      isOpen_iUnion fun i => (T i).isOpen_image he (by linarith [hr i])
    convert h1.isClosed_compl using 1
    ext y
    simp
  obtain ⟨c, hc, h2⟩ := exists_le_norm_normalVector (he := he) (v := fun _ => v) (σ := fun _ => s)
    hn.continuous (hv.continuous.comp continuous_snd) (hs.comp contMDiff_snd) h1
    fun ⟨t, y⟩ ⟨ht, hy⟩ hy0 => by
      obtain rfl : t = 0 := ht
      by_cases hV : y ∈ V
      · exact h0 y hV hy0
      · refine (hS y hV).isTransverseAt hn (hv.comp contMDiff_snd) (fun _ => hv1)
          (((hS y hV).eventually_eq_zero_iff.self_of_nhds.1 hy0).resolve_right ?_)
        rintro ⟨i, t, -, rfl⟩
        exact hy i ⟨(t, 0), by simpa using hr i, rfl⟩
  refine ⟨.const he hv, fun _ => hv1, .const he hs, fun _ => hsv, fun p hp =>
    isSectionAt_const (hS p.2 hp) p.1, ⟨c, hc, fun t y hy hyc w hw => ?_⟩, fun i hi =>
    hν i (or_self_iff.1 hi), fun p hp i t hi => hZ p.2 hp.2 i t hi, isSheetedEnd_const hT _,
    isSheetedEnd_const hT _, fun i r hr' => ?_⟩
  · simpa [normalVector, pathDeriv] using h2 (0, y) ⟨rfl, hy⟩ hyc w hw
  · obtain ⟨c, hc, h3⟩ := hT' i r hr'
    exact ⟨c, 0, hc, fun _ p _ hp hp' => h3 p hp hp'⟩

/-- A static section that is a power of the coordinate in each tube. -/
theorem isSurfaceSection_const {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k : ι → ℕ}
    {ν : ι → ℝ} {V Z : Set Y} {v : Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {s : Y → ℍ[ℝ]}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hsv : ∀ y, imQ (v y) * s y = s y * imQ (direction he u y))
    (hS : ∀ y ∉ V, IsSectionAt he u v T k (univ ×ˢ Z) (fun _ => s) (0, y))
    (h0 : ∀ y ∈ V, s y = 0 → ∀ w : ℍ[ℝ], imQ (v y) * w = w * imQ (direction he u y) →
      normalVector e (fun _ => s) 0 y w = 0 → w = 0)
    (hZ : ∀ y ∈ Z, ∀ i t, k i ≠ 0 → y ≠ T i (t, 0))
    (hT : ∀ i, ∃ d : ℤ, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → s (T i p) =
      orbitSpinor (exp (2 * Real.pi * I * d * p.1 / (T i).period) * p.2 ^ k i))
    (hν : ∀ i, 1 < k i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0) :
    IsSurfaceSection he u (fun _ => v) T k k k ν V (univ ×ˢ Z) (fun _ _ _ => 0) (fun _ _ _ => 0)
      fun _ => s := by
  have hr (i : ι) := (T i).radius_pos
  refine isSurfaceSection_of_le hn hv hv1 hs hsv hS h0 hZ (fun i => (hT i).imp fun d hd p hp =>
    hd p (hp.trans (half_lt_self (hr i)))) (fun i r hr' => ⟨((T i).radius / 2) ^ k i,
      pow_pos (half_pos (hr i)) _, fun p hp hp' => ?_⟩) hν
  obtain ⟨d, hd⟩ := hT i
  have h3 : (2 * Real.pi * I * d * p.1 / (T i).period : ℂ) =
      (2 * Real.pi * d * p.1 / (T i).period : ℝ) * I := by
    push_cast
    ring
  rw [hd p (hp'.trans_lt hr'), norm_orbitSpinor, norm_mul, norm_pow, h3, norm_exp_ofReal_mul_I,
    one_mul]
  exact pow_le_pow_left₀ (half_pos (hr i)).le hp _

end SeibergWitten.VortexEnd
