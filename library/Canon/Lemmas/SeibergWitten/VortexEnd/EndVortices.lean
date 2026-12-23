/-
The vortices at the ends of approximate solutions near currents.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.EndLength
import Canon.Lemmas.SeibergWitten.VortexLine.Vortices
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionNormalForm

/-!
# The vortices at the ends

At the ends of the product an approximate solution near a current has vortices along the closed
orbits there, with the multiplicities of the current as degrees.

## Main result

* `SeibergWitten.VortexEnd.exists_hasVortices_of_isStart`
-/

open Complex Filter Manifold MonopoleFloer SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set SmoothEulerStructure Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k m : ι → ℕ} {Z Ω : Set (ℝ × Y)} {ε ς κ : ℝ} {σ σ' P B : ℝ → Y → ℍ[ℝ]} {f : ℂ → ℝ}
  (hσ' : IsNormalSection he u (fun _ => v) Ω σ' P B)
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hσ' hn1 hv1 in
/-- The part `α` of a spinor near the explicit field. -/
private theorem norm_alphaPart_sub_profile_le {ρ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) {t : ℝ} {y : Y}
    {q : ℍ[ℝ]} (hq : ‖q - vortexSpinor κ f ρ σ' B t y‖ ≤ 1) :
    ‖(√(2 * κ * ρ ^ 2))⁻¹ • alphaPart (v y) (direction he u y) q -
      (ρ * Real.exp (f (ρ * ‖σ' t y‖ : ℝ))) • σ' t y‖ ≤ (√(2 * κ * ρ ^ 2))⁻¹ := by
  set N := √(2 * κ * ρ ^ 2) with hN
  have hN' : N = √(2 * κ) * ρ := by rw [hN, Real.sqrt_mul (by positivity), Real.sqrt_sq hρ.le]
  have hN0 : 0 < N := Real.sqrt_pos.2 (by positivity)
  set b := √(κ / 2) * (1 - (ρ * ‖σ' t y‖ * Real.exp (f (ρ * ‖σ' t y‖ : ℝ))) ^ 2) *
    Real.exp (-f (ρ * ‖σ' t y‖ : ℝ)) with hb
  have h1 : alphaPart (v y) (direction he u y) (q - b • B t y) =
      alphaPart (v y) (direction he u y) q := by
    have h2 : imQ (v y) * B t y * imQ (direction he u y) = B t y := by
      rw [hσ'.imQ_mul_spinor, neg_mul, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg,
        mul_one, neg_neg]
    rw [alphaPart, alphaPart, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h2]
    module
  have h2 := norm_alphaPart_sub_le (hv1 y) (hn1 y) (φ := q - b • B t y)
    (ψ := N • (ρ * Real.exp (f (ρ * ‖σ' t y‖ : ℝ))) • σ' t y)
    (by simp only [mul_smul_comm, smul_mul_assoc, hσ'.imQ_mul])
  have h3 : q - b • B t y - N • (ρ * Real.exp (f (ρ * ‖σ' t y‖ : ℝ))) • σ' t y =
      q - vortexSpinor κ f ρ σ' B t y := by
    rw [vortexSpinor, ← hb, hN']
    module
  rw [h1, h3] at h2
  have h4 := mul_le_mul_of_nonneg_left (h2.trans hq) (inv_pos.2 hN0).le
  rwa [mul_one, ← Real.norm_of_nonneg (inv_pos.2 hN0).le, ← norm_smul, smul_sub, inv_smul_smul₀
    hN0.ne', Real.norm_of_nonneg (inv_pos.2 hN0).le] at h4

variable [Finite ι] {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {x w : Y → ℍ[ℝ]} {n : ι → ℤ}
  (hx : HasPolynomialEnd T c n x fun s => σ (ς * s)) (hσ : ∀ p, IsSectionAt he u v T k Z σ p)

include hx hσ in
/-- A section with given zeros at the end turns about the orbits as a power. -/
private theorem eventually_eq_orbitSpinor : ∀ᶠ s in atTop, ∀ i, ∀ z : ℂ,
    ‖z‖ = (T i).radius / 2 → σ (ς * s) (T i (0, z)) = orbitSpinor (z ^ m i) := by
  filter_upwards [eventually_all.2 hx.eventually_eq_tube] with s hs i z hz
  have hr := (T i).radius_pos
  have h1 : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝[<] 1) (𝓝 z) :=
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
  have h2 : ContinuousAt (fun z : ℂ => σ (ς * s) (T i (0, z))) z := by
    have h3 := (LinearTube.contMDiffAt (T := T i) (p := (0, z))
      (by simp only [hz]; linarith)).continuousAt
    exact (hσ (ς * s, T i (0, z))).eventually_contMDiffAt.self_of_nhds.continuousAt.comp
      (f := fun z : ℂ => (ς * s, T i (0, z)))
      (continuousAt_const.prodMk (h3.comp (f := fun z : ℂ => ((0 : ℝ), z)) (by fun_prop)))
  refine tendsto_nhds_unique (h2.tendsto.comp h1) (((contDiff_orbitSpinor.continuous.comp
    (continuous_pow (m i))).continuousAt.tendsto.comp h1).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (2 / 3 : ℝ) < 1 by norm_num)] with r hr'
  have h3 : ‖((0 : ℝ), (r : ℂ) * z).2‖ = r * ((T i).radius / 2) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hr'.1]), hz]
  have h4 := hs i (0, r * z) (by
    rw [h3]
    nlinarith [hr'.2])
  rw [endPolynomial_eq_pow (T i) (c i) s (by
    rw [h3]
    nlinarith [hr'.1])] at h4
  simpa using h4.symm

variable [CompactSpace Y] (hc : IsPolynomialEnd he u v T k Z ς c)
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hw : HasEnd e w fun s => σ' (ς * s)) (hσσ' : IsPositiveMultiple Ω ε σ σ')
  (hΩ : ∀ᶠ s in atTop, ∀ y, (∀ i, 1 < m i → y ∉ (T i).image ((T i).radius / 2)) → (ς * s, y) ∈ Ω)
  (hκ : 0 < κ) (hf : IsProfile κ f) {g : ℕ → ℂ → ℝ} (hg : ∀ d, IsRadialVortex κ d (g d))
  (hT : ∀ i, (T i).IsAdapted he u v b₀)

include hc hx hd hσ hw hσσ' hΩ hκ hf hg hT hσ' hn1 hv1 in
/-- **The vortices at one end.** -/
private theorem eventually_hasVortices (hς : ς ≠ 0) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hδr : ∀ i, δ ≤ (T i).radius / 2) : ∀ᶠ ρ : ℝ in atTop, ∀ t, ρ ^ τ ≤ t →
      ∀ φ : Y → ℍ[ℝ], Continuous φ →
      (∀ y, (ς * t, y) ∈ Ω → ‖φ y - vortexSpinor κ f ρ σ' B (ς * t) y‖ ≤ 1) →
      (∀ i, 1 < m i → ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 → ∃ z : ℂ,
        |‖z‖ - (ρ * ‖p.2‖) ^ m i * Real.exp (g (m i) (ρ * p.2))| ≤ δ / 4 ∧
          ‖φ (T i p) - (ρ * √(2 * κ)) • orbitSpinor z‖ ≤ 1) →
      HasVortices T g m δ ρ fun y =>
        (√(2 * κ * ρ ^ 2))⁻¹ • alphaPart (v y) (direction he u y) (φ y) := by
  choose R hR using fun i => (hg (m i)).exists_abs_sub_one_le hκ (half_pos hδ)
  have h0 : Tendsto (fun ρ : ℝ => (√(2 * κ * ρ ^ 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)))
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hΩ.and (eventually_eq_orbitSpinor hx hσ))
  filter_upwards [eventually_gt_atTop 0, h0.eventually_le_const (show 0 < δ / 8 by positivity),
    eventually_abs_norm_profileSection_sub_le hc hx hd hσ hw hσσ' hΩ hκ hf hg hς hT hσ'
      (show 0 < δ / 4 by positivity),
    eventually_abs_norm_profileSection_sub_limit_le hw hκ hf hτ (show 0 < δ / 8 by positivity),
    (tendsto_rpow_atTop hτ).eventually_ge_atTop S, (tendsto_id.atTop_mul_const hδ).eventually
      (eventually_all.2 fun i => eventually_ge_atTop (R i))]
    with ρ hρ h1 h2 h3 h4 h5 t ht φ hφ hφΩ hφT
  obtain ⟨hΩt, hσt⟩ := hS t (h4.trans ht)
  set N := √(2 * κ * ρ ^ 2) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hN' : N = ρ * √(2 * κ) := by
    rw [hN, Real.sqrt_mul (by positivity), Real.sqrt_sq hρ.le, mul_comm]
  set α : Y → ℍ[ℝ] := fun y => N⁻¹ • alphaPart (v y) (direction he u y) (φ y) with hα
  have key {y : Y} (hy : ∀ i, 1 < m i → y ∉ (T i).image ((T i).radius / 2)) :
      ‖α y - (ρ * Real.exp (f (ρ * ‖σ' (ς * t) y‖ : ℝ))) • σ' (ς * t) y‖ ≤ δ / 8 :=
    (norm_alphaPart_sub_profile_le hσ' hn1 hv1 hρ hκ (hφΩ y (hΩt y hy))).trans h1
  -- the length
  have h6 {y : Y} (hy : ∀ i, 1 < m i → y ∉ (T i).image ((T i).radius / 2)) :
      |‖α y‖ - ‖profileSection f (ρ * ‖w y‖ : ℝ)‖| ≤ δ / 4 := by
    have h7 := (abs_norm_sub_norm_le _ _).trans (key hy)
    have h8 := h3 t ht y
    rw [norm_profileSection (by positivity)] at h8
    rw [norm_smul (ρ * _), Real.norm_of_nonneg (by positivity), mul_right_comm ρ] at h7
    exact (abs_sub_le _ _ _).trans ((add_le_add h7 h8).trans (by linarith))
  have h7 (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) :
      |‖α (T i p)‖ - (ρ * ‖p.2‖) ^ m i * Real.exp (g (m i) (ρ * p.2))| ≤ δ / 2 := by
    by_cases h : 1 < m i → (T i).radius / 2 ≤ ‖p.2‖
    · exact (abs_sub_le _ _ _).trans ((add_le_add (h6 (notMem_image_half hd hp h))
        (h2.2 i p hp h)).trans (by linarith))
    · push Not at h
      obtain ⟨z, hz, hzφ⟩ := hφT i h.1 p h.2
      have h8 := norm_alphaPart_sub_le (hv1 (T i p)) (hn1 (T i p)) (φ := φ (T i p))
        (ψ := N • orbitSpinor z) (by
          rw [(hT i).field_eq p hp, (hT i).direction_eq p hp, mul_smul_comm, imQ_mul_orbitSpinor,
            smul_mul_assoc])
      have h9 := mul_le_mul_of_nonneg_left (h8.trans (hN' ▸ hzφ)) (inv_pos.2 hN0).le
      rw [mul_one, ← Real.norm_of_nonneg (inv_pos.2 hN0).le, ← norm_smul, smul_sub,
        inv_smul_smul₀ hN0.ne', Real.norm_of_nonneg (inv_pos.2 hN0).le] at h9
      have h10 := (abs_norm_sub_norm_le _ _).trans (h9.trans h1)
      rw [norm_orbitSpinor] at h10
      exact (abs_sub_le _ _ _).trans ((add_le_add h10 hz).trans (by linarith))
  have h8 (y : Y) (hy : ∀ i, y ∉ (T i).image δ) : 1 - δ ≤ ‖α y‖ := by
    by_cases hy' : ∀ i, y ∉ (T i).image ((T i).radius / 2)
    · linarith [(abs_le.1 (h6 fun i _ => hy' i)).1, h2.1 y hy']
    · simp only [not_forall, not_not] at hy'
      obtain ⟨i, p, hp, rfl⟩ := hy'
      have h8 := hR i (ρ * p.2) (by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
        exact (h5 i).trans (mul_le_mul_of_nonneg_left (not_lt.1 fun h => hy i ⟨p, h, rfl⟩) hρ.le))
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le] at h8
      linarith [(abs_le.1 h8).1,
        (abs_le.1 (h7 i p (lt_trans hp (half_lt_self (T i).radius_pos)))).1]
  refine ⟨fun i p hp => (h7 i p hp).trans (half_le_self hδ.le), h8, fun i => ?_⟩
  -- the turns
  have hr := (T i).radius_pos
  set z : ℝ → ℂ := fun s => (T i).radius / 2 * exp (2 * Real.pi * s * I) with hz
  have hzn (s : ℝ) : ‖z s‖ = (T i).radius / 2 := by
    have h9 : ‖exp (2 * Real.pi * s * I)‖ = 1 := by
      exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * s)
    have h10 : ((T i).radius / 2 : ℂ) = ((T i).radius / 2 : ℝ) := by push_cast; rfl
    rw [hz, norm_mul, h9, mul_one, h10, norm_real, Real.norm_of_nonneg (by linarith)]
  have hzr (s : ℝ) : ‖((0 : ℝ), z s).2‖ < (T i).radius := (hzn s).trans_lt (half_lt_self hr)
  have h9 : HasTurns (fun s => z s ^ m i) (m i) := by
    have h10 : HasTurns (fun s : ℝ => exp (2 * Real.pi * s * I)) 1 :=
      ⟨fun s => 2 * Real.pi * s * I, by fun_prop, fun _ => rfl, fun s => by push_cast; ring⟩
    have h11 : ((T i).radius / 2 : ℂ) ≠ 0 := div_ne_zero (ofReal_ne_zero.2 hr.ne') two_ne_zero
    simpa using ((HasTurns.const h11).mul h10).zpow (m i)
  refine ⟨fun s => firstValue (α (T i (0, z s))), h9.of_exists_norm_sub_lt ?_ (fun s => ?_)
    fun s => ?_, fun s => ?_⟩
  · simp only [hα, (hT i).field_eq _ (hzr _), (hT i).direction_eq _ (hzr _), map_smul,
      values_alphaPart.1]
    exact (firstValue.continuous.comp (hφ.comp (continuous_iff_continuousAt.2 fun s =>
      (LinearTube.contMDiffAt (hzr s)).continuousAt.comp (f := fun s => ((0 : ℝ), z s))
        (by fun_prop)))).const_smul N⁻¹
  · have h10 : exp (2 * Real.pi * (s + 1 : ℝ) * I) = exp (2 * Real.pi * s * I) := by
      rw [← exp_periodic (2 * Real.pi * s * I)]
      push_cast
      ring_nf
    simp only [hz, h10]
  · have hy := notMem_image_half (m := m) hd (hzr s) fun _ => (hzn s).ge
    obtain ⟨C, d, hd0, h10⟩ := hσσ'
    obtain ⟨r, hr0, -, h11, -⟩ := h10 _ (hΩt _ hy)
    rw [hσt i _ (hzn s)] at h11
    have h12 := key hy
    have h13 := h8 _ (notMem_image hd (hzr s) (s := fun _ => δ)
      (fun j => (hδr j).trans (half_le_self (T j).radius_pos.le)) ((hδr i).trans (hzn s).ge))
    set q := α (T i (0, z s))
    set E := ρ * Real.exp (f (ρ * ‖σ' (ς * t) (T i (0, z s))‖ : ℝ))
    have hE : 0 < E := by positivity
    have h14 : ‖q - (E * r) • orbitSpinor (z s ^ m i)‖ ≤ δ / 8 + E * r * ‖z s ^ m i‖ / 2 := by
      have h15 := mul_le_mul_of_nonneg_left h11 hE.le
      rw [← Real.norm_of_nonneg hE.le, ← norm_smul, Real.norm_of_nonneg hE.le, smul_sub, smul_smul,
        norm_orbitSpinor] at h15
      linarith [norm_sub_le_norm_sub_add_norm_sub q (E • σ' (ς * t) (T i (0, z s)))
        ((E * r) • orbitSpinor (z s ^ m i))]
    refine ⟨E * r, ?_⟩
    have h15 := norm_sub_norm_le q ((E * r) • orbitSpinor (z s ^ m i))
    rw [norm_smul (E * r), Real.norm_of_nonneg (mul_pos hE (hd0.trans_le hr0)).le,
      norm_orbitSpinor] at h15
    have h16 : firstValue q - (E * r : ℝ) * z s ^ m i =
        firstValue (q - (E * r) • orbitSpinor (z s ^ m i)) := by
      rw [map_sub, smul_orbitSpinor]
      exact congrArg (_ - ·) (Complex.ext rfl (neg_neg _).symm)
    rw [h16]
    refine norm_values_le.1.trans_lt (h14.trans_lt ?_)
    linarith
  · have h10 : imQ (v (T i (0, z s))) * α (T i (0, z s)) =
        α (T i (0, z s)) * imQ (direction he u (T i (0, z s))) := by
      rw [hα, mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (hv1 _) (hn1 _)]
    rw [(hT i).field_eq _ (hzr s), (hT i).direction_eq _ (hzr s)] at h10
    exact (orbitSpinor_firstValue h10).symm

variable {ν : ι → ℝ} {S₁ : ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  (ha : ∀ i, 1 < m i → HasSheets (T i) (ν i) ς S₁ (c i) (a i))

include hc hx hd hσ hw hσσ' hΩ hκ hf hg hT hσ' hn1 hv1 ha in
/-- **The vortices at one end** of approximate solutions. -/
private theorem eventually_hasVortices_isNearTubeField (hς : ς = 1 ∨ ς = -1) (S ε K : ℝ) {τ δ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ < 1) (hδ : 0 < δ) : ∀ᶠ ρ : ℝ in atTop, ∀ A φ : ℝ → Y → ℍ[ℝ],
      (∀ t, Continuous (φ t)) →
      (∀ p : ℝ × Y, p ∈ Ω → ‖φ p.1 p.2 - vortexSpinor κ f ρ σ' B p.1 p.2‖ ≤ ρ ^ (τ - 1)) →
      (∀ i, 1 < m i → ∃ g,
        IsNearPotential κ ρ (T i).period (ς * ν i * (T i).period) S ε (sheetPolynomial ρ (a i)) g ∧
        IsEndVortex κ ρ S (sheetPolynomial ρ (a i)) g ∧
        IsNearTubeField he u (T i) κ (ν i) ρ (ρ ^ (τ - 1)) K
          {q | S < ς * q.1 ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius}
          (fun b => sheetPolynomial ρ (a i) (ς * b)) (fun b => g (ς * b)) A φ) →
      ∀ t, ρ ^ τ ≤ t → HasVortices T g m δ ρ fun y =>
        (√(2 * κ * ρ ^ 2))⁻¹ • alphaPart (v y) (direction he u y) (φ (ς * t) y) := by
  obtain ⟨δ', hδ', hδr⟩ : ∃ δ' ∈ Ioc 0 (min δ (1 / 2)), ∀ i, δ' ≤ (T i).radius / 2 :=
    ((show ∀ᶠ δ' in 𝓝[>] 0, δ' ∈ Ioc 0 (min δ (1 / 2)) from Ioc_mem_nhdsGT (by positivity)).and
      (eventually_all.2 fun i => mem_of_superset (Ioc_mem_nhdsGT (half_pos (T i).radius_pos))
        fun _ h => h.2)).exists
  have hς0 : ς ≠ 0 := by obtain rfl | rfl := hς <;> norm_num
  have h1 : ∀ᶠ ρ in atTop, ∀ i, 1 < m i → _ := eventually_all.2 fun i =>
    eventually_imp_distrib_left.2 fun hi => (ha i hi).isSheets.eventually_exists_orbitSpinor (hT i)
      hκ hς (hg (m i)) S ε hτ (show 0 < δ' / 4 by linarith [hδ'.1]) 0
  simp only [pow_zero, div_one] at h1
  filter_upwards [h1, eventually_hasVortices hσ' hn1 hv1 hx hσ hc hd hw hσσ' hΩ hκ hf hg hT hς0 hτ
    hδ'.1 (hδ'.2.trans (min_le_right _ _)) hδr, eventually_ge_atTop 1,
    (tendsto_rpow_atTop hτ).eventually_gt_atTop S] with ρ h1 h2 hρ hS A φ hφ hφΩ hφT t ht
  have h3 : ρ ^ (τ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ (by linarith)
  refine (h2 t ht (φ (ς * t)) (hφ _) (fun y hy => (hφΩ _ hy).trans h3) fun i hi p hp => ?_).mono
    (hδ'.2.trans (min_le_left _ _))
  obtain ⟨g', h4, h5, h6⟩ := hφT i hi
  have h7 : ς * (ς * t) = t := by obtain rfl | rfl := hς <;> ring
  have hr := (T i).radius_pos
  obtain ⟨z, h8, h9⟩ := h1 i hi g' h4 h5 h6 t p ht ⟨(hS.trans_le ht).trans_eq h7.symm,
    hp.trans (by linarith)⟩ (hp.trans (half_lt_self hr))
  exact ⟨z, h8, h9.trans h3⟩

/-- **The vortices at the ends** of approximate solutions near a current. -/
theorem exists_hasVortices_of_isStart
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hT : ∀ i, (T i).IsAdapted he u v b₀)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hσ : ∀ p, IsSectionAt he u v T k Z σ p) {m' : ι → ℕ} {c' : (i : ι) → Fin (m' i) → ℝ × ℝ → ℂ}
    (hc : IsPolynomialEnd he u v T k Z (-1) c) (hc' : IsPolynomialEnd he u v T k Z 1 c')
    {x' : Y → ℍ[ℝ]} {n' : ι → ℤ} (hx : HasPolynomialEnd T c n x fun s => σ (-s))
    (hx' : HasPolynomialEnd T c' n' x' σ) {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    (ha : ∀ i, 1 < m i → HasSheets (T i) (ν i) (-1) S₁ (c i) (a i))
    (ha' : ∀ i, 1 < m' i → HasSheets (T i) (ν i) 1 S₁ (c' i) (a' i)) (hκ : 0 < κ)
    (hf : IsProfile κ f) (hg : ∀ d, IsRadialVortex κ d (g d)) :
    ∃ r₀ > 0, ∀ {S l r ε ε' K : ℝ} {σ' P B : ℝ → Y → ℍ[ℝ]} {w w' : Y → ℍ[ℝ]},
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2)
      r ≤ r₀ → IsNormalSection he u (fun _ => v) Ω σ' P B →
      HasEnd e w (fun s => σ' (-s)) → HasEnd e w' σ' → IsPositiveMultiple Ω ε' σ σ' →
      ∀ τ δ : ℝ, 0 < τ → τ < 1 → 0 < δ → ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ A φ : ℝ → Y → ℍ[ℝ],
        IsStart he u v T k m m' ν κ ρ S l r (ρ ^ (τ - 1)) ε K f σ' P B a a' A φ →
        ∀ t, ρ ^ τ ≤ t → ∀ p ∈ ({(-1, m), (1, m')} : Set (ℝ × (ι → ℕ))),
          HasVortices T g p.2 δ ρ fun y =>
            (√(2 * κ * ρ ^ 2))⁻¹ • alphaPart (v y) (direction he u y) (φ (p.1 * t) y) := by
  obtain ⟨r₀, hr₀, hr₀'⟩ : ∃ r₀ > 0, ∀ i, r₀ ≤ (T i).radius / 2 :=
    ((show ∀ᶠ r₀ : ℝ in 𝓝[>] 0, 0 < r₀ from self_mem_nhdsWithin).and (eventually_all.2 fun i =>
      mem_of_superset (Ioc_mem_nhdsGT (half_pos (T i).radius_pos)) fun _ h => h.2)).exists
  refine ⟨r₀, hr₀, fun {S l r ε ε' K σ' P B w w'} hr hσ' hw hw' hσσ' τ δ hτ hτ1 hδ => ?_⟩
  have hi (i : ι) (y : Y) (hy : y ∉ (T i).image ((T i).radius / 2)) :
      y ∉ (T i).image r ∧ y ∉ (T i).image (1 / 2 * (T i).radius) :=
    ⟨fun h => hy (image_mono (fun p hp => lt_of_lt_of_le hp (hr.trans (hr₀' i))) h), by
      rwa [one_div, inv_mul_eq_div]⟩
  have h1 := eventually_hasVortices_isNearTubeField (ς := -1) (w := w) hσ' hn1 hv1
    (by simpa using hx) hσ hc hd (by simpa using hw) hσσ' (by
      filter_upwards [eventually_gt_atTop (-(S + l))] with s hs y hy i
      exact ⟨fun hk => (hi i y (hy i (hk.trans_le
        (hc.exists_card_eq (ν := ν) (.inr rfl) (one_pos.trans hk)).1))).1,
        fun hm _ => (hi i y (hy i hm)).2, fun _ h => by linarith⟩)
    hκ hf hg hT ha (.inr rfl) S ε K hτ hτ1 hδ
  have h2 := eventually_hasVortices_isNearTubeField (ς := 1) (w := w') hσ' hn1 hv1
    (by simpa using hx') hσ hc' hd (by simpa using hw') hσσ' (by
      filter_upwards [eventually_gt_atTop (-(S + l))] with s hs y hy i
      exact ⟨fun hk => (hi i y (hy i (hk.trans_le
        (hc'.exists_card_eq (ν := ν) (.inl rfl) (one_pos.trans hk)).1))).1,
        fun _ h => by linarith, fun hm _ => (hi i y (hy i hm)).2⟩)
    hκ hf hg hT ha' (.inl rfl) S ε K hτ hτ1 hδ
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨ρ₀, fun ρ hρ A φ h t ht p hp => ?_⟩
  have hφ (t : ℝ) : Continuous (φ t) :=
    h.contMDiff_spinor.continuous.comp (continuous_const.prodMk continuous_id)
  obtain rfl | rfl := hp
  · refine (hρ₀ ρ hρ).1 A φ hφ (fun p hp => (h.norm_sub_le p hp).2) (fun i hi => ?_) t ht
    obtain ⟨g', h3, h4, h5⟩ := h.exists_left i hi
    exact ⟨g', by simpa using h3, h4,
      by simpa only [ofReal_neg, ofReal_one, neg_one_mul, lt_neg (a := S)] using h5⟩
  · refine (hρ₀ ρ hρ).2 A φ hφ (fun p hp => (h.norm_sub_le p hp).2) (fun i hi => ?_) t ht
    obtain ⟨g', h3, h4, h5⟩ := h.exists_right i hi
    exact ⟨g', by simpa using h3, h4, by simpa using h5⟩

end SeibergWitten.VortexEnd
