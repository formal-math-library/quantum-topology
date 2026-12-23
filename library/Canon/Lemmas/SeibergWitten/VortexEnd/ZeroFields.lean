/-
Static solutions near the zeros of a field.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.PieceFields
import Canon.Lemmas.SeibergWitten.ZeroLine.StartSolution

/-!
# Static solutions near the zeros of a field

In the flat coordinates near a zero of a field that does not move, the Seiberg-Witten equations with
a large perturbation have static solutions. They are near the solutions on the planes across the
line. On the core they are near the vacuum of the field, and off the carrier near the explicit field
along the zeros of a normal section.

## Main result

* `SeibergWitten.VortexEnd.StillSet.exists_isZeroField`
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexEnd

private theorem norm_vec_le (a b : ℂ) : ‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖ ≤ ‖a‖ + ‖b‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h1 : ‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rfl
  rw [h1, add_sq]
  have : 0 ≤ 2 * ‖a‖ * ‖b‖ := by positivity
  linarith

/-- **Fields near the solutions on the planes** are at most a multiple of `ρ`. -/
private theorem exists_norm_le {κ : ℝ} (hκ : 0 < κ) (ε : ℝ) {μ : ℂ} (hμ : μ ≠ 0) {c : ℝ → ℝ}
    (hc : Continuous c) {K : Set (ℝ × ℂ)} (hK : IsCompact K) : ∃ C : ℝ, ∀ ρ : ℝ, 1 ≤ ρ →
      ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
        {f : ℝ × ℂ → Y} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]},
      IsNearSlices he u v m n w D f κ ε (ρ ^ 2 * μ) (fun t => ρ ^ 2 * c t) g A φ →
      ∀ t, ∀ p ∈ K, p ∈ D → ‖A t (f p)‖ ≤ C * ρ ∧ ‖φ t (f p)‖ ≤ C * ρ := by
  obtain ⟨C, hC, H⟩ := exists_norm_sections_sq_le hκ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun p => fieldSize (c p.1) μ p.2) (by
    unfold fieldSize
    fun_prop)
  obtain ⟨R, hR⟩ : ∃ R, R = √(C * M) := ⟨_, rfl⟩
  refine ⟨2 * ((2 + √(2 * κ) + |ε|) * R + (√(2 * κ) + |ε|) * R),
    fun ρ hρ Y _ _ _ e he u v m n w D f g A φ hN t p hp hpD => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hμρ : (ρ ^ 2 * μ : ℂ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.2 hρ0.ne')) hμ
  have h1 : fieldSize (ρ ^ 2 * c p.1) (ρ ^ 2 * μ) p.2 ≤ ρ ^ 2 * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM p hp)) (by positivity))
    have h2 : ‖(ρ : ℂ) ^ 2 * μ‖ = ρ ^ 2 * ‖μ‖ := by
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ0.le]
    have h3 : (ρ ^ 2 : ℝ) ^ (2 / 3 : ℝ) ≤ ρ ^ 2 :=
      Real.rpow_le_self_of_one_le (one_le_pow₀ hρ) (by norm_num)
    rw [fieldSize, fieldSize, h2, Real.mul_rpow (by positivity) (norm_nonneg μ), abs_mul,
      abs_of_pos (by positivity : 0 < ρ ^ 2)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (norm_nonneg μ) (2 / 3))
    linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p hp)
  have h2 {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ C * fieldSize (ρ ^ 2 * c p.1) (ρ ^ 2 * μ) p.2) :
      x ≤ R * ρ := by
    rw [hR]
    refine (sq_le_sq₀ hx (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (h.trans (mul_le_mul_of_nonneg_left h1 hC.le)).trans_eq (by ring)
  obtain ⟨h3, h4, h5⟩ := H hμρ (hN.isPotential p.1) p.2
  replace h3 := h2 (norm_nonneg _) h3
  replace h4 := h2 (norm_nonneg _) h4
  replace h5 := h2 (norm_nonneg _) h5
  have h6 : ‖realConnection (g p.1) p.2‖ ≤ 2 * (R * ρ) := by
    have h7 := norm_realConnection_sub_le (k := fun _ => 0)
      ((hN.isPotential p.1).contDiff.differentiable (by simp) p.2) (differentiableAt_const 0)
    simp only [sub_zero] at h7
    have h8 : realConnection (fun _ => 0) p.2 = 0 := by
      simp [realConnection, StableMappingClass.Moduli.wirtingerBar]
    rw [h8, sub_zero] at h7
    linarith
  obtain ⟨x, y, k1, k2, k3⟩ := hN.exists_pair t p hpD
  have k4 : ε * ‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖ ≤ |ε| * (R * ρ) :=
    mul_le_mul (le_abs_self ε) h4 (norm_nonneg _) (abs_nonneg ε)
  have hκ0 := Real.sqrt_nonneg (2 * κ)
  have k5 (z : ℂ) (hz : ‖z‖ ≤ R * ρ) : ‖(√(2 * κ) : ℂ) * z‖ ≤ √(2 * κ) * (R * ρ) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hκ0]
    exact mul_le_mul_of_nonneg_left hz hκ0
  have k6 : ‖x‖ ≤ (2 + √(2 * κ) + |ε|) * R * ρ := by
    refine (norm_le_norm_add_norm_sub' x _).trans ((add_le_add ((norm_vec_le _ _).trans
      (add_le_add h6 (k5 _ h3))) (k2.trans k4)).trans_eq (by ring))
  have k7 : ‖y‖ ≤ (√(2 * κ) + |ε|) * R * ρ := by
    refine (norm_le_norm_add_norm_sub' y _).trans ((add_le_add ((norm_vec_le _ _).trans
      (add_le_add norm_zero.le (k5 _ h4))) (k3.trans k4)).trans_eq (by ring))
  have k8 : ‖(WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A t (f p)), φ t (f p)) : SpinorPair)‖ ≤
      (2 + √(2 * κ) + |ε|) * R * ρ + (√(2 * κ) + |ε|) * R * ρ := by
    rw [k1]
    refine (hN.isFlatFrame.pairIsometry.norm_map (WithLp.toLp 2 (x, y))).trans_le ?_
    have h7 := norm_add_le (WithLp.toLp 2 (x, 0) :
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) (WithLp.toLp 2 (0, y))
    rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
      zero_add] at h7
    exact h7.trans (add_le_add k6 k7)
  have k9 := (WithLp.norm_fst_le _ _).trans k8
  have k10 := (WithLp.norm_snd_le _ _).trans k8
  change ‖-(1 / 2 : ℝ) • star (A t (f p))‖ ≤ _ at k9
  rw [norm_smul, Quaternion.norm_star, norm_neg, Real.norm_of_nonneg (by norm_num)] at k9
  refine ⟨by linarith, k10.trans ?_⟩
  have := (norm_nonneg _).trans k8
  linarith

section Chart

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} {N : StillSet he u J} {j : J}

/-- The length and the direction of a field are unique. -/
private theorem eq_of_smul_eq {l l' : ℝ} {v v' : Fin 3 → ℝ} (hl : 0 < l) (hl' : 0 < l')
    (hv : v ⬝ᵥ v = 1) (hv' : v' ⬝ᵥ v' = 1) (h : l • v = l' • v') : l = l' ∧ v = v' := by
  have h1 : l = l' := by
    refine (sq_eq_sq₀ hl.le hl'.le).1 ?_
    have h2 := congrArg (fun x => x ⬝ᵥ x) h
    simpa [smul_dotProduct, dotProduct_smul, hv, hv', sq] using h2
  exact ⟨h1, smul_right_injective _ hl.ne' (h.trans (by rw [h1]))⟩

variable {V : Y → Fin 3 → ℝ} {L : Y → ℝ} {s b : Y → ℍ[ℝ]}
  (hV : ∀ y, N.field y ≠ 0 → 0 < L y ∧ N.field y = L y • V y ∧ V y ⬝ᵥ V y = 1)
  (hs : ∀ y, s y = ‖(N.chart j).rate‖⁻¹ • alphaPart (V y) (direction he u y) (N.chart j).spinor)
  (hb : ∀ y, b y =
    (2 * ‖(N.chart j).rate‖) • betaPart (V y) (direction he u y) (N.chart j).spinor)
  {p : ℝ × ℂ} (hp : p ∈ closure (N.chart j).region)

include hV hs hp

/-- **The vacuum on the core** is a multiple of the section of the line. -/
private theorem eventually_vacuum_eq (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hy : (N.chart j).toFun p ∈ N.core) : ∀ᶠ y in 𝓝 ((N.chart j).toFun p),
      N.field y ≠ 0 ∧ s y ≠ 0 ∧ N.vacuum y = (√(L y) / ‖s y‖) • s y := by
  have hZ := (N.chart j).isFlatLine
  have hpD := (N.chart j).closure_subset hp
  have h1 : ∀ᶠ y in 𝓝 ((N.chart j).toFun p), y ∈ (N.chart j).toFun '' (N.chart j).source := by
    rw [← (hZ.isFlatRegion.isLocalDiffeomorphAt (he := he) hpD).map_nhds_eq']
    exact image_mem_map (hZ.isFlatRegion.isOpen.mem_nhds hpD)
  have hμ := norm_pos_iff.2 hZ.rate_ne_zero
  filter_upwards [h1, (N.eventually_vacuum).filter_mono (nhds_le_nhdsSet hy),
    (N.eventually_eq_smul j).filter_mono (nhds_le_nhdsSet hy)] with y h2 h3 h4
  obtain ⟨v, l, r, hl, hr, hv, h5, h6⟩ := h4 h2
  obtain ⟨-, -, h7, h8⟩ := h3
  have h9 : ‖N.vacuum y‖ ^ 2 = ‖imQ (N.field y)‖ := by
    rw [← h8, norm_mul, norm_mul, Quaternion.norm_star, norm_imQ (hn1 y), mul_one, sq]
  have h10 : N.field y ≠ 0 := fun h => by
    have h11 : imQ 0 = 0 := map_zero imQCLM
    rw [h, h11, norm_zero] at h9
    exact h7 (norm_eq_zero.1 (eq_zero_of_pow_eq_zero h9))
  obtain ⟨k1, k2, k3⟩ := hV y h10
  obtain ⟨k4, rfl⟩ := eq_of_smul_eq k1 hl k3 hv (k2.symm.trans h5)
  have k5 : N.vacuum y = (r * ‖(N.chart j).rate‖) • s y := by
    rw [h6, hs, smul_smul, mul_assoc, mul_inv_cancel₀ hμ.ne', mul_one]
  have k6 : s y ≠ 0 := fun h => h7 (by rw [k5, h, smul_zero])
  have k7 : L y = (r * ‖(N.chart j).rate‖ * ‖s y‖) ^ 2 := by
    have k8 : imQ (L y • V y) = L y • imQ (V y) := map_smul imQCLM _ _
    rw [k5, k2, k8, norm_smul, norm_smul, norm_imQ k3, mul_one, Real.norm_of_nonneg k1.le,
      Real.norm_of_nonneg (by positivity)] at h9
    exact h9.symm
  refine ⟨h10, k6, ?_⟩
  rw [k7, Real.sqrt_sq (by positivity), mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 k6), k5]

include hb

variable {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {m₀ M : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
  (hΩ : ∀ᶠ y in 𝓝ˢ (N.domain \ interior N.carrier), ∀ t, (t, y) ∈ Ω)
  (h : N.IsJoined (interior N.carrier) v μ σ P B)

include hv1 hm hμm hΩ h

/-- **The explicit field off the carrier** is that of the line. -/
private theorem eventually_data_eq (hy : (N.chart j).toFun p ∉ interior N.carrier) :
    ∀ᶠ y in 𝓝 ((N.chart j).toFun p), N.field y ≠ 0 ∧ ∀ t, (t, y) ∈ Ω ∧ v t y = V y ∧ μ t y = L y ∧
      σ t y = s y ∧ P t y = 0 ∧ B t y = b y := by
  have h1 : (N.chart j).toFun p ∈ N.domain \ interior N.carrier :=
    ⟨.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩), hy⟩
  filter_upwards [h.eventually_eq j p hp hy, h.eventually_spinor_eq j p hp hy,
    hΩ.filter_mono (nhds_le_nhdsSet h1)] with y h2 h3 h4
  have h5 (t : ℝ) : 0 < μ t y := hm.trans_le (hμm t y)
  have h6 : N.field y ≠ 0 := fun h7 => by
    have h8 := (h2 0).1
    rw [h7] at h8
    have h9 := (smul_eq_zero.1 h8.symm).resolve_left (h5 0).ne'
    simpa [h9] using hv1 0 y
  obtain ⟨k1, k2, k3⟩ := hV y h6
  refine ⟨h6, fun t => ?_⟩
  obtain ⟨k4, k5⟩ := eq_of_smul_eq (h5 t) k1 (hv1 t y) k3 ((h2 t).1.symm.trans k2)
  exact ⟨h4 t, k5, k4, by rw [(h2 t).2, hs, k5], (h3 t).1, by rw [(h3 t).2, hb, k5]⟩

/-- **On the line** the component of the field is negative, or it is one and the explicit field is
that of a normal section. -/
private theorem lt_zero_or_isLocalStart [CompactSpace Y]
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : IsSteady e v) (hμ : IsSteady e μ)
    (hσ : IsNormalSection he u v Ω σ P B) (hμσ : ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hy : (N.chart j).toFun p ∈ N.core ∪ (interior N.carrier)ᶜ) (h0 : p.2 = 0) :
    (N.chart j).length p.1 < 0 ∨ (∀ᶠ t in 𝓝 p.1, (N.chart j).length t = 1) ∧
      IsLocalStart he u V L s b ((N.chart j).toFun p) := by
  have hZ := (N.chart j).isFlatLine
  have hpD := (N.chart j).closure_subset hp
  obtain ⟨t₀, z⟩ := p
  obtain rfl : z = 0 := h0
  have h1 {t : ℝ} (ht : (t, (0 : ℂ)) ∈ (N.chart j).source)
      (hF : N.field ((N.chart j).toFun (t, 0)) ≠ 0) : 0 < L ((N.chart j).toFun (t, 0)) ∧
        L ((N.chart j).toFun (t, 0)) = |(N.chart j).length t| ∧
        (s ((N.chart j).toFun (t, 0)) = 0 ↔ 0 < (N.chart j).length t) := by
    obtain ⟨k1, k2, k3⟩ := hV _ hF
    rw [hs, hZ.direction_eq _ ht]
    exact ⟨k1, hZ.section_eq_zero_iff ht k1 k2 k3⟩
  have h2 (hF : N.field ((N.chart j).toFun (t₀, 0)) ≠ 0)
      (h : s ((N.chart j).toFun (t₀, 0)) ≠ 0) : (N.chart j).length t₀ < 0 := by
    obtain ⟨k1, k2, k3⟩ := h1 hpD hF
    exact (not_lt.1 (k3.not.1 h)).lt_of_ne (abs_pos.1 (k1.trans_eq k2))
  rcases hy with hy | hy
  · have h3 := (eventually_vacuum_eq hV hs hp hn1 hy).self_of_nhds
    exact .inl (h2 h3.1 h3.2.1)
  · have h3 := eventually_data_eq hV hs hb hp hv1 hm hμm hΩ h hy
    by_cases h4 : s ((N.chart j).toFun (t₀, 0)) = 0
    · refine .inr ⟨?_, hσ.isLocalStart hv.contMDiff hv1 hμ.contMDiff hm hμm
        (fun t y => hμσ (t, y)) (h3.mono fun y hy => hy.2)⟩
      have h5 : ContinuousAt (fun t : ℝ => (t, (0 : ℂ))) t₀ := by fun_prop
      have h6 := ((hZ.isFlatRegion.contMDiffAt hpD).continuousAt.comp
        (f := fun t : ℝ => (t, (0 : ℂ))) h5).eventually h3
      filter_upwards [h6, h5.eventually (hZ.isFlatRegion.isOpen.mem_nhds hpD),
        hZ.contDiff.continuous.continuousAt.eventually
          (lt_mem_nhds ((h1 hpD h3.self_of_nhds.1).2.2.1 h4))] with t k1 k2 k3
      obtain ⟨-, k4, k5⟩ := h1 k2 k1.1
      obtain ⟨l1, -, l2, l3, -⟩ := k1.2 0
      have k6 := hμσ _ l1
      rw [l2, l3, Function.comp_apply, k5.2 k3, norm_zero, zero_pow two_ne_zero, mul_zero, k4,
        abs_of_pos k3] at k6
      exact sub_eq_zero.1 (abs_nonpos_iff.1 k6)
    · exact .inl (h2 h3.self_of_nhds.1 h4)

omit hV hs hp hb hv1 hm hμm hΩ h in
/-- A larger constant. -/
private theorem StillSet.IsZeroField.mono {κ ρ ε C C' : ℝ} {f : ℂ → ℝ} {A φ : Y → ℍ[ℝ]}
    (h : N.IsZeroField j v μ κ ρ ε C f σ P B A φ) (hρ : 0 < ρ) (hC : C ≤ C') :
    N.IsZeroField j v μ κ ρ ε C' f σ P B A φ where
  exists_isNearSlices := h.exists_isNearSlices
  contMDiffAt := h.contMDiffAt
  norm_le p hp := (h.norm_le p hp).imp (fun h => h.trans (by gcongr)) fun h => h.trans (by gcongr)
  pathError_eq_zero := h.pathError_eq_zero
  norm_sub_vacuum_le p hp hy := (h.norm_sub_vacuum_le p hp hy).imp (fun h => h.trans (by gcongr))
    fun h => h.trans (by gcongr)
  norm_sub_le p hp hy t := (h.norm_sub_le p hp hy t).imp (fun h => h.trans (by gcongr))
    fun h => h.trans (by gcongr)

omit hp hb hv1 hm hμm hΩ h in
/-- **The explicit field on the core** is near the vacuum. -/
private theorem exists_norm_sub_vacuum_le [T2Space Y] [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f)
    (hb : ∀ y, b y =
      (2 * ‖(N.chart j).rate‖) • betaPart (V y) (direction he u y) (N.chart j).spinor) :
    ∃ C > 0, ∀ p ∈ closure (N.chart j).region, (N.chart j).toFun p ∈ N.core → ∀ ρ, C ≤ ρ →
      let y := (N.chart j).toFun p
      ‖staticForm he u f ρ V L s y - harmonicForm he u (fun _ => N.vacuum) 0 y‖ ≤ C / ρ ∧
      ‖√(L y) • vortexSpinor (1 / 2) f ρ (fun _ => s) (fun _ => b) 0 y -
        (ρ * √(2 * (1 / 2))) • N.vacuum y‖ ≤ C / ρ := by
  have hK : IsCompact ((N.chart j).toFun '' closure (N.chart j).region ∩ N.core) :=
    ((N.chart j).isCompact_closure.image_of_continuousOn
      ((N.chart j).isFlatLine.isFlatRegion.contMDiffOn.continuousOn.mono
        (N.chart j).closure_subset)).inter_right N.isCompact_core.isClosed
  obtain ⟨C, hC, H⟩ := exists_forall_of_isCompact hK (Q := fun C y => ∀ ρ, C ≤ ρ →
    ‖staticForm he u f ρ V L s y - harmonicForm he u (fun _ => N.vacuum) 0 y‖ ≤ C / ρ ∧
    ‖√(L y) • vortexSpinor (1 / 2) f ρ (fun _ => s) (fun _ => b) 0 y -
      (ρ * √(2 * (1 / 2))) • N.vacuum y‖ ≤ C / ρ)
    (fun {C C' y} hC hCC h ρ hρ => by
      have hρ0 : 0 < ρ := hC.trans_le (hCC.trans hρ)
      exact (h ρ (hCC.trans hρ)).imp (fun h => h.trans (by gcongr)) fun h => h.trans (by gcongr))
    (by
    rintro _ ⟨⟨p, hp, rfl⟩, hy⟩
    have h1 := eventually_vacuum_eq hV hs hp hn1 hy
    have h2 : IsLocalStart he u V L s b ((N.chart j).toFun p) := by
      have h0 := h1.self_of_nhds.2.1
      rw [funext hs] at h0
      rw [funext hs, funext hb]
      exact isLocalStart_of_ne_zero hn hn1 (F := N.field)
        ((N.eventually_vacuum.filter_mono (nhds_le_nhdsSet hy)).mono fun y h => h.1)
        (h1.mono fun y h => hV y h.1) _ _ h0
    obtain ⟨C, ρ₀, h3⟩ := h2.exists_norm_sub_harmonicForm_le hn hn1 hf (by norm_num)
      h1.self_of_nhds.2.1
    refine ⟨max 1 (max C ρ₀), by positivity, ?_⟩
    filter_upwards [h1.eventually_nhds, h3] with y h4 h5 ρ hρ
    have hρ0 : 0 < ρ := one_pos.trans_le ((le_max_left _ _).trans hρ)
    have h6 : C ≤ max 1 (max C ρ₀) := (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨h7, h8⟩ := h5 ρ (((le_max_right _ _).trans (le_max_right _ _)).trans hρ)
    rw [← h4.self_of_nhds.2.2] at h8
    rw [harmonicForm_congr (χ := fun _ => N.vacuum)
      (((continuous_snd.tendsto ((0 : ℝ), y)).eventually h4).mono fun p hp => hp.2.2.symm)] at h7
    exact ⟨h7.trans (by gcongr), h8.trans (by gcongr)⟩)
  exact ⟨C, hC, fun p hp hy => H _ ⟨⟨p, hp, rfl⟩, hy⟩⟩

end Chart

/-- **Static solutions near the zeros** of the field. -/
theorem StillSet.exists_isZeroField {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J : Type} [Finite J]
      {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {m₀ M : ℝ} {Ω : Set (ℝ × Y)}
      {σ P B : ℝ → Y → ℍ[ℝ]}, N.IsSlow δ → IsSteady e v → (∀ t y, v t y ⬝ᵥ v t y = 1) →
      IsSteady e μ → 0 < m₀ → (∀ t y, m₀ ≤ μ t y) → IsNormalSection he u v Ω σ P B →
      (∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) →
      (∀ᶠ y in 𝓝ˢ (N.domain \ interior N.carrier), ∀ t, (t, y) ∈ Ω) →
      N.IsJoined (interior N.carrier) v μ σ P B → ∃ C ρ₀ : ℝ, ∀ j ρ, ρ₀ ≤ ρ → ∃ A φ : Y → ℍ[ℝ],
        N.IsZeroField j v μ (1 / 2) ρ ε C f σ P B A φ := by
  obtain ⟨δ, hδ, H⟩ := exists_static_near_field (Y := Y) hf hε
  refine ⟨δ, hδ, fun {e he u} hu0 hu {J _ N v μ m₀ M Ω σ P B} hN hv hv1 hμ hm hμm hσ hμσ hΩ h => ?_⟩
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := contMDiff_direction he u hu hu0
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 :=
    dotProduct_direction_self he u (hu0 y)
  -- the length and the direction of the field
  let L (y : Y) : ℝ := ‖imQ (N.field y)‖
  let V (y : Y) : Fin 3 → ℝ := (L y)⁻¹ • N.field y
  have hV (y : Y) (hy : N.field y ≠ 0) : 0 < L y ∧ N.field y = L y • V y ∧ V y ⬝ᵥ V y = 1 := by
    have h1 : L y ^ 2 = N.field y ⬝ᵥ N.field y := norm_imQ_sq _
    have h2 : L y ≠ 0 := fun h3 => hy (dotProduct_self_eq_zero.1 (by rw [← h1, h3]; simp))
    refine ⟨(norm_nonneg _).lt_of_ne' h2, (smul_inv_smul₀ h2 _).symm, ?_⟩
    simp only [V, smul_dotProduct, dotProduct_smul, ← h1, smul_eq_mul]
    field_simp
  clear_value L V
  suffices H1 : ∀ j, ∃ C > 0, ∀ ρ, C ≤ ρ → ∃ A φ : Y → ℍ[ℝ],
      N.IsZeroField j v μ (1 / 2) ρ ε C f σ P B A φ by
    choose C hC H1 using H1
    obtain ⟨C', hC'⟩ := Finite.exists_le C
    refine ⟨C', C', fun j ρ hρ => ?_⟩
    obtain ⟨A, φ, h1⟩ := H1 j ρ ((hC' j).trans hρ)
    exact ⟨A, φ, h1.mono ((hC j).trans_le ((hC' j).trans hρ)) (hC' j)⟩
  intro j
  have hZ := (N.chart j).isFlatLine
  have hD := (N.chart j).closure_subset
  obtain ⟨s, hs⟩ : ∃ s : Y → ℍ[ℝ], ∀ y, s y =
    ‖(N.chart j).rate‖⁻¹ • alphaPart (V y) (direction he u y) (N.chart j).spinor :=
      ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Y → ℍ[ℝ], ∀ y, b y =
    (2 * ‖(N.chart j).rate‖) • betaPart (V y) (direction he u y) (N.chart j).spinor :=
      ⟨_, fun _ => rfl⟩
  have h1 {p : ℝ × ℂ} (hp : p ∈ closure (N.chart j).region)
      (hy : (N.chart j).toFun p ∉ interior N.carrier) :=
    eventually_data_eq hV hs hb hp hv1 hm hμm hΩ h hy
  have hK : IsCompact (closure (N.chart j).region ∩
      (N.chart j).toFun ⁻¹' (N.core ∪ (interior N.carrier)ᶜ)) :=
    (N.chart j).isCompact_closure.of_isClosed_subset
      ((hZ.isFlatRegion.contMDiffOn.continuousOn.mono hD).preimage_isClosed_of_isClosed
        isClosed_closure (N.isCompact_core.isClosed.union isOpen_interior.isClosed_compl))
      inter_subset_left
  obtain ⟨C₁, ρ₁, H₁⟩ := H hu0 hu hZ (hN j).1 hV hs hb hK (fun p hp => ⟨hD hp.1,
      hD (map_mem_closure (f := fun p : ℝ × ℂ => (p.1, -p.2)) (by fun_prop) hp.1
        fun q hq => (N.chart j).neg_mem _ _ hq),
      hp.2.elim (fun hy => (eventually_vacuum_eq hV hs hp.1 hn1 hy).self_of_nhds.1)
        fun hy => (h1 hp.1 hy).self_of_nhds.1,
      (hN j).2 p hp.1 fun hy => hp.2.elim hy.2 fun h => h hy.1⟩)
    fun p hp => lt_zero_or_isLocalStart hV hs hb hp.1 hv1 hm hμm hΩ h hn1 hv hμ hσ hμσ hp.2
  obtain ⟨C₂, H₂⟩ := exists_norm_le (κ := 1 / 2) (by norm_num) ε hZ.rate_ne_zero
    hZ.contDiff.continuous (N.chart j).isCompact_closure
  obtain ⟨C₃, hC₃, H₃⟩ := exists_norm_sub_vacuum_le hV hs hn hn1 hf hb
  refine ⟨1 + |C₁| + |C₂| + C₃ + |ρ₁|, by positivity, fun ρ hρ => ?_⟩
  have k1 := le_abs_self C₁
  have k2 := le_abs_self C₂
  have k3 := le_abs_self ρ₁
  have k4 := abs_nonneg C₁
  have k5 := abs_nonneg C₂
  have k6 := abs_nonneg ρ₁
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨g, A, φ, h2, h3, h4⟩ := H₁ ρ (by linarith)
  have hκ : 2 * (1 / 2) * ρ ^ 2 = ρ ^ 2 := by ring
  refine ⟨A, φ, ⟨⟨g, { h3 with
      isFlatRegion := { hZ.isFlatRegion with
        isOpen := (N.chart j).isOpen_region
        contMDiffOn := hZ.isFlatRegion.contMDiffOn.mono (subset_closure.trans hD)
        mfderiv_apply := fun p hp => hZ.isFlatRegion.mfderiv_apply p (hD (subset_closure hp)) }
      injOn := hZ.injOn.mono (subset_closure.trans hD)
      direction_eq := fun p hp => hZ.direction_eq p (hD (subset_closure hp))
      exists_pair := fun t p hp => h3.exists_pair t p (hD (subset_closure hp)) }⟩,
    fun p hp => ⟨(h2 p (hD hp)).1, (h2 p (hD hp)).2.1⟩, fun p hp => ?_, fun p hp => ?_,
    fun p hp hy => ?_, fun p hp hy t => ?_⟩⟩
  · exact (H₂ ρ (by linarith) h3 0 p hp (hD hp)).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right (by linarith) hρ0.le))
      fun h => h.trans (mul_le_mul_of_nonneg_right (by linarith) hρ0.le)
  · simp only [hκ]
    exact (h2 p (hD hp)).2.2
  · obtain ⟨h5, h6⟩ := h4 p ⟨hp, .inl hy⟩
    obtain ⟨h7, h8⟩ := H₃ p hp hy ρ (by linarith)
    have h9 : C₁ / ρ + C₃ / ρ ≤ (1 + |C₁| + |C₂| + C₃ + |ρ₁|) / ρ := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hρ0.le
    exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h5 h7).trans h9),
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h6 h8).trans h9)⟩
  · obtain ⟨h5, h6⟩ := h4 p ⟨hp, .inr hy⟩
    have h7 : C₁ / ρ ≤ (1 + |C₁| + |C₂| + C₃ + |ρ₁|) / ρ :=
      div_le_div_of_nonneg_right (by linarith) hρ0.le
    have h8 := h1 hp hy
    obtain ⟨-, -, h9, h10, -, h11⟩ := h8.self_of_nhds.2 t
    refine ⟨?_, ?_⟩
    · rw [vortexForm_add_strengthForm_eq (h8.mono fun y hy t =>
        ⟨(hy.2 t).2.1, (hy.2 t).2.2.1, (hy.2 t).2.2.2.1, (hy.2 t).2.2.2.2.1⟩)]
      exact h5.trans h7
    · simp only [vortexSpinor, h9, h10, h11]
      simp only [vortexSpinor] at h6
      exact h6.trans h7

end SeibergWitten.VortexEnd
