/-
The length of the spinor of approximate solutions along surfaces.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.FarTube
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexLine.VortexNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.FarField
import Canon.Lemmas.SeibergWitten.VortexSurface.SeamUnion

/-!
# The length of the spinor far from a surface

Consider approximate solutions of the Seiberg-Witten equations along a surface. Where a section with
zeros along the surface is not small, the length of the spinor tends to that of the vacuum.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_le_norm_alphaPart`
-/

open Complex Filter Manifold Metric MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ}

/-- The part `α` of a spinor near one in the line bundle. -/
private theorem norm_sub_le_alphaPart {w n : Fin 3 → ℝ} (hw : w ⬝ᵥ w = 1) (hn : n ⬝ᵥ n = 1)
    {φ χ : ℍ[ℝ]} (h : imQ w * χ = χ * imQ n) {δ : ℝ} (hφ : ‖φ - χ‖ ≤ δ) :
    ‖χ‖ - δ ≤ ‖alphaPart w n φ‖ := by
  have h1 := (norm_alphaPart_sub_le hw hn h).trans hφ
  have h2 := norm_sub_norm_le χ (alphaPart w n φ)
  rw [norm_sub_rev] at h2
  linarith

section Tube

variable {T : LinearTube e} {ν κ ρ δ K : ℝ} {R : Set (ℝ × ℝ × ℂ)} {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ}
  {A φ : ℝ → Y → ℍ[ℝ]} {s : ℝ} {p : ℝ × ℂ}

/-- The length of the spinor in a tube is that of the section `P exp g`. -/
private theorem IsNearTubeField.le_norm_alphaPart (hT : T.IsAdapted he u v b₀)
    (h : IsNearTubeField he u T κ ν ρ δ K R P g A φ) (hp : (s, p) ∈ R) (hpT : ‖p.2‖ < T.radius) :
    ‖tubeSpinor κ ν 0 ρ P g s p‖ - δ ≤
      ‖alphaPart (v (T p)) (direction he u (T p)) (φ s (T p))‖ := by
  obtain ⟨k, θ, -, -, -, -, h⟩ := h
  have h1 := (h s p hp).2
  rw [hT.field_eq p hpT]
  rw [hT.direction_eq p hpT, tubeSpinor, smul_orbitSpinor, spinorSMul_orbitSpinor] at h1
  rw [hT.direction_eq p hpT]
  refine (sub_le_sub_right (le_of_eq ?_) δ).trans (norm_sub_le_alphaPart (by simp) (by simp)
    (imQ_mul_orbitSpinor _) h1)
  simp only [tubeSpinor, norm_smul, norm_orbitSpinor, norm_mul, norm_exp_ofReal_mul_I, norm_real,
    ← ofReal_mul, one_mul]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Where the polynomials at an end are not small, the sheets are at a distance. -/
private theorem HasSheets.exists_le_norm_sub {ς S : ℝ} {m : ℕ} {c : Fin m → ℝ × ℝ → ℂ}
    {a : Fin m → ℂ → ℂ} (ha : HasSheets T ν ς S c a) : ∃ S₀, S ≤ S₀ ∧ ∀ η : ℝ, 0 < η → ∃ d > 0,
      ∀ (s : ℝ) (p : ℝ × ℂ), S₀ < s → η ≤ ‖endPolynomial T c s p‖ → ∀ i,
        d ≤ ‖exp (-(ν * p.1 * I)) * p.2 - a i ⟨s, ς * p.1⟩‖ := by
  have hr := T.radius_pos
  have h1 : ∀ᶠ S' in atTop, ∀ i, ∀ b : ℂ, S' < b.re → ‖a i b‖ < T.radius / 12 :=
    eventually_all.2 fun i => by
      have h2 := (ha.isSheets.tendsto i).eventually
        (ball_mem_nhds 0 (by positivity : 0 < T.radius / 12))
      obtain ⟨S', h3⟩ := eventually_atTop.1 (eventually_comap.1 h2)
      filter_upwards [eventually_ge_atTop S'] with x hx b hb
      simpa using h3 b.re (hx.trans hb.le) b rfl
  obtain ⟨S₀, h2, hS⟩ := (h1.and (eventually_ge_atTop S)).exists
  refine ⟨S₀, hS, fun η hη => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 T.radius ^ m := ⟨_, rfl⟩
  have hM0 : 0 < M := hM ▸ by positivity
  refine ⟨min (T.radius / 12) (η / (2 * M)), by positivity, fun s p hs hp i => ?_⟩
  by_contra! h
  obtain ⟨h3, h4⟩ := lt_min_iff.1 h
  set w := exp (-(ν * p.1 * I)) * p.2 with hw
  have h5 : ‖w‖ = ‖p.2‖ := by
    rw [hw, norm_mul, ← ofReal_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
  have h6 (j : Fin m) : ‖a j ⟨s, ς * p.1⟩‖ < T.radius / 12 := h2 j _ hs
  have h7 := norm_sub_norm_le w (a i ⟨s, ς * p.1⟩)
  have h8 : T.cutoff (2 * p.2) = 1 := T.cutoff_eq_one (by
    rw [norm_mul, Complex.norm_two, ← h5]
    linarith [h6 i])
  have h9 := congrArg norm (ha.eval_eq s p.1 p.2 (hS.trans_lt hs))
  rw [← hw, norm_mul, ← ofReal_natCast, ← ofReal_mul, ← ofReal_mul, ← neg_mul, ← ofReal_neg,
    norm_exp_ofReal_mul_I, one_mul] at h9
  rw [endPolynomial, h8, one_smul, ← h9, sheetPolynomial, eval_prod, norm_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hp
  simp only [ofReal_one, one_mul, eval_sub, eval_X, eval_C] at hp
  have h10 : ∏ j ∈ Finset.univ.erase i, ‖w - a j ⟨s, ς * p.1⟩‖ ≤ M := by
    refine (Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ =>
      (norm_sub_le w _).trans (?_ : _ ≤ max 1 T.radius)).trans ?_
    · linarith [h6 i, h6 j, le_max_right 1 T.radius]
    · rw [Finset.prod_const, hM]
      exact pow_le_pow_right₀ (le_max_left _ _) ((Finset.card_le_univ _).trans_eq (by simp))
  refine hp.not_gt ?_
  calc _ ≤ η / (2 * M) * M := by gcongr
    _ = η / 2 := by field_simp
    _ < η := half_lt_self hη

/-- The length of the spinor at an end with many sheets. -/
private theorem HasSheets.exists_le_norm_alphaPart {v : ℝ → Y → Fin 3 → ℝ}
    (hT : ∀ t, T.IsAdapted he u (v t) b₀) (hκ : 0 < κ) {ς S : ℝ} (hς : ς = 1 ∨ ς = -1) {m : ℕ}
    {c : Fin m → ℝ × ℝ → ℂ} {a : Fin m → ℂ → ℂ} (ha : HasSheets T ν ς S c a) :
    ∃ S₀, S ≤ S₀ ∧ ∀ S' l η : ℝ, S₀ ≤ S' → 0 < l → 0 < η → ∀ᶠ ρ in atTop,
      ∀ {K : ℝ} {g : ℂ → ℂ → ℝ} {R : Set (ℝ × ℝ × ℂ)} {A φ : ℝ → Y → ℍ[ℝ]},
        IsNearPotential κ ρ T.period (ς * ν * T.period) S' 1 (sheetPolynomial ρ a) g →
        IsEndVortex κ ρ S' (sheetPolynomial ρ a) g →
        IsNearTubeField he u T κ ν ρ 1 K R (fun b => sheetPolynomial ρ a (ς * b))
          (fun b => g (ς * b)) A φ →
        ∀ (s : ℝ) (p : ℝ × ℂ), (s, p) ∈ R → S' + l ≤ ς * s → ‖p.2‖ < T.radius →
          η ≤ ‖endPolynomial T c (ς * s) p‖ → (1 - η) * (ρ * √(2 * κ)) ≤
            ‖alphaPart (v s (T p)) (direction he u (T p)) (φ s (T p))‖ := by
  obtain ⟨S₀, hS₀, hd⟩ := ha.exists_le_norm_sub
  refine ⟨S₀, hS₀, fun S' l η hS' hl hη => ?_⟩
  obtain ⟨d, hd0, hd⟩ := hd η hη
  obtain ⟨C, ρ₀, h0, h⟩ := (ha.isSheets.mono (hS₀.trans hS')).exists_norm_field_sub_le T.period_pos
    hκ hς (J := ∅) (by simp) (lt_min hd0 (half_pos hl)) ν 0
  filter_upwards [eventually_ge_atTop ρ₀, (tendsto_id.atTop_mul_const (by positivity :
    0 < η * √(2 * κ))).eventually_ge_atTop (|C| + 1)]
      with ρ hρ hρ' K g R A φ hg hgv hA s p hR hs hp hη
  have hρ1 := h0.trans hρ
  have hρ0 := one_pos.trans_le hρ1
  have h1 := hA.le_norm_alphaPart (hT s) hR hp
  obtain ⟨h2, -, h3⟩ := h ρ g hρ hg hgv s p
    (by linarith [min_le_right d (l / 2)]) fun i _ => (min_le_left _ _).trans
      (hd (ς * s) p (by linarith) hη i)
  have h4 := norm_sub_norm_le _ _ |>.trans ((norm_sub_rev _ _).trans_le h3)
  rw [Finset.card_empty, pow_zero, pow_zero, potential_one hκ, Real.exp_zero, ofReal_one, mul_one,
    mul_one, norm_smul, norm_orbitSpinor, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul,
    norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h2),
    Real.norm_of_nonneg (by positivity)] at h4
  have h5 : C / ρ ≤ |C| := (div_le_div_of_nonneg_right (le_abs_self C) hρ0.le).trans
    (div_le_self (abs_nonneg C) hρ1)
  rw [id_eq] at hρ'
  linarith

/-- The length of the spinor near a multiple core. -/
private theorem eventually_le_norm_alphaPart {v : ℝ → Y → Fin 3 → ℝ}
    (hT : ∀ t, T.IsAdapted he u (v t) b₀) (hκ : 0 < κ) (k : ℕ) {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∀ᶠ ρ in atTop, ∀ {ν K : ℝ} {R : Set (ℝ × ℝ × ℂ)} {A φ : ℝ → Y → ℍ[ℝ]},
      IsNearTubeField he u T κ ν ρ 1 K R (fun _ => X ^ k) (fun _ => potential κ (X ^ k)) A φ →
      ∀ (s : ℝ) (p : ℝ × ℂ), (s, p) ∈ R → d ≤ ‖p.2‖ → ‖p.2‖ < T.radius →
        (1 - η) * (ρ * √(2 * κ)) ≤
          ‖alphaPart (v s (T p)) (direction he u (T p)) (φ s (T p))‖ := by
  have h1 := ((potential_spec hκ (monic_X_pow (R := ℂ) k)).2.tendsto_norm hκ).eventually_const_lt
    (sub_lt_self 1 (half_pos hη))
  rw [← cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at h1
  obtain ⟨r, -, h1⟩ := h1
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (r / d), (tendsto_id.atTop_mul_const
    (by positivity : 0 < η / 2 * √(2 * κ))).eventually_ge_atTop 1]
      with ρ hρ0 hρ hρ' ν K R A φ hA s p hR hp hpT
  have h2 := hA.le_norm_alphaPart (hT s) hR hpT
  rw [tubeSpinor, norm_smul, norm_orbitSpinor, Real.norm_of_nonneg (by positivity), norm_mul,
    ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul] at h2
  have h3 : r ≤ ‖(flatPoint ν ρ s p).2‖ := by
    rw [flatPoint, norm_mul, norm_mul, ← ofReal_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I,
      mul_one, norm_real, Real.norm_of_nonneg hρ0.le]
    exact ((div_le_iff₀ hd).1 hρ).trans (by gcongr)
  have h4 := mul_le_mul_of_nonneg_left (h1 h3).le (by positivity : 0 ≤ ρ * √(2 * κ))
  have h5 := (sub_le_sub_right h4 1).trans h2
  rw [id_eq] at hρ'
  linarith

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A section that vanishes at the core is small near it, for bounded times. -/
private theorem exists_le_of_le_norm {σ : ℝ → Y → ℍ[ℝ]} (hσ : Continuous fun q : ℝ × Y => σ q.1 q.2)
    (h0 : ∀ s t, σ s (T (t, 0)) = 0) (S : ℝ) {η : ℝ} (hη : 0 < η) : ∃ d > 0, ∀ (s : ℝ) (p : ℝ × ℂ),
      |s| ≤ S → ‖p.2‖ < T.radius → η ≤ ‖σ s (T p)‖ → d ≤ ‖p.2‖ := by
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, ∀ q ∈ Icc (-S) S ×ˢ Icc 0 T.period, ‖σ q.1 (T (q.2, z))‖ < η := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q _ => ?_
    have h2 : ContinuousAt (fun x : ℂ × ℝ × ℝ => T (x.2.2, x.1)) (0, q) :=
      ContinuousAt.comp (g := T) (f := fun x : ℂ × ℝ × ℝ => (x.2.2, x.1))
        (LinearTube.contMDiffAt (by simpa using T.radius_pos)).continuousAt (by fun_prop)
    have h3 : ContinuousAt (fun x : ℂ × ℝ × ℝ => σ x.2.1 (T (x.2.2, x.1))) (0, q) :=
      ContinuousAt.comp (g := fun q : ℝ × Y => σ q.1 q.2) hσ.continuousAt
        ((by fun_prop : ContinuousAt (fun x : ℂ × ℝ × ℝ => x.2.1) (0, q)).prodMk h2)
    exact h3.norm.eventually_lt_const (by simpa [h0] using hη)
  obtain ⟨d, hd, h1⟩ := eventually_nhds_iff_ball.1 h1
  refine ⟨d, hd, fun s p hs hp hη => ?_⟩
  by_contra! h
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico T.period_pos p.1 0
  have h2 : T (p.1 + n • T.period, p.2) = T p :=
    (T.eq_iff (p.1 + n • T.period, p.2) p hp hp).2 ⟨rfl, -n, by simp⟩
  refine hη.not_gt (h2 ▸ h1 p.2 (by simpa using h) (s, p.1 + n • T.period)
    ⟨abs_le.1 hs, hn.1, by simpa using hn.2.le⟩)

end Tube

/-- The length of the spinor at the ends with many sheets. -/
private theorem IsSheetedEnd.exists_le_norm_alphaPart {ι : Type*} [Finite ι] {T : ι → LinearTube e}
    {v : ℝ → Y → Fin 3 → ℝ} (hT : ∀ i t, (T i).IsAdapted he u (v t) b₀) {κ : ℝ} (hκ : 0 < κ)
    {ν : ι → ℝ} {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {m : ι → ℕ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
    {σ : ℝ → Y → ℍ[ℝ]} (h : IsSheetedEnd T ν ς a σ) :
    ∃ S₀ : ℝ, ∀ S l η : ℝ, S₀ ≤ S → 0 < l → 0 < η → ∀ᶠ ρ in atTop, ∀ i, 1 < m i →
      ∀ {K : ℝ} {g : ℂ → ℂ → ℝ} {R : Set (ℝ × ℝ × ℂ)} {A φ : ℝ → Y → ℍ[ℝ]},
        IsNearPotential κ ρ (T i).period (ς * ν i * (T i).period) S 1 (sheetPolynomial ρ (a i)) g →
        IsEndVortex κ ρ S (sheetPolynomial ρ (a i)) g →
        IsNearTubeField he u (T i) κ (ν i) ρ 1 K R (fun b => sheetPolynomial ρ (a i) (ς * b))
          (fun b => g (ς * b)) A φ → ∀ s p, (s, p) ∈ R → S + l ≤ ς * s →
        ‖p.2‖ < (T i).radius / 2 → η ≤ ‖σ s (T i p)‖ → (1 - η) * (ρ * √(2 * κ)) ≤
          ‖alphaPart (v s (T i p)) (direction he u (T i p)) (φ s (T i p))‖ := by
  obtain ⟨c, d, S₁, h⟩ := h
  choose! S₂ hS₂ h1 using fun i (hi : 1 < m i) =>
    ((h i).2.1 hi).exists_le_norm_alphaPart (hT i) hκ hς
  obtain ⟨S₀, hS₀⟩ := Finite.exists_le S₂
  refine ⟨max S₀ S₁, fun S l η hS hl hη =>
    eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => ?_⟩
  obtain ⟨hS', hS₁⟩ := max_le_iff.1 hS
  filter_upwards [h1 i hi S l η ((hS₀ i).trans hS') hl hη]
    with ρ h2 K g R A φ hg hgv hA s p hR hs hp hη'
  have h3 := (h i).2.2 (ς * s) p (by linarith) hp
  have h4 : ς * (ς * s) = s := by rcases hς with rfl | rfl <;> ring
  rw [h4] at h3
  rw [h3, norm_orbitSpinor, norm_mul, norm_phase, one_mul] at hη'
  exact h2 hg hgv hA s p hR hs (by linarith [(T i).radius_pos]) hη'

variable [CompactSpace Y] {J : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}
  {μ : ℝ → Y → ℝ} {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

/-- **The length of the spinor** of approximate solutions along a surface tends to that of the
vacuum where the section is not small. -/
theorem StillSet.HasSurface.exists_le_norm_alphaPart
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ}
    (hf : IsProfile κ f) :
    ∃ S₀ : ℝ, ∀ {S l r ε₀ ε ε' K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]},
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      S₀ ≤ S → 0 < l → (∀ i, 2 * r ≤ (T i).radius) → IsNormalSection he u v Ω σ P B →
      IsPositiveMultiple Ω ε' σ₀ σ → ε ≤ 1 → ∀ η : ℝ, 0 < η → ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
        ∀ A φ : ℝ → Y → ℍ[ℝ],
          IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε₀ ε K f σ P B a a' A φ →
          ∀ t, ∀ y ∉ interior N.carrier, η ≤ ‖σ₀ t y‖ →
            (1 - η) * (ρ * √(2 * κ * μ t y)) ≤ ‖alphaPart (v t y) (direction he u y) (φ t y)‖ := by
  have hVT (i : ι) : Disjoint V ((T i).image (T i).radius) :=
    (h.disjoint_domain i).mono_left subset_union_left
  obtain ⟨S₀, hk⟩ := h.toIsSurfaceSection.exists_isSheets hVT
  obtain ⟨S₁, hl⟩ := h.isSheetedEnd_left.exists_le_norm_alphaPart h.isAdapted hκ (.inr rfl)
  obtain ⟨S₂, hr⟩ := h.isSheetedEnd_right.exists_le_norm_alphaPart h.isAdapted hκ (.inl rfl)
  refine ⟨max S₁ S₂, fun {S l r ε₀ ε ε' K σ P B} => ?_⟩
  intro Ω hS hl0 hr0 hσ hp hε η hη
  obtain ⟨hS₁, hS₂⟩ := max_le_iff.1 hS
  -- the part where the zeros are simple
  have h1 : ∀ᶠ ρ in atTop, ∀ {A φ : ℝ → Y → ℍ[ℝ]},
      IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε₀ ε K f σ P B a a' A φ → ∀ s y, (s, y) ∈ Ω →
        η ≤ ‖σ₀ s y‖ → (1 - η) * (ρ * √(2 * κ * μ s y)) ≤
          ‖alphaPart (v s y) (direction he u y) (φ s y)‖ := by
    obtain ⟨C, hC, hCσ⟩ := hp.exists_norm_le
    obtain ⟨m₀, hm₀, hm⟩ := h.exists_pos
    obtain ⟨D, ρ₀, hD⟩ := hσ.exists_norm_sub_vacuumForm_le hn hn1 h.isSteady_field.contMDiff
      h.dotProduct_self hκ hf (by positivity : 0 < η / (C + 1))
    filter_upwards [eventually_ge_atTop ρ₀, eventually_ge_atTop 1, (tendsto_id.atTop_mul_const
      (by positivity : 0 < η * √(2 * κ))).eventually_ge_atTop ((√m₀)⁻¹ + |D|)]
        with ρ hρ hρ1 hρ' A φ hst s y hy hη'
    have h2 : η / (C + 1) ≤ ‖σ s y‖ := by
      rw [div_le_iff₀ (by positivity)]
      have := (hCσ _ hy).1
      nlinarith [norm_nonneg (σ s y)]
    have h3 : 0 < ‖σ s y‖ := lt_of_lt_of_le (by positivity) h2
    have h4 : ‖√(μ s y) • vortexSpinor κ f ρ σ B s y -
        √(μ s y) • (ρ * √(2 * κ) / ‖σ s y‖) • σ s y‖ ≤ √(μ s y) * |D| := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((hD ρ hρ s y h2).2.trans (div_le_of_le_mul₀
        (one_pos.trans_le hρ1).le (abs_nonneg D) ((le_abs_self D).trans
          (le_mul_of_one_le_right (abs_nonneg D) hρ1)))) (Real.sqrt_nonneg _)
    have h5 := norm_sub_le_alphaPart (h.dotProduct_self s y) (hn1 y)
      (by rw [smul_smul, mul_smul_comm, smul_mul_assoc, hσ.imQ_mul])
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (hst.norm_sub_le _ hy.1 hy.2).2 h4))
    have hρ0 := one_pos.trans_le hρ1
    have h6 : 1 ≤ √(μ s y) * (√m₀)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.2 hm₀)]
      exact Real.sqrt_le_sqrt (hm s y)
    have h7 := mul_le_mul_of_nonneg_left hρ' (Real.sqrt_nonneg (μ s y))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h3.ne'] at h5
    rw [Real.sqrt_mul (by positivity)]
    rw [id_eq] at h7
    linarith
  -- the multiple cores
  have h2 : ∀ᶠ ρ in atTop, ∀ i, 1 < k i → ∀ {A φ : ℝ → Y → ℍ[ℝ]},
      IsTubeStart he u T k m m' ν κ ρ S l r 1 ε K a a' A φ → ∀ s p, |s| < S + l →
        ‖p.2‖ < r → η ≤ ‖σ₀ s (T i p)‖ → (1 - η) * (ρ * √(2 * κ)) ≤
          ‖alphaPart (v s (T i p)) (direction he u (T i p)) (φ s (T i p))‖ := by
    refine eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => ?_
    obtain ⟨d, hd, h1⟩ := exists_le_of_le_norm (T := T i) h.isSteady.contMDiff.continuous
      (fun s t => (h.isMovingSectionAt (s, T i (t, 0)) fun h1 => disjoint_left.1 (hVT i) h1
        ⟨(t, 0), by simpa using (T i).radius_pos, rfl⟩).eventually_eq_zero_iff.self_of_nhds.2
          (.inr ⟨i, t, (one_pos.trans hi).ne', rfl⟩)) (S + l) hη
    filter_upwards [eventually_le_norm_alphaPart (h.isAdapted i) hκ (k i) hd hη]
      with ρ h2 A φ hst s p hs hp hη'
    have h3 : ‖p.2‖ < (T i).radius := by linarith [hr0 i, norm_nonneg p.2]
    exact h2 (hst.isNearTubeField_core i hi) s p ⟨hs, by linarith [norm_nonneg p.2]⟩
      (h1 s p hs.le h3 hη') h3
  refine eventually_atTop.1 ?_
  filter_upwards [h1, h2, hl S l η hS₁ hl0 hη, hr S l η hS₂ hl0 hη]
    with ρ h1 h2 h3 h4 A φ hst t y hyV hy
  by_contra hnot
  have h5 {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius / 2) (hpy : T i p = y) :
      ‖alphaPart (v t (T i p)) (direction he u (T i p)) (φ t (T i p))‖ <
        (1 - η) * (ρ * √(2 * κ)) := by
    have h6 := h.length_eq_one i t p (by linarith [(T i).radius_pos])
    rw [← hpy, h6, mul_one] at hnot
    exact not_le.1 hnot
  have h6 {i : ι} {p : ℝ × ℂ} (hi : 1 < m i) (ht : t ≤ -(S + l)) (hp : ‖p.2‖ < (T i).radius / 2)
      (hpy : T i p = y) : False := by
    obtain ⟨g, hg, hgv, hA⟩ := hst.exists_left i hi
    exact (h5 hp hpy).not_ge (h3 i hi (R := {q | q.1 < -S ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius})
      (by simpa using hg.mono hε) hgv (by simpa using hA) t p
      ⟨by linarith, by linarith [(T i).radius_pos]⟩ (by linarith) hp (hpy ▸ hy))
  have h7 {i : ι} {p : ℝ × ℂ} (hi : 1 < m' i) (ht : S + l ≤ t) (hp : ‖p.2‖ < (T i).radius / 2)
      (hpy : T i p = y) : False := by
    obtain ⟨g, hg, hgv, hA⟩ := hst.exists_right i hi
    exact (h5 hp hpy).not_ge (h4 i hi (R := {q | S < q.1 ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius})
      (by simpa using hg.mono hε) hgv (by simpa using hA) t p
      ⟨by linarith, by linarith [(T i).radius_pos]⟩ (by linarith) hp (hpy ▸ hy))
  refine hnot (h1 hst t y ⟨fun i => ⟨?_, ?_, ?_⟩, hyV⟩ hy)
  · rintro hi ⟨p, hp, hpy⟩
    have hp' : ‖p.2‖ < (T i).radius / 2 := lt_of_lt_of_le hp (by linarith [hr0 i])
    obtain ht | ht := lt_or_ge |t| (S + l)
    · exact (h5 hp' hpy).not_ge (h2 i hi hst.toIsTubeStart t p ht hp (hpy ▸ hy))
    obtain ⟨hm, hm', -⟩ := (hk i).2.2 hi
    obtain ht | ht := le_abs.1 ht
    · exact h7 hm' ht hp' hpy
    · exact h6 hm (by linarith) hp' hpy
  · rintro hi ht ⟨p, hp, hpy⟩
    exact h6 hi (by linarith) (lt_of_lt_of_eq hp (by ring)) hpy
  · rintro hi ht ⟨p, hp, hpy⟩
    exact h7 hi ht.le (lt_of_lt_of_eq hp (by ring)) hpy

end SeibergWitten.VortexEnd
