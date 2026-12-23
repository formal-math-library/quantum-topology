/-
Fields near the ends of a curve that nearly solve the Seiberg-Witten equations.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.SeibergWitten.VortexEnd.EndField
import Canon.Lemmas.SeibergWitten.VortexEnd.LatePhase
import Canon.Lemmas.SeibergWitten.VortexEnd.NearTube
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeLimit
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeSize
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantField
import Canon.Lemmas.SeibergWitten.VortexSurface.StoppingClock

/-!
# Fields near the ends

Near an end with many sheets there are fields that solve the Seiberg-Witten equations up to a small
error and are constant at late times. Where the sheets are simple, they are close to the explicit
field of a normal section.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_endField`
-/

open Complex Filter Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Exponentials of powers beat powers. -/
private theorem eventually_mul_exp_le {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (C a : ℝ) (N : ℕ) :
    ∀ᶠ ρ : ℝ in atTop, C * ρ ^ N * Real.exp (-(c * (ρ ^ τ - a))) ≤ 1 / ρ := by
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((N + 1 : ℕ) / τ) c hc).comp
    (tendsto_rpow_atTop hτ)).const_mul (C * Real.exp (c * a))
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const one_pos, eventually_gt_atTop 0] with ρ h2 hρ
  rw [le_div_iff₀ hρ]
  refine le_of_eq_of_le ?_ h2
  rw [Function.comp_apply, ← Real.rpow_mul hρ.le, mul_div_cancel₀ _ hτ.ne', Real.rpow_natCast,
    pow_succ, show -(c * (ρ ^ τ - a)) = c * a + -c * ρ ^ τ by ring, Real.exp_add]
  ring

/-- Solutions further out. -/
theorem IsNearPotential.restrict {κ ρ τ φ S ε : ℝ} {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ}
    (hg : IsNearPotential κ ρ τ φ S ε P g) {S' : ℝ} (h : S ≤ S') :
    IsNearPotential κ ρ τ φ S' ε P g :=
  ⟨hg.contDiffOn.mono fun _ hb => h.trans_lt hb, fun b z hb => hg.apply_add b z (h.trans_lt hb),
    fun n b z hn hb => hg.norm_le n b z hn (h.trans_lt hb)⟩

/-- The size of the field for another speed of the phase. -/
theorem norm_tubeForm_le_add (κ ν k ρ : ℝ) (P : ℂ → ℂ[X]) (g : ℂ → ℂ → ℝ) (s : ℝ) (p : ℝ × ℂ) :
    ‖tubeForm ν k ρ g s p‖ ≤ ‖tubeForm ν 0 ρ g s p‖ + 2 * |k| ∧
      ‖tubeSpinor κ ν k ρ P g s p‖ = ‖tubeSpinor κ ν 0 ρ P g s p‖ := by
  constructor
  · obtain ⟨h1, h2, h3, h4⟩ : (VortexSurface.unit 1).re = 0 ∧ (VortexSurface.unit 1).imI = 1 ∧
      (VortexSurface.unit 1).imJ = 0 ∧ (VortexSurface.unit 1).imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have h5 : tubeForm ν k ρ g s p = tubeForm ν 0 ρ g s p - (2 * k) • VortexSurface.unit 1 := by
      ext <;> simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
        Quaternion.imK_sub, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul, h1, h2, h3, h4] <;> simp [tubeForm]
      ring
    rw [h5]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, norm_unit, mul_one, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
  · have h1 (k : ℝ) (t : ℝ) : ‖exp (k * t * I)‖ = 1 := by
      rw [← ofReal_mul, norm_exp_ofReal_mul_I]
    simp only [tubeSpinor, norm_smul, norm_orbitSpinor, norm_mul, h1]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}

/-- **Fields near an end with many sheets.** They solve the Seiberg-Witten equations up to an error
of the size `ρ⁻¹` and are constant after the time `ρ ^ τ`. Where the normal section `σ` is large or
holomorphic they are close to its explicit field. -/
theorem IsSheets.exists_endField (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hT : T.IsAdapted he u v b₀) {κ ν : ℝ} (hκ : 0 < κ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {f : ℂ → ℝ} (hf : IsProfile κ f) {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) {S₁ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets T.period (ς * ν * T.period) S₁ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S₀ : ℝ) (g : ℝ → ℂ → ℂ → ℝ), S₁ ≤ S₀ ∧ (∀ ρ, 1 ≤ ρ →
      IsNearPotential κ ρ T.period (ς * ν * T.period) S₀ ε (sheetPolynomial ρ a) (g ρ) ∧
      IsEndVortex κ ρ S₀ (sheetPolynomial ρ a) (g ρ)) ∧
    ∀ {S l r k c d : ℝ} {Ω : Set (ℝ × Y)} {L : Set (ℝ × ℝ × ℂ)} {σ σ₀ P B : ℝ → Y → ℍ[ℝ]}
      {w w' : Fin 3 → Y → ℍ[ℝ]} {θ h : ℝ → Y → ℝ}, S₀ ≤ S → 0 < c → 0 < d →
      IsNormalSection he u (fun _ => v) Ω σ P B →
      (∀ j, HasEnd e (w j) (fun s => ![σ, P, B] j (-s)) ∧ HasEnd e (w' j) (![σ, P, B] j)) →
      IsTubeSection he u T ν ς k a L σ₀ θ h →
      (∀ s p, S ≤ ς * s → r ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 / 4 * T.radius →
        ς * s ≤ S + l ∨ 2 / 5 * T.radius ≤ ‖p.2‖ →
        (s, p) ∈ L ∧ (s, T p) ∈ Ω ∧ σ₀ s (T p) = σ s (T p) ∧
          (c ≤ ‖σ s (T p)‖ ∨ pathDirac he u P σ s (T p) = 0 ∧ B s (T p) = 0)) →
      ∃ K, ∀ τ R₁ : ℝ, 0 < τ → ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
        ∃ (θ' : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ]),
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × Y => θ' q.1 q.2) ∧
          (∀ l : List (Fin 4), l.length ≤ 2 → ∀ s y, |pathDerivs e θ' l s y| ≤ K) ∧
          (∀ s y, |s| ≤ R₁ → θ' s y = θ s y) ∧
          (∀ s p, ρ ^ τ ≤ ς * s → ‖p.2‖ < T.radius →
            A s (T p) = A (ς * ρ ^ τ) (T p) ∧ φ s (T p) = φ (ς * ρ ^ τ) (T p)) ∧
          ∀ s p, S < ς * s → ‖p.2‖ < T.radius →
            ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => A q.1 q.2) (s, T p) ∧
            ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => φ q.1 q.2) (s, T p) ∧
            (‖A s (T p) - (tubeForm ν k ρ (fun b => g ρ (ς * b)) s p -
                2 * pathGradient e θ' s (T p))‖ ≤ C / ρ ∧
              ‖φ s (T p) - spinorSMul (direction he u (T p)) (exp (θ' s (T p) * I))
                (tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g ρ (ς * b))
                  s p)‖ ≤ C / ρ) ∧
            (‖A s (T p)‖ ≤ C * ρ ∧ ‖φ s (T p)‖ ≤ C * ρ) ∧
            ‖pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) A φ s (T p)‖ ≤ C / ρ ∧
            (S + 1 ≤ ς * s → r + d ≤ ‖p.2‖ → ‖p.2‖ ≤ 2 / 3 * T.radius →
              ς * s ≤ S + l - 1 ∨ 1 / 2 * T.radius ≤ ‖p.2‖ →
              ‖A s (T p) - vortexForm he u (fun _ => v) f ρ P σ s (T p)‖ ≤ C / ρ ∧
                ‖φ s (T p) - vortexSpinor κ f ρ σ B s (T p)‖ ≤ C / ρ) := by
  -- the solutions
  have hT0 := T.period_pos
  obtain ⟨C₁, ε₁, S₂, hε₁, hS₂, h1⟩ := ha.exists_norm_tubeForm_le hκ ν 0 hς
  obtain ⟨S₃, C₂, c₂, N, hS₃, hc₂, h2⟩ := (ha.mono hS₂).exists_isEndVortex_tube hκ hT0
    (lt_min hε (lt_min one_pos hε₁)) ν hς T.radius
  choose! g hg hgv hgl using h2
  obtain ⟨S₄, hS₄, h3⟩ := IsSheets.exists_norm_sub_tubeForm_le hn hn1 hv hv1 hT hκ hν hf hς
    (ha.mono (hS₂.trans hS₃))
  have hS₅ : S₃ ≤ max (S₄ + 1) 0 := le_max_of_le_left (by linarith)
  refine ⟨max (S₄ + 1) 0, g, (hS₂.trans hS₃).trans hS₅, fun ρ hρ => ⟨((hg ρ hρ).mono
    (min_le_left _ _)).restrict hS₅, fun b w hb => hgv ρ hρ b w (hS₅.trans_lt hb)⟩, ?_⟩
  intro S l r k c d Ω L σ σ₀ P B w w' θ h hS' hc hd hσ hw hθ hQ
  obtain ⟨hS, hS0⟩ := max_le_iff.1 hS'
  have hr0 := T.radius_pos
  set d' := min d (min 1 (T.radius / 12))
  have hd' : 0 < d' := by positivity
  have hd1 : d' ≤ d := min_le_left _ _
  have hd2 : d' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d' ≤ T.radius / 12 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₃, ρ₃, h4⟩ := h3 hc hd' hσ hθ
  have hbox (s : ℝ) (p : ℝ × ℂ) (h1 : S + 1 ≤ ς * s) (h2 : r + d ≤ ‖p.2‖)
      (h3 : ‖p.2‖ ≤ 2 / 3 * T.radius) (h4 : ς * s ≤ S + l - 1 ∨ 1 / 2 * T.radius ≤ ‖p.2‖)
      (s' : ℝ) (p' : ℝ × ℂ) (h5 : |s' - s| ≤ d') (h6 : ‖p' - p‖ ≤ d') :
      S₃ < ς * s' ∧ ‖p'.2‖ < T.radius ∧ (s', p') ∈ L ∧ (s', T p') ∈ Ω ∧
        σ₀ s' (T p') = σ s' (T p') ∧ (c ≤ ‖σ s' (T p')‖ ∨
          S₄ < ς * s' ∧ pathDirac he u P σ s' (T p') = 0 ∧ B s' (T p') = 0) := by
    have h7 : |ς * s' - ς * s| ≤ d' := by
      rw [← mul_sub, abs_mul]
      rcases hς with rfl | rfl <;> simpa using h5
    have h8 := (norm_snd_le (p' - p)).trans h6
    have h9 := (abs_norm_sub_norm_le p'.2 p.2).trans h8
    rw [abs_le] at h7 h9
    obtain ⟨h10, h11, h12, h13⟩ := hQ s' p' (by linarith) (by linarith) (by linarith)
      (h4.imp (fun h => by linarith) fun h => by linarith)
    exact ⟨by linarith, by linarith, h10, h11, h12, h13.imp_right fun h => ⟨by linarith, h⟩⟩
  -- the clock
  obtain ⟨K₀, hK₀⟩ := exists_clock
  obtain ⟨K₁, hK₁⟩ := exists_abs_pathDerivs_comp_le he hθ.contMDiff_phase
    (fun l => (hθ.exists_le l).imp fun C hC t y => (hC t y).1) K₀
  refine ⟨K₁, fun τ R₁ hτ => ?_⟩
  -- the constants
  obtain ⟨x, hx⟩ : ∃ x, HasEnd e x fun s => σ (ς * s) := by
    rcases hς with rfl | rfl
    · exact ⟨w' 0, by simpa using (hw 0).2⟩
    · exact ⟨w 0, by simpa using (hw 0).1⟩
  obtain ⟨C₅, δ₅, S₅, hδ₅, h5⟩ := hθ.exists_abs_deriv_le hT hς ha hσ.contMDiff hx
    (r₁ := 1 / 2 * T.radius) (r₂ := 2 / 3 * T.radius) (by linarith) (by linarith)
  obtain ⟨C₆, δ₆, hδ₆, h6⟩ := hσ.exists_norm_vortexForm_sub_le hn hn1 hv hv1 hκ hf hw
  have hB₀ (t : ℝ) : |deriv Real.smoothTransition t| ≤ 2 :=
    abs_le.2 ⟨by linarith [Real.deriv_smoothTransition_nonneg t],
      Real.deriv_smoothTransition_le_two t⟩
  have h7 : ∀ᶠ ρ : ℝ in atTop, 1 ≤ ρ ∧ ρ₃ ≤ ρ ∧
      max (max R₁ (S + l + 1)) (max S₅ (max (S + 1) 0)) ≤ ρ ^ τ - 2 ∧
      C₂ * ρ ^ N * Real.exp (-(c₂ * (ρ ^ τ - 2))) ≤ 1 / ρ ∧
      K₀ * C₅ * ρ ^ 0 * Real.exp (-(δ₅ * (ρ ^ τ - 2))) ≤ 1 / ρ ∧
      C₆ * ρ ^ 3 * Real.exp (-(δ₆ * (ρ ^ τ - 2))) ≤ 1 / ρ :=
    (eventually_ge_atTop 1).and ((eventually_ge_atTop ρ₃).and
      (((tendsto_atTop_add_const_right _ (-2) (tendsto_rpow_atTop hτ)).eventually_ge_atTop _).and
        ((eventually_mul_exp_le hc₂ hτ _ _ _).and ((eventually_mul_exp_le hδ₅ hτ _ _ _).and
          (eventually_mul_exp_le hδ₆ hτ _ _ _)))))
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.1 h7
  obtain ⟨C, hC⟩ : ∃ C, C = |C₃| + |C₁| + 8 * |K₁| + 2 * |k| + 20 := ⟨_, rfl⟩
  refine ⟨C, ρ₀, fun ρ hρ => ?_⟩
  obtain ⟨hρ1, hρ3, hR, h8, h9, h10⟩ := hρ₀ ρ hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  set R := ρ ^ τ - 2 with hRdef
  obtain ⟨⟨hR1, hR2⟩, hR3, hR4, hR5⟩ := (max_le_iff.1 hR).imp max_le_iff.1
    fun h => (max_le_iff.1 h).imp_right max_le_iff.1
  obtain ⟨ψ, hψ, hψ1, hψ2, hψ3⟩ := hK₀ R hR5
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hψ4 (s : ℝ) (hs : ρ ^ τ ≤ ς * s) : ψ s = ς * R ∧ deriv ψ s = 0 := by
    have h11 (t : ℝ) (ht : R + 1 ≤ ς * t) : ψ t = ς * R := by
      rw [← (hψ2 ς hς t (by linarith)).2.2 ht, ← mul_assoc, hς2, one_mul]
    refine ⟨h11 s (by linarith), ?_⟩
    have h12 : ψ =ᶠ[𝓝 s] fun _ => ς * R := by
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
        (lt_mem_nhds (show R + 1 < ς * s by linarith))] with t ht using h11 t (le_of_lt ht)
    rw [h12.deriv_eq, deriv_const]
  obtain ⟨hθ1, hθ2⟩ : (∀ t y, pathGradient e (fun t => θ (ψ t)) t y = pathGradient e θ (ψ t) y +
      (((deriv ψ t - 1) * deriv (fun s => θ s y) (ψ t) : ℝ) : ℍ[ℝ])) ∧
        ∀ l : List (Fin 4), l.length ≤ 2 → ∀ t y, |pathDerivs e (fun t => θ (ψ t)) l t y| ≤ K₁ :=
    ⟨fun t y => (hK₁ ψ hψ hψ3 t y).1, fun l hl t y => (hK₁ ψ hψ hψ3 t y).2 l hl⟩
  have hδ (s : ℝ) (p : ℝ × ℂ) (hs : R ≤ ς * s) (hp : ‖p.2‖ < T.radius) :
      ‖tubeForm ν k ρ (fun b => g ρ (ς * b)) s p -
        tubeForm ν k ρ (fun _ => potential κ (X ^ m)) s p‖ ≤ 1 / ρ ∧
      ‖tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g ρ (ς * b)) s p -
        tubeSpinor κ ν k ρ (fun _ => X ^ m) (fun _ => potential κ (X ^ m)) s p‖ ≤ 1 / ρ := by
    obtain ⟨h11, h12⟩ := hgl ρ hρ1 k s p (by linarith) hp.le
    have h13 : 0 ≤ C₂ * ρ ^ N :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h11) (Real.exp_pos _)
    have h14 : C₂ * ρ ^ N * Real.exp (-(c₂ * (ς * s))) ≤ 1 / ρ :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left hs hc₂.le))) h13).trans h8
    exact ⟨h11.trans h14, h12.trans h14⟩
  have hθ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × Y => θ (ψ q.1) q.2 :=
    hθ.contMDiff_phase.comp ((hψ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨A, φ, h11⟩ := (ha.mono (hS₂.trans hS₃)).exists_late_solution hT hn hn1 hν hκ hς
    hθ.exp_eq (hg ρ hρ1) (hgv ρ hρ1) (θ := fun t => θ (ψ t)) hθ' hB₀ (by positivity) hδ
  refine ⟨fun t => θ (ψ t), A, φ, hθ', hθ2, fun s y hs =>
    congrArg (θ · y) (hψ1 s (hs.trans hR1)), fun s p hs hp => ?_, fun s p hs hp => ?_⟩
  · have h12 : ς * (ς * ρ ^ τ) = ρ ^ τ := by rw [← mul_assoc, hς2, one_mul]
    obtain ⟨h13, h14⟩ := (h11 s p (by linarith) hp).2.2.2.2.1 (by linarith)
    obtain ⟨h15, h16⟩ := (h11 (ς * ρ ^ τ) p (by linarith) hp).2.2.2.2.1 (by linarith)
    obtain ⟨h17, h18⟩ := hψ4 s hs
    obtain ⟨h19, h20⟩ := hψ4 (ς * ρ ^ τ) h12.ge
    rw [h13, h14, h15, h16, tubeForm_const ν k ρ _ s (ς * ρ ^ τ), hθ1, hθ1, h17, h18, h19, h20]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h12, h13, ⟨h14, h15⟩, h16, -, h17⟩ := h11 s p (by linarith) hp
    have hC' {x : ℝ} (hx : x ≤ C) : x / ρ ≤ C / ρ := div_le_div_of_nonneg_right hx hρ0.le
    have n₁ := abs_nonneg C₁
    have n₂ := abs_nonneg C₃
    have n₄ := abs_nonneg K₁
    have n₅ := abs_nonneg k
    have hC1 : 1 ≤ C := by linarith
    have hC'' {x : ℝ} (hx : x ≤ C₁ * ρ + (2 * |k| + 8 * |K₁| + 1)) : x ≤ C * ρ := by
      have h18 := mul_le_mul_of_nonneg_right (le_abs_self C₁) hρ0.le
      have h19 := le_mul_of_one_le_right (show 0 ≤ C - |C₁| by linarith) hρ1
      linarith
    have h18 : 1 / ρ ≤ 1 := (div_le_one hρ0).2 hρ1
    obtain ⟨h19, h20⟩ := h1 ρ S₃ (g ρ) hρ1 hS₃ ((hg ρ hρ1).mono ((min_le_right _ _).trans
      (min_le_right _ _))) s p (by linarith)
    obtain ⟨h21, h22⟩ := norm_tubeForm_le_add κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b))
      (fun b => g ρ (ς * b)) s p
    refine ⟨h12, h13, ⟨h14.trans (hC' hC1), h15.trans (hC' hC1)⟩, ⟨?_, ?_⟩, h17.trans ?_,
      fun n₆ n₇ n₈ n₉ => ?_⟩
    · have h23 := norm_two_mul_pathGradient_le fun k => hθ2 [k] (by simp) s (T p)
      have h24 := norm_sub_le (tubeForm ν k ρ (fun b => g ρ (ς * b)) s p)
        (2 * pathGradient e (fun t => θ (ψ t)) s (T p))
      have h25 := norm_le_insert' (A s (T p)) (tubeForm ν k ρ (fun b => g ρ (ς * b)) s p -
        2 * pathGradient e (fun t => θ (ψ t)) s (T p))
      exact hC'' (by linarith [le_abs_self K₁])
    · have h25 := norm_le_insert' (φ s (T p)) (spinorSMul (direction he u (T p))
        (exp (θ (ψ s) (T p) * I)) (tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b))
          (fun b => g ρ (ς * b)) s p))
      rw [norm_spinorSMul (sum_sq_eq_one (hn1 _)) (norm_exp_ofReal_mul_I _), h22] at h25
      exact hC'' (by linarith)
    · have h23 := mul_le_mul_of_nonneg_left h18 (one_div_nonneg.2 hρ0.le)
      refine le_trans ?_ (hC' (x := 20) (by linarith))
      rw [div_eq_mul_one_div 20]
      linarith
    · have h22 (s : ℝ) (hs : S + 1 ≤ ς * s)
          (h : ς * s ≤ S + l - 1 ∨ 1 / 2 * T.radius ≤ ‖p.2‖) :=
        h4 ρ (g ρ) hρ3 ((hg ρ hρ1).mono ((min_le_right _ _).trans (min_le_left _ _))) (hgv ρ hρ1)
          s p (hbox s p hs n₇ n₈ h)
      have hρ' : 0 ≤ 1 / ρ := one_div_nonneg.2 hρ0.le
      have hC₃ {x : ℝ} (hx : x ≤ C₃ / ρ + 5 * (1 / ρ)) : x ≤ C / ρ := by
        refine hx.trans (le_trans (le_of_eq ?_) (hC' (x := C₃ + 5) (by linarith [le_abs_self C₃])))
        ring
      rcases lt_or_ge (ς * s) R with h23 | h23
      · have h24 : |s| < R := by
          rw [← abs_of_nonneg (a := ς * s) (by linarith), abs_mul] at h23
          rcases hς with rfl | rfl <;> simpa using h23
        have h25 : ψ =ᶠ[𝓝 s] id := by
          filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h24)] with t ht
          exact hψ1 t (le_of_lt ht)
        have h26 : pathGradient e (fun t => θ (ψ t)) s (T p) = pathGradient e θ s (T p) := by
          rw [hθ1, h25.deriv_eq, h25.eq_of_nhds, deriv_id]
          simp
        rw [h26] at h14
        rw [h25.eq_of_nhds, id_eq] at h15
        obtain ⟨h27, h28⟩ := h22 s n₆ n₉
        rw [norm_sub_rev] at h27 h28
        have h29 := norm_add_le_of_le h14 h27
        have h30 := norm_add_le_of_le h15 h28
        rw [sub_add_sub_cancel] at h29 h30
        exact ⟨hC₃ (h29.trans (by linarith)), hC₃ (h30.trans (by linarith))⟩
      · have h24 := (hψ2 ς hς s h23).1
        have h25 : 1 / 2 * T.radius ≤ ‖p.2‖ := n₉.resolve_left (by linarith)
        obtain ⟨h26, h27⟩ := h22 (ψ s) (by linarith) (.inr h25)
        obtain ⟨h28, h29⟩ := hδ (ψ s) p h24 hp
        obtain ⟨h30, h31⟩ := h16 h23
        obtain ⟨h32, h33⟩ := h6 ρ R ς s (ψ s) (T p) hρ1 hR5 hς h23 h24
        set x := (deriv ψ s - 1) * deriv (fun s => θ s (T p)) (ψ s) with hxdef
        have h34 : ‖(2 * x : ℍ[ℝ])‖ ≤ 2 * (1 / ρ) := by
          have h35 : ∀ᶠ t in 𝓝 (ψ s), (t, p) ∈ L ∧ σ₀ t (T p) = σ t (T p) := by
            filter_upwards [Metric.closedBall_mem_nhds (ψ s) hd'] with t ht
            obtain ⟨-, -, h36, -, h37, -⟩ := hbox (ψ s) p (by linarith) n₇ n₈ (.inr h25) t p ht
              (by simpa using hd'.le)
            exact ⟨h36, h37⟩
          have h36 := h5 (ψ s) p (hR3.trans h24) h25 n₈ h35
          have h37 := h36.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
            (mul_le_mul_of_nonneg_left h24 hδ₅.le)))
              (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h36) (Real.exp_pos _)))
          have h38 : |x| ≤ 1 / ρ := by
            rw [hxdef, abs_mul]
            refine (mul_le_mul (hψ3 s).1 h37 (abs_nonneg _)
              ((abs_nonneg _).trans (hψ3 s).1)).trans (le_of_eq_of_le ?_ h9)
            rw [pow_zero, mul_one, mul_assoc]
          rw [two_mul]
          refine (norm_add_le _ _).trans ?_
          rw [Quaternion.norm_coe, Real.norm_eq_abs]
          linarith
        rw [tubeForm_const ν k ρ _ s (ψ s), hθ1, ← hxdef] at h30
        rw [← norm_spinorSMul_sub (hn1 (T p)) (norm_exp_ofReal_mul_I (θ (ψ s) (T p)))] at h29
        constructor
        · have h35 := norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le
            (norm_sub_le_of_le h30 h28) h34) h26) (h32.trans h10)
          refine hC₃ (le_trans (le_of_eq (congrArg _ ?_)) (h35.trans (by linarith)))
          noncomm_ring
        · replace h31 : ‖φ s (T p) - spinorSMul (direction he u (T p)) (exp (θ (ψ s) (T p) * I))
            (tubeSpinor κ ν k ρ (fun _ => X ^ m) (fun _ => potential κ (X ^ m)) (ψ s) p)‖ ≤ 1 / ρ :=
            h31
          have h35 := norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le h31 h29) h27)
            (h33.trans h10)
          refine hC₃ (le_trans (le_of_eq (congrArg _ ?_)) (h35.trans (by linarith)))
          abel

end SeibergWitten.VortexEnd
