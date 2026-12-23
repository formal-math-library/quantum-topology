/-
The fields in one tube near an orbit that nearly solve the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreField
import Canon.Lemmas.SeibergWitten.VortexEnd.EndPatch

/-!
# The fields in one tube

A current can contain cylinders over a closed orbit with multiplicities, and have ends with many
sheets at the orbit. We describe the fields that replace the explicit field of its normal section
there, and compare them with each other and with the explicit field.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_endPatch`: the fields near an end.
* `SeibergWitten.VortexEnd.IsTubeSection.exists_corePatch`: the fields near a multiple cylinder.
-/

open Complex Filter Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}

/-- **Fields near an end with many sheets**, some of which may lie on the core. -/
theorem IsSheets.exists_endPatch (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hT : T.IsAdapted he u v b₀) {κ ν : ℝ} (hκ : 0 < κ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {f : ℂ → ℝ} (hf : IsProfile κ f) {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) {S₁ : ℝ} {m k : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets T.period (ς * ν * T.period) S₁ a) {ε l : ℝ} (hε : 0 < ε) (hl : 0 ≤ l)
    (hk : 1 < k → ∃ J : Finset (Fin m), J.card = k ∧ (∀ j ∈ J, ∀ b : ℂ, S₁ < b.re → a j b = 0) ∧
      ∃ S₀, S₁ ≤ S₀ ∧ ∀ S₂, ∃ d > 0, ∀ j ∉ J, ∀ b : ℂ, S₀ < b.re → b.re < S₂ → d ≤ ‖a j b‖) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ {r j j' c : ℝ} {Ω : Set (ℝ × Y)} {L L' : Set (ℝ × ℝ × ℂ)}
      {σ σ₀ P B : ℝ → Y → ℍ[ℝ]} {w w' : Fin 3 → Y → ℍ[ℝ]} {θ θ' h h' : ℝ → Y → ℝ},
      0 < r → r ≤ r₀ → 0 < c → IsNormalSection he u (fun _ => v) Ω σ P B →
      (∀ j, HasEnd e (w j) (fun s => ![σ, P, B] j (-s)) ∧ HasEnd e (w' j) (![σ, P, B] j)) →
      IsTubeSection he u T ν ς j a L σ₀ θ h →
      (∀ s p, S - 2 ≤ ς * s → ‖p.2‖ ≤ 3 / 4 * T.radius →
        ς * s ≤ S + l + 2 ∨ 2 / 5 * T.radius ≤ ‖p.2‖ → (s, p) ∈ L ∧ ((1 < k → 3 / 4 * r ≤ ‖p.2‖) →
          (s, T p) ∈ Ω ∧ σ₀ s (T p) = σ s (T p) ∧
            (c ≤ ‖σ s (T p)‖ ∨ pathDirac he u P σ s (T p) = 0 ∧ B s (T p) = 0))) →
      (1 < k → IsTubeSection he u T ν 1 j' (fun _ : Fin k => 0) L' σ₀ θ' h' ∧
        ∀ s p, |s| ≤ S + l + 2 → ‖p.2‖ ≤ 3 * r → (s, p) ∈ L') →
      ∃ K, ∀ τ : ℝ, 0 < τ → ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ (g : ℂ → ℂ → ℝ) (A φ : ℝ → Y → ℍ[ℝ]),
        IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g ∧
        IsEndVortex κ ρ S (sheetPolynomial ρ a) g ∧
        IsNearTubeField he u T κ ν ρ (C / ρ) K {q | S < ς * q.1 ∧ ‖q.2.2‖ < 2 / 3 * T.radius}
          (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) A φ ∧
        (∀ s p, ρ ^ τ ≤ ς * s → ‖p.2‖ < T.radius →
          A s (T p) = A (ς * ρ ^ τ) (T p) ∧ φ s (T p) = φ (ς * ρ ^ τ) (T p)) ∧
        ∀ s p, S - 1 < ς * s → ‖p.2‖ < 2 / 3 * T.radius →
          ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => A q.1 q.2) (s, T p) ∧
          ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => φ q.1 q.2) (s, T p) ∧
          (‖A s (T p)‖ ≤ C * ρ ∧ ‖φ s (T p)‖ ≤ C * ρ) ∧
          ‖pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) A φ s (T p)‖ ≤ C / ρ ∧
          ((1 < k → r ≤ ‖p.2‖) → ς * s ≤ S + l ∨ 1 / 2 * T.radius ≤ ‖p.2‖ →
            ‖A s (T p) - vortexForm he u (fun _ => v) f ρ P σ s (T p)‖ ≤ C / ρ ∧
              ‖φ s (T p) - vortexSpinor κ f ρ σ B s (T p)‖ ≤ C / ρ) ∧
          (1 < k → ς * s < S + l + 1 → ‖p.2‖ < 2 * r →
            ‖A s (T p) - (tubeForm ν j' ρ (fun _ => potential κ (X ^ k)) s p -
                2 * pathGradient e θ' s (T p))‖ ≤ C / ρ ∧
              ‖φ s (T p) - spinorSMul (direction he u (T p)) (exp (θ' s (T p) * I))
                (tubeSpinor κ ν j' ρ (fun _ => X ^ k) (fun _ => potential κ (X ^ k)) s p)‖ ≤
                  C / ρ) := by
  obtain ⟨S₀, g, hS₀, hg, hE⟩ := ha.exists_endField hn hn1 hv hv1 hT hκ hν hf hς
    (lt_min hε one_pos)
  obtain ⟨S₃, hS₃, hJ⟩ : ∃ S₃, S₁ ≤ S₃ ∧ ∀ S₂, ∃ d > 0, 1 < k → ∃ J : Finset (Fin m), J.card = k ∧
      (∀ j ∈ J, ∀ b : ℂ, S₃ < b.re → a j b = 0) ∧
        ∀ j ∉ J, ∀ b : ℂ, S₃ < b.re → b.re < S₂ → d ≤ ‖a j b‖ := by
    by_cases h : 1 < k
    · obtain ⟨J, hJ, hJ0, S₃, hS₃, hJd⟩ := hk h
      refine ⟨S₃, hS₃, fun S₂ => (hJd S₂).imp fun d hd => ⟨hd.1, fun _ => ⟨J, hJ, fun j hj b hb =>
        hJ0 j hj b (hS₃.trans_lt hb), hd.2⟩⟩⟩
    · exact ⟨S₁, le_rfl, fun _ => ⟨1, one_pos, fun h' => absurd h' h⟩⟩
  have hr0 := T.radius_pos
  refine ⟨max (max S₀ S₃ + 2) 2, fun S hS => ?_⟩
  obtain ⟨hS, hS2⟩ := max_le_iff.1 hS
  obtain ⟨d, hd, hJ⟩ := hJ (S + l + 3)
  refine ⟨min (d / 4) (min (1 / 2) (T.radius / 6)), by positivity, ?_⟩
  intro r j j' c Ω L L' σ σ₀ P B w w' θ θ' h h' hr hr' hc hσ hw hθ hQ hcore
  obtain ⟨hrd, hr1, hrT⟩ := (le_min_iff.1 hr').imp_right le_min_iff.1
  obtain ⟨hS4, hS5⟩ : S₀ ≤ S - 2 ∧ S₃ ≤ S - 2 :=
    ⟨by linarith [le_max_left S₀ S₃], by linarith [le_max_right S₀ S₃]⟩
  obtain ⟨r', d', hd', hrd1, hrd2⟩ : ∃ r' d' : ℝ, 0 < d' ∧
      (∀ x, r' ≤ x → 1 < k → 3 / 4 * r ≤ x) ∧ ∀ x, 0 ≤ x → (1 < k → r ≤ x) → r' + d' ≤ x := by
    by_cases h : 1 < k
    · exact ⟨3 / 4 * r, r / 4, by positivity, fun x hx _ => hx, fun x _ hx => by linarith [hx h]⟩
    · exact ⟨-1, 1, one_pos, fun x hx h' => absurd h' h, fun x hx _ => by linarith⟩
  obtain ⟨K, hK⟩ := hE (S := S - 2) (l := l + 4) (r := r') hS4 hc hd' hσ hw hθ
    fun s p h1 h2 h3 h4 => by
      obtain ⟨h5, h6⟩ := hQ s p h1 h3 (h4.imp_left fun h => by linarith)
      exact ⟨h5, h6 (hrd1 _ h2)⟩
  refine ⟨max K |j|, fun τ hτ => ?_⟩
  obtain ⟨C₁, ρ₁, h1⟩ := hK τ (S + l + 2) hτ
  have habs {t M : ℝ} (h1 : -M ≤ ς * t) (h2 : ς * t ≤ M) : |t| ≤ M := by
    rw [abs_le]
    rcases hς with rfl | rfl <;> constructor <;> linarith
  obtain ⟨C₂, ρ₂, h2⟩ : ∃ C₂ ρ₂ : ℝ, 1 < k → ∀ (ρ : ℝ) (g : ℂ → ℂ → ℝ), ρ₂ ≤ ρ →
      IsNearPotential κ ρ T.period (ς * ν * T.period) (S - 2) 1 (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ (S - 2) (sheetPolynomial ρ a) g → ∀ s p, S - 1 < ς * s →
      ς * s < S + l + 1 → ‖p.2‖ < 2 * r →
      ‖tubeForm ν j ρ (fun b => g (ς * b)) s p - 2 * pathGradient e θ s (T p) -
          (tubeForm ν j' ρ (fun _ => potential κ (X ^ k)) s p -
            2 * pathGradient e θ' s (T p))‖ ≤ C₂ / ρ ∧
        ‖spinorSMul (direction he u (T p)) (exp (θ s (T p) * I)) (tubeSpinor κ ν j ρ
            (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p) -
          spinorSMul (direction he u (T p)) (exp (θ' s (T p) * I)) (tubeSpinor κ ν j' ρ
            (fun _ => X ^ k) (fun _ => potential κ (X ^ k)) s p)‖ ≤ C₂ / ρ := by
    by_cases h : 1 < k
    · obtain ⟨J, hJk, hJ0, hJd⟩ := hJ h
      obtain ⟨C₂, ρ₂, h2⟩ := hθ.exists_norm_sub_core_le hn1 hT hκ hν (S := S - 2)
        (S' := S + l + 3) (d := 2 * r) hς (ha.mono (hS₃.trans hS5)) (by positivity) hJk
        (fun i hi b hb => hJ0 i hi b (hS5.trans_lt hb))
        (fun i hi b hb hb' => le_trans (by linarith) (hJd i hi b (hS5.trans_lt hb) hb'))
        (hcore h).1
      refine ⟨C₂, ρ₂, fun _ ρ g hρ hg hgv s p hs hs' hp => h2 ρ g hρ hg hgv s p (by linarith)
        (by linarith) hp (by linarith) ?_⟩
      filter_upwards [(continuous_const.mul continuous_fst).continuousAt.eventually
        (Ioo_mem_nhds (by linarith : S - 2 < ς * s) (by linarith : ς * s < S + l + 2)),
        continuous_snd.snd.norm.continuousAt.eventually (gt_mem_nhds hp)] with x hx hxr
      obtain ⟨hx1, hx2⟩ : S - 2 < ς * x.1 ∧ ς * x.1 < S + l + 2 := hx
      exact ⟨(hQ x.1 x.2 hx1.le (by linarith) (.inl hx2.le)).1,
        (hcore h).2 x.1 x.2 (habs (by linarith) (by linarith)) (by linarith)⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  refine ⟨|C₁| + |C₂|, max (max ρ₁ ρ₂) 1, fun ρ hρ => ?_⟩
  obtain ⟨⟨hρ1, hρ2⟩, hρ3⟩ := (max_le_iff.1 hρ).imp_left max_le_iff.1
  have hρ0 : 0 < ρ := one_pos.trans_le hρ3
  obtain ⟨ϑ, A, φ, h3, h4, h5, h6, h7⟩ := h1 ρ hρ1
  obtain ⟨h8, h9⟩ := hg ρ hρ3
  have hC₁ : C₁ / ρ ≤ (|C₁| + |C₂|) / ρ :=
    div_le_div_of_nonneg_right (by linarith [le_abs_self C₁, abs_nonneg C₂]) hρ0.le
  refine ⟨g ρ, A, φ, (h8.mono (min_le_left _ _)).restrict (by linarith),
    fun b z hb => h9 b z (by linarith), ⟨j, ϑ, le_max_right _ _, fun b => ?_, h3, fun l hl s y =>
      (h4 l hl s y).trans (le_max_left _ _), fun s p hp => ?_⟩, h6, fun s p hs hp => ?_⟩
  · rw [(monic_sheetPolynomial ρ a _).2]
    exact hθ.exp_eq
  · obtain ⟨h10, h11⟩ := (h7 s p (by linarith [hp.1]) (by linarith [hp.2])).2.2.1
    exact ⟨h10.trans hC₁, h11.trans hC₁⟩
  · obtain ⟨h10, h11, ⟨h12, h13⟩, ⟨h14, h15⟩, h16, h17⟩ := h7 s p (by linarith) (by linarith)
    refine ⟨h10, h11, ⟨h14.trans ?_, h15.trans ?_⟩, h16.trans hC₁, fun h18 h19 => ?_,
      fun h18 h19 h20 => ?_⟩
    · gcongr
      linarith [le_abs_self C₁, abs_nonneg C₂]
    · gcongr
      linarith [le_abs_self C₁, abs_nonneg C₂]
    · obtain ⟨h20, h21⟩ := h17 (by linarith) (hrd2 _ (norm_nonneg _) h18) hp.le
        (h19.imp_left fun h => by linarith)
      exact ⟨h20.trans hC₁, h21.trans hC₁⟩
    · obtain ⟨h21, h22⟩ := h2 h18 ρ (g ρ) hρ2 ((h8.mono (min_le_right _ _)).restrict hS4)
        (fun b z hb => h9 b z (hS4.trans_lt hb)) s p hs h19 h20
      have h23 : |s| < S + l + 2 :=
        (habs (by linarith) h19.le).trans_lt (by linarith)
      have h24 : ∀ᶠ q : ℝ × Y in 𝓝 (s, T p), ϑ q.1 q.2 = θ q.1 q.2 :=
        (continuous_fst.abs.continuousAt.eventually (gt_mem_nhds h23)).mono fun q hq =>
          h5 q.1 q.2 (le_of_lt hq)
      have h25 : pathGradient e ϑ s (T p) = pathGradient e θ s (T p) := by
        simp only [pathGradient, VortexSurface.pathDeriv_congr h24]
      rw [h25] at h12
      rw [h5 s _ h23.le] at h13
      have h26 := norm_add_le_of_le h12 h21
      have h27 := norm_add_le_of_le h13 h22
      rw [sub_add_sub_cancel, ← add_div] at h26 h27
      have h28 : (C₁ + C₂) / ρ ≤ (|C₁| + |C₂|) / ρ := div_le_div_of_nonneg_right
        (add_le_add (le_abs_self _) (le_abs_self _)) hρ0.le
      exact ⟨h26.trans h28, h27.trans h28⟩

/-- **Fields near a multiple core.** -/
theorem IsTubeSection.exists_corePatch (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hT : T.IsAdapted he u v b₀) {κ ν : ℝ} (hκ : 0 < κ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {f : ℂ → ℝ} (hf : IsProfile κ f) {k : ℕ}
    {S r j : ℝ} {L : Set (ℝ × ℝ × ℂ)} {Ω : Set (ℝ × Y)} {σ σ₀ P B : ℝ → Y → ℍ[ℝ]}
    {θ h : ℝ → Y → ℝ} (hr : 0 < r) (hrT : 3 * r < T.radius)
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B)
    (hθ : IsTubeSection he u T ν 1 j (fun _ : Fin k => 0) L σ₀ θ h)
    (hQ : ∀ s p, |s| ≤ S + 2 → 3 / 4 * r ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 * r →
      (s, p) ∈ L ∧ (s, T p) ∈ Ω ∧ σ₀ s (T p) = σ s (T p)) :
    ∃ K C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ A φ : ℝ → Y → ℍ[ℝ],
      IsNearTubeField he u T κ ν ρ 0 K {q | |q.1| < S ∧ ‖q.2.2‖ < 2 * r} (fun _ => X ^ k)
        (fun _ => potential κ (X ^ k)) A φ ∧
      ∀ s p, |s| < S + 1 → ‖p.2‖ < 2 * r →
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => A q.1 q.2) (s, T p) ∧
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => φ q.1 q.2) (s, T p) ∧
        (A s (T p) = tubeForm ν j ρ (fun _ => potential κ (X ^ k)) s p -
            2 * pathGradient e θ s (T p) ∧
          φ s (T p) = spinorSMul (direction he u (T p)) (exp (θ s (T p) * I))
            (tubeSpinor κ ν j ρ (fun _ => X ^ k) (fun _ => potential κ (X ^ k)) s p)) ∧
        (‖A s (T p)‖ ≤ C * ρ ∧ ‖φ s (T p)‖ ≤ C * ρ) ∧
        pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) A φ s (T p) = 0 ∧
        (r ≤ ‖p.2‖ → ‖A s (T p) - vortexForm he u (fun _ => v) f ρ P σ s (T p)‖ ≤ C / ρ ∧
          ‖φ s (T p) - vortexSpinor κ f ρ σ B s (T p)‖ ≤ C / ρ) := by
  obtain ⟨K, hK⟩ := hθ.exists_abs_pathDerivs_le
  obtain ⟨C, ρ₀, h1⟩ := hθ.exists_coreField hn hn1 hv hv1 hT hκ hν hf (S := S + 2)
    (r := 3 / 4 * r) (d := min 1 (r / 4)) (by positivity) (by linarith) (by positivity) hσ
    fun s p h1 h2 h3 => hQ s p h1 h2 (by linarith)
  refine ⟨max K |j|, C, ρ₀, fun ρ hρ => ?_⟩
  obtain ⟨A, φ, h2⟩ := h1 ρ hρ
  have h3 := min_le_left 1 (r / 4)
  have h4 := min_le_right 1 (r / 4)
  refine ⟨A, φ, ⟨j, θ, le_max_right _ _, fun _ => ?_, hθ.contMDiff_phase, fun l hl s y =>
    (hK l hl s y).trans (le_max_left _ _), fun s p hp => ?_⟩, fun s p hs hp => ?_⟩
  · rw [natDegree_X_pow]
    exact hθ.exp_eq
  · obtain ⟨h5, h6⟩ := (h2 s p (by linarith [hp.1]) (by linarith [hp.2])).2.2.1
    rw [h5, h6, sub_self, sub_self, norm_zero]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨h5, h6, h7, h8, h9, h10⟩ := h2 s p (by linarith) (by linarith)
    exact ⟨h5, h6, h7, h8, h9, fun h => h10 (by linarith) (by linarith) (by linarith)⟩

end SeibergWitten.VortexEnd
