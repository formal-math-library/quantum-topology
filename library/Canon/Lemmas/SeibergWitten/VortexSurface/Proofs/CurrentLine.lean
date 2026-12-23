/-
The flow lines of rigid currents.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.RigidEnds
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentOnto
import Canon.Lemmas.SeibergWitten.VortexPosition.Proofs.NearLines
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.StartLine
import Canon.Lemmas.SeibergWitten.VortexSurface.UniqueLine

/-!
# The flow lines of rigid currents

For large perturbations there is one flow line of the Seiberg-Witten equations near each rigid
current of a contact form, up to gauge transformations and shifts of the time. It is near
approximate solutions with vortices along the current, whose constants are as good as one wishes.

## Main results

* `SeibergWitten.VortexSurface.IsFlatPath.exists_isNearbyLine`: the flow line and the approximate
  solutions.
* `SeibergWitten.VortexSurface.IsFlatPath.exists_isCurrentLine`: the flow line.
-/

open EmbeddedContact Filter MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type}
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {deg : GeneratorBelow α Γ L → ℤ}

/-- Subsequences have the same limit. -/
theorem HasCurrentLimit.comp {r : ℕ → ℝ} {y : ℕ → ℝ → MonopoleFloer.Field Y} {p m : Set Y →₀ ℕ}
    {𝒞 : Set (ℝ × Y) →₀ ℕ} (h : HasCurrentLimit P α' v r y p m 𝒞) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    HasCurrentLimit P α' v (r ∘ φ) (y ∘ φ) p m 𝒞 := by
  obtain ⟨c, τ, a, h1, h2⟩ := h
  exact ⟨c ∘ φ, τ ∘ φ, a ∘ φ, fun n => h1 (φ n), h2.comp hφ⟩

variable [Fintype ι] (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
  (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁)
  (hL' : ∀ q : ι → ℕ, ∑ i, q i * (T i).period ≠ L) (hc : IsZeroEnergy P α' v c)
  (hx : IsVortexFamily P α' v c T g x deg) {d : FarFloer.Taubes.OrientationData α J}
  (hJ : IsRegularStructure α J)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card)

include hα hn hP hL hc hx hJ

/-- **The flow line near a rigid current** is near approximate solutions with good constants. -/
theorem IsFlatPath.exists_isNearbyLine [MeasurableSpace Y] [BorelSpace Y] {ν : ι → ℝ}
    {a : (i : ι) → Fin ((R.lower k).1.1 (T i).orbit) → ℂ → ℂ}
    {a' : (i : ι) → Fin ((R.upper k).1.1 (T i).orbit) → ℂ → ℂ} {s s' : Y → ℍ[ℝ]}
    {σ : ℝ → Y → ℍ[ℝ]} (hσ : IsCurrentSection (P.isLocalFrameOn 0) (P.datum 0).field v T
      (fun i => (R.current k).rest (T i).orbit) (fun i => (R.lower k).1.1 (T i).orbit)
      (fun i => (R.upper k).1.1 (T i).orbit) ν (R.current k).graphCurve.image a a' s s' σ)
    {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) : ∃ N : ℝ, 1 ≤ N ∧
    ∀ (S₁ l₁ ε₁ τ₁ : ℝ) (r₁ : ℝ → ℝ → ℝ), 0 < ε₁ → 0 < τ₁ → (∀ S l, 0 < r₁ S l) →
    ∃ (S l r δ ε M τ : ℝ) (σ' P' B' : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y)
      (R' : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A φ : ℝ → ℝ → Y → ℍ[ℝ]) (n : ℝ → ℝ → Y → Fin 3 → ℝ)
      (z : ℝ → ℝ → MonopoleFloer.Field Y),
      S₁ ≤ S ∧ l₁ ≤ l ∧ r ≤ r₁ S l ∧ ε ≤ ε₁ ∧ 0 < τ ∧ τ ≤ τ₁ ∧
      let he := P.isLocalFrameOn 0
      let u := (P.datum 0).field
      let k' (i : ι) := (R.current k).rest (T i).orbit
      let q (i : ι) := (R.lower k).1.1 (T i).orbit
      let q' (i : ι) := (R.upper k).1.1 (T i).orbit
      IsNormalTube he u v T k' q q' ν a a' S l r δ σ' P' B' foot R' ∧
      IsPositiveMultiple (simpleRegion T k' q q' (S + 2 * l) r (1 / 2)) ε σ σ' ∧
      (∀ᶠ ρ in atTop,
        IsStart he u v T k' q q' ν (1 / 2) ρ S (2 * l) r (ρ ^ (τ - 1)) ε M f σ' P' B' a a' (A ρ)
          (φ ρ) ∧
        IsApproximateLine he u (fun _ => v) (n ρ) τ ρ (fun _ y => ρ ^ 2 • v y) (A ρ) (φ ρ) ∧
        ∃ V, IsNearbyLine he u (fun _ => v) (n ρ) (N * τ) ρ (fun _ _ => 1) (fun _ y => ρ ^ 2 • v y)
          (A ρ) (φ ρ) V (z (ρ ^ 2))) ∧
      IsCurrentLine P α' v x (R.upper k) (R.lower k) (R.current k).toCurrent z ∧
      ∀ (r : ℕ → ℝ) (y : ℕ → ℝ → MonopoleFloer.Field Y), Tendsto r atTop atTop →
        (∀ n, ∃ f, IsLineBetween P (r n) (x (r n) (R.lower k)) (x (r n) (R.upper k)) f (y n)) →
        HasCurrentLimit P α' v r y (R.upper k).1.1 (R.lower k).1.1 (R.current k).toCurrent →
          ∀ᶠ n in atTop, IsSameLine P (r n) (y n) (z (r n)) := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  borelize Y
  have hpm : R.upper k ≠ R.lower k := fun h =>
    (R.current k).ne hα hn (P.isLocalFrameOn 0) hJ (congrArg (fun m => m.1.1) h)
  obtain ⟨K, h1⟩ := hσ.exists_isUniformlyOnto (b := 0) (P.datum 0).contMDiff_field
    (P.datum 0).field_ne_zero hα hJ.isCompatibleStructure hP.isReebFrame contMDiff_const
    (by norm_num) hf hx.isRadialVortex hP.isAdapted hP.isFlatBelow (R.current k)
  obtain ⟨N, hN, h2⟩ := hP.exists_isCurrentLine_of_isApproximateLine hα hn hL hc hx
    (R.current k) hpm hσ hJ.isCompatibleStructure
  obtain ⟨S₂, l₂, ε₂, τ₂, r₂, hε₂, hτ₂, hr₂, h3⟩ := hP.exists_isSameLine_of_norm_sub_le hα hn
    hx (R.current k) (VortexPosition.exists_forall_curveDeriv_ne hα hn hP hL hJ R k) hσ hN K hf
  refine ⟨N, hN, fun S₁ l₁ ε₁ τ₁ r₁ hε₁ hτ₁ hr₁ => ?_⟩
  obtain ⟨S, l, r, δ, ε, M, σ', P', B', w, w', foot, R', hS, hl, hr, hε, hε', hT, hσ', hw, hs,
    h4⟩ := h1 (max S₁ S₂) (max l₁ l₂) (min ε₁ ε₂) (fun S l => min (r₁ S l) r₂)
      (lt_min hε₁ hε₂) fun S l => lt_min (hr₁ S l) hr₂
  obtain ⟨hS₁, hS₂⟩ := max_le_iff.1 hS
  obtain ⟨hl₁, hl₂⟩ := max_le_iff.1 hl
  obtain ⟨hε₁', hε₂'⟩ := le_min_iff.1 hε'
  obtain ⟨hr₁', hr₂'⟩ := le_min_iff.1 hr
  obtain ⟨τ, hτ, hτ₁', hτ₂', hNτ⟩ : ∃ τ > 0, τ ≤ τ₁ ∧ τ ≤ τ₂ ∧ N * τ ≤ 1 / 4 :=
    ⟨min (min τ₁ τ₂) (1 / 4 / N), lt_min (lt_min hτ₁ hτ₂) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)⟩
  obtain ⟨A, φ, n, hA, hv⟩ := h4 τ hτ (by nlinarith)
  have h5 (ρ : ℝ) : 2 * (1 / 2) * ρ ^ 2 = ρ ^ 2 := by ring
  simp only [h5, Pi.zero_apply, sub_zero] at hA hv
  have h7 := hA.mono fun ρ ⟨h7, h8, h9, h10, h11⟩ => And.intro h7
    (⟨h7.contMDiff_form, h7.contMDiff_spinor, h8, h9, h10, h11⟩ : IsApproximateLine
      (P.isLocalFrameOn 0) (P.datum 0).field (fun _ => v) (n ρ) τ ρ (fun _ y => ρ ^ 2 • v y) (A ρ)
        (φ ρ))
  obtain ⟨z, hz, hz'⟩ := h2 τ A φ n hτ hNτ (h7.mono fun ρ h => h.2) fun δ hδ => by
    filter_upwards [hv δ hδ, eventually_ge_atTop 0] with ρ h8 h9
    rwa [Real.sqrt_sq h9] at h8
  refine ⟨S, l, r, δ, ε, M, τ, σ', P', B', foot, R', A, φ, n, z, hS₁, hl₁, hr₁', hε₁', hτ, hτ₁', hT,
    hσ', ?_, hz, fun r y hr hy hlim => ?_⟩
  · filter_upwards [h7, hz'] with ρ h8 h9 using ⟨h8.1, h8.2, h9⟩
  obtain ⟨ε', hε', h8⟩ := h3 hS₂ hl₂ hr₂' hε₂' hT hσ' (hw 0).1 (hw 0).2 hs M τ A φ n z hτ hτ₂' h7
    (hz.eventually_isLineBetween.mono fun _ h => h.1) hz'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hr.eventually hz.eventually_isLineBetween)
  have h9 := hr.comp (tendsto_add_atTop_nat N₀)
  have hN₀ (n : ℕ) := (hN₀ (n + N₀) (Nat.le_add_left _ _)).1
  have hlim := hlim.comp (φ := (· + N₀)) fun _ _ h => by simpa using h
  choose f' hf' using fun n => hy (n + N₀)
  have h10 := VortexPosition.eventually_exists_norm_sub_le hα hn hP hL hJ R k hc hx h9
    (fun n => ⟨_, hf' n⟩) hlim (fun n => ⟨1, hN₀ n⟩) (hz.hasCurrentLimit _ h9 hN₀) hε'
  obtain ⟨c', τ', b, hτ', hlim⟩ := hlim
  have h11 := hP.eventually_flow_eq_sum hα hJ.isCompatibleStructure hL hc hx (I := fun _ => 1) h9
    hf' (fun n => ⟨(hτ' n).1, (hτ' n).2.2⟩) hlim rfl rfl fun i => by
      fin_cases i
      exact (R.current k).hasTamedIndex
  rw [← map_add_atTop_eq_nat N₀, eventually_map]
  filter_upwards [h9.eventually h8, h10, h11] with n h8 h10 h11
  refine h8 _ ?_ h10
  simpa [h11] using hf' n

include hL' in
/-- **Each rigid current has one flow line**, for large perturbations. -/
theorem IsFlatPath.exists_isCurrentLine :
    ∃ z : ℝ → ℝ → MonopoleFloer.Field Y,
      IsCurrentLine P α' v x (R.upper k) (R.lower k) (R.current k).toCurrent z ∧
      ∀ (r : ℕ → ℝ) (y : ℕ → ℝ → MonopoleFloer.Field Y), Tendsto r atTop atTop →
        (∀ n, ∃ f, IsLineBetween P (r n) (x (r n) (R.lower k)) (x (r n) (R.upper k)) f (y n)) →
        HasCurrentLimit P α' v r y (R.upper k).1.1 (R.lower k).1.1 (R.current k).toCurrent →
          ∀ᶠ n in atTop, IsSameLine P (r n) (y n) (z (r n)) := by
  borelize Y
  obtain ⟨ν, a, a', s, s', σ, hσ⟩ := hP.exists_isCurrentSection hα hL hL' hc hx (R.current k)
  obtain ⟨f, hf⟩ := exists_isProfile (κ := 1 / 2) (by norm_num)
  obtain ⟨N, hN, h1⟩ := hP.exists_isNearbyLine hα hn hL hc hx hJ R k hσ hf
  obtain ⟨S, l, r, δ, ε, M, τ, σ', P', B', foot, R', A, φ, n, z, -, -, -, -, -, -, -, -, -, hz⟩ :=
    h1 0 0 1 1 (fun _ _ => 1) one_pos one_pos fun _ _ => one_pos
  exact ⟨z, hz⟩

end SeibergWitten.VortexSurface
