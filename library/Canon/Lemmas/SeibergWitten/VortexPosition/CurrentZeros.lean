/-
The zeros of trajectories near a current with stable sheets in a flat tube.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexPosition.SequenceRoots
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeEnds

/-!
# The zeros near stable sheets

The zeros of trajectories converge to a holomorphic current. If this has stable sheets in the tube
of a closed orbit, then the zeros are everywhere as near to the sheets as where the ends begin, up
to a factor and errors that are smaller than all powers.

The manifold `Y` is in the lowest universe, `Type`, and not in an arbitrary one, as in
`HasThickLimit.exists_isFlatSection_end`.

## Main result

* `SeibergWitten.VortexPosition.HasThickLimit.exists_tube_hasRootsNear`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface (IsReebFrame orbitSpinor)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {ν : ℝ}
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {E : ℝ}
  {r a : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {p m : Set Y →₀ ℕ} {𝒞 : Set (ℝ × Y) →₀ ℕ}
  (h : HasThickLimit he u v b α E r a z p m 𝒞)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hα : IsReebFrame o he α v)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hT : T.IsAdapted he u v b)
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

open Classical in
include h hdir hn hα hb hT hν in
/-- **The zeros in a flat tube** where the limit has stable sheets: they are near the sheets
everywhere, if they are so where the ends begin. -/
theorem HasThickLimit.exists_tube_hasRootsNear {S : ℝ} {k q q' : ℕ} {as : Fin q → ℂ → ℂ}
    {as' : Fin q' → ℂ → ℂ} (hs : IsStableTube T.period (ν * T.period) S k as as')
    (hm : ∀ c x : ℂ, S < c.re → ‖x‖ < T.radius / 2 → currentWeight 𝒞 (T.flatBox ν (c, x)) =
      ({i | Fin.append (0 : Fin k → ℂ) (as · c) i = x} : Finset (Fin (k + q))).card)
    (hm' : ∀ c x : ℂ, S < c.re → ‖x‖ < T.radius / 2 → currentWeight 𝒞 (T.flatBox ν (-c, x)) =
      ({i | Fin.append (0 : Fin k → ℂ) (as' · c) i = x} : Finset (Fin (k + q'))).card)
    (hm₀ : k ≠ 0 → ∀ M : ℝ, ∃ ρ > 0, ∀ c x : ℂ, |c.re| ≤ M → ‖x‖ ≤ ρ →
      currentWeight 𝒞 (T.flatBox ν (c, x)) = ({i | (0 : Fin k → ℂ) i = x} : Finset (Fin k)).card)
    (hp : ∀ x : ℝ × ℂ, x.2 ≠ 0 → ‖x.2‖ < T.radius →
      cylinderWeight p (0, T x) = 0 ∧ cylinderWeight m (0, T x) = 0) :
    ∃ S' d d₀ C : ℝ, S < S' ∧ 0 < d₀ ∧ d₀ < d ∧ d < T.radius / 2 ∧ ∀ᶠ n in atTop,
      let w (c x : ℂ) := lineCoordinate he u v (z n) (T.flatBox ν) (fun _ => orbitSpinor 1)
        (c + a n, x)
      ∀ δ ≥ 0, (∀ c x : ℂ, S' < c.re → c.re < S' + 3 → ‖x‖ < d →
          (w c x = 0 → ‖x‖ ≤ d₀ ∨ ∃ j, ‖x - as j c‖ ≤ δ) ∧
          (w (-c) x = 0 → ‖x‖ ≤ d₀ ∨ ∃ j, ‖x - as' j c‖ ≤ δ)) →
        (∀ c : ℂ, S' < c.re →
          HasRootsNear (w c) d (C * δ + 1 / r n) (Fin.append (0 : Fin k → ℂ) (as · c)) ∧
          HasRootsNear (w (-c)) d (C * δ + 1 / r n) (Fin.append (0 : Fin k → ℂ) (as' · c))) ∧
        (k ≠ 0 → ∀ c : ℂ, |c.re| < S' + 1 → HasRootsNear (w c) d₀ (1 / r n) (0 : Fin k → ℂ)) := by
  obtain ⟨D, hD⟩ : ∃ D, D = T.radius / 4 := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    exact div_pos T.radius_pos four_pos
  obtain ⟨S', D₁, hS, hS', hD₁, hD₁D, h1, h2⟩ := hs.exists_start (D := D / 8) (by positivity)
  obtain ⟨ρ, hρ, h3⟩ : ∃ ρ > 0, k ≠ 0 → ∀ c x : ℂ, |c.re| ≤ S' + 3 + D / 8 → ‖x‖ ≤ ρ →
      currentWeight 𝒞 (T.flatBox ν (c, x)) =
        ({i | (0 : Fin k → ℂ) i = x} : Finset (Fin k)).card := by
    by_cases hk : k = 0
    · exact ⟨1, one_pos, fun hk' => absurd hk hk'⟩
    · obtain ⟨ρ, hρ, h3⟩ := hm₀ hk (S' + 3 + D / 8)
      exact ⟨ρ, hρ, fun _ => h3⟩
  obtain ⟨D₀, hD₀, h4, h5⟩ : ∃ D₀, 0 < D₀ ∧ 2 * D₀ ≤ D₁ ∧ 2 * D₀ ≤ ρ :=
    ⟨min (D₁ / 2) (ρ / 2), by positivity, by linarith [min_le_left (D₁ / 2) (ρ / 2)],
      by linarith [min_le_right (D₁ / 2) (ρ / 2)]⟩
  -- the sections
  obtain ⟨K₁, hK₁, hw₁⟩ := h.exists_isFlatSection_end hdir hn hα hb hT hν hs.isSheets
    (fun c hc => (hs.ne_zero c hc).1) (k := k) (.inl rfl) hD0 (by linarith)
    (fun c x hc hx => by simpa using hm c x hc (by linarith)) hp hS fun c hc => (h1 c hc).1
  obtain ⟨K₂, hK₂, hw₂⟩ := h.exists_isFlatSection_end hdir hn hα hb hT hν hs.isSheets_neg
    (fun c hc => (hs.ne_zero c hc).2) (k := k) (.inr rfl) hD0 (by linarith)
    (fun c x hc hx => by simpa using hm' c x hc (by linarith)) hp hS fun c hc => (h1 c hc).2
  have hs1 : {c : ℂ | S' < ((1 : ℝ) * c : ℂ).re} = {c | S' < c.re} := by simp
  have hs2 : {c : ℂ | S' < ((-1 : ℝ) * c : ℂ).re} = {c | c.re < -S'} := by simp [lt_neg]
  rw [hs1] at hw₁
  rw [hs2] at hw₂
  -- the zeros where the ends begin
  have hroots (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ c : ℂ, S' < c.re → c.re < S' + 3 →
      HasRootsNear (fun x => lineCoordinate he u v (fun t => z n (t + a n)) (T.flatBox ν)
        (fun _ => orbitSpinor 1) (c, x)) (3 / 4 * D) ε (Fin.append (0 : Fin k → ℂ) (as · c)) ∧
      HasRootsNear (fun x => lineCoordinate he u v (fun t => z n (t + a n)) (T.flatBox ν)
        (fun _ => orbitSpinor 1) (-c, x)) (3 / 4 * D) ε
          (Fin.append (0 : Fin k → ℂ) (as' · c)) := by
    have h6 := h.eventually_hasRootsNear_append hdir hn hα hT hν hs.isSheets
      (fun c hc => (hs.ne_zero c hc).1) (k := k) (.inl rfl) (R := 3 / 4 * D) (R' := D / 8)
      (by linarith) (by positivity) (by linarith)
      (fun c x hc hx => by simpa using hm c x hc (by linarith)) (s := S') (t := S' + 3)
      (by linarith) (by linarith) (fun c hc => (h1 c (by linarith)).1) hε
    have h7 := h.eventually_hasRootsNear_append hdir hn hα hT hν hs.isSheets_neg
      (fun c hc => (hs.ne_zero c hc).2) (k := k) (.inr rfl) (R := 3 / 4 * D) (R' := D / 8)
      (by linarith) (by positivity) (by linarith)
      (fun c x hc hx => by simpa using hm' c x hc (by linarith)) (s := S') (t := S' + 3)
      (by linarith) (by linarith) (fun c hc => (h1 c (by linarith)).2) hε
    filter_upwards [h6, h7] with n g1 g2 c hc hc'
    simp only [lineCoordinate_flatBox_comp_add]
    exact ⟨by simpa using g1 c ⟨hc.le, hc'.le⟩, by simpa using g2 c ⟨hc.le, hc'.le⟩⟩
  obtain ⟨C, hC⟩ := hs.exists_eventually_hasRootsNear (by linarith) hS'.le hD₀ (D := D)
    (by linarith) (fun c hc hc' =>
      ⟨fun i => ⟨h4.trans ((h2 c hc hc').1 i), (h1 c (by linarith)).1 i⟩,
        fun i => ⟨h4.trans ((h2 c hc hc').2 i), (h1 c (by linarith)).2 i⟩⟩) h.tendsto_atTop
    ⟨K₁, hK₁, hw₁⟩ ⟨K₂, hK₂, hw₂⟩
    (fun hk => h.exists_isFlatSection_core hdir hn hα hb hT hν hD₀ (by linarith) (M := S' + 3)
      (by linarith) (fun c x hc hx => h3 hk c x (by linarith) (by linarith)) hp)
    (.of_forall fun n c x hx =>
      have hx' : ‖x‖ < T.radius := (mem_ball_zero_iff.1 hx).trans (by linarith)
      ⟨lineCoordinate_flatBox_add_period _ _ hx', fun y =>
        lineConnection_flatBox_add_period _ _ hx' y⟩) hroots
  refine ⟨S', 5 / 8 * D, 5 / 8 * D₀, C, by linarith, by positivity, by linarith, by linarith, ?_⟩
  simpa only [lineCoordinate_flatBox_comp_add] using hC

end SeibergWitten.VortexPosition
