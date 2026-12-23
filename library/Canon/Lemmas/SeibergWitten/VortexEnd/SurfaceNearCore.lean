/-
Solutions of the Seiberg-Witten equations near a surface in the tubes of its orbits.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.LocalPhases
import Canon.Lemmas.SeibergWitten.VortexEnd.RigidSurface
import Canon.Lemmas.SeibergWitten.VortexPosition.LongerTube
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeLimit
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeSurface
import Canon.Lemmas.SeibergWitten.VortexPosition.LaterTube
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Solutions near the orbits

Near the orbits the zeros of solutions are as near to a rigid surface as far from them, and two
solutions whose zeros are near the surface differ by phases.

## Main results

* `SeibergWitten.VortexEnd.StillSet.IsRigidSurface.exists_isNearOver_core`: the positions.
* `SeibergWitten.VortexEnd.StillSet.IsRigidSurface.exists_hasPhaseNear_core`: the phases.
-/

open Complex EmbeddedContact.Ends Filter Manifold Metric MonopoleFloer
open FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open SeibergWitten.MovingPath (CountsOneOver HaveBoundsOver IsNearOver IsSteadySurface)
open SeibergWitten.MovingPath (exists_le_dist zeroSet)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Parts of a tube are compact. -/
private theorem isCompact_image_tube {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (T : LinearTube e) {C : Set ℂ} (hC : IsCompact C) (hCT : C ⊆ ball 0 T.radius) :
    IsCompact (T '' {p | p.2 ∈ C}) := by
  have h1 (x : ℂ) (hx : x ∈ C) : ‖x‖ < T.radius := mem_ball_zero_iff.1 (hCT hx)
  have h2 : T '' {p | p.2 ∈ C} = T '' (Icc 0 T.period ×ˢ C) := by
    refine (image_mono fun p hp => hp.2).antisymm' ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs, h2⟩ := T.exists_mem_Icc_forall_apply_eq p.1
    exact ⟨(s, p.2), ⟨hs, hp⟩, h2 _ (h1 _ hp)⟩
  rw [h2]
  exact (isCompact_Icc.prod hC).image_of_continuousOn
    (T.contMDiffOn.continuousOn.mono fun p hp => h1 _ hp.2)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J} {χ : J → Y → ℝ}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]} {q : ℕ} {b : Fin q → ℝ → ℝ}
  {η : Fin q → Y → Fin 3 → ℝ} (hR : N.IsRigidSurface χ v T k m m' ν V Z σ b η)
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ) {O : Set Y}
  (hTO : ∀ i, (T i).image (T i).radius ⊆ O)

include h in
omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The surface in a tube. -/
theorem StillSet.HasSurface.mem_surface_tube_iff (i : ι) (t : ℝ) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < (T i).radius) : (t, T i p) ∈ N.surface V Z ↔ (t, T i p) ∈ Z := by
  have h1 := disjoint_right.1 (h.disjoint_domain i) ⟨p, hp, rfl⟩
  refine ⟨fun h2 => h2.elim And.left ?_, fun h2 => .inl ⟨h2, fun h3 => h1 (.inl h3)⟩⟩
  rintro ⟨j, x, hx, -, h3⟩
  exact absurd (.inr (.inr (mem_iUnion.2 ⟨j, _, subset_closure hx, h3⟩))) h1

include h in
omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The core of a tube only meets this tube. -/
private theorem eq_of_core_eq {i i' : ι} {y : Y} (hy : y ∈ (T i).image (T i).radius) {t : ℝ}
    (h0 : T i' (t, 0) = y) : i' = i := by
  by_contra h1
  exact disjoint_left.1 (h.disjoint_tube h1) ⟨(t, 0), by simpa using (T i').radius_pos, h0⟩ hy

include h in
omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- In a tube the surface lives off the orbit. -/
theorem StillSet.HasSurface.apply_mem_offZeros {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius)
    (hp0 : p.2 ≠ 0) : T i p ∈ N.offZeros T := by
  refine ⟨fun h1 => absurd (.inr h1) (disjoint_right.1 (h.disjoint_domain i) ⟨p, hp, rfl⟩),
    fun i' t h1 => ?_⟩
  obtain rfl := eq_of_core_eq h ⟨p, hp, rfl⟩ h1
  exact hp0 (((T i').eq_iff _ p (by simpa using (T i').radius_pos) hp).1 h1).1.symm

include h hTO in
omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Smaller tubes, and their parts off the orbit. -/
private theorem image_mem_nhds (i : ι) {d₀ d : ℝ} (hd₀ : 0 < d₀) (hd : d₀ < d)
    (hdT : d < (T i).radius) (t : ℝ) : T i '' {p | ‖p.2‖ ≤ d} ∈ 𝓝 (T i (t, 0)) ∧
      IsCompact (T i '' {p | d₀ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ d}) ∧
        T i '' {p | d₀ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ d} ⊆ O ∩ N.offZeros T := by
  refine ⟨mem_of_superset (((T i).isOpen_image he hdT.le).mem_nhds
    ⟨(t, 0), by simpa using hd₀.trans hd, rfl⟩) (image_mono fun p (hp : ‖p.2‖ < d) => hp.le),
    isCompact_image_tube (T i) (C := {x | d₀ ≤ ‖x‖ ∧ ‖x‖ ≤ d}) ?_ ?_, ?_⟩
  · refine (isCompact_closedBall (0 : ℂ) d).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx => mem_closedBall_zero_iff.2 hx.2
  · exact fun x hx => mem_ball_zero_iff.2 (hx.2.trans_lt hdT)
  · rintro _ ⟨p, hp, rfl⟩
    have h1 := hp.2.trans_lt hdT
    exact ⟨hTO i ⟨p, h1, rfl⟩, h.apply_mem_offZeros h1 (norm_pos_iff.1 (hd₀.trans_le hp.1))⟩

include h in
omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- In the tubes the field has the first direction. -/
theorem StillSet.HasSurface.isAdapted_tube (i : ι) :
    (T i).IsAdapted he u (fun _ => ![1, 0, 0]) 0 :=
  ⟨(h.isAdapted i 0).direction_eq, fun _ _ => rfl, (h.isAdapted i 0).perturbation_eq⟩

include hR h in
omit [T2Space Y] [CompactSpace Y] in
/-- **The surface does not come near the orbits** in finite time. -/
theorem StillSet.IsRigidSurface.notMem_closure_surface (i : ι) (s t : ℝ) :
    (s, T i (t, 0)) ∉ closure (N.surface V Z) := by
  intro h0
  have hi : ‖((t, 0) : ℝ × ℂ).2‖ < (T i).radius := by simpa using (T i).radius_pos
  have hd := disjoint_right.1 (h.disjoint_domain i) ⟨(t, 0), hi, rfl⟩
  have h1 := h.isMovingSectionAt (s, T i (t, 0)) fun h1 => hd (.inl h1)
  have h2 : map (fun q : ℝ × ℝ × ℂ => (q.1, T i q.2)) (𝓝 (s, t, 0)) = 𝓝 (s, T i (t, 0)) := by
    rw [nhds_prod_eq, nhds_prod_eq (y := T i (t, 0)),
      ← (LinearTube.isLocalDiffeomorphAt he hi).map_nhds_eq']
    exact (prod_map_map_eq (f₁ := 𝓝 s) (m₁ := id)).symm.trans (by rw [map_id])
  rw [mem_closure_iff_frequently, ← h2, frequently_map] at h0
  have h3 : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, t, 0), ‖q.2.2‖ < (T i).radius :=
    (continuous_snd.snd.norm.continuousAt).eventually_lt_const hi
  have h4 := h1.eventually_eq_zero_iff
  by_cases hk : k i = 0
  · have h5 : σ s (T i (t, 0)) ≠ 0 := fun h5 => by
      rcases h4.self_of_nhds.1 h5 with h5 | ⟨i', t', hk', h5⟩
      · exact hR.ne_core _ h5 i t rfl
      · exact hk' (eq_of_core_eq h ⟨(t, 0), hi, rfl⟩ h5.symm ▸ hk)
    have h6 := h1.eventually_contMDiffAt.self_of_nhds.continuousAt.eventually_ne h5
    rw [← h2, eventually_map] at h4 h6
    obtain ⟨q, h7, h8, h9, h10⟩ := (h0.and_eventually (h3.and (h4.and h6))).exists
    exact h10 (h9.2 (.inl ((h.mem_surface_tube_iff i _ h8).1 h7)))
  · obtain ⟨f, hf, h5⟩ := h1.exists_eq i t hk rfl
    have h6 := h5.self_of_nhds.1.continuousAt.eventually_ne hf
    rw [← h2, eventually_map] at h4
    obtain ⟨q, h7, h8, h9, h10, h11⟩ := (h0.and_eventually (h3.and (h4.and (h5.and h6)))).exists
    have h12 := (h.mem_surface_tube_iff i _ h8).1 h7
    have h13 := norm_orbitSpinor (f q * q.2.2 ^ k i)
    rw [← h10.2, h9.2 (.inl h12), norm_zero, eq_comm, norm_eq_zero, mul_eq_zero,
      pow_eq_zero_iff hk] at h13
    exact hR.ne_core _ h12 i q.2.1 (congrArg (T i) (Prod.ext rfl (h13.resolve_left h11).symm))

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
  {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ n t i (p : ℝ × ℂ), ‖p.2‖ < (T i).radius → W n t (T i p) = r n • ![1, 0, 0]) {M : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin M)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) κ y))
  {σ' : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t y, ‖σ' t y‖ < δ →
    ∃ q : ℝ × Y, dist (t, κ y) (q.1, κ q.2) ≤ η ∧ (q ∈ N.surface V Z ∨
      q.2 ∈ N.domain ∧ N.field q.2 = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = q.2))
  {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y}
  (hS : IsSteadySurface he (N.unitField v) (N.surface V Z) (O ∩ N.offZeros T) d' L) {E : ℝ}
  {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ j, HasZeroLimitOver he u O E r W σ' (z j))
  (hz' : HaveBoundsOver he u r W (N.unitField v) (O ∩ {y | y ∈ N.domain → N.field y ≠ 0}) z)
  (hc : ∀ j, CountsOneOver he u r W (N.unitField v) (N.surface V Z) (O ∩ N.offZeros T) (z j))
  {i : ι} (hk : ∀ j, k i ≠ 0 → ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, HasWinding (fun x =>
    tubeSection he u (T i) (ν i) (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
      (0, s * exp (2 * Real.pi * x * I))) 1 (k i))

include h hTO hκ hσ hS in
omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **In a smaller tube** the section `σ'` is only small near the surface and the orbit. -/
theorem StillSet.HasSurface.exists_norm_lt_tube (i : ι) {R : ℝ} (hRT : R < (T i).radius) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ t, ∀ p : ℝ × ℂ, ‖p.2‖ < R → ‖σ' t (T i p)‖ < δ →
      (∃ q ∈ N.surface V Z, dist (t, κ (T i p)) (q.1, κ q.2) ≤ η) ∨ k i ≠ 0 ∧ ‖p.2‖ ≤ η := by
  let A := T i '' {p | p.2 ∈ closedBall 0 R ∩ {x | k i ≠ 0 → η ≤ ‖x‖}}
  let B := ((O ∩ N.offZeros T) ∪ {y ∈ (T i).image (T i).radius | k i = 0})ᶜ
  have hA : IsCompact A := by
    refine isCompact_image_tube _ ((isCompact_closedBall 0 R).inter_right ?_)
      (inter_subset_left.trans (closedBall_subset_ball hRT))
    by_cases hk : k i = 0
    · simp [hk]
    · simpa [hk] using isClosed_le continuous_const continuous_norm
  have hB : IsClosed B := by
    refine (hS.isOpen.union ?_).isClosed_compl
    by_cases hk : k i = 0
    · simpa [hk] using (T i).isOpen_image he le_rfl
    · simp [hk]
  have hAB : Disjoint A B := by
    refine disjoint_compl_right_iff_subset.2 ?_
    rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    have h3 := (mem_closedBall_zero_iff.1 h1).trans_lt hRT
    by_cases hk : k i = 0
    · exact .inr ⟨⟨p, h3, rfl⟩, hk⟩
    · exact .inl ⟨hTO i ⟨p, h3, rfl⟩,
        h.apply_mem_offZeros h3 (norm_pos_iff.1 (hη.trans_le (h2 hk)))⟩
  obtain ⟨c, hc, h1⟩ := exists_le_dist hκ.1.continuous hκ.2.1 hA.isClosed hB hAB
  obtain ⟨δ, hδ, h2⟩ := hσ (min η (c / 2)) (by positivity)
  refine ⟨δ, hδ, fun t p hp h3 => ?_⟩
  obtain ⟨q, h4, h5⟩ := h2 t _ h3
  refine or_iff_not_imp_left.2 fun h6 => by_contra fun h7 => ?_
  have h8 : T i p ∈ A := by
    refine ⟨p, ⟨mem_closedBall_zero_iff.2 hp.le, fun hk => ?_⟩, rfl⟩
    by_contra! h8
    exact h7 ⟨hk, h8.le⟩
  have h9 : q.2 ∈ B := by
    rintro (h9 | h9)
    · rcases h5 with h5 | h5 | ⟨i', s, -, h5⟩
      · exact h6 ⟨q, h5, h4.trans (min_le_left _ _)⟩
      · exact h9.2.1 h5.1 h5.2
      · exact h9.2.2 i' s h5
    · rcases h5 with h5 | h5 | ⟨i', s, hk, h5⟩
      · exact h6 ⟨q, h5, h4.trans (min_le_left _ _)⟩
      · exact disjoint_left.1 (h.disjoint_domain i) (.inr h5.1) h9.1
      · exact hk (eq_of_core_eq h h9.1 h5 ▸ h9.2)
  have h10 := (h1 _ h8 _ h9).trans ((le_max_right _ _).trans (h4.trans (min_le_right _ _)))
  linarith

include hR h hTO hdir hn hr hW hκ hσ hS hz hz' hc hk

/-- Solutions in a tube converge to the surface. -/
private theorem exists_tubeLimit : ∃ (R S E' : ℝ) (q q' : ℕ) (a : Fin q → ℂ → ℂ)
    (a' : Fin q' → ℂ → ℂ), (T i).IsAdapted he u (fun _ => ![1, 0, 0]) 0 ∧
    (∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0) ∧
    IsStableTube (T i).period (ν i * (T i).period) S (k i) a a' ∧ R ∈ Ioo 0 (T i).radius ∧
    (∀ c : ℂ, S < c.re → (∀ j, ‖a j c‖ ≤ R / 2) ∧ ∀ j, ‖a' j c‖ ≤ R / 2) ∧
    (∀ c x : ℂ, S < c.re → ‖x‖ < R →
      ((T i).flatBox (ν i) (c, x) ∈ N.surface V Z ↔ ∃ j, x = a j c) ∧
      ((T i).flatBox (ν i) (-c, x) ∈ N.surface V Z ↔ ∃ j, x = a' j c)) ∧
    ∀ j, HasTubeLimit he u (T i) (ν i) E' R S (k i) a a' r
      fun n t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2) := by
  obtain ⟨S, R, q, q', a, a', -, hν, hs, hR0, haR, hZ⟩ := hR.exists_isStableTube i
  have hT := h.isAdapted_tube i
  have hZ' (c x : ℂ) (hx : ‖x‖ < R) : (T i).flatBox (ν i) (c, x) ∈ N.surface V Z ↔
      (T i).flatBox (ν i) (c, x) ∈ Z :=
    h.mem_surface_tube_iff i _ <|
      (LinearTube.norm_exp_mul_snd (ν i) (c, x)).trans_lt (hx.trans hR0.2)
  have hZ₁ (c x : ℂ) (hc : S < c.re) (hx : ‖x‖ < R) :
      ((T i).flatBox (ν i) (c, x) ∈ N.surface V Z ↔ ∃ j, x = a j c) ∧
        ((T i).flatBox (ν i) (-c, x) ∈ N.surface V Z ↔ ∃ j, x = a' j c) := by
    rw [hZ' c x hx, hZ' (-c) x hx]
    exact hZ c x hc hx
  have hS1 : S < max S 0 + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
  obtain ⟨E', h1⟩ := exists_hasTubeLimit hdir hn hT hν hs hR0 haR (fun n t => hW n t i) hκ hZ₁ hr hS
    (fun p hp0 hp => ⟨hTO i ⟨p, hp, rfl⟩, h.apply_mem_offZeros hp hp0⟩)
    (hR.notMem_closure_surface h i) hz' (fun y hy => ⟨hTO i hy, fun hyN => absurd (.inr hyN)
      (disjoint_right.1 (h.disjoint_domain i) hy)⟩) hc (fun j => (hz j).mono inter_subset_left)
    (fun η => h.exists_norm_lt_tube hTO hκ hσ hS i hR0.2) hk (R' := R / 2)
    ⟨half_pos hR0.1, half_lt_self hR0.1⟩ hS1 (by positivity)
  have h2 : R / 2 / 2 = R / 4 := by ring
  exact ⟨R / 2, _, E', q, q', a, a', hT, hν, hs.mono hS1.le,
    ⟨half_pos hR0.1, (half_lt_self hR0.1).trans hR0.2⟩, fun c hc => h2 ▸ haR c (hS1.trans hc),
    fun c x hc hx => hZ₁ c x (hS1.trans hc) (hx.trans (half_lt_self hR0.1)), h1⟩

/-- **Positions near an orbit**: the zeros of solutions are as near to the surface as far from the
orbit, up to a factor. -/
theorem StillSet.IsRigidSurface.exists_isNearOver_core (j : Fin 2) (t : ℝ) :
    ∃ U ∈ 𝓝 (T i (t, 0)), ∃ (A' : Set Y) (C : ℝ), IsCompact A' ∧ A' ⊆ O ∩ N.offZeros T ∧
      ∀ A, IsCompact A → A ⊆ O ∩ N.offZeros T → ∀ η > 0, ∃ H₀ > 0, ∀ᶠ n in atTop, ∀ H, 0 ≤ H →
        H ≤ H₀ → IsNearOver κ A' H (zeroSet he u (W n) (z j n)) (N.surface V Z) →
          IsNearOver κ (A ∩ U) (C * H + η / √(r n)) (zeroSet he u (W n) (z j n))
            (N.surface V Z) := by
  obtain ⟨R, S, E', q, q', a, a', hT, hν, hs, hR0, haR, hZ, h1⟩ :=
    exists_tubeLimit hR h hTO hdir hn hr hW hκ hσ hS hz hz' hc hk
  obtain ⟨d, d₀, C, hd₀, hd, hdR, h2⟩ := exists_isNearOver_tube hdir hn hT hν hs ⟨hR0.1, hR0.2.le⟩
    haR (fun n t p hp => hW n t i p (hp.trans hR0.2)) hκ hZ (h1 j)
  obtain ⟨h3, h4, h5⟩ := image_mem_nhds h hTO i hd₀ hd (hdR.trans hR0.2) t
  exact ⟨_, h3, _, C, h4, h5, fun A hA hAO => h2 A hA fun t h6 => (hAO h6).2.2 i t rfl⟩

/-- **Phases near an orbit** between two solutions whose zeros are near the surface. -/
theorem StillSet.IsRigidSurface.exists_hasPhaseNear_core (hA : ∀ j A, IsCompact A →
      A ⊆ O ∩ N.offZeros T → ∀ η > 0, ∀ᶠ n in atTop,
        IsNearOver κ A (η / √(r n)) (zeroSet he u (W n) (z j n)) (N.surface V Z))
    (hp : ∀ A, IsCompact A → A ⊆ O ∩ N.offZeros T → ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ n in atTop,
      ∀ t, ∀ y ∈ A, HasPhaseNear he u K X δ (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y))
    (t : ℝ) : ∃ U ∈ 𝓝 (T i (t, 0)), ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ n in atTop, ∀ t, ∀ y ∈ U,
      HasPhaseNear he u K X δ (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y) := by
  obtain ⟨R, S, E', q, q', a, a', hT, hν, hs, hR0, haR, hZ, h1⟩ :=
    exists_tubeLimit hR h hTO hdir hn hr hW hκ hσ hS hz hz' hc hk
  obtain ⟨d, d₀, hd₀, hd, hdR, h2⟩ := exists_hasPhaseNear_tube hdir hn hT hν hs ⟨hR0.1, hR0.2.le⟩
    haR (fun n t p hp => hW n t i p (hp.trans hR0.2)) hκ hZ h1
  obtain ⟨h3, h4, h5⟩ := image_mem_nhds h hTO i hd₀ hd (hdR.trans hR0.2) t
  refine ⟨_, h3, h2 (fun j => hA j _ h4 h5) fun A hA h6 hAd => hp A hA ?_⟩
  rintro y hy
  obtain ⟨p, hp, rfl⟩ := hAd hy
  have h7 := lt_of_le_of_lt hp (hdR.trans hR0.2)
  exact ⟨hTO i ⟨p, h7, rfl⟩, h.apply_mem_offZeros h7 fun h8 => h6 p.1 (by rwa [← h8])⟩

end SeibergWitten.VortexEnd
