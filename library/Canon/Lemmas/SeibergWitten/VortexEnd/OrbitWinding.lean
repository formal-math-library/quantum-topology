/-
The winding numbers of solutions about an orbit and about the sheets of a surface near it.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.BallSection
import Canon.Lemmas.SeibergWitten.MovingPath.DiscCount
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceNearCore
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentZeros

/-!
# Winding numbers about an orbit

At the ends of the tube about a closed orbit the winding numbers of solutions on large circles are
given. They are the sums of those about the orbit and about the sheets of a surface to which the
zeros of the solutions converge. This determines them in finite time.

## Main results

* `SeibergWitten.VortexEnd.StillSet.eventually_isNearOver`: the zeros tend to the surface.
* `SeibergWitten.VortexEnd.StillSet.IsRigidSurface.eventually_hasWinding_core`: the winding number
  about the orbit.
* `SeibergWitten.VortexEnd.StillSet.IsRigidSurface.exists_discCount_tube`: the number of zeros near
  the only sheet in a tube.
-/

open Complex EmbeddedContact.Ends Filter Manifold Metric MonopoleFloer
open FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open SeibergWitten.MovingPath (CountsOneOver HaveBoundsOver IsNearOver IsSteadySurface)
open SeibergWitten.MovingPath (IsUnitSection discCount zeroSet)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The late zeros in a tube are near its core. -/
private theorem IsSheetedEnd.eventually_norm_lt {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {ι : Type*} {T : ι → LinearTube e} {ν : ι → ℝ} {ς : ℝ} {m : ι → ℕ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]} (h : IsSheetedEnd T ν ς a σ) (i : ι)
    {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 →
      σ (ς * s) (T i p) = 0 → ‖p.2‖ < ρ := by
  obtain ⟨c, d, S, h⟩ := h
  obtain ⟨hc, -, h⟩ := h i
  have h1 : Tendsto (fun x => ∑ j, ‖c i j x‖ * (T i).radius ^ (j : ℕ)) (comap Prod.fst atTop)
      (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ =>
      ((hc j).choose_spec.2.tendsto (hc j).choose_spec.1).norm.mul_const ((T i).radius ^ (j : ℕ))
  filter_upwards [eventually_comap.1 (h1.eventually_lt_const (pow_pos hρ (m i))),
    eventually_gt_atTop S, eventually_endPolynomial_eq_zero_iff (T i) hc] with s h1 hs h2 p hp h3
  have hp' : ‖p.2‖ < (T i).radius := by linarith [norm_nonneg p.2]
  rw [h s p hs hp, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero, mul_eq_zero,
    or_iff_right (exp_ne_zero _), h2 p hp'] at h3
  by_contra! h4
  refine (h1 (s, p.1) rfl).not_ge ((pow_le_pow_left₀ hρ.le h4 (m i)).trans ?_)
  rw [← norm_pow, eq_neg_of_add_eq_zero_left h3, norm_neg]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_mul, norm_pow]
  gcongr

section Tube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν : ℝ} {k : ℕ} {Z : Set (ℝ × Y)}
  {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hz : ∀ᶠ n in atTop, MonopoleFloer.IsSmoothFamily (z n))
  (hZ : ∀ s < T.radius, ∀ η > 0, ∀ᶠ n in atTop, ∀ c x : ℂ, ‖x‖ ≤ s →
    ‖tubeSection he u T ν (z n) (c, x)‖ ^ 2 < 3 / 4 →
      (∃ c' x' : ℂ, T.flatBox ν (c', x') ∈ Z ∧ ‖c' - c‖ ≤ η ∧ ‖x' - x‖ ≤ η) ∨ k ≠ 0 ∧ ‖x‖ ≤ η)

include hdir hz hZ

omit [CompactSpace Y] [T2Space Y] in
/-- The winding number on circles about the orbit does not change away from the surface. -/
private theorem eventually_hasWinding_of_convex {J : Set ℂ} (hJ : Convex ℝ J) {s η : ℝ}
    (hs : s < T.radius) (hη : 0 < η) (hηs : η < s) (h : ∀ c ∈ J, ∀ c' x : ℂ, ‖c' - c‖ ≤ η →
      |‖x‖ - s| ≤ η → T.flatBox ν (c', x) ∉ Z) : ∀ᶠ n in atTop, ∀ b ∈ J, ∀ c ∈ J, ∀ m : ℤ,
    HasWinding (fun t => tubeSection he u T ν (z n) (b, s * exp (2 * Real.pi * t * I))) 1 m →
      HasWinding (fun t => tubeSection he u T ν (z n) (c, s * exp (2 * Real.pi * t * I))) 1 m := by
  have h1 : ‖(s : ℂ)‖ = s := by rw [norm_real, Real.norm_of_nonneg (hη.trans hηs).le]
  filter_upwards [hz, hZ s hs η hη] with n hz hZ b hb c hc m hm
  refine hasWinding_of_convex hJ ?_ (fun p hp h0 => ?_) hb hc hm
  · refine (contDiffOn_lineCoordinate hdir (T.contMDiffOn_flatBox ν) contDiffOn_const
      contMDiff_const hz).continuousOn.mono fun p hp => ?_
    exact (mem_sphere_zero_iff_norm.1 hp.2).trans_lt (h1.trans_lt hs)
  · have h2 : ‖p.2‖ = s := (mem_sphere_zero_iff_norm.1 hp.2).trans h1
    obtain ⟨c', x', h3, h4, h5⟩ | ⟨-, h3⟩ := hZ p.1 p.2 h2.le (by
      rw [h0, norm_zero]
      norm_num)
    · refine h p.1 hp.1 c' x' h4 ?_ h3
      rw [← h2]
      exact (abs_norm_sub_norm_le _ _).trans h5
    · exact (h3.trans_lt hηs).ne h2

/-- On a large circle we see the zeros near the orbit and near the sheets. -/
private theorem eventually_exists_add_sum_eq (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0) {l : ℕ} {b : Fin l → ℂ → ℂ} {c : ℂ} {s R : ℝ}
    (hs : s ∈ Ioo 0 T.radius) (hR : s < R) (hb : ∀ j, ContinuousAt (b j) c)
    (hb0 : ∀ j, b j c ≠ 0 ∧ ‖b j c‖ < s) (hinj : Function.Injective fun j => b j c)
    (hbZ : ∀ᶠ c' in 𝓝 c, ∀ x, ‖x‖ ≤ R → T.flatBox ν (c', x) ∈ Z → ∃ j, x = b j c') :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ∃ (m₀ : ℤ) (m : Fin l → ℤ),
      HasWinding (fun t => tubeSection he u T ν (z n) (c, δ * exp (2 * Real.pi * t * I))) 1 m₀ ∧
      (∀ j, HasWinding (fun t => tubeSection he u T ν (z n)
        (c, b j c + δ * exp (2 * Real.pi * t * I))) 1 (m j)) ∧
      HasWinding (fun t => tubeSection he u T ν (z n) (c, s * exp (2 * Real.pi * t * I))) 1
        (m₀ + ∑ j, m j) := by
  let y (o : Option (Fin l)) : ℂ := o.elim 0 fun j => b j c
  have hy : ∀ o, ‖y o‖ < s
    | none => by simpa [y] using hs.1
    | some j => (hb0 j).2
  have hy' : ∀ o o', o ≠ o' → y o ≠ y o'
    | none, none, h => (h rfl).elim
    | none, some j, _ => (hb0 j).1.symm
    | some j, none, _ => (hb0 j).1
    | some j, some j', h => fun h' => h (congrArg some (hinj h'))
  have h1 : ∀ᶠ δ : ℝ in 𝓝 0, (∀ o, ‖y o‖ + δ < s) ∧ Pairwise fun o o' => 2 * δ < ‖y o - y o'‖ := by
    refine (eventually_all.2 fun o => ?_).and (eventually_all.2 fun o =>
      eventually_all.2 fun o' => ?_)
    · exact (continuous_const.add continuous_id).continuousAt.eventually_lt_const
        (by simpa using hy o)
    · by_cases h : o = o'
      · exact .of_forall fun _ h' => (h' h).elim
      · exact ((continuous_const.mul continuous_id).continuousAt.eventually_lt_const (by
          simpa using sub_ne_zero.2 (hy' o o' h))).mono fun δ hδ _ => hδ
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with δ ⟨h2, h3⟩ (hδ : 0 < δ)
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff_ball.1 (hbZ.and (eventually_all.2 fun j =>
    (hb j).eventually (ball_mem_nhds _ (half_pos hδ))))
  have hRs := sub_pos.2 hR
  filter_upwards [hz, hZ s hs.2 (min (η / 2) (min (δ / 2) (R - s))) (by positivity)] with n hz hZ
  have h5 (x : ℂ) (hx : ‖x‖ ≤ s) (hx1 : ‖tubeSection he u T ν (z n) (c, x)‖ ^ 2 < 3 / 4) :
      ∃ o, ‖x - y o‖ < δ := by
    obtain ⟨c', x', h7, h8, h9⟩ | ⟨-, h7⟩ := hZ c x hx hx1
    · rw [le_min_iff, le_min_iff] at h8 h9
      obtain ⟨h10, h11⟩ := h4 c' (mem_ball_iff_norm.2 (by linarith))
      obtain ⟨j, rfl⟩ := h10 x' (by linarith [norm_le_norm_add_norm_sub' x' x]) h7
      refine ⟨some j, ?_⟩
      have h12 := norm_sub_le_norm_sub_add_norm_sub x (b j c') (b j c)
      rw [norm_sub_rev x (b j c')] at h12
      exact h12.trans_lt (by linarith [mem_ball_iff_norm.1 (h11 j)])
    · refine ⟨none, ?_⟩
      rw [le_min_iff, le_min_iff] at h7
      simpa [y] using h7.2.1.trans_lt (half_lt_self hδ)
  obtain ⟨m, h6, h7⟩ := exists_hasWinding_tubeSection hdir hn hT (ν := ν) (c := c) hz hδ hs h2 h3 h5
  rw [Fintype.sum_option] at h7
  exact ⟨m none, fun j => m (some j), by simpa [y] using h6 none, fun j => h6 (some j), h7⟩

end Tube

section

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J} {χ : J → Y → ℝ}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]} {q : ℕ} {b : Fin q → ℝ → ℝ}
  {η : Fin q → Y → Fin 3 → ℝ} (hR : N.IsRigidSurface χ v T k m m' ν V Z σ b η)
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ)

include hR h

variable {O : Set Y} (hTO : ∀ i, (T i).image (T i).radius ⊆ O)
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
  {W : ℕ → ℝ → Y → Fin 3 → ℝ} {M : ℕ} {κ : Y → EuclideanSpace ℝ (Fin M)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) κ y))
  {σ' : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t y, ‖σ' t y‖ < δ →
    ∃ q : ℝ × Y, dist (t, κ y) (q.1, κ q.2) ≤ η ∧ (q ∈ N.surface V Z ∨
      q.2 ∈ N.domain ∧ N.field q.2 = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = q.2))
  {E : ℝ} {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y} {j : Fin 2}
  (hz : HasZeroLimitOver he u O E r W σ' (z j))
  (hz' : HaveBoundsOver he u r W (N.unitField v) (O ∩ {y | y ∈ N.domain → N.field y ≠ 0}) z)

include hTO

omit hR in
omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The tubes do not meet the zeros of the field. -/
private theorem image_tube_subset (i : ι) :
    (T i).image (T i).radius ⊆ O ∩ {y | y ∈ N.domain → N.field y ≠ 0} := fun _ hy =>
  ⟨hTO i hy, fun hyN => absurd (.inr hyN) (disjoint_right.1 (h.disjoint_domain i) hy)⟩

omit hR [T2Space Y] [CompactSpace Y] in
include hz' in
/-- The solutions are smooth. -/
private theorem eventually_isSmoothFamily (i : ι) : ∀ᶠ n in atTop,
    MonopoleFloer.IsSmoothFamily fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2) := by
  obtain ⟨D, hD⟩ := hz' {T i (0, 0)} isCompact_singleton (singleton_subset_iff.2
    (image_tube_subset h hTO i ⟨(0, 0), by simpa using (T i).radius_pos, rfl⟩))
  exact hD.mono fun n ⟨_, _, _, hD⟩ => ((hD j).1 0 _ rfl).smooth

omit hR h hTO in
include hn hr hκ hσ hz hz' in
/-- **The zeros of the solutions** tend to the surface off the orbits and the zeros of the field. -/
theorem StillSet.eventually_isNearOver (hO : IsOpen (O ∩ N.offZeros T)) {A : Set Y}
    (hA : IsCompact A) (hAO : A ⊆ O ∩ N.offZeros T) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, IsNearOver κ A η (zeroSet he u (W n) (z j n)) (N.surface V Z) := by
  obtain ⟨c, hc, h1⟩ := MovingPath.exists_le_dist hκ.1.continuous hκ.2.1 hA.isClosed
    hO.isClosed_compl (disjoint_compl_right_iff_subset.2 hAO)
  obtain ⟨δ, hδ, h2⟩ := hσ (min η (c / 2)) (by positivity)
  filter_upwards [hz'.eventually_norm_lt hn hr (hz.mono inter_subset_left) hA
    (fun y hy => ⟨(hAO hy).1, (hAO hy).2.1⟩) hδ] with n hn p hp hpA
  obtain ⟨q, h3, h4⟩ := h2 p.1 p.2 (hn p.1 p.2 hpA (by
    rw [show MovingPath.alphaField he u _ _ _ _ = 0 from hp, norm_zero, zero_pow two_ne_zero,
      mul_zero]
    positivity))
  refine ⟨q, h4.resolve_right fun h5 => ?_, h3.trans (min_le_left _ _)⟩
  have h6 : q.2 ∉ O ∩ N.offZeros T := by
    rintro ⟨-, h6, h7⟩
    rcases h5 with h5 | ⟨i, s, -, h5⟩
    · exact h6 h5.1 h5.2
    · exact h7 i s h5
  have h7 := (h1 p.2 hpA q.2 h6).trans ((le_max_right _ _).trans (h3.trans (min_le_right _ _)))
  linarith

end

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J} {χ : J → Y → ℝ}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]} {q : ℕ} {b : Fin q → ℝ → ℝ}
  {η : Fin q → Y → Fin 3 → ℝ} (hR : N.IsRigidSurface χ v T k m m' ν V Z σ b η)
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ)

include hR h

omit [T2Space Y] [CompactSpace Y] in
/-- The late surface in a tube consists of the graphs of the sheets. -/
private theorem exists_sheets (i : ι) (ς : ℤˣ) {ρ R : ℝ} (hρ : 0 < ρ) (hRT : R < (T i).radius) :
    ∃ (S : ℝ) (l : ℕ) (b : Fin l → ℂ → ℂ), (if ς = 1 then m' i else m i) = k i + l ∧
      ∀ c : ℂ, S < (ς : ℤ) * c.re → (∀ j, DifferentiableAt ℂ (b j) c ∧ b j c ≠ 0 ∧ ‖b j c‖ < ρ) ∧
        (Function.Injective fun j => b j c) ∧
        ∀ x : ℂ, ‖x‖ ≤ R → ((T i).flatBox (ν i) (c, x) ∈ N.surface V Z ↔ ∃ j, x = b j c) := by
  obtain ⟨S, R', q, q', a₁, a₁', hm, -, hs, hR', haR, hZ⟩ := hR.exists_isStableTube i
  obtain ⟨κ, S₁, hκ, h1⟩ := h.exists_le_norm i R hRT
  -- the sheets at the end `ς`
  obtain ⟨l, φ, b, hl, hb, hb0, hbZ⟩ : ∃ (l : ℕ) (φ : ℝ) (b : Fin l → ℂ → ℂ),
      (if ς = 1 then m' i else m i) = k i + l ∧ IsSheets (T i).period φ S b ∧
      (∀ c : ℂ, S < c.re → ∀ j, b j c ≠ 0 ∧ ‖b j c‖ ≤ R' / 4) ∧ ∀ c x : ℂ, S < c.re → ‖x‖ < R' →
        ((T i).flatBox (ν i) ((ς : ℤ) * c, x) ∈ Z ↔ ∃ j, x = b j c) := by
    rcases Int.units_eq_one_or ς with rfl | rfl
    · exact ⟨q, _, a₁, by simpa using hm.2, hs.isSheets, fun c hc j => ⟨(hs.ne_zero c hc).1 j,
        (haR c hc).1 j⟩, fun c x hc hx => by simpa using (hZ c x hc hx).1⟩
    · exact ⟨q', _, a₁', by simpa using hm.1, hs.isSheets_neg, fun c hc j => ⟨(hs.ne_zero c hc).2 j,
        (haR c hc).2 j⟩, fun c x hc hx => by simpa using (hZ c x hc hx).2⟩
  have hς (x : ℝ) : ((ς : ℤ) : ℝ) * ((ς : ℤ) * x) = x := by
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
  have hς' (c : ℂ) : ((ς : ℤ) : ℂ) * ((ς : ℤ) * c) = c ∧ ((ς : ℤ) * c).re = (ς : ℤ) * c.re := by
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
  -- late points of the surface are near the orbit
  have h2 : ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 →
      σ ((ς : ℤ) * s) (T i p) = 0 → ‖p.2‖ < R' := by
    rcases Int.units_eq_one_or ς with rfl | rfl
    · simpa using h.isSheetedEnd_right.eventually_norm_lt i hR'.1
    · simpa using h.isSheetedEnd_left.eventually_norm_lt i hR'.1
  have h3 : ∀ᶠ s in atTop, ∀ c : ℂ, c.re = s → ∀ j, ‖b j c‖ < ρ :=
    eventually_comap.1 (eventually_all.2 fun j =>
      (hb.tendsto j).norm.eventually_lt_const (by simpa using hρ))
  obtain ⟨S₂, h4⟩ := eventually_atTop.1 ((h2.and h3).and
    ((eventually_gt_atTop S).and (eventually_gt_atTop S₁)))
  refine ⟨S₂, l, fun j c => b j ((ς : ℤ) * c), hl, fun c hc => ?_⟩
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := h4 _ hc.le
  rw [← (hς' c).2] at h7
  refine ⟨fun j => ⟨?_, (hb0 _ h7 j).1, h6 _ (hς' c).2 j⟩,
    injective_sheets hb h7 fun j => (hb0 _ h7 j).1, fun x hx => ?_⟩
  · exact ((hb.differentiableOn j).differentiableAt ((isOpen_lt continuous_const
      continuous_re).mem_nhds h7)).comp c (differentiableAt_id.const_mul _)
  · have h9 : ‖exp (ν i * c.im * I) * x‖ = ‖x‖ := LinearTube.norm_exp_mul_snd (ν i) (c, x)
    have h10 := h9.trans_lt (hx.trans_lt hRT)
    have h11 := hbZ ((ς : ℤ) * c) x h7
    rw [(hς' c).1] at h11
    rw [LinearTube.flatBox, h.mem_surface_tube_iff i _ h10]
    refine ⟨fun h12 => (h11 ?_).1 h12, fun ⟨j, hj⟩ => (h11 ?_).2 ⟨j, hj⟩⟩
    · have h13 := (h.isMovingSectionAt _ fun h13 => disjoint_left.1 (h.disjoint_domain i) (.inl h13)
        ⟨_, h10, rfl⟩).eventually_eq_zero_iff.self_of_nhds.2 (.inl h12)
      rcases lt_or_ge ‖x‖ ((T i).radius / 2) with h14 | h14
      · exact h9 ▸ h5 _ (h9.trans_lt h14) (by rwa [hς])
      · refine absurd (h1 c.re (c.im, exp (ν i * c.im * I) * x) (h8.trans_le ?_)
          (h14.trans h9.ge) (h9.trans_le hx)) ?_
        · rcases Int.units_eq_one_or ς with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
        · rw [h13, norm_zero]
          exact hκ.not_ge
    · rw [hj]
      linarith [(hb0 _ h7 j).2, hR'.1]

variable {O : Set Y} (hTO : ∀ i, (T i).image (T i).radius ⊆ O)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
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
  {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y} {j : Fin 2}
  (hz : HasZeroLimitOver he u O E r W σ' (z j))
  (hz' : HaveBoundsOver he u r W (N.unitField v) (O ∩ {y | y ∈ N.domain → N.field y ≠ 0}) z)
  {i : ι}

include hTO

omit hR in
include hn hr hW hκ hσ hS hz hz' in
/-- Where the solutions are small in the tube the surface or the orbit is near. -/
private theorem eventually_flatBox_mem : ∀ s < (T i).radius, ∀ η > 0, ∀ᶠ n in atTop, ∀ c x : ℂ,
    ‖x‖ ≤ s → ‖tubeSection he u (T i) (ν i) (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
      (c, x)‖ ^ 2 < 3 / 4 → (∃ c' x' : ℂ, (T i).flatBox (ν i) (c', x') ∈ N.surface V Z ∧
        ‖c' - c‖ ≤ η ∧ ‖x' - x‖ ≤ η) ∨ k i ≠ 0 ∧ ‖x‖ ≤ η := by
  intro s hs η hη
  obtain ⟨R, hR1, hR2⟩ := exists_between (max_lt hs (T i).radius_pos)
  exact eventually_exists_flatBox ⟨(le_max_right _ _).trans_lt hR1, hR2⟩ hr (fun n t => hW n t i)
    hz' (image_tube_subset h hTO i) (hz.mono inter_subset_left) hn
    (fun η => h.exists_norm_lt_tube hTO hκ hσ hS i hR2)
    (h.isAdapted_tube i) hκ ((le_max_left _ _).trans_lt hR1) hη

include hdir hn hr hW hκ hσ hS hz hz'

/-- The winding number about the orbit does not change in finite time. -/
private theorem eventually_hasWinding_orbit (B : ℝ) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
    ∀ c₁ c₂ : ℂ, |c₁.re| ≤ B → |c₂.re| ≤ B → ∀ m₀ : ℤ,
      HasWinding (fun x => tubeSection he u (T i) (ν i)
        (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
          (c₁, δ * exp (2 * Real.pi * x * I))) 1 m₀ →
        HasWinding (fun x => tubeSection he u (T i) (ν i)
          (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
            (c₂, δ * exp (2 * Real.pi * x * I))) 1 m₀ := by
  obtain ⟨ρ, hρ, h1⟩ := exists_forall_notMem_of_notMem_closure (ν i)
    (hR.notMem_closure_surface h i) (B + 1)
  have hJ : {c : ℂ | |c.re| ≤ B} = reLm ⁻¹' Icc (-B) B := ext fun c => abs_le (a := c.re)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hρ) (T i).radius_pos)] with δ hδ
  have hδ0 := hδ.1
  have hδρ := hδ.2.trans_le (min_le_left _ _)
  have h2 := eventually_hasWinding_of_convex hdir (eventually_isSmoothFamily h hTO hz' i)
    (eventually_flatBox_mem h hTO hn hr hW hκ hσ hS hz hz') (J := {c | |c.re| ≤ B})
    (hJ ▸ (convex_Icc _ _).linear_preimage reLm) (hδ.2.trans_le (min_le_right _ _))
    (η := min (δ / 2) 1) (by positivity) (by linarith [min_le_left (δ / 2) 1])
    fun c (hc : |c.re| ≤ B) c' x h2 h3 => h1 c' x ?_ ?_
  · exact h2.mono fun n h2 c₁ c₂ h3 h4 => h2 c₁ h3 c₂ h4
  · have h4 := (abs_re_le_norm (c' - c)).trans (h2.trans (min_le_right _ _))
    rw [sub_re] at h4
    linarith [abs_sub_abs_le_abs_sub c'.re c.re]
  · linarith [(abs_le.1 h3).2, min_le_left (δ / 2) 1]

/-- At an end the winding number is the sum of those about the orbit and about the sheets. -/
private theorem exists_sheets_add_sum_eq {ς : ℤˣ} (hm : ∃ s ∈ Ioo 0 (T i).radius, ∀ᶠ n in atTop,
      ∃ᶠ t : ℝ in atTop, HasWinding (fun x => tubeSection he u (T i) (ν i)
        (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
          (((ς : ℤ) * t : ℝ), s * exp (2 * Real.pi * x * I))) 1 (if ς = 1 then m' i else m i)) :
    ∃ (S R : ℝ) (l : ℕ) (b : Fin l → ℂ → ℂ), R ∈ Ioo 0 (T i).radius ∧
      (if ς = 1 then m' i else m i) = k i + l ∧ ∀ c : ℂ, S < (ς : ℤ) * c.re →
        (∀ o, DifferentiableAt ℂ (b o) c ∧ b o c ≠ 0 ∧ ‖b o c‖ < R ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 (c, b o c),
          (T i).flatBox (ν i) p ∈ N.surface V Z ↔ p.2 = b o p.1) ∧
        (∀ x : ℂ, ‖x‖ ≤ R → ((T i).flatBox (ν i) (c, x) ∈ N.surface V Z ↔ ∃ o, x = b o c)) ∧
        ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ∃ (m₀ : ℤ) (w : Fin l → ℤ), m₀ + ∑ o, w o = k i + l ∧
          HasWinding (fun x => tubeSection he u (T i) (ν i)
            (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
              (c, δ * exp (2 * Real.pi * x * I))) 1 m₀ ∧
          ∀ o, HasWinding (fun x => tubeSection he u (T i) (ν i)
            (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
              (c, b o c + δ * exp (2 * Real.pi * x * I))) 1 (w o) := by
  obtain ⟨s, hs, hm⟩ := hm
  obtain ⟨R, hsR, hRT⟩ := exists_between hs.2
  obtain ⟨S, l, b, hl, hb⟩ := exists_sheets hR h i ς (half_pos hs.1) hRT
  have hz₁ := eventually_isSmoothFamily h hTO hz' i (j := j)
  have hz₂ := eventually_flatBox_mem h hTO hn hr hW hκ hσ hS hz hz' (i := i)
  have hopen (c : ℂ) (hc : S < (ς : ℤ) * c.re) : ∀ᶠ c' : ℂ in 𝓝 c, S < (ς : ℤ) * c'.re :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_re)).mem_nhds hc
  have hRs := sub_pos.2 hsR
  have hs0 := hs.1
  refine ⟨S + 1, R, l, b, ⟨hs.1.trans hsR, hRT⟩, hl, fun c hc => ?_⟩
  have hc' : S < (ς : ℤ) * c.re := by linarith
  obtain ⟨h1, h2, h3⟩ := hb c hc'
  refine ⟨fun o => ⟨(h1 o).1, (h1 o).2.1, by linarith [(h1 o).2.2], ?_⟩, h3, ?_⟩
  · refine eventually_iff_eq (fun o => (h1 o).1.continuousAt) h2 ?_
    filter_upwards [continuousAt_fst.eventually (hopen c hc'),
      continuousAt_snd.norm.eventually_lt_const (by linarith [(h1 o).2.2] : ‖b o c‖ < R)]
      with p hp hp'
    exact (hb p.1 hp).2.2 p.2 hp'.le
  have h4 := eventually_exists_add_sum_eq hdir hz₁ hz₂ hn (h.isAdapted_tube i) hs hsR
    (fun o => (h1 o).1.continuousAt) (fun o => ⟨(h1 o).2.1, by linarith [(h1 o).2.2]⟩) h2
    ((hopen c hc').mono fun c' hc' x hx => ((hb c' hc').2.2 x hx).1)
  have h5 := eventually_hasWinding_of_convex hdir hz₁ hz₂ (J := {c | S + 1 < (ς : ℤ) * c.re})
    (convex_halfSpace_gt (((ς : ℤ) : ℝ) • reLm).isLinear _) hs.2
    (η := min (s / 2) (min 1 (R - s))) (by positivity)
    (by linarith [min_le_left (s / 2) (min 1 (R - s))]) fun c₁ hc₁ c₂ x h5 h6 h7 => ?_
  · filter_upwards [h4] with δ h4
    filter_upwards [h4, h5, hm] with n ⟨m₀, w, h6, h7, h8⟩ h5 hm
    obtain ⟨t, ht, ht'⟩ := (hm.and_eventually (eventually_gt_atTop (S + 1))).exists
    refine ⟨m₀, w, (h8.unique (h5 _ ?_ c hc _ ht)).trans (by exact_mod_cast hl), h6, h7⟩
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simpa using ht'
  · rw [le_min_iff, le_min_iff] at h5 h6
    have h8 : S < (ς : ℤ) * c₂.re := by
      have h9 := (abs_re_le_norm (c₂ - c₁)).trans h5.2.1
      rw [sub_re, abs_le] at h9
      change S + 1 < (ς : ℤ) * c₁.re at hc₁
      rcases Int.units_eq_one_or ς with rfl | rfl <;> simp at hc₁ ⊢ <;> linarith
    obtain ⟨o, rfl⟩ := ((hb c₂ h8).2.2 x (by linarith [(abs_le.1 h6.2.2).2])).1 h7
    linarith [((hb c₂ h8).1 o).2.2, (abs_le.1 h6.1).1]

/-- **The winding number about an orbit** in finite time, from that at one of the ends. -/
theorem StillSet.IsRigidSurface.eventually_hasWinding_core
    (hc : CountsOneOver he u r W (N.unitField v) (N.surface V Z) (O ∩ N.offZeros T) (z j)) {ς : ℤˣ}
    (hm : ∃ s ∈ Ioo 0 (T i).radius, ∀ᶠ n in atTop, ∃ᶠ t : ℝ in atTop, HasWinding (fun x =>
      tubeSection he u (T i) (ν i) (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
        (((ς : ℤ) * t : ℝ), s * exp (2 * Real.pi * x * I))) 1 (if ς = 1 then m' i else m i)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, HasWinding (fun x =>
      tubeSection he u (T i) (ν i) (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
        (0, s * exp (2 * Real.pi * x * I))) 1 (k i) := by
  obtain ⟨S, R, l, b, hR0, -, h1⟩ :=
    exists_sheets_add_sum_eq hR h hTO hdir hn hr hW hκ hσ hS hz hz' hm
  obtain ⟨-, -, -, -, -, -, -, hν, -⟩ := hR.exists_isStableTube i
  obtain ⟨c, hcS⟩ : ∃ c : ℂ, S < (ς : ℤ) * c.re := ⟨((ς : ℤ) * (S + 1) : ℝ), by
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp⟩
  obtain ⟨h2, -, h3⟩ := h1 c hcS
  filter_upwards [h3, eventually_all.2 fun o => eventually_hasWinding_sheet hR0 hr
    (fun n t => hW n t i) hz' (image_tube_subset h hTO i) (hz.mono inter_subset_left) hn
    (fun η => h.exists_norm_lt_tube hTO hκ hσ hS i hR0.2) (h.isAdapted_tube i) hκ hS
    (fun p hp0 hp => ⟨hTO i ⟨p, hp, rfl⟩, h.apply_mem_offZeros hp hp0⟩) hdir hν (h2 o).1 (h2 o).2.1
    (h2 o).2.2.1 (h2 o).2.2.2 hc,
    eventually_hasWinding_orbit hR h hTO hdir hn hr hW hκ hσ hS hz hz' |c.re|] with δ h3 h4 h5
  filter_upwards [h3, eventually_all.2 h4, h5] with n ⟨m₀, w, h6, h7, h8⟩ h4 h5
  have h9 (o : Fin l) : w o = 1 := (h8 o).unique (h4 o)
  have h10 : m₀ = k i := by simpa [h9] using h6
  exact h10 ▸ h5 c 0 le_rfl (by simp) m₀ h7

/-- Round the only sheet in a tube the solutions turn once. -/
private theorem exists_only_sheet {ς : ℤˣ}
    (hς : (if ς = 1 then (m i, m' i) else (m' i, m i)) = (k i, k i + 1))
    (hm : ∀ ς : ℤˣ, ∃ s ∈ Ioo 0 (T i).radius, ∀ᶠ n in atTop, ∃ᶠ t : ℝ in atTop, HasWinding (fun x =>
      tubeSection he u (T i) (ν i) (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
        (((ς : ℤ) * t : ℝ), s * exp (2 * Real.pi * x * I))) 1 (if ς = 1 then m' i else m i)) :
    ∃ (S R : ℝ) (b : ℂ → ℂ), R ∈ Ioo 0 (T i).radius ∧ ∀ c : ℂ, S < (ς : ℤ) * c.re →
      (DifferentiableAt ℂ b c ∧ b c ≠ 0 ∧ ‖b c‖ < R ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 (c, b c),
        (T i).flatBox (ν i) p ∈ N.surface V Z ↔ p.2 = b p.1) ∧
      (∀ x : ℂ, ‖x‖ ≤ R → ((T i).flatBox (ν i) (c, x) ∈ N.surface V Z ↔ x = b c)) ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, HasWinding (fun x => tubeSection he u (T i) (ν i)
        (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
          (c, b c + δ * exp (2 * Real.pi * x * I))) 1 1 := by
  obtain ⟨hς₁, hς₂⟩ : (if ς = 1 then m' i else m i) = k i + 1 ∧
      (if -ς = 1 then m' i else m i) = k i := by
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp_all [Prod.ext_iff]
  obtain ⟨S', _, l', b', -, hl', h1⟩ :=
    exists_sheets_add_sum_eq hR h hTO hdir hn hr hW hκ hσ hS hz hz' (hm (-ς))
  obtain ⟨S, R, l, b, hR0, hl, h2⟩ :=
    exists_sheets_add_sum_eq hR h hTO hdir hn hr hW hκ hσ hS hz hz' (hm ς)
  obtain rfl : l' = 0 := by omega
  obtain rfl : l = 1 := by omega
  obtain ⟨c', hc'⟩ : ∃ c : ℂ, S' < ((-ς : ℤˣ) : ℤ) * c.re := ⟨(((-ς : ℤˣ) : ℤ) * (S' + 1) : ℝ), by
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp⟩
  refine ⟨S, R, b 0, hR0, fun c hc => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h2 c hc
  refine ⟨h3 0, fun x hx => by simpa using h4 x hx, ?_⟩
  filter_upwards [(h1 c' hc').2.2, h5, eventually_hasWinding_orbit hR h hTO hdir hn hr hW hκ hσ hS
    hz hz' (max |c'.re| |c.re|)] with δ h5 h6 h7
  filter_upwards [h5, h6, h7] with n ⟨m₀, w, h8, h9, _⟩ ⟨m₁, w₁, h10, h11, h12⟩ h7
  have h13 : m₁ = m₀ := h11.unique (h7 c' c (le_max_left _ _) (le_max_right _ _) m₀ h9)
  have h14 : w₁ 0 = 1 := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one] at h8 h10
    omega
  exact h14 ▸ h12 0

/-- **The zeros near the only sheet** in a tube count one across the surface. -/
theorem StillSet.IsRigidSurface.exists_discCount_tube {ς : ℤˣ}
    (hς : (if ς = 1 then (m i, m' i) else (m' i, m i)) = (k i, k i + 1))
    (hm : ∀ ς : ℤˣ, ∃ s ∈ Ioo 0 (T i).radius, ∀ᶠ n in atTop, ∃ᶠ t : ℝ in atTop, HasWinding (fun x =>
      tubeSection he u (T i) (ν i) (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
        (((ς : ℤ) * t : ℝ), s * exp (2 * Real.pi * x * I))) 1 (if ς = 1 then m' i else m i)) :
    ∃ ε > 0, ∃ S, ∀ s : ℝ, S ≤ s → ∃ (K : ℝ) (A : Set Y), IsCompact A ∧ A ⊆ O ∩ N.offZeros T ∧
      ∀ᶠ n in atTop, ∀ y ∈ (T i).image ε, ((ς : ℤ) * s, y) ∈ N.surface V Z →
        ∃ Ψ J' q, Ψ 0 = ((ς : ℤ) * s, y) ∧
          MovingPath.IsAxisChart he (N.unitField v) K (N.surface V Z) Ψ J' ∧
          MapsTo Ψ (ball 0 2) (univ ×ˢ A) ∧ IsUnitSection he u (W n) Ψ q ∧
            discCount he u (r n) (W n) (z j n) Ψ q = 1 := by
  obtain ⟨S, R, b, hR0, h1⟩ := exists_only_sheet hR h hTO hdir hn hr hW hκ hσ hS hz hz' hς hm
  obtain ⟨-, -, -, -, -, -, -, hν, -⟩ := hR.exists_isStableTube i
  refine ⟨R, hR0.1, S + 1, fun s hs => ?_⟩
  let g (t : ℝ) : ℂ := ((ς : ℤ) * s : ℝ) + t * I
  have hg (t : ℝ) : (g t).re = (ς : ℤ) * s ∧ (g t).im = t := by simp [g]
  have hgS (t : ℝ) : S < (ς : ℤ) * (g t).re := by
    rw [(hg t).1]
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp <;> linarith
  -- the sheet at this time is a loop off the orbit
  let C := range fun t => (T i).flatBox (ν i) (g t, b (g t))
  have hCZ (t : ℝ) : (T i).flatBox (ν i) (g t, b (g t)) ∈ N.surface V Z :=
    ((h1 _ (hgS t)).2.1 _ (h1 _ (hgS t)).1.2.2.1.le).2 rfl
  have hC : IsPreconnected C := by
    refine isPreconnected_range (continuous_iff_continuousAt.2 fun t => ?_)
    have h2 : ContinuousAt g t := by fun_prop
    exact ContinuousAt.comp (g := (T i).flatBox (ν i)) (f := fun t => (g t, b (g t)))
      (((T i).contMDiffOn_flatBox (ν i)).continuousOn.continuousAt
        ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds
          ((h1 _ (hgS t)).1.2.2.1.trans hR0.2)))
      (h2.prodMk (ContinuousAt.comp (g := b) (h1 _ (hgS t)).1.1.continuousAt h2))
  obtain ⟨ρ, hρ, h2⟩ := exists_forall_notMem_of_notMem_closure (ν i)
    (hR.notMem_closure_surface h i) |s|
  let A' := T i '' {p | ‖p.2‖ ≤ R} \ (T i).image (min ρ R)
  have hA' : IsCompact A' := (((T i).isClosed_image_le hR0.2).sdiff
    ((T i).isOpen_image he ((min_le_right _ _).trans hR0.2.le))).isCompact
  have hA'O : A' ⊆ O ∩ N.offZeros T := by
    rintro _ ⟨⟨p, hp, rfl⟩, hp'⟩
    have h3 := lt_of_le_of_lt hp hR0.2
    refine ⟨hTO i ⟨p, h3, rfl⟩, h.apply_mem_offZeros h3 fun h4 => hp' ⟨p, ?_, rfl⟩⟩
    simpa [h4] using ⟨hρ, hR0.1⟩
  have hCA : C ⊆ N.surface V Z ∩ univ ×ˢ A' := by
    rintro _ ⟨t, rfl⟩
    have h3 := (h1 _ (hgS t)).1.2.2.1
    have h4 := LinearTube.norm_exp_mul_snd (ν i) (g t, b (g t))
    refine ⟨hCZ t, mem_univ _, ⟨_, h4.trans_le h3.le, rfl⟩, ?_⟩
    rintro ⟨p, hp, h5⟩
    have h6 := (((T i).eq_iff _ _ (lt_trans hp ((min_le_right _ _).trans_lt hR0.2))
      (h4.trans_lt (h3.trans hR0.2))).1 h5).1
    refine h2 (g t) (b (g t)) ?_ ?_ (hCZ t)
    · rw [(hg t).1]
      rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
    · exact (h4.symm.trans (congrArg norm h6.symm)).trans_le (hp.le.trans (min_le_left _ _))
  -- one point of it
  obtain ⟨K₀, Ψ₀, J₀, A₀, hΨ0, hΨ, hA₀, hA₀O, hΨA, hq, h3⟩ := exists_isAxisChart_sheet hR0 hr
    (fun n t => hW n t i) hz' (image_tube_subset h hTO i) (hz.mono inter_subset_left) hn
    (fun η => h.exists_norm_lt_tube hTO hκ hσ hS i hR0.2) (h.isAdapted_tube i) hκ hS
    (fun p hp0 hp => ⟨hTO i ⟨p, hp, rfl⟩, h.apply_mem_offZeros hp hp0⟩) hdir hν
    (h1 _ (hgS 0)).1.1 (h1 _ (hgS 0)).1.2.1 (h1 _ (hgS 0)).1.2.2.1 (h1 _ (hgS 0)).1.2.2.2
  obtain ⟨δ, h3, h4⟩ := (h3.and (h1 _ (hgS 0)).2.2).exists
  obtain ⟨K, A, hA, hAO, h5⟩ := hS.exists_isAxisChart A' hA' hA'O
  refine ⟨K, A, hA, hAO, ?_⟩
  have hzO : HaveBoundsOver he u r W (N.unitField v) (O ∩ N.offZeros T) z :=
    fun A hA hAO => hz' A hA (hAO.trans fun y hy => ⟨hy.1, hy.2.1⟩)
  filter_upwards [hzO.eventually_forall_exists_isUnitSection hdir hn hr hA hAO K,
    MovingPath.eventually_discCount_eq_one hdir hn hκ hr hzO hS j (fun A hA hAO η hη =>
      StillSet.eventually_isNearOver hn hr hκ hσ hz hz' hS.isOpen hA hAO hη) hA₀ hA₀O
      (B := {(T i).flatBox (ν i) (g 0, b (g 0))}) (by
        filter_upwards [hq, h3, h4] with n hq ⟨m₀, h6, h7⟩ h4 p hp
        rw [h7.unique h4, Int.cast_one] at h6
        exact ⟨Ψ₀, J₀, _, hΨ0.trans hp.symm, hΨ, hΨA, hq, h6⟩) hA' hA'O
      (fun p hp => ⟨C, hCA, hC, hp, _, ⟨0, rfl⟩, rfl⟩) hA hAO K] with n h6 h7 y hy hyZ
  have hyC : ((ς : ℤ) * s, y) ∈ C := by
    obtain ⟨p, hp, rfl⟩ := hy
    have h8 : (T i).flatBox (ν i) (g p.1, exp (-(ν i * p.1 * I)) * p.2) = ((ς : ℤ) * s, T i p) := by
      simp [LinearTube.flatBox, hg, ← mul_assoc, ← exp_add]
    have h9 : ‖exp (-(ν i * p.1 * I)) * p.2‖ ≤ R := by
      have h10 := LinearTube.norm_exp_mul_snd (-ν i) (g p.1, p.2)
      rw [(hg p.1).2] at h10
      push_cast at h10
      rw [← neg_mul, ← neg_mul, h10]
      exact hp.le
    rw [← h8] at hyZ ⊢
    exact ⟨p.1, congrArg (fun x => (T i).flatBox (ν i) (g p.1, x))
      (((h1 _ (hgS p.1)).2.1 _ h9).1 hyZ).symm⟩
  obtain ⟨Ψ, J', h8, h9, h10⟩ := h5 _ hyZ (hCA hyC).2.2
  obtain ⟨q, hq⟩ := h6 _ Ψ J' h9.toIsFieldChart h10
  exact ⟨Ψ, J', q, h8, h9, h10, hq, h7 Ψ J' q (h8 ▸ hyC) h9 h10 hq⟩

end SeibergWitten.VortexEnd
