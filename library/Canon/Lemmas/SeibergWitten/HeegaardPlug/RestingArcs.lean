/-
Moving arcs in a three-manifold that come to rest, and small motions that take them to each other.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExpLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingForm
import Canon.Lemmas.SeibergWitten.VortexSurface.ExistsSmallMotion

/-!
# Arcs that come to rest

We are given moving arcs in a three-manifold by coordinates, in which they are graphs over an
interval. If these graphs come to rest at one end, exponentially and with all derivatives, then
small motions take the late arcs to each other, and to their limits.

## Main definition

* `SeibergWitten.HeegaardPlug.IsArcFamily`: moving arcs that come to rest.

## Main results

* `SeibergWitten.HeegaardPlug.IsArcFamily.isSteady`: functions along the arcs come to rest.
* `SeibergWitten.HeegaardPlug.IsArcFamily.exists_isSmallMotion`: the motions.
-/

open Complex Filter Manifold Set SeibergWitten.VortexSurface Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Paths with one end**, which stand still before. -/
theorem isSteady_of_end [CompactSpace M]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {ς δ : ℝ}
    (hς : ς = 1 ∨ ς = -1) (hδ : 0 < δ) {G : ℝ → M → F} {G' : M → F}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × M => G p.1 p.2)
    (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ G') (h0 : ∀ t, ς * t < 1 → ∀ y, G t y = G 0 y)
    (h : ∀ l, ∃ C, ∀ t, 0 ≤ ς * t → ∀ y,
      ‖pathDerivs e (fun s z => G s z - G' z) l t y‖ ≤ C * Real.exp (-(δ * (ς * t)))) :
    IsSteady e G := by
  have hG0 : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ (G 0) := hG.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 (t : ℝ) (y : M) (ht : ς * t < 1) : ∀ᶠ q : ℝ × M in 𝓝 (t, y), G q.1 q.2 = G 0 q.2 := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × M => ς * q.1)
      continuous_const).mem_nhds ht] with q hq using h0 q.1 hq q.2
  refine ⟨⟨hG, fun l => ?_⟩, δ, hδ, fun l => ?_⟩
  · obtain ⟨C, hC⟩ := h l
    obtain ⟨C₀, hC₀⟩ := exists_norm_pathDerivs_const_le he hG0 l
    obtain ⟨C₁, hC₁⟩ := exists_norm_pathDerivs_const_le he hG' l
    refine ⟨max C₀ (|C| + C₁), fun t y => ?_⟩
    rcases lt_or_ge (ς * t) 1 with ht | ht
    · rw [(pathDerivs_congr (g := fun _ => G 0) (h1 t y ht) l).self_of_nhds]
      exact (hC₀ t y).trans (le_max_left _ _)
    · have h2 : G = fun s z => (G s z - G' z) + G' z := by
        funext s z
        abel
      rw [h2, pathDerivs_add he (hG.sub (hG'.comp contMDiff_snd)) (hG'.comp contMDiff_snd)]
      refine ((norm_add_le _ _).trans (add_le_add ?_ (hC₁ t y))).trans (le_max_right _ _)
      refine (hC t (by linarith) y).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg C) ?_))
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hδ.le (by linarith)))
  · have h2 : (fun t y => pathDeriv e (fun s z => G s z - G' z) t y (unit 0)) =
        fun t y => pathDeriv e G t y (unit 0) := by
      funext t y
      simp [pathDeriv_unit_zero]
    obtain ⟨C, hC⟩ := h (l ++ [0])
    simp only [pathDerivs_append] at hC
    refine ⟨|C|, fun ⟨t, y⟩ _ => ?_⟩
    rcases lt_or_ge (ς * t) 1 with ht | ht
    · have h3 := pathDerivs_congr (e := e) (g := fun _ => G 0) (h1 t y ht) [0]
      have h4 : pathDerivs e (fun _ => G 0) [0] = fun _ _ => 0 := by
        funext t y
        simp [pathDerivs, pathDeriv_unit_zero]
      rw [h4] at h3
      have h5 := (pathDerivs_congr (e := e) (f := fun t y => pathDeriv e G t y (unit 0))
        (g := fun _ _ => 0) h3 l).self_of_nhds
      rw [h5, pathDerivs_zero, norm_zero]
      positivity
    · have h3 : |t| = ς * t := by
        rcases hς with rfl | rfl
        · rw [one_mul] at ht ⊢
          exact abs_of_nonneg (by linarith)
        · rw [neg_one_mul] at ht ⊢
          exact abs_of_nonpos (by linarith)
      have h4 := hC t (by linarith) y
      change ‖pathDerivs e
        (fun t y => pathDeriv e (fun s z => G s z - G' z) t y (unit 0)) l t y‖ ≤ _ at h4
      rw [h2] at h4
      change _ ≤ |C| * Real.exp (-(δ * |t|))
      rw [h3]
      exact h4.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)

/-- A clock that runs at late times only, where it shows the time. -/
theorem exists_clock {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (R : ℝ) : ∃ (θ : ℝ → ℝ) (b : ℝ),
    ContDiff ℝ ∞ θ ∧ (∀ t, R < ς * θ t) ∧ (∀ t, b ≤ ς * t → θ t = t) ∧
      ∀ t, ς * t < 1 → θ t = θ 0 := by
  obtain ⟨c, hc, h0, h1, h2, -⟩ := exists_delayClock
  have hςς (t : ℝ) : ς * (ς * t) = t := by rcases hς with rfl | rfl <;> ring
  have hR := abs_nonneg R
  have h3 (t : ℝ) (ht : ς * t < 1) : c (ς * t - (|R| + 2)) = 0 := h1 _ (by linarith)
  refine ⟨fun t => ς * (|R| + 2 + c (ς * t - (|R| + 2))), |R| + 2, ?_, fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact contDiff_const.mul (contDiff_const.add (hc.comp (by fun_prop)))
  · rw [hςς]
    linarith [le_abs_self R, h2 (ς * t - (|R| + 2))]
  · simp only
    rw [h0 _ (sub_nonneg.2 ht), add_sub_cancel, hςς]
  · simp only
    rw [h3 t ht, h3 0 (by simp)]

variable {J : Type*} {n : J → ℂ × ℝ → M} {D : J → Set (ℂ × ℝ)} {κ ς : ℝ} {ζ ζ' : J → ℝ × ℝ → ℂ}

/-- Arcs in a three-manifold that move until they come to rest at one end. In the coordinates `n j`
on the set `D j` the points of the arc at the time `t` are `(ζ j (t, τ), τ)`, and those of the limit
are given by `ζ' j`. -/
structure IsArcFamily (κ ς : ℝ) (n : J → ℂ × ℝ → M) (D : J → Set (ℂ × ℝ)) (ζ ζ' : J → ℝ × ℝ → ℂ) :
    Prop where
  isOpen (j : J) : IsOpen (D j)
  isLocalDiffeomorphAt (j : J) (p : ℂ × ℝ) (hp : p ∈ D j) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (n j) p
  hasExpLimit (j : J) (K : Set ℝ) (hK : IsCompact K) (hKD : K ⊆ Prod.snd '' D j) :
    HasExpLimit κ ς (Prod.snd '' D j) K (ζ j) (ζ' j)
  mem (j : J) (x : ℝ × ℝ) (hx : x.2 ∈ Prod.snd '' D j) : (ζ j x, x.2) ∈ D j ∧ (ζ' j x, x.2) ∈ D j
  eq_of_lt (j : J) (t τ : ℝ) (ht : ς * t < 1) (hτ : τ ∈ Prod.snd '' D j) : ζ j (t, τ) = ζ j (0, τ)
  eq_of_eq (i j : J) (p q : ℂ × ℝ) (hp : p ∈ D i) (hq : q ∈ D j) (h : n i p = n j q) (t : ℝ) :
    n i (ζ i (t, p.2), p.2) = n j (ζ j (t, q.2), q.2)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Maps that are smooth in local coordinates are smooth. -/
private theorem contMDiffOn_of_comp_eq {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    (hn : ∀ j, ∀ p ∈ D j, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (n j) p)
    (hD : ∀ j, IsOpen (D j)) {g : J → ℝ × ℂ × ℝ → N}
    (hg : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℂ × ℝ) I' ∞ (g j) (univ ×ˢ D j)) {G : ℝ → M → N}
    (hGn : ∀ j s, ∀ p ∈ D j, G s (n j p) = g j (s, p)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) I' ∞ (fun q : ℝ × M => G q.1 q.2)
      (univ ×ˢ ⋃ j, n j '' D j) := by
  rintro ⟨s, x⟩ ⟨-, hx⟩
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨Φ, hpΦ, hΦ⟩ := hn j p hp
  have h3 : n j p ∈ Φ.target := hΦ hpΦ ▸ Φ.map_source hpΦ
  have h4 : Φ.symm (n j p) = p := by
    rw [hΦ hpΦ]
    exact Φ.left_inv hpΦ
  have h5 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Φ.symm (n j p) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h3)
  have h6 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) I' ∞
      (fun q : ℝ × M => g j (q.1, Φ.symm q.2)) (s, n j p) := by
    have h7 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ × ℝ) I' ∞ (g j) (s, Φ.symm (n j p)) :=
      (hg j).contMDiffAt ((isOpen_univ.prod (hD j)).mem_nhds ⟨trivial, h4.symm ▸ hp⟩)
    exact h7.comp (s, n j p) (f := fun q : ℝ × M => (q.1, Φ.symm q.2))
      (contMDiffAt_fst.prodMk_space (h5.comp (s, n j p) contMDiffAt_snd))
  refine (h6.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have h7 : ∀ᶠ x in 𝓝 (n j p), x ∈ Φ.target ∧ Φ.symm x ∈ D j :=
    (Φ.open_target.eventually_mem h3).and
      (h5.continuousAt.eventually (h4.symm ▸ (hD j).eventually_mem hp))
  filter_upwards [continuousAt_snd.eventually h7] with q hq
  have h8 : n j (Φ.symm q.2) = q.2 := (hΦ (Φ.map_target hq.1)).trans (Φ.right_inv hq.1)
  exact (congrArg (G q.1) h8).symm.trans (hGn j q.1 _ hq.2)

namespace IsArcFamily

omit [IsManifold (𝓡 3) ∞ M] in
/-- Two families of arcs that agree where they meet. -/
theorem sum {J' : Type*} {n' : J' → ℂ × ℝ → M} {D' : J' → Set (ℂ × ℝ)} {u u' : J' → ℝ × ℝ → ℂ}
    (h : IsArcFamily κ ς n D ζ ζ') (h' : IsArcFamily κ ς n' D' u u')
    (hn : ∀ i j, ∀ p ∈ D i, ∀ q ∈ D' j, n i p = n' j q → ∀ t,
      n i (ζ i (t, p.2), p.2) = n' j (u j (t, q.2), q.2)) :
    IsArcFamily κ ς (Sum.elim n n') (Sum.elim D D') (Sum.elim ζ u) (Sum.elim ζ' u') where
  isOpen := by
    rintro (j | j)
    exacts [h.isOpen j, h'.isOpen j]
  isLocalDiffeomorphAt := by
    rintro (j | j)
    exacts [h.isLocalDiffeomorphAt j, h'.isLocalDiffeomorphAt j]
  hasExpLimit := by
    rintro (j | j)
    exacts [h.hasExpLimit j, h'.hasExpLimit j]
  mem := by
    rintro (j | j)
    exacts [h.mem j, h'.mem j]
  eq_of_lt := by
    rintro (j | j)
    exacts [h.eq_of_lt j, h'.eq_of_lt j]
  eq_of_eq := by
    rintro (i | i) (j | j) p q hp hq hpq t
    · exact h.eq_of_eq i j p q hp hq hpq t
    · exact hn i j p hp q hq hpq t
    · exact (hn j i q hq p hp hpq.symm t).symm
    · exact h'.eq_of_eq i j p q hp hq hpq t

variable (h : IsArcFamily κ ς n D ζ ζ')
include h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points of the arcs tend to their limits. -/
theorem tendsto (hκ : 0 < κ) (hς : ς = 1 ∨ ς = -1) (j : J) {τ : ℝ} (hτ : τ ∈ Prod.snd '' D j) :
    Tendsto (fun t => n j (ζ j (ς * t, τ), τ)) atTop (𝓝 (n j (ζ' j (0, τ), τ))) :=
  (h.isLocalDiffeomorphAt j _ (h.mem j (0, τ) hτ).2).contMDiffAt.continuousAt.tendsto.comp
    (((h.hasExpLimit j {τ} isCompact_singleton (singleton_subset_iff.2 hτ)).tendsto hκ hς
      rfl).prodMk_nhds tendsto_const_nhds)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The projection to the arcs** and to their limits. -/
theorem exists_projection [T2Space M] (hκ : 0 < κ) (hς : ς = 1 ∨ ς = -1) :
    ∃ (r : ℝ → M → M) (r' : M → M), (∀ t j, ∀ p ∈ D j, r t (n j p) = n j (ζ j (t, p.2), p.2)) ∧
      ∀ j, ∀ p ∈ D j, r' (n j p) = n j (ζ' j (0, p.2), p.2) := by
  classical
  have key (u : J → ℝ × ℝ → ℂ) (t : ℝ) (hu : ∀ i j p q, p ∈ D i → q ∈ D j → n i p = n j q →
      n i (u i (t, p.2), p.2) = n j (u j (t, q.2), q.2)) :
      ∃ r : M → M, ∀ j, ∀ p ∈ D j, r (n j p) = n j (u j (t, p.2), p.2) := by
    refine ⟨fun y => if h : ∃ q : J × ℂ × ℝ, q.2 ∈ D q.1 ∧ n q.1 q.2 = y then
      n h.choose.1 (u h.choose.1 (t, h.choose.2.2), h.choose.2.2) else y, fun j p hp => ?_⟩
    have h1 : ∃ q : J × ℂ × ℝ, q.2 ∈ D q.1 ∧ n q.1 q.2 = n j p := ⟨(j, p), hp, rfl⟩
    exact (dif_pos h1).trans (hu _ j _ p h1.choose_spec.1 hp h1.choose_spec.2)
  choose r hr using fun t => key ζ t fun i j p q hp hq hpq => h.eq_of_eq i j p q hp hq hpq t
  obtain ⟨r', hr'⟩ := key ζ' 0 fun i j p q hp hq hpq => by
    refine tendsto_nhds_unique (h.tendsto hκ hς i ⟨p, hp, rfl⟩) ?_
    simp only [h.eq_of_eq i j p q hp hq hpq]
    exact h.tendsto hκ hς j ⟨q, hq, rfl⟩
  exact ⟨r, r', fun t j p hp => hr t j p hp, hr'⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The limits do not depend on the time. -/
theorem limit_eq (j : J) (t τ : ℝ) : ζ' j (t, τ) = ζ' j (0, τ) := by
  rw [← (h.hasExpLimit j ∅ isCompact_empty (empty_subset _)).limit_eq t (0, τ)]
  simp

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coordinates cover an open set. -/
theorem isOpen_iUnion : IsOpen (⋃ j, n j '' D j) := by
  refine _root_.isOpen_iUnion fun j => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← (h.isLocalDiffeomorphAt j p hp).map_nhds_eq']
  exact image_mem_map ((h.isOpen j).mem_nhds hp)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The projections are smooth. -/
theorem contMDiff_projection {r : ℝ → M → M} {u : J → ℝ × ℝ → ℂ} (hu : u = ζ ∨ u = ζ')
    (hr : ∀ t j, ∀ p ∈ D j, r t (n j p) = n j (u j (t, p.2), p.2)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => r q.1 q.2)
      (univ ×ˢ ⋃ j, n j '' D j) := by
  refine contMDiffOn_of_comp_eq h.isLocalDiffeomorphAt h.isOpen
    (g := fun j q => n j (u j (q.1, q.2.2), q.2.2)) (fun j => ?_) fun j t p hp => hr t j p hp
  rintro ⟨t, p⟩ ⟨-, hp⟩
  have hτ : p.2 ∈ Prod.snd '' D j := ⟨p, hp, rfl⟩
  have h0 := h.hasExpLimit j ∅ isCompact_empty (empty_subset _)
  have h1 : ContDiffAt ℝ ∞ (u j) (t, p.2) ∧ (u j (t, p.2), p.2) ∈ D j := by
    have h2 := (isOpen_univ.prod (isOpenMap_snd _ (h.isOpen j))).mem_nhds
      (show (t, p.2) ∈ (univ : Set ℝ) ×ˢ (Prod.snd '' D j) from ⟨trivial, hτ⟩)
    rcases hu with rfl | rfl
    · exact ⟨h0.contDiffOn.contDiffAt h2, (h.mem j (t, p.2) hτ).1⟩
    · exact ⟨h0.contDiffOn_limit.contDiffAt h2, (h.mem j (t, p.2) hτ).2⟩
  exact ((h.isLocalDiffeomorphAt j _ h1.2).contMDiffAt.comp (t, p)
    (f := fun q : ℝ × ℂ × ℝ => (u j (q.1, q.2.2), q.2.2)) (ContDiffAt.contMDiffAt
      ((h1.1.comp (t, p) (f := fun q : ℝ × ℂ × ℝ => (q.1, q.2.2)) (by fun_prop)).prodMk
        (by fun_prop)))).contMDiffWithinAt

omit [IsManifold (𝓡 3) ∞ M] in
/-- Functions along the arcs, cut off. -/
private theorem contMDiff_smul_projection {r : ℝ → M → M} {u : J → ℝ × ℝ → ℂ}
    (hu : u = ζ ∨ u = ζ') (hr : ∀ t j, ∀ p ∈ D j, r t (n j p) = n j (u j (t, p.2), p.2))
    {f : M → F} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f) {χ : M → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hχD : tsupport χ ⊆ ⋃ j, n j '' D j) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun q : ℝ × M => χ q.2 • f (r q.1 q.2) := by
  rintro ⟨t, y⟩
  by_cases hy : y ∈ tsupport χ
  · have h2 := (h.contMDiff_projection hu hr).contMDiffAt
      ((isOpen_univ.prod h.isOpen_iUnion).mem_nhds (show (t, y) ∈ univ ×ˢ _ from ⟨trivial, hχD hy⟩))
    exact (hχ.comp contMDiff_snd (t, y)).smul ((hf _).comp (t, y) h2)
  · refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually ((isClosed_tsupport χ).isOpen_compl.eventually_mem
      hy)] with q hq
    rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]

/-- **Functions along the arcs** come to rest. -/
theorem isSteady [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hκ : 0 < κ)
    (hς : ς = 1 ∨ ς = -1) {r : ℝ → M → M} {r' : M → M}
    (hr : ∀ t j, ∀ p ∈ D j, r t (n j p) = n j (ζ j (t, p.2), p.2))
    (hr' : ∀ j, ∀ p ∈ D j, r' (n j p) = n j (ζ' j (0, p.2), p.2)) {f : M → F}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f) {χ : M → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hχD : tsupport χ ⊆ ⋃ j, n j '' D j) : IsSteady e fun t y => χ y • f (r t y) := by
  have hr'' (t : ℝ) (j : J) (p : ℂ × ℝ) (hp : p ∈ D j) : r' (n j p) = n j (ζ' j (t, p.2), p.2) := by
    rw [hr' j p hp, h.limit_eq j t]
  have hG := h.contMDiff_smul_projection (.inl rfl) hr hf hχ hχD
  have hG' := h.contMDiff_smul_projection (r := fun _ => r') (.inr rfl) hr'' hf hχ hχD
  refine isSteady_of_end he hς hκ (G' := fun y => χ y • f (r' y)) hG
    (hG'.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)) (fun t ht y => ?_) fun l => ?_
  · by_cases hy : y ∈ tsupport χ
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 (hχD hy)
      rw [hr t j p hp, hr 0 j p hp, h.eq_of_lt j t p.2 ht ⟨p, hp, rfl⟩]
    · simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  set H : ℝ → M → F := fun t y => χ y • f (r t y) - χ y • f (r' y)
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun q : ℝ × M => H q.1 q.2 := hG.sub hG'
  have hc : IsCompact (tsupport χ) := (isClosed_tsupport χ).isCompact
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, 0 ≤ ς * t → ∀ y ∈ tsupport χ,
      ‖pathDerivs e H l t y‖ ≤ C * Real.exp (-(κ * (ς * t))) := by
    refine hc.induction_on (p := fun B => ∃ C, ∀ t, 0 ≤ ς * t → ∀ y ∈ B,
      ‖pathDerivs e H l t y‖ ≤ C * Real.exp (-(κ * (ς * t)))) ⟨0, by simp⟩
      (fun B B' hB ⟨C, hC⟩ => ⟨C, fun t ht y hy => hC t ht y (hB hy)⟩) ?_ fun y hy => ?_
    · rintro B B' ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨max C C', fun t ht y hy => ?_⟩
      rcases hy with hy | hy
      · exact (hC t ht y hy).trans (by gcongr; exact le_max_left _ _)
      · exact (hC' t ht y hy).trans (by gcongr; exact le_max_right _ _)
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 (hχD hy)
    obtain ⟨K, hKp, hKD, hK⟩ := local_compact_nhds ((h.isOpen j).mem_nhds hp)
    have hn := h.isLocalDiffeomorphAt j
    have hI : IsOpen (Prod.snd '' D j) := isOpenMap_snd _ (h.isOpen j)
    have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    have hKI : Prod.snd '' K ⊆ Prod.snd '' D j := image_mono hKD
    have hO : IsOpen ((univ : Set ℝ) ×ˢ D j) := isOpen_univ.prod (h.isOpen j)
    have hS : {t | 0 ≤ ς * t} ×ˢ K ⊆ univ ×ˢ D j := prod_mono (subset_univ _) hKD
    have hs {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : M → W}
        (hg : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ g) : ContDiffOn ℝ ∞ (fun p => g (n j p)) (D j) :=
      fun p hp => ((hg _).comp p (hn p hp).contMDiffAt).contDiffAt.contDiffWithinAt
    -- the function along the arc
    have h1 := (h.hasExpLimit j _ hK2 hKI).comp hI hKI hκ hς hK2
      (V := {q : ℝ × ℂ | (q.2, q.1) ∈ D j}) ((h.isOpen j).preimage (by fun_prop))
      (Φ := fun q => f (n j (q.2, q.1))) ((hs hf).comp (by fun_prop) fun q hq => hq)
      (fun x hx => (h.mem j x hx).1) fun x hx => (h.mem j x hx).2
    let π : ℝ × ℂ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ)))
    have h2 (N : ℕ) := (h1.derivBoundOn N).comp hO hS
      (w := fun q : ℝ × ℂ × ℝ => Real.exp (-(κ * (ς * q.1)))) (isOpen_univ.prod hI)
      (HasExpLimit.endStrip_subset hKI) (h1.contDiffOn.sub h1.contDiffOn_limit)
      π.contDiff.contDiffOn (fun q hq => ⟨trivial, q.2, hq.2, rfl⟩)
      (fun q hq => ⟨hq.1, q.2, hq.2, rfl⟩) (fun _ _ => (Real.exp_pos _).le) (K := 1)
      (fun q _ => (one_mul _).ge) (.fderiv_clm π _)
    have h3 (N : ℕ) : DerivBoundOn N (fun q : ℝ × ℂ × ℝ => Real.exp (-(κ * (ς * q.1))))
        (fun q => H q.1 (n j q.2)) ({t | 0 ≤ ς * t} ×ˢ K) := by
      have h4 := DerivBoundOn.bilinear hO hS (.lsmul ℝ ℝ)
        ((hs hχ).comp contDiffOn_snd fun q hq => hq.2)
        ((h1.contDiffOn.sub h1.contDiffOn_limit).comp π.contDiff.contDiffOn
          fun q hq => ⟨trivial, q.2, hq.2, rfl⟩) (fun _ _ => zero_le_one)
        (fun _ _ => (Real.exp_pos _).le) ((DerivBoundOn.comp_snd (h.isOpen j) (hs hχ) hK
          hKD).mono_set (prod_mono_left (subset_univ _))) (h2 N)
      simp only [one_mul] at h4
      refine h4.congr_eventuallyEq fun q hq =>
        eventually_of_mem (hO.mem_nhds (hS hq)) fun q hq => ?_
      simp only [H, hr q.1 j q.2 hq.2, hr'' q.1 j q.2 hq.2, ← smul_sub]
      rfl
    obtain ⟨C, hC⟩ := (derivBoundOn_pathDerivs he hn (h.isOpen j) hH hKD hK
      (T := {t | 0 ≤ ς * t}) (w := fun t => Real.exp (-(κ * (ς * t))))
      (fun _ _ => (Real.exp_pos _).le) h3 l 0).exists_norm_le
    refine ⟨n j '' K, mem_nhdsWithin_of_mem_nhds ?_, C, ?_⟩
    · rw [← (hn p hp).map_nhds_eq']
      exact image_mem_map hKp
    · rintro t ht _ ⟨q, hq, rfl⟩
      exact hC (t, q) ⟨ht, hq⟩
  refine ⟨max C 0, fun t ht y => ?_⟩
  by_cases hy : y ∈ tsupport χ
  · exact (hC t ht y hy).trans (by gcongr; exact le_max_left _ _)
  · rw [pathDerivs_eq_zero (Ω := {q : ℝ × M | q.2 ∉ tsupport χ})
      ((isClosed_tsupport χ).isOpen_compl.preimage continuous_snd) (fun q hq => ?_) l (t, y) hy,
      norm_zero]
    · positivity
    · simp only [H, image_eq_zero_of_notMem_tsupport hq, zero_smul, sub_zero]

/-- **Moving arcs that come to rest** are taken to each other, and to their limits, by small
motions. -/
theorem exists_isSmallMotion [Finite J] [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hκ : 0 < κ)
    (hς : ς = 1 ∨ ς = -1) {K : J → Set ℝ} (hK : ∀ j, IsCompact (K j))
    (hKD : ∀ j, K j ⊆ Prod.snd '' D j) {O : Set (M × M)} (hO : O ∈ 𝓝ˢ (diagonal M)) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ b in atTop,
      ∀ u ∈ ({fun j x => ζ j (ς * b, x.2), ζ'} : Set (J → ℝ × ℝ → ℂ)), ∃ φ : ℝ → M → M,
        IsSmallMotion e δ φ ∧ (∀ t, Function.Bijective (φ t)) ∧ (∀ t y, (y, φ t y) ∈ O) ∧
        (∀ t, ∀ y ∉ ⋃ j, n j '' D j, φ t y = y) ∧
        (∀ j, ∀ p ∈ D j, (∀ t, ζ j (t, p.2) = u j (0, p.2)) → ∀ t, φ t (n j p) = n j p) ∧
        ∀ t, b ≤ ς * t → ∀ j, ∀ τ ∈ K j, φ t (n j (ζ j (t, τ), τ)) = n j (u j (0, τ), τ) := by
  obtain ⟨r, r', hr, hr'⟩ := h.exists_projection hκ hς
  -- the points of the arcs stay in a compact set
  have h1 (j : J) := (h.hasExpLimit j _ (hK j) (hKD j)).exists_isCompact (hKD j) hκ hς (hK j)
    (V := {q : ℝ × ℂ | (q.2, q.1) ∈ D j}) ((h.isOpen j).preimage (by fun_prop))
    (fun x hx => (h.mem j x (hKD j hx.2)).1) fun x hx => (h.mem j x (hKD j hx.2)).2
  choose Q hQD hQ hQK using h1
  have h2 : IsCompact (⋃ j, (fun q : ℝ × ℂ => n j (q.2, q.1)) '' Q j) :=
    isCompact_iUnion fun j => (hQ j).image_of_continuousOn fun q hq =>
      ((h.isLocalDiffeomorphAt j _ (hQD j hq)).contMDiffAt.continuousAt.comp
        (f := fun q : ℝ × ℂ => (q.2, q.1)) (by fun_prop)).continuousWithinAt
  have h3 : (⋃ j, (fun q : ℝ × ℂ => n j (q.2, q.1)) '' Q j) ⊆ ⋃ j, n j '' D j :=
    iUnion_mono fun j => by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, hQD j hq, rfl⟩
  have h4 := VortexSurface.exists_isSmallMotion he hς h.isOpen_iUnion h2 h3 (r' := r')
    (fun y hy => ?_)
    (fun f hf χ hχ hχD => h.isSteady he hκ hς hr hr' hf hχ hχD) hO hδ
  · filter_upwards [h4, eventually_ge_atTop 0] with b hb hb0 u hu
    obtain ⟨r'', hr'', h5⟩ : ∃ r'' ∈ ({r (ς * b), r'} : Set (M → M)),
        ∀ j, ∀ p ∈ D j, r'' (n j p) = n j (u j (0, p.2), p.2) := by
      rcases hu with rfl | rfl
      · exact ⟨r (ς * b), .inl rfl, fun j p hp => hr _ j p hp⟩
      · exact ⟨r', .inr rfl, hr'⟩
    obtain ⟨φ, hφ, hφb, hφO, hφU, hφr⟩ := hb r'' hr''
    refine ⟨φ, hφ, hφb, hφO, fun t y hy => hφU t y (.inl hy), fun j p hp hu t =>
      hφU t _ (.inr fun s => ?_), fun t ht j τ hτ => ?_⟩
    · rw [hr s j p hp, h5 j p hp, hu s]
    · have h6 := (h.mem j (t, τ) (hKD j hτ)).1
      rw [hφr t ht _ (mem_iUnion.2 ⟨j, _, (hQK j (t, τ) ⟨hb0.trans ht, hτ⟩).1, rfl⟩) (hr t j _ h6),
        h5 j _ h6]
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
    simp only [hr _ j p hp, hr' j p hp]
    exact h.tendsto hκ hς j ⟨p, hp, rfl⟩

end IsArcFamily

end SeibergWitten.HeegaardPlug
