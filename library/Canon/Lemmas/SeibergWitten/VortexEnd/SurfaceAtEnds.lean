/-
The ends of surfaces along moving fields are surfaces that do not move.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtRest

/-!
# The surface at its ends

A surface up to the zeros of a field is given by a section that comes to rest at both ends, with the
field. Its limits there are sections, too, and give surfaces that do not move. In the tubes their
zeros are the cores, with the multiplicities of the end.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.limit`: the limits.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_end`: they exist.
-/

open Complex Filter Function Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ}
  {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

omit [T2Space Y] [CompactSpace Y] [Finite ι] in
/-- A power of the coordinate near a core is a section. -/
private theorem isSectionAt_core {v' : Y → Fin 3 → ℝ}
    {σ' : Y → ℍ[ℝ]} (hσ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ')
    (himQ : ∀ y, imQ (v' y) * σ' y = σ' y * imQ (direction he u y)) {d : ι → ℤ}
    (hσT : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 → σ' (T i p) =
      orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ k i)) (i : ι) (t : ℝ) :
    IsSectionAt he u v' T k (univ ×ˢ {y | σ' y = 0 ∧ y ∉ V ∧ ∀ i t, T i (t, 0) ≠ y})
      (fun _ => σ') (0, T i (t, 0)) := by
  have hr (i : ι) : 0 < (T i).radius / 2 := half_pos (T i).radius_pos
  have h1 : ∀ᶠ q : ℝ × Y in 𝓝 (0, T i (t, 0)), q.2 ∈ (T i).image ((T i).radius / 2) :=
    continuousAt_snd.eventually (((T i).isOpen_image he (by linarith [hr i])).mem_nhds
      ⟨(t, 0), by simpa using hr i, rfl⟩)
  have h2 (q : Y) (hq : q ∈ (T i).image ((T i).radius / 2)) (h0 : σ' q = 0) :
      k i ≠ 0 ∧ ∃ t, q = T i (t, 0) := by
    obtain ⟨p, hp, rfl⟩ := hq
    rw [hσT i p hp, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero, mul_eq_zero,
      or_iff_right (exp_ne_zero _)] at h0
    refine ⟨fun hk => by simp [hk] at h0, p.1, ?_⟩
    rw [← eq_zero_of_pow_eq_zero h0]
  have h3 (j : ι) (t : ℝ) (hk : k j ≠ 0) : σ' (T j (t, 0)) = 0 := by
    rw [hσT j (t, 0) (by simpa using hr j), zero_pow hk, mul_zero, ← norm_eq_zero, norm_orbitSpinor,
      norm_zero]
  have h4 : ∀ᶠ q : ℝ × Y in 𝓝 (0, T i (t, 0)),
      q ∉ (univ ×ˢ {y | σ' y = 0 ∧ y ∉ V ∧ ∀ i t, T i (t, 0) ≠ y} : Set (ℝ × Y)) :=
    h1.mono fun q hq hqL => by
      obtain ⟨t', ht'⟩ := (h2 q.2 hq hqL.2.1).2
      exact hqL.2.2.2 i t' ht'.symm
  refine ⟨.of_forall fun q => (hσ'.comp contMDiff_snd) q, .of_forall fun q => himQ q.2, ?_,
    h4.mono fun q hq hq' => absurd hq' hq, fun h => absurd h h4.self_of_nhds, fun j t' hk ht' => ?_⟩
  · filter_upwards [h1] with q hq
    refine ⟨fun h0 => ?_, fun h => h.elim (fun h => h.2.1) fun ⟨j, t', hk, ht'⟩ => ht' ▸ h3 j t' hk⟩
    obtain ⟨hk, t', ht'⟩ := h2 q.2 hq h0
    exact .inr ⟨i, t', hk, ht'⟩
  · refine ⟨fun q => exp (2 * Real.pi * I * d j * q.2.1 / (T j).period), exp_ne_zero _, ?_⟩
    have h5 : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (0, t', 0), ‖q.2.2‖ < (T j).radius / 2 :=
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℂ => ‖q.2.2‖).continuousAt.eventually
        (gt_mem_nhds (by simpa using hr j))
    filter_upwards [h5] with q hq
    exact ⟨((contDiff_phase (d j) (T j).period).comp
      (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.1)).contDiffAt, hσT j q.2 hq⟩

include hdir hn

/-- The limit of a section is the section of a surface that does not move. -/
private theorem isSurfaceSection_limit (h : IsSurfaceSection he u v T k m m' ν V Z a a' σ)
    (hV : IsClosed V) (hVT : ∀ y ∈ V, ∀ i t, T i (t, 0) ≠ y) {ς : ℤˣ} {k' : ι → ℕ}
    {a₀ : (i : ι) → Fin (k' i) → ℂ → ℂ} (hς : IsSheetedEnd T ν (ς : ℤ) a₀ σ)
    (hν : ∀ i, 1 < k' i → 1 < m i ∨ 1 < m' i) {v' : Y → Fin 3 → ℝ} {σ' : Y → ℍ[ℝ]}
    (hv' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v') (hσ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ')
    (hvt : ∀ y, Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' y)))
    (hσt : ∀ y, Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' y))) :
    IsSurfaceSection he u (fun _ => v') T k' k' k' ν V
      (univ ×ˢ {y | σ' y = 0 ∧ y ∉ V ∧ ∀ i t, T i (t, 0) ≠ y}) (fun _ _ _ => 0) (fun _ _ _ => 0)
        fun _ => σ' := by
  obtain ⟨d, hd⟩ := hς.exists_tendsto
  have hσT (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius / 2) :=
    tendsto_nhds_unique (hσt (T i p)) (hd i p hp)
  have hu1 (y : Y) : v' y ⬝ᵥ v' y = 1 :=
    tendsto_nhds_unique ((((by fun_prop : Continuous fun w : Fin 3 → ℝ => w ⬝ᵥ w).tendsto _).comp
      (hvt y)).congr fun t => h.dotProduct_self _ y) tendsto_const_nhds
  have himQ (y : Y) : imQ (v' y) * σ' y = σ' y * imQ (direction he u y) :=
    tendsto_nhds_unique (((imQCLM.continuous.tendsto _).comp (hvt y)).mul (hσt y))
      (((hσt y).mul_const _).congr fun t => (h.imQ_mul _ y).symm)
  have htr (y : Y) (hy : ∀ i t, T i (t, 0) ≠ y) (h0 : σ' y = 0) :
      IsTransverseAt he u v' (fun _ => σ') (0, y) := by
    by_cases hyT : ∃ i, y ∈ (T i).image ((T i).radius / 3)
    · obtain ⟨i, p, hp, rfl⟩ := hyT
      have hp' : ‖p.2‖ < (T i).radius / 2 := hp.trans (by linarith [(T i).radius_pos])
      exact absurd h0 (hς.ne_zero hp' (fun h3 => hy i p.1 (congrArg (T i) (Prod.ext rfl h3.symm)))
        (hσt _))
    · obtain ⟨c, hc, hle⟩ := h.exists_le
      exact isTransverseAt_limit hn h.dotProduct_self h.isSteady hc
        (fun t => hle t y fun i hi => hyT ⟨i, hi⟩) (hvt y) hσt h0
  refine isSurfaceSection_of_le hdir hv' hu1 hσ' himQ (fun y hy => ?_)
    (fun y hy h0 => htr y (hVT y hy) h0) (fun y hy i t _ ht => hy.2.2 i t ht.symm)
    (fun i => ⟨d i, hσT i⟩) (fun i r hr => ?_) fun i hi => h.rotation_eq i (hν i hi)
  · by_cases hyT : ∃ i t, T i (t, 0) = y
    · obtain ⟨i, t, rfl⟩ := hyT
      exact isSectionAt_core hσ' himQ hσT i t
    · push Not at hyT
      have h1 : ∀ᶠ z in 𝓝 y, z ∉ V ∧ ∀ i t, T i (t, 0) ≠ z := by
        have h2 : Tendsto (fun z : Y => ((0 : ℝ), z)) (𝓝 y) (𝓝 (0, y)) :=
          (continuous_const.prodMk continuous_id).continuousAt
        filter_upwards [hV.isOpen_compl.mem_nhds hy, h2.eventually (eventually_notMem_core (T := T)
          (k := fun _ => 1) (p := (0, y)) fun i t _ ht => hyT i t ht.symm)] with z hz hz'
        exact ⟨hz, fun i t ht => hz' i t one_ne_zero ht.symm⟩
      have h2 (t : ℝ) (z : Y) : Tendsto (fun q : ℝ × Y => q.2) (𝓝 (t, z)) (𝓝 z) := continuousAt_snd
      have h3 := isMovingSectionAt_limit hdir hn (T := T) (S := Z) h.isSteady_field h.isSteady
        (h1.eventually_nhds.mono fun z hz t => ⟨h.dotProduct_self t z,
          (h.isMovingSectionAt (t, z) hz.self_of_nhds.1).of_notMem_core
            (((h2 t z).eventually hz).mono fun q hq i t ht => hq.2 i t ht.symm) 0⟩)
        (.of_forall fun z => ⟨hvt z, hσt z⟩) (h1.mono fun z hz => htr z hz.2)
      refine (h3.of_notMem_core (((h2 0 y).eventually h1).mono fun q hq i t ht =>
        hq.2 i t ht.symm) k').congr_field ?_
      filter_upwards [(h2 0 y).eventually h1] with q hq
      exact ⟨rfl, fun h4 => ⟨trivial, h4.2.1⟩, fun h4 => ⟨trivial, h4.2, hq⟩⟩
  · obtain ⟨c, S, hc, hcS⟩ := h.exists_le_norm i r hr
    refine ⟨c, hc, fun p hp hp' => ge_of_tendsto (hσt _).norm ?_⟩
    filter_upwards [eventually_gt_atTop S] with t ht
    refine hcS _ p (ht.trans_le ?_) hp hp'
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp [le_abs_self]

omit hdir hn [T2Space Y] [CompactSpace Y] [Finite ι] in
/-- The limit of a section continues the vacuum. -/
private theorem isContinued_limit (h : N.IsContinued V v μ σ) {ς : ℤˣ} {v' : Y → Fin 3 → ℝ}
    {μ' : Y → ℝ} {σ' : Y → ℍ[ℝ]}
    (hvt : ∀ y, Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' y)))
    (hμt : ∀ y, Tendsto (fun t => μ ((ς : ℤ) * t) y) atTop (𝓝 (μ' y)))
    (hσt : ∀ y, Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' y))) :
    N.IsContinued V (fun _ => v') (fun _ => μ') fun _ => σ' := by
  obtain ⟨c, hc, h1⟩ := h.exists_vacuum_eq
  refine ⟨⟨c, hc, h1.mono fun y hy _ => ?_⟩, fun j p hp hpV =>
    (h.eventually_eq j p hp hpV).mono fun y hy _ => ⟨?_, ?_⟩⟩
  · have h2 : c ≤ ‖σ' y‖ := ge_of_tendsto (hσt y).norm (.of_forall fun t => (hy _).1)
    exact ⟨h2, tendsto_nhds_unique tendsto_const_nhds
      (((((Real.continuous_sqrt.tendsto _).comp (hμt y)).div (hσt y).norm (hc.trans_le h2).ne').smul
        (hσt y)).congr fun t => (hy _).2.symm)⟩
  · exact tendsto_nhds_unique tendsto_const_nhds (((hμt y).smul (hvt y)).congr fun t =>
      (hy _).1.symm)
  · have h2 : Continuous fun w : Fin 3 → ℝ =>
        alphaPart w (direction he u y) (N.chart j).spinor := by
      unfold alphaPart
      exact (continuous_const.sub ((imQCLM.continuous.mul continuous_const).mul
        continuous_const)).const_smul (1 / 2 : ℝ)
    exact tendsto_nhds_unique (hσt y) ((((h2.tendsto _).comp (hvt y)).const_smul _).congr fun t =>
      (hy _).2.symm)

/-- **The limits of a surface** are surfaces that do not move. -/
theorem StillSet.HasSurface.limit (h : N.HasSurface v μ T k m m' ν V Z a a' σ) (ς : ℤˣ)
    {v' : Y → Fin 3 → ℝ} {μ' : Y → ℝ} {σ' : Y → ℍ[ℝ]}
    (hvt : ∀ y, Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' y)))
    (hμt : ∀ y, Tendsto (fun t => μ ((ς : ℤ) * t) y) atTop (𝓝 (μ' y)))
    (hσt : ∀ y, Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' y))) :
    let k' := if ς = 1 then m' else m
    N.HasSurface (fun _ => v') (fun _ => μ') T k' k' k' ν V
      (univ ×ˢ {y | σ' y = 0 ∧ y ∉ V ∧ ∀ i t, T i (t, 0) ≠ y}) (fun _ _ _ => 0)
      (fun _ _ _ => 0) fun _ => σ' := by
  have hv' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v' := by
    obtain ⟨w, hw, hwt⟩ := h.isSteady_field.exists_tendsto (he := he) ς
    rwa [show v' = w from funext fun y => tendsto_nhds_unique (hvt y) (hwt y)]
  have hμ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ μ' := by
    obtain ⟨w, hw, hwt⟩ := h.isSteady_length.exists_tendsto (he := he) ς
    rwa [show μ' = w from funext fun y => tendsto_nhds_unique (hμt y) (hwt y)]
  have hσ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ' := by
    obtain ⟨w, hw, hwt⟩ := h.isSteady.exists_tendsto (he := he) ς
    rwa [show σ' = w from funext fun y => tendsto_nhds_unique (hσt y) (hwt y)]
  have hVT (y : Y) (hy : y ∈ V) (i : ι) (t : ℝ) : T i (t, 0) ≠ y := fun ht =>
    disjoint_left.1 (h.disjoint_domain i) (.inl hy) ⟨(t, 0), by simpa using (T i).radius_pos, ht⟩
  obtain ⟨k', a₀, rfl, h1, h2⟩ : ∃ (k' : ι → ℕ) (a₀ : (i : ι) → Fin (k' i) → ℂ → ℂ),
      k' = (if ς = 1 then m' else m) ∧ IsSheetedEnd T ν (ς : ℤ) a₀ σ ∧
        ∀ i, 1 < k' i → 1 < m i ∨ 1 < m' i := by
    rcases Int.units_eq_one_or ς with rfl | rfl
    · exact ⟨m', a', by simp, by simpa using h.isSheetedEnd_right, fun i => .inr⟩
    · exact ⟨m, a, by simp, by simpa using h.isSheetedEnd_left, fun i => .inl⟩
  have h3 := isSurfaceSection_limit hdir hn h.toIsSurfaceSection h.isClosed hVT h1 h2 hv' hσ' hvt
    hσt
  obtain ⟨c, hc, hμc⟩ := h.exists_pos
  obtain ⟨M, hM⟩ := h.exists_abs_sub_le
  obtain ⟨M', hM'⟩ := h.exists_norm_sub_line_le
  exact
    { h3, isContinued_limit h.toIsContinued hvt hμt hσt with
      isClosed := h.isClosed
      subset_interior := h.subset_interior
      isSteady_length := .const he hμ'
      exists_pos := ⟨c, hc, fun _ y => ge_of_tendsto (hμt y) (.of_forall fun t => hμc _ y)⟩
      exists_abs_sub_le := ⟨M, fun _ y hy => le_of_tendsto_of_tendsto' ((hμt y).sub_const 1).abs
        (((hσt y).norm.pow 2).const_mul M) fun t => hM _ y hy⟩
      isAdapted := fun i _ => ⟨(h.isAdapted i 0).direction_eq, fun p hp =>
        tendsto_nhds_unique (hvt _) (tendsto_const_nhds.congr fun t =>
          ((h.isAdapted i _).field_eq p hp).symm), fun p hp => rfl⟩
      length_eq_one := fun i _ p hp => tendsto_nhds_unique (hμt _) (tendsto_const_nhds.congr
        fun t => (h.length_eq_one i _ p hp).symm)
      disjoint_tube := h.disjoint_tube
      disjoint_domain := h.disjoint_domain
      exists_norm_sub_line_le := ⟨M', fun j p hp hpN => (hM' j p hp hpN).mono fun q hq _ =>
        le_of_tendsto ((hvt _).sub_const _).norm (.of_forall fun t => hq _)⟩ }

/-- **The ends of a surface** are surfaces that do not move. -/
theorem StillSet.HasSurface.exists_end (h : N.HasSurface v μ T k m m' ν V Z a a' σ) (ς : ℤˣ) :
    ∃ (v' : Y → Fin 3 → ℝ) (μ' : Y → ℝ) (σ' : Y → ℍ[ℝ]) (L : Set Y),
      (∀ y, Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' y)) ∧
        Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' y))) ∧
      (∀ y ∈ L, ∀ i t, T i (t, 0) ≠ y) ∧ let k' := if ς = 1 then m' else m
        N.HasSurface (fun _ => v') (fun _ => μ') T k' k' k' ν V (univ ×ˢ L) (fun _ _ _ => 0)
          (fun _ _ _ => 0) fun _ => σ' := by
  obtain ⟨v', -, hvt⟩ := h.isSteady_field.exists_tendsto (he := he) ς
  obtain ⟨μ', -, hμt⟩ := h.isSteady_length.exists_tendsto (he := he) ς
  obtain ⟨σ', -, hσt⟩ := h.isSteady.exists_tendsto (he := he) ς
  exact ⟨v', μ', σ', _, fun y => ⟨hvt y, hσt y⟩, fun y hy => hy.2.2, h.limit hdir hn ς hvt hμt hσt⟩

end SeibergWitten.VortexEnd
