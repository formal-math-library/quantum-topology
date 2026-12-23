/-
Sequences of paths that converge uniformly near each time.
-/
import Canon.Lemmas.MonopoleFloer.Push.TripleLimits
import Canon.Lemmas.MonopoleFloer.Sobolev.Paths

/-!
# Bounds near each time

Sequences of continuous functions that are Cauchy sequences, uniformly near each point, are bounded
there and converge jointly in the index and the point.

## Main results

* `MonopoleFloer.exists_tendsto_prod`: joint limits.
* `MonopoleFloer.exists_jetNorm_le_of_prod`: bounds for functions.
* `MonopoleFloer.IsSobolevTrajectory.exists_fieldNorm_toPair_le`,
  `MonopoleFloer.IsSobolevTrajectory.fieldNorm_toPair_lt`: the pairs of a path of Sobolev class.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (jetNorm contMDiff_slice jetNorm_add_le jetNorm_clm_le
  jetNorm_nonneg continuous_jetNorm)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace MonopoleFloer

section Sequences

variable {X : Type*} [TopologicalSpace X] {t : X}

omit [TopologicalSpace X] in
/-- Pairs of late indices consist of late indices. -/
theorem tendsto_fst_prod {l : Filter X} :
    Tendsto (fun p : (ℕ × ℕ) × X => (p.1.1, p.2)) (atTop ×ˢ l) (atTop ×ˢ l) := by
  rw [← prod_atTop_atTop_eq]
  exact (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd

/-- Functions that are Cauchy sequences near each point converge jointly in the index and the
point. -/
theorem exists_tendsto_prod {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → X → E}
    (hf : ∀ n, Continuous (f n))
    (h : ∀ r : ℝ, 0 < r → ∀ᶠ p : (ℕ × ℕ) × X in atTop ×ˢ 𝓝 t, ‖f p.1.2 p.2 - f p.1.1 p.2‖ < r) :
    ∃ x, Tendsto (fun p : ℕ × X => f p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 x) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 (h (ε / 4) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 hA
  have h1 := hB.and (Metric.tendsto_nhds.1 ((hf N).tendsto t) (ε / 4) (by positivity))
  refine ⟨_, image_mem_map ((eventually_ge_atTop N).prod_mk h1), ?_⟩
  rintro _ ⟨⟨n, s⟩, ⟨hn, hs, hs'⟩, rfl⟩ _ ⟨⟨n', s'⟩, ⟨hn', hr, hr'⟩, rfl⟩
  have h2 := hAB (hN N n le_rfl hn) hs
  have h3 := hAB (hN N n' le_rfl hn') hr
  rw [← dist_eq_norm] at h2 h3
  have h4 := dist_triangle4 (f n s) (f N s) (f N t) (f N s')
  have h5 := dist_triangle_right (f n s) (f n' s') (f N s')
  rw [dist_comm (f N t)] at h4
  linarith

/-- Continuous functions that bound each other near a point are bounded there. -/
theorem exists_eventually_le_of_prod {ν : ℕ → X → ℝ} (hν : ∀ n, Continuous (ν n)) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᶠ p : (ℕ × ℕ) × X in atTop ×ˢ 𝓝 t, ν p.1.2 p.2 ≤ C * ν p.1.1 p.2 + C) :
    ∃ R, ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝 t, ν p.1 p.2 ≤ R := by
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 h
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 hA
  have h1 := ((hν N).tendsto t).eventually_le_const (lt_add_one (ν N t))
  refine ⟨C * (ν N t + 1) + C, ((eventually_ge_atTop N).prod_mk (hB.and h1)).mono fun p hp => ?_⟩
  have h2 := hAB (hN N p.1 le_rfl hp.1) hp.2.1
  have h3 := mul_le_mul_of_nonneg_left hp.2.2 hC
  simp only at h2
  linarith

/-- Conditions that hold near each point of a compact set hold on the set. -/
theorem eventually_forall_mem_of_prod {α : Type*} {l : Filter α} {K : Set X}
    (hK : IsCompact K) {P : α → X → Prop} (h : ∀ t ∈ K, ∀ᶠ p : α × X in l ×ˢ 𝓝 t, P p.1 p.2) :
    ∀ᶠ a in l, ∀ t ∈ K, P a t := by
  obtain ⟨A, hA, B, hB, h⟩ := eventually_prod_iff.1 (hK.mem_prod_nhdsSet_of_forall h)
  exact hA.mono fun a ha t ht => h ha (hB.self_of_nhdsSet t ht)

end Sequences

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The function zero has the norm zero. -/
theorem jetNorm_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (k : ℕ) :
    jetNorm e k (0 : Y → V) = 0 :=
  ((jetNorm_clm_le he (0 : ℝ →L[ℝ] V) k (u := 0) contMDiff_const).trans_eq (by simp)).antisymm
    (jetNorm_nonneg _ _)

/-- Functions that are Cauchy sequences near a time are bounded there. -/
theorem exists_jetNorm_le_of_prod {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {k : ℕ}
    {θ : ℕ → ℝ → Y → ℝ} (hθ : ∀ n, FarTopology.InstantonClosed.IsSmoothFamily (θ n)) {t : ℝ}
    (h : ∀ᶠ p : (ℕ × ℕ) × ℝ in atTop ×ˢ 𝓝 t, jetNorm e.toFun k (θ p.1.2 p.2 - θ p.1.1 p.2) < 1) :
    ∃ R, ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t, jetNorm e.toFun k (θ p.1 p.2) ≤ R :=
  exists_eventually_le_of_prod (fun n => continuous_jetNorm e (hθ n) k) zero_le_one
    (h.mono fun p hp => by
      have h1 : jetNorm e.toFun k (θ p.1.1 p.2 + (θ p.1.2 p.2 - θ p.1.1 p.2)) ≤ _ :=
        jetNorm_add_le e.isFrame k (contMDiff_slice (hθ p.1.1) p.2)
          ((contMDiff_slice (hθ p.1.2) p.2).sub (contMDiff_slice (hθ p.1.1) p.2))
      rw [add_sub_cancel] at h1
      linarith)

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {k : ℕ} {c : ℕ → ℝ → BlownUp Y}
  {ξ : ℕ → ℝ → Y → ℝ}
  (h : IsSobolevTrajectory he u q k c ξ)
include h

/-- A path of Sobolev class is bounded near each time. -/
theorem IsSobolevTrajectory.exists_fieldNorm_le (t : ℝ) : ∃ R, ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
    fieldNorm e k ((c p.1 p.2).form, (c p.1 p.2).spinor) ≤ R :=
  exists_eventually_le_of_prod (fun n => continuous_fieldNorm_family he (h.isSmoothTangentPath n).1
    k) zero_le_one ((h.isNear t 1 one_pos).mono fun p hp => by
      have hc := (h.isConfiguration p.1.1 p.2).1
      have hc' := (h.isConfiguration p.1.2 p.2).1
      have h1 := fieldNorm_add_le he k hc (isSmoothField_sub hc' hc)
      rw [add_sub_cancel] at h1
      exact h1.trans ((add_le_add_right hp.1.le _).trans_eq (by rw [one_mul]; rfl)))

/-- The pairs of a path of Sobolev class are bounded near each time. -/
theorem IsSobolevTrajectory.exists_fieldNorm_toPair_le (t : ℝ) :
    ∃ R, ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t, fieldNorm e k (c p.1 p.2).toPair ≤ R := by
  refine exists_eventually_le_of_prod (fun n => continuous_fieldNorm_family he
    (isSmoothFamily_toPair (h.isSmoothTangentPath n)) k) zero_le_three
      ((h.isNear t 1 one_pos).mono fun p hp => ?_)
  have hc := h.isConfiguration p.1.1 p.2
  have hc' := h.isConfiguration p.1.2 p.2
  have h1 := hp.fieldNorm_toPair_le he hc hc' le_rfl
  have h2 := fieldNorm_add_le he k hc.isSmoothField_toPair
    (isSmoothField_sub hc'.isSmoothField_toPair hc.isSmoothField_toPair)
  rw [add_sub_cancel] at h2
  linarith

/-- The pairs of a path of Sobolev class are Cauchy sequences near each time. -/
theorem IsSobolevTrajectory.fieldNorm_toPair_lt (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p : (ℕ × ℕ) × ℝ in atTop ×ˢ 𝓝 t,
      fieldNorm e k ((c p.1.2 p.2).toPair - (c p.1.1 p.2).toPair) < r := by
  obtain ⟨R, hR⟩ := h.exists_fieldNorm_toPair_le t
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, (2 * R + s) * s < r ∧ 0 < s := by
    have h1 : Tendsto (fun s : ℝ => (2 * R + s) * s) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact ((h1.eventually_lt_const hr).and self_mem_nhdsWithin).exists
  filter_upwards [h.isNear t s hs', tendsto_fst_prod.eventually hR] with p hp hp'
  exact (hp.fieldNorm_toPair_le he (h.isConfiguration _ _) (h.isConfiguration _ _) hp').trans_lt hs

end MonopoleFloer
