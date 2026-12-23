/-
Maps which embed open sets of a three-dimensional space into a level of a four-manifold.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.LevelCoord
import Canon.Lemmas.Links5.Proofs.Cerf.LevelIsotopy

/-!
# Charts of a level

A map which embeds an open set of a three-dimensional space into a regular level of a four-manifold
is a chart of the level.  A map which embeds a compact convex body into the level is one near the
body after a change outside it.

## Main definitions

* `Links5.Cerf.IsLevelChart h β O`: the map `β` embeds the open set `O` into the level.

## Main results

* `Links5.Cerf.IsLevelChart.exists_coord`: smooth maps into the level have smooth coordinates.
* `Links5.Cerf.exists_isLevelChart_of_convex`: maps which embed a compact convex body.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {h : M → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : E → M} {O : Set E} {q : E}

/-- The map `β` embeds the open set `O` into the zero level of `h`. -/
structure IsLevelChart (h : M → ℝ) (β : E → M) (O : Set E) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen O
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) (𝓡 4) ∞ β O
  /-- It is injective. -/
  injOn : InjOn β O
  /-- It is immersed. -/
  mfderiv_injective : ∀ q ∈ O, Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) β q)
  /-- It lies in the level. -/
  level : ∀ q ∈ O, h (β q) = 0

/-- The differential of a map in terms of its coordinates. -/
theorem mfderiv_eq_of_coord {G : F → M} {c : F → E} {y : F}
    (hβ : MDifferentiableAt 𝓘(ℝ, E) (𝓡 4) β q) (hc : DifferentiableAt ℝ c y) (hcy : c y = q)
    (he : ∀ᶠ p in 𝓝 y, β (c p) = G p) (v : F) :
    mfderiv 𝓘(ℝ, F) (𝓡 4) G y v = mfderiv 𝓘(ℝ, E) (𝓡 4) β q (fderiv ℝ c y v) := by
  subst hcy
  rw [(show G =ᶠ[𝓝 y] β ∘ c from he.mono fun p hp => hp.symm).mfderiv_eq,
    mfderiv_comp y hβ hc.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

namespace IsLevelChart

/-- A chart restricts to smaller open sets. -/
theorem mono (hβ : IsLevelChart h β O) {O' : Set E} (hO' : IsOpen O') (hs : O' ⊆ O) :
    IsLevelChart h β O' :=
  ⟨hO', hβ.contMDiffOn.mono hs, hβ.injOn.mono hs, fun q hq => hβ.mfderiv_injective q (hs hq),
    fun q hq => hβ.level q (hs hq)⟩

/-- A chart is smooth and in the level near each point. -/
theorem eventually (hβ : IsLevelChart h β O) (hq : q ∈ O) :
    ∀ᶠ p in 𝓝 q, ContMDiffAt 𝓘(ℝ, E) (𝓡 4) ∞ β p ∧ h (β p) = 0 := by
  filter_upwards [hβ.isOpen.mem_nhds hq] with p hp using
    ⟨hβ.contMDiffOn.contMDiffAt (hβ.isOpen.mem_nhds hp), hβ.level p hp⟩

variable [IsManifold (𝓡 4) ∞ M]

/-- **Smooth maps into the level have smooth coordinates in a chart of the level.** -/
theorem exists_coord (hβ : IsLevelChart h β O) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hE : Module.finrank ℝ E = 3)
    (hq : q ∈ O) {G : F → M} {y : F}
    (hG : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℝ, F) (𝓡 4) ∞ G p ∧ h (G p) = 0) (e : G y = β q) :
    ∃ c : F → E, c y = q ∧ ∀ᶠ p in 𝓝 y, ContDiffAt ℝ ∞ c p ∧ c p ∈ O ∧ β (c p) = G p := by
  obtain ⟨c, hc, hcy, he⟩ := exists_level_coord hh hreg hE (hβ.eventually hq)
    (hβ.mfderiv_injective q hq) hG e
  have h0 : ∀ᶠ p in 𝓝 y, c p ∈ O :=
    hc.continuousAt.preimage_mem_nhds (hβ.isOpen.mem_nhds (by rwa [hcy]))
  have h1 := h0.and he
  refine ⟨c, hcy, ?_⟩
  filter_upwards [h1.eventually_nhds, hG.eventually_nhds] with p hp hp' using
    ⟨contDiffAt_of_level_chart hh hreg hE hβ.isOpen hβ.contMDiffOn hβ.injOn hβ.mfderiv_injective
      hβ.level (hp'.mono fun _ h => h.1) hp, hp.self_of_nhds⟩

end IsLevelChart

variable [IsManifold (𝓡 4) ∞ M]

/-- An immersion into the level is a chart near each point. -/
theorem exists_isLevelChart_of_nhds (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hE : Module.finrank ℝ E = 3)
    (hβ : ∀ᶠ p in 𝓝 q, ContMDiffAt 𝓘(ℝ, E) (𝓡 4) ∞ β p ∧ h (β p) = 0)
    (hd : Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) β q)) : ∃ O, q ∈ O ∧ IsLevelChart h β O := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have hZ := isRegularZeroSet_levelFun (c := 0) hh hreg
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  obtain ⟨β', hβ', hβv⟩ := exists_map_level hZ hβ
  have hd' : Injective (mfderiv 𝓘(ℝ, E) (𝓡 3) β' q) := by
    have hev : β =ᶠ[𝓝 q] Subtype.val ∘ β' := hβv.mono fun _ h => h.symm
    rw [hev.mfderiv_eq, mfderiv_comp q ((hZ.contMDiff_val _).mdifferentiableAt (by simp))
      (hβ'.self_of_nhds.mdifferentiableAt (by simp))] at hd
    exact Injective.of_comp hd
  have hbij : Bijective (mfderiv 𝓘(ℝ, E) (𝓡 3) β' q) := by
    let D : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := (mfderiv 𝓘(ℝ, E) (𝓡 3) β' q).toLinearMap
    have hD : Injective D := hd'
    exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D)
      (by simp [hE])).1 hD⟩
  obtain ⟨Φ, hq, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (I := 𝓘(ℝ, E)) (J := 𝓡 3) (n := ∞) (f := β') (by simp)
    BoundarylessManifold.isInteriorPoint hβ' hbij
  obtain ⟨O, hO, hOo, hqO⟩ := _root_.eventually_nhds_iff.1
    (hβ.and (hβv.and (Φ.open_source.eventually_mem hq)))
  refine ⟨O, hqO, hOo, fun p hp => (hO p hp).1.1.contMDiffWithinAt, fun p hp p' hp' e => ?_,
    fun p hp => ?_, fun p hp => (hO p hp).1.2⟩
  · refine Φ.toPartialEquiv.injOn (hO p hp).2.2 (hO p' hp').2.2 ?_
    rw [← (hO p hp).2.1, ← (hO p' hp').2.1] at e
    exact (hΦ (hO p hp).2.2).symm.trans ((Subtype.ext e).trans (hΦ (hO p' hp').2.2))
  · have hev : β =ᶠ[𝓝 p] Subtype.val ∘ β' := by
      filter_upwards [hOo.mem_nhds hp] with p hp using (hO p hp).2.1.symm
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡 3) ∞ β' p := ⟨Φ, (hO p hp).2.2, hΦ⟩
    rw [hev.mfderiv_eq, mfderiv_comp p ((hZ.contMDiff_val _).mdifferentiableAt (by simp))
      (hloc.mdifferentiableAt (by simp))]
    exact (injective_mfderiv_val hZ _).comp
      (hloc.mfderivToContinuousLinearEquiv (by simp)).injective

/-- An immersion into the level near a compact set on which it is injective is a chart near this
set. -/
theorem exists_isLevelChart_of_isCompact [T2Space M] (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hE : Module.finrank ℝ E = 3)
    {K : Set E} (hK : IsCompact K)
    (hβ : ∀ q ∈ K, ∀ᶠ p in 𝓝 q, ContMDiffAt 𝓘(ℝ, E) (𝓡 4) ∞ β p ∧ h (β p) = 0)
    (hi : InjOn β K) (hd : ∀ q ∈ K, Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) β q)) :
    ∃ O, K ⊆ O ∧ IsLevelChart h β O := by
  have h1 : ∀ q ∈ K, ∃ O, q ∈ O ∧ IsLevelChart h β O := fun q hq =>
    exists_isLevelChart_of_nhds hh hreg hE (hβ q hq) (hd q hq)
  choose! V hqV hV using h1
  obtain ⟨S, hS, hSi⟩ := hi.exists_mem_nhdsSet hK
    (fun q hq => ((hβ q hq).self_of_nhds.1.continuousAt))
    fun q hq => ⟨V q, (hV q hq).isOpen.mem_nhds (hqV q hq), (hV q hq).injOn⟩
  have hO : ∀ p ∈ interior S ∩ ⋃ q ∈ K, V q, ∃ q ∈ K, p ∈ V q := fun p hp => by
    simpa using hp.2
  refine ⟨interior S ∩ ⋃ q ∈ K, V q, fun q hq => ⟨subset_interior_iff_mem_nhdsSet.2 hS hq,
    mem_biUnion hq (hqV q hq)⟩, isOpen_interior.inter (isOpen_biUnion fun q hq => (hV q hq).isOpen),
    fun p hp => ?_, hSi.mono (inter_subset_left.trans interior_subset), fun p hp => ?_,
    fun p hp => ?_⟩ <;> obtain ⟨q, hq, hpq⟩ := hO p hp
  exacts [((hV q hq).contMDiffOn.contMDiffAt ((hV q hq).isOpen.mem_nhds hpq)).contMDiffWithinAt,
    (hV q hq).mfderiv_injective p hpq, (hV q hq).level p hpq]

/-- A map into the level which agrees on a compact convex body with a map that embeds the body is a
chart near the body. -/
theorem exists_isLevelChart_of_eqOn [T2Space M] (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hE : Module.finrank ℝ E = 3)
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (hKi : (interior K).Nonempty) {b : E → M}
    (hb : ContMDiff 𝓘(ℝ, E) (𝓡 4) ∞ b) (hi : InjOn b K)
    (hd : ∀ q ∈ K, Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) b q)) (heq : EqOn β b K)
    (hβ : ∀ q ∈ K, ∀ᶠ p in 𝓝 q, ContMDiffAt 𝓘(ℝ, E) (𝓡 4) ∞ β p ∧ h (β p) = 0) :
    ∃ O, K ⊆ O ∧ IsLevelChart h β O := by
  refine exists_isLevelChart_of_isCompact hh hreg hE hK hβ (heq.injOn_iff.2 hi) fun q hq => ?_
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) K q :=
    (uniqueDiffOn_convex hKc hKi q hq).uniqueMDiffWithinAt
  have e := mfderivWithin_congr (I := 𝓘(ℝ, E)) (I' := 𝓡 4) heq (heq hq)
  rw [mfderivWithin_eq_mfderiv hu ((hβ q hq).self_of_nhds.1.mdifferentiableAt (by simp)),
    mfderivWithin_eq_mfderiv hu (hb.mdifferentiableAt (by simp))] at e
  exact e ▸ hd q hq

/-- **A map which embeds a compact convex body into the level is a chart near the body**, after a
change outside it. -/
theorem exists_isLevelChart_of_convex [T2Space M] [CompactSpace M]
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hE : Module.finrank ℝ E = 3) {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) {b : E → M} (hb : ContMDiff 𝓘(ℝ, E) (𝓡 4) ∞ b)
    (hi : InjOn b K) (hd : ∀ q ∈ K, Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) b q))
    (hl : ∀ q ∈ K, h (b q) = 0) : ∃ β O, K ⊆ O ∧ IsLevelChart h β O ∧ EqOn β b K := by
  obtain ⟨U, ρ, hU, hUl, hρ, hρl, hρ0⟩ := exists_level_retraction hh hreg
  have heq : EqOn (ρ ∘ b) b K := fun q hq => hρ0 _ (hl q hq)
  obtain ⟨O, hKO, hO⟩ := exists_isLevelChart_of_eqOn hh hreg hE hK hKc hKi hb hi hd heq
    fun q hq => by
      filter_upwards [hb.continuous.continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hUl (hl q hq)))] with p hp using
        ⟨(hρ.contMDiffAt (hU.mem_nhds hp)).comp p (hb p), hρl _ hp⟩
  exact ⟨_, O, hKO, hO, heq⟩

end Links5.Cerf
