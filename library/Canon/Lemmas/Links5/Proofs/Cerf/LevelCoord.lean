/-
Smooth maps into a level read in a chart of the level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Level
import Canon.Lemmas.Manifold.SubmanifoldRetraction

/-!
# Coordinates in a level

A map which immerses an open set of a three-dimensional space into a regular level of a four-manifold
is a chart of the level: the coordinates in it of a smooth map into the level are smooth.

## Main results

* `Links5.Cerf.exists_level_coord`: local coordinates.
* `Links5.Cerf.contDiffAt_of_level_chart`: coordinates are smooth.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {h : M → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth map into a regular level is smooth as a map to the level. -/
theorem exists_map_level (hZ : IsRegularZeroSet (𝓡 4) 3 (levelFun h 0)) {G : F → M} {y : F}
    (hG : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℝ, F) (𝓡 4) ∞ G p ∧ h (G p) = 0) :
    let _ := hZ.chartedSpace
    ∃ G' : F → zeroSet (levelFun h 0), (∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℝ, F) (𝓡 3) ∞ G' p) ∧
      ∀ᶠ p in 𝓝 y, (G' p : M) = G p := by
  classical
  intro _
  obtain ⟨N, hN, hNo, hy⟩ := _root_.eventually_nhds_iff.1 hG
  let G' : F → zeroSet (levelFun h 0) := fun p => if hp : h (G p) = 0 then
    ⟨G p, mem_zeroSet_levelFun.2 hp⟩ else ⟨G y, mem_zeroSet_levelFun.2 (hN y hy).2⟩
  have hval : ∀ p ∈ N, (G' p : M) = G p := fun p hp => by simp only [G', dif_pos (hN p hp).2]
  have hG' : ContMDiffOn 𝓘(ℝ, F) (𝓡 3) ∞ G' N := hZ.contMDiffOn_of_comp_val
    (ContMDiffOn.congr (fun p hp => (hN p hp).1.contMDiffWithinAt) hval)
  exact ⟨G', by
    filter_upwards [hNo.mem_nhds hy] with p hp using hG'.contMDiffAt (hNo.mem_nhds hp), by
    filter_upwards [hNo.mem_nhds hy] with p hp using hval p hp⟩

/-- Near a point a smooth map into a regular level has smooth coordinates in a chart of the level. -/
theorem exists_level_coord (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hE : Module.finrank ℝ E = 3)
    {β : E → M} {q : E} (hβ : ∀ᶠ p in 𝓝 q, ContMDiffAt 𝓘(ℝ, E) (𝓡 4) ∞ β p ∧ h (β p) = 0)
    (hd : Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) β q)) {G : F → M} {y : F}
    (hG : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℝ, F) (𝓡 4) ∞ G p ∧ h (G p) = 0) (e : G y = β q) :
    ∃ c : F → E, ContDiffAt ℝ ∞ c y ∧ c y = q ∧ ∀ᶠ p in 𝓝 y, β (c p) = G p := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have hZ := isRegularZeroSet_levelFun (c := 0) hh hreg
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  obtain ⟨β', hβ', hβv⟩ := exists_map_level hZ hβ
  obtain ⟨G', hG', hGv⟩ := exists_map_level hZ hG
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
  have he : G' y = β' q := Subtype.ext
    (hGv.self_of_nhds.trans (e.trans hβv.self_of_nhds.symm))
  have ht : G' y ∈ Φ.target := by
    rw [he, show β' q = Φ q from hΦ hq]
    exact Φ.toPartialEquiv.map_source hq
  have hcy : Φ.symm (G' y) = q := by
    rw [he, show β' q = Φ q from hΦ hq]
    exact Φ.toPartialEquiv.left_inv hq
  have hsm : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (fun p => Φ.symm (G' p)) y :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ht)).comp y hG'.self_of_nhds
  refine ⟨fun p => Φ.symm (G' p), hsm.contDiffAt, hcy, ?_⟩
  have h1 := hG'.self_of_nhds.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds ht)
  have h2 : ∀ᶠ p in 𝓝 y, (β' (Φ.symm (G' p)) : M) = β (Φ.symm (G' p)) :=
    Tendsto.eventually (by simpa only [hcy] using hsm.continuousAt.tendsto) hβv
  filter_upwards [h1, h2, hGv] with p hp hp' hp''
  rw [← hp', ← hp'']
  exact congrArg Subtype.val
    ((hΦ (Φ.toPartialEquiv.map_target hp)).trans (Φ.toPartialEquiv.right_inv hp))

/-- The coordinates of a smooth map into a regular level in a chart of the level are smooth. -/
theorem contDiffAt_of_level_chart (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hE : Module.finrank ℝ E = 3)
    {β : E → M} {O : Set E} (hO : IsOpen O) (hβ : ContMDiffOn 𝓘(ℝ, E) (𝓡 4) ∞ β O)
    (hβi : InjOn β O) (hβd : ∀ q ∈ O, Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) β q))
    (hβl : ∀ q ∈ O, h (β q) = 0) {G : F → M} {y : F}
    (hG : ∀ᶠ p in 𝓝 y, ContMDiffAt 𝓘(ℝ, F) (𝓡 4) ∞ G p) {c : F → E}
    (hc : ∀ᶠ p in 𝓝 y, c p ∈ O ∧ β (c p) = G p) : ContDiffAt ℝ ∞ c y := by
  have hy := hc.self_of_nhds
  obtain ⟨c', hc', hc'y, he⟩ := exists_level_coord hh hreg hE
    (by filter_upwards [hO.mem_nhds hy.1] with p hp using
      ⟨hβ.contMDiffAt (hO.mem_nhds hp), hβl p hp⟩) (hβd _ hy.1)
    (by
      filter_upwards [hc, hG] with p hp hp' using
        ⟨hp', hp.2 ▸ hβl _ hp.1⟩) hy.2.symm
  refine hc'.congr_of_eventuallyEq ?_
  filter_upwards [hc, he, hc'.continuousAt.preimage_mem_nhds (hO.mem_nhds (by rw [hc'y]; exact hy.1))]
    with p hp hp' hp'' using hβi hp.1 hp'' (hp.2.trans hp'.symm)

end Links5.Cerf
