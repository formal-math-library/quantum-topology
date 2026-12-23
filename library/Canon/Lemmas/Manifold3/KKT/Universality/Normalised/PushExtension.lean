/-
Forms carried to the result of a surgery and extended over the new cores.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ExtendForm
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.NewTorus

/-!
# Extension over the new cores

A closed one-form which on each old solid torus is a multiple of the angular form of the meridian
is carried to a form which extends over the new cores, being there the opposite multiple of the
angular form of the new core.  A closed form which vanishes on the old solid tori extends by zero.

## Main results

* `Manifold3.ParallelGluing.exists_oneFormExtension`: extension of one-forms.
* `Manifold3.ParallelGluing.exists_zeroExtension`: extension of forms vanishing on the tubes.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.ParallelGluing

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN) {k : ℕ}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ} {Y : Set N} {r : ℝ}

/-- A point outside the image of the complement of the cores is on a new core. -/
theorem exists_core_eq {y : N} (hy : y ∉ G.oldImage) :
    ∃ c ∈ I, ∃ t : ℝ, G.tube c (t, 0) = y :=
  (G.cover y).resolve_left hy

/-- The points of an open set whose images lie in an open set form an open set. -/
theorem isOpen_preimage_map (hY : IsOpen Y) : IsOpen {x | x ∉ coresOn κ I ∧ G.map x ∈ Y} :=
  G.contMDiffOn_map.continuousOn.isOpen_inter_preimage G.isClosed_cores.isOpen_compl hY

/-- **Extension over the new cores**, given models near the new cores. -/
theorem exists_pushExtension (hY : IsOpen Y)
    (hα : ∀ x ∉ coresOn κ I, G.map x ∈ Y → IsSmoothFormOn (𝓡 3) {x} α ∧ extDeriv (𝓡 3) α x = 0)
    (hloc : ∀ c ∈ I, ∀ t : ℝ, G.tube c (t, 0) ∈ Y →
      ∃ (V : Set N) (μ : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ), IsOpen V ∧
        G.tube c (t, 0) ∈ V ∧ IsSmoothFormOn (𝓡 3) V μ ∧
        ∀ y ∈ V ∩ Y, y ∈ G.oldImage → μ y = G.pushForm α y) :
    ∃ α' : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ, IsSmoothFormOn (𝓡 3) Y α' ∧
      (∀ y ∈ Y, extDeriv (𝓡 3) α' y = 0) ∧
      ∀ y ∈ Y, y ∈ G.oldImage → α' y = G.pushForm α y := by
  set U := {x | x ∉ coresOn κ I ∧ G.map x ∈ Y} with hU
  have hUo : IsOpen U := G.isOpen_preimage_map hY
  have hαU : IsSmoothFormOn (𝓡 3) U α := fun x hx => (hα x hx.1 hx.2).1 x rfl
  have hUY : ∀ y ∈ Y \ G.oldImageᶜ, ∃ x ∈ U, G.map x = y := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨x, hx, rfl⟩ := not_not.1 hy'
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  obtain ⟨α', h1, h2, h3⟩ := exists_extend_form (I := 𝓡 3) hY G.isOpen_oldImage.isClosed_compl
    (by rw [compl_compl]; exact G.dense_oldImage) (ν := G.pushForm α)
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hUY y hy
      exact G.isSmoothFormOn_pushForm hUo (fun z hz => hz.1) hαU _ (mem_image_of_mem _ hx))
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hUY y hy
      exact G.extDeriv_pushForm hUo (fun z hz => hz.1) hαU hx (hα x hx.1 hx.2).2)
    fun p hp => by
      obtain ⟨c, hc, t, rfl⟩ := G.exists_core_eq hp.1
      obtain ⟨V, μ, hV, hpV, hμ, he⟩ := hloc c hc t hp.2
      exact ⟨V, μ, hV, hpV, hμ, fun y hy => he y hy.1 (not_not.1 hy.2)⟩
  exact ⟨α', h1, h2, fun y hy hy' => h3 y ⟨hy, not_not.2 hy'⟩⟩

/-- A point near a new core in the image of the complement of the cores, in both coordinates. -/
theorem exists_coordinates {c : ι} (hc : c ∈ I) {y : N} (hy : y ∈ G.oldImage) {t : ℝ} {w : ℂ}
    (he : G.tube c (t, w) = y) : ∃ (θ : ℝ) (z : ℂ), w ≠ 0 ∧ ‖z‖ = ‖w‖ ∧ z ≠ 0 ∧
      κ c (θ, z) ∉ coresOn κ I ∧ G.map (κ c (θ, z)) = y ∧
      ∀ a : E₃, ∃ v u : ℝ × ℂ, tubeDeriv (G.tube c) (t, w) v = a ∧ (u.2 / z).im = -v.1 ∧
        mfderiv (𝓡 3) (𝓡 3) G.map (κ c (θ, z)) (tubeDeriv (κ c) (θ, z) u) = a := by
  have hw : w ≠ 0 := by
    rintro rfl
    exact G.tube_notMem c hc t (he ▸ hy)
  obtain ⟨θ, z, hz, hz0, hmap, hnm, hvec⟩ := G.exists_old_vector hc t hw
  refine ⟨θ, z, hw, hz, hz0, hnm, hmap.trans he, fun a => ?_⟩
  obtain ⟨v, hv⟩ := (G.bijective_mfderiv_tube hc (t, w)).2 a
  obtain ⟨u, hu, -, hT⟩ := hvec v
  exact ⟨v, u, hv, hu, hT.symm.trans hv⟩

/-- **One-forms which are multiples of the meridian form extend**, the value at the vector with
core component `v.1` being `-m v.1/2π`. -/
theorem exists_oneFormExtension (hY : IsOpen Y) (hr : 0 < r)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ∀ x ∉ coresOn κ I, G.map x ∈ Y → IsSmoothFormOn (𝓡 3) {x} α ∧ extDeriv (𝓡 3) α x = 0)
    {m : ι → ℝ} (hm : ∀ c ∈ I, (∃ t, G.tube c (t, 0) ∈ Y) → HasTubeValues (κ c) r α (m c) 0) :
    ∃ α' : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothFormOn (𝓡 3) Y α' ∧
      (∀ y ∈ Y, extDeriv (𝓡 3) α' y = 0) ∧
      ∀ y ∈ Y, y ∈ G.oldImage → α' y = G.pushForm α y := by
  refine G.exists_pushExtension hY hα fun c hc t₀ ht₀ => ?_
  obtain ⟨W, ν, hW, htW, hν, -, hval⟩ := G.exists_coreAngleForm hc t₀ hr
  refine ⟨W, m c • ν, hW, htW, hν.smul _, fun y hy hyo => ?_⟩
  obtain ⟨t, w, hw, he, hv⟩ := hval y hy.1
  obtain ⟨θ, z, -, hzw, hz0, hnm, hmap, hvec⟩ := G.exists_coordinates hc hyo he
  refine ContinuousAlternatingMap.ext fun a => ?_
  obtain ⟨v, u, hva, hu, hua⟩ := hvec (a 0)
  subst hmap
  rw [show a = ![a 0] from funext fun i => by fin_cases i; rfl]
  refine (?_ : m c * ν _ ![a 0] = _)
  refine Eq.trans ?_ (G.pushForm_map α hnm ![tubeDeriv (κ c) (θ, z) u]).symm |>.trans ?_
  · rw [hm c hc ⟨t₀, ht₀⟩ θ z hz0 (hzw ▸ hw) u, hu, ← hva, hv v]
    ring
  · exact congrArg (G.pushForm α _) (funext fun i => by fin_cases i; exact hua)

/-- **Forms vanishing on the old solid tori extend.** -/
theorem exists_zeroExtension (hY : IsOpen Y) (hr : 0 < r)
    (hα : ∀ x ∉ coresOn κ I, G.map x ∈ Y → IsSmoothFormOn (𝓡 3) {x} α ∧ extDeriv (𝓡 3) α x = 0)
    (h0 : ∀ c ∈ I, (∃ t, G.tube c (t, 0) ∈ Y) → ∀ (θ : ℝ) (z : ℂ), z ≠ 0 → ‖z‖ < r →
      α (κ c (θ, z)) = 0) :
    ∃ α' : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ, IsSmoothFormOn (𝓡 3) Y α' ∧
      (∀ y ∈ Y, extDeriv (𝓡 3) α' y = 0) ∧
      ∀ y ∈ Y, y ∈ G.oldImage → α' y = G.pushForm α y := by
  refine G.exists_pushExtension hY hα fun c hc t₀ ht₀ => ?_
  obtain ⟨W, ν, hW, htW, -, -, hval⟩ := G.exists_coreAngleForm hc t₀ hr
  refine ⟨W, 0, hW, htW, isSmoothFormOn_zero, fun y hy hyo => ?_⟩
  obtain ⟨t, w, hw, he, -⟩ := hval y hy.1
  obtain ⟨θ, z, -, hzw, hz0, hnm, hmap, -⟩ := G.exists_coordinates hc hyo he
  subst hmap
  refine ContinuousAlternatingMap.ext fun a => ?_
  choose a' ha' using fun i => (G.bijective_mfderiv_map hnm).2 (a i)
  rw [show a = fun i => mfderiv (𝓡 3) (𝓡 3) G.map (κ c (θ, z)) (a' i) from
    funext fun i => (ha' i).symm]
  refine Eq.trans ?_ (G.pushForm_map α hnm a').symm
  rw [h0 c hc ⟨t₀, ht₀⟩ θ z hz0 (hzw ▸ hw)]
  rfl

end Manifold3.ParallelGluing

end
