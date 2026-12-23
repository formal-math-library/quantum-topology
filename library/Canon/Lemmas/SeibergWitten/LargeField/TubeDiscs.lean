/-
Discs across the closed orbits of tubes.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingRules
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LeafMaps
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Positivity
import Canon.Lemmas.SeibergWitten.LargeField.NearOrbits
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitAction
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv

/-!
# Discs across the orbits of tubes

The discs `z ↦ (s, T (t, z))` of a linear tube `T` meet the cylinder over its closed orbit once,
with the sign one. If the zeros of a path of spinors lie near such orbits, with multiplicities, then
these discs see the multiplicities.

## Main results

* `SeibergWitten.LargeField.intersectionSign_tube`: the sign of the intersection.
* `SeibergWitten.LargeField.IsNearOrbits.count_eq`: the number of zeros on a disc.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold Manifold3 Metric Set Topology
open FarFloer.Taubes FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

/-- The turns of a path without zeros are its winding number. -/
theorem SmoothEulerStructure.HasTurns.hasWinding {f : ℝ → ℂ} {k : ℤ} (h : HasTurns f k) :
    EmbeddedContact.Ends.HasWinding f 1 k := by
  obtain ⟨ℓ, hℓ, h1, h2⟩ := h
  refine ⟨fun t => h1 t ▸ exp_ne_zero _, fun t => (ℓ t).im / (2 * Real.pi), by fun_prop,
    fun t => ?_, ?_⟩
  · rw [← h1, norm_exp, ofReal_exp, ← exp_add]
    congr 1
    push_cast
    field_simp
    simp [re_add_im]
  · have h3 := congrArg im (h2 0)
    rw [zero_add] at h3
    simp only [h3, add_im]
    simp
    field_simp
    ring

namespace SeibergWitten

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

namespace VortexLine.LinearTube

/-- Disjoint tubes have different orbits. -/
theorem eq_of_mem_orbit {ι : Type*} {T : ι → LinearTube e}
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {i j : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) (h : T i p ∈ (T j).orbit) :
    i = j ∧ p.2 = 0 := by
  obtain ⟨p', hp', h1⟩ := h
  have h2 : p'.2 = 0 := hp'
  have h3 : ‖p'.2‖ < (T j).radius := by simpa [h2] using (T j).radius_pos
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, ((((T i).eq_iff _ _ h3 hp).1 h1).1.symm.trans h2)⟩
  · exact ((hd hij).le_bot ⟨⟨p, hp, rfl⟩, ⟨p', h3, h1⟩⟩).elim

/-- A compact set off the orbit of a tube misses a small tube. -/
theorem eventually_forall_notMem_image [T2Space Y] (T : LinearTube e) {K : Set Y} (hK : IsCompact K)
    (h : ∀ y ∈ K, y ∉ T.orbit) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ y ∈ K, y ∉ T.image δ := by
  have h1 : IsOpen ({p : ℝ × ℂ | ‖p.2‖ < T.radius} ∩ T ⁻¹' Kᶜ) :=
    T.contMDiffOn.continuousOn.isOpen_inter_preimage
      (isOpen_lt (by fun_prop) continuous_const) hK.isClosed.isOpen_compl
  obtain ⟨U, V, -, hV, hU, hV0, h2⟩ := generalized_tube_lemma (s := Icc 0 T.period)
    (t := {(0 : ℂ)}) isCompact_Icc isCompact_singleton h1 fun p hp => by
      have hp0 : p.2 = 0 := hp.2
      exact ⟨by simpa [hp0] using T.radius_pos, fun h3 => h _ h3 ⟨p, hp0, rfl⟩⟩
  obtain ⟨δ, hδ, h3⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ T.radius_pos)] with δ' hδ' y hy hy'
  obtain ⟨p, hp, rfl⟩ := hy'
  have hp' : ‖p.2‖ < min δ T.radius := lt_trans hp hδ'.2
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico T.period_pos p.1 0
  have h4 : T (p.1 - n • T.period, p.2) = T p := (T.eq_iff (p.1 - n • T.period, p.2) p
    (hp'.trans_le (min_le_right _ _)) (hp'.trans_le (min_le_right _ _))).2 ⟨rfl, n, by simp⟩
  refine (h2 (mk_mem_prod (hU ⟨hn.1, ?_⟩) (h3 (mem_ball_zero_iff.2
    (hp'.trans_le (min_le_left _ _)))))).2 (h4 ▸ hy)
  simpa using hn.2.le

end VortexLine.LinearTube

namespace LargeField

variable {T : LinearTube e}

/-- The differential of a disc across a tube. -/
theorem pairDeriv_tube {g : ℂ → ℂ} {g' : ℂ →L[ℝ] ℂ} {ζ : ℂ} (hg : HasFDerivAt g g' ζ)
    (hr : ‖g ζ‖ < T.radius) (s t : ℝ) (w : ℂ) :
    pairDeriv (fun ζ => (s, T (t, g ζ))) ζ w = (0, modelDeriv T (t, g ζ) (0, g' w)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, g ζ) (modelDeriv T (t, g ζ)) :=
    ((LinearTube.contMDiffAt (p := (t, g ζ)) hr).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := h1.comp ζ ((hasFDerivAt_const t ζ).prodMk hg).hasMFDerivAt
  refine Prod.ext ?_ (DFunLike.congr_fun h2.mfderiv w)
  exact DFunLike.congr_fun (hasMFDerivAt_const s ζ).mfderiv w

variable [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}

/-- **Discs across a tube** meet the cylinder over its orbit with the sign one. -/
theorem intersectionSign_tube (hα : IsReebFrame o he α v) {ϕ : ℝ → Y → Y} (hϕ : IsReebFlow α ϕ)
    {t : ℝ} (hv : v (T (t, 0)) = ![1, 0, 0]) {g : ℂ → ℂ} (h0 : g 0 = 0) {δ : ℝ} (hδ : 0 < δ)
    (hg : HasFDerivAt g (δ • ContinuousLinearMap.id ℝ ℂ) 0) (s : ℝ) :
    intersectionSign α (leafMap ϕ (s, T (t, 0))) (fun ζ => (s, T (t, g ζ))) 0 0 = 1 := by
  have hX := isTamedStructure_leftMul hα
  let x : Y := T (t, 0)
  let E (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := e k x
  have hr : ‖((t, 0) : ℝ × ℂ).2‖ < T.radius := by simpa using T.radius_pos
  obtain ⟨R, hR, h1⟩ := exists_curveDeriv_leafMap hϕ (s, x) 0
  rw [zero_im, hϕ.2.1] at hR
  have h2 : leftMul he v x (1, 0) = (0, R) := by
    simpa using hX.apply_smul hα.isContactForm hR 1 0
  have h3 (w : ℂ) :
      pairDeriv (fun ζ => (s, T (t, g ζ))) 0 w = (0, δ • (w.re • E 1 + w.im • E 2)) := by
    rw [pairDeriv_tube hg (by simpa [h0] using T.radius_pos), h0]
    have h3 : ((0, δ • w) : ℝ × ℂ) = δ • (w.re • (0, 1) + w.im • (0, I)) := by
      ext <;> simp
    refine Prod.ext rfl ((congrArg (modelDeriv T (t, 0)) h3).trans ?_)
    rw [map_smul, map_add, map_smul, map_smul]
    exact congrArg (δ • ·) (congrArg₂ (· + ·) (congrArg (w.re • ·) (T.mfderiv_one _ hr))
      (congrArg (w.im • ·) (T.mfderiv_I _ hr)))
  have h4 : leftMul he v x (0, δ • E 1) = (0, δ • E 2) := by
    obtain ⟨q, hq⟩ : ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = 0 ∧ q.imJ = δ ∧ q.imK = 0 :=
      ⟨⟨0, 0, δ, 0⟩, rfl, rfl, rfl, rfl⟩
    have h4 := leftMul_tangentVector (he := he) (v := v) (p := (s, x)) q
    simp only [hv, x] at h4
    simp [tangentVector, imQ_re, imQ_imI, imQ_imJ, imQ_imK, hq] at h4
    exact h4
  have h5 := hX.volume_pos x (u := (1, 0)) (v := (0, δ • E 1)) (by simp) fun a b h => ?_
  · have h6 (w : ℂ) : pairDeriv (leafMap ϕ (s, x)) 0 w = (w.re, w.im • R) := h1 w
    have h7 : (leafMap ϕ (s, x) 0).2 = x := congrArg Prod.snd (leafMap_zero hϕ (s, x))
    rw [h2, h4] at h5
    rw [EmbeddedContact.intersectionSign, h3, h3, h6, h6, h7]
    simp [sign_pos h5]
  · have h6 : R = E 0 := by
      have h6 := (Reeb.existsUnique_isReebVector hα.isContactForm x).unique hR (hα.isReebVector x)
      simpa [x, hv, Fin.sum_univ_three] using h6
    let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ x)
    have hB (k : Fin 3) : B.repr (E k) = Finsupp.single k 1 := by
      rw [← B.repr_self]
      exact congrArg B.repr (he.toBasisAt_coe (mem_univ x) k).symm
    have h7 := congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) => B.repr w.2 1) h
    rw [h2, h6] at h7
    simp [hB, hδ.ne'] at h7

/-- The component of a section in a tube. -/
theorem spinorInner_orbitSpinor (w : ℂ) :
    spinorInner ![-1, 0, 0] (orbitSpinor w) (orbitSpinor 1) = w := by
  have h (w : ℂ) : (orbitSpinor w).re = 0 ∧ (orbitSpinor w).imI = 0 ∧ (orbitSpinor w).imJ = w.re ∧
      (orbitSpinor w).imK = -w.im := ⟨rfl, rfl, rfl, rfl⟩
  rw [spinorInner, spinorSMul_orbitSpinor]
  refine Complex.ext ?_ ?_ <;> simp [h]

/-- **Discs across a tube** see the multiplicity of the zeros near its orbit. -/
theorem IsNearOrbits.count_eq [T2Space Y] [CompactSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
    {b : Y → Fin 3 → ℝ} (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    {z : ℝ → MonopoleFloer.Field Y} (hz : MonopoleFloer.IsSmoothFamily z)
    {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : IsWindingForm he u v z τ) {c : (ℂ → ℝ × Y) → ℤ}
    (hc : IsCountingForm (smallSet he u v z) c τ) {ι : Type*} {T : ι → LinearTube e}
    (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {p : ι → ℕ} {δ t : ℝ} (hδ : ∀ i, δ < (T i).radius) (hδ0 : 0 < δ)
    (h : IsNearOrbits T p δ (alphaPath he u v z t)) (i : ι) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgr : ∀ ζ, ‖g ζ‖ < (T i).radius) (hg1 : ∀ ζ, ‖ζ‖ = 1 → g ζ = δ * ζ) :
    c (fun ζ => (t, T i (0, g ζ))) = p i := by
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun ζ => (t, T i (0, g ζ)) :=
    contMDiff_const.prodMk (contMDiffOn_univ.1 ((T i).contMDiffOn.comp
      (contDiff_const.prodMk hg).contMDiff.contMDiffOn fun ζ _ => hgr ζ))
  have hb (ζ : ℂ) (hζ : ‖ζ‖ = 1) : (t, T i (0, g ζ)) ∉ smallSet he u v z := by
    refine not_lt.2 (h.le_norm_sq _ fun j hj => ?_)
    have h1 : ‖((0, g ζ) : ℝ × ℂ).2‖ = δ := by
      simp [hg1 ζ hζ, hζ, abs_of_pos hδ0]
    obtain ⟨p', hp', h2⟩ := hj
    have hp'r : ‖p'.2‖ < (T j).radius := lt_trans hp' (hδ j)
    by_cases hij : j = i
    · subst hij
      rw [← (((T j).eq_iff _ _ hp'r (hgr ζ)).1 h2).1] at h1
      exact hp'.ne h1
    · exact (hd hij).le_bot ⟨⟨p', hp'r, h2⟩, ⟨_, hgr ζ, rfl⟩⟩
  obtain ⟨c', -, hc', h1⟩ := hτ.exists_isDiscCount hdir hn hv hv1 hz
  obtain ⟨w, hw, h2⟩ := h.exists_hasTurns i
  have h3 := h1 _ (orbitSpinor 1) hD hb fun ζ _ => by
    rw [(hT i).field_eq _ (hgr ζ), (hT i).direction_eq _ (hgr ζ)]
    exact alphaPart_ne_zero_of_near (by simp) (by simp) (by simp) (by simp [norm_orbitSpinor])
      (imQ_mul_orbitSpinor 1) (by simp) (by simp)
  have h4 : c (fun ζ => (t, T i (0, g ζ))) = c' fun ζ => (t, T i (0, g ζ)) := by
    exact_mod_cast (hc.eq_integral _ hD hb).trans (hc'.eq_integral _ hD hb).symm
  refine h4.trans (h3.unique ?_)
  have h5 (s : ℝ) : ‖exp (2 * Real.pi * s * I)‖ = 1 := by
    exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * s)
  convert hw.hasWinding using 2 with s
  rw [(hT i).direction_eq _ (hgr _), hg1 _ (h5 s), h2, spinorInner_orbitSpinor]

end LargeField

end SeibergWitten
