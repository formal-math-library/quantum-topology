/-
Charts of the cone on a tetrahedron that square the distance from the tetrahedral point.
-/
import Canon.Lemmas.WebFoams.Corner.LorentzFamily
import Canon.Lemmas.WebFoams.Tetrahedral.SeamCoordinates

/-!
# Charts of the cone on a tetrahedron that square the distance

A chart of the cone on a tetrahedron is homogeneous of degree two.  The distance from the
tetrahedral point is smooth in the chart off the origin, also over the facets and the seams.  So the
points of `ℝ⁴` may be moved along the rays such that the chart squares the distance.

## Main results

* `WebFoams.IsConeChart.contDiffAt_radiusSq`: the distance is smooth in the chart.
* `WebFoams.IsConeChart.exists_norm_eq`: charts that square the distance.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

variable {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space} {q : Coord 4 → SpaceTime} {x : Coord 4}

/-- The square of the distance from the tetrahedral point in a chart. -/
def radiusSq (q : Coord 4 → SpaceTime) (x : Coord 4) : ℝ := (q x).1 ^ 2 + ‖(q x).2‖ ^ 2

/-- The factor that moves a point so that the chart squares its distance from the origin. -/
def coneScale (q : Coord 4 → SpaceTime) (x : Coord 4) : ℝ := √(‖x‖ ^ 2 / √(radiusSq q x))

theorem radiusSq_eq_zero_iff : radiusSq q x = 0 ↔ q x = 0 := by
  rw [radiusSq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [Prod.ext_iff]

/-- A function that is smooth in coordinates is smooth. -/
private theorem contDiffAt_of_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : E → F}
    {f : F → G} {x : E} (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ x)
    (hf : ContDiffAt ℝ ∞ (f ∘ φ) x) : ContDiffAt ℝ ∞ f (φ x) := by
  have h := hφ.localInverse_left_inv hφ.localInverse_mem_target
  refine (ContDiffAt.comp (φ x) (by rwa [h])
    hφ.localInverse_contMDiffAt.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hφ.localInverse_eventuallyEq_right] with y hy
  exact (congrArg f hy).symm

/-- The corner map followed by a Lorentz map squares the distance. -/
theorem norm_radial_corner {L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)} (hL : IsFuture L) (x : E3) :
    ‖radial L (corner x)‖ = ‖x‖ ^ 2 := by
  rw [norm_radial (L := L) (IsFutureLorentz.null (L := LinearMap.toContinuousLinearMap L) hL),
    norm_corner, norm_sq_eq]

namespace IsConeChart

theorem apply_zero (h : IsConeChart v mid q) : q 0 = 0 := by
  simpa using h.smul 0 le_rfl 0

theorem radiusSq_pos (h : IsConeChart v mid q) (hx : x ≠ 0) : 0 < radiusSq q x := by
  refine lt_of_le_of_ne (by unfold radiusSq; positivity) fun h0 => hx ?_
  obtain ⟨s, -, hs⟩ := (h.eq_iff 0 x).1 (h.apply_zero.trans (radiusSq_eq_zero_iff.1 h0.symm).symm)
  rw [hs]
  ext k
  simp [signAct]

theorem radiusSq_smul (h : IsConeChart v mid q) (r : ℝ) (x : Coord 4) :
    radiusSq q (r • x) = (r ^ 2) ^ 2 * radiusSq q x := by
  rw [radiusSq, radiusSq, h.apply_smul, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul,
    mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The square of the distance is smooth off the origin. -/
theorem contDiffAt_radiusSq (h : IsConeChart v mid q) (hv : IsTetrahedralData v mid) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (radiusSq q) x := by
  have hN : ContDiff ℝ ∞ fun p : SpaceTime => p.1 ^ 2 + ‖p.2‖ ^ 2 :=
    (contDiff_fst.pow 2).add (contDiff_snd.norm_sq ℝ)
  by_cases hf : IsFree (Finset.univ : Finset (Fin 4)) x
  · exact hN.contDiffAt.comp x (h.isLocalDiffeomorphAt x hf).contMDiffAt.contDiffAt
  by_cases hJ : ({k | x k = 0} : Finset (Fin 4)).card = 2
  · obtain ⟨φ, ψ, g, hφ, h0, hψ, hg, he⟩ := h.isNormalAt x _ rfl hJ
    rw [← h0]
    have hs (J : Finset (Fin 4)) : stretch J 0 (0 : Coord 4) = 0 := by
      ext k
      simp [stretch]
    have hg0 : g 0 = 0 := by simpa [hs] using hg.2.2.1 0
    refine contDiffAt_of_comp hφ ((hN.contDiffAt.comp (0 : Coord 4) (ContDiffAt.comp 0
      (hg0.symm ▸ hψ.contMDiffAt.contDiffAt) (hg.2.2.2.1 hJ).contDiffAt)).congr_of_eventuallyEq ?_)
    filter_upwards [he] with y hy
    simp [radiusSq, hy]
  · obtain ⟨k, hk, hl⟩ := exists_axis hx hf hJ
    obtain ⟨j, A, L, ρ, φ, hA, hL, -, hφ, rfl, he⟩ := h.exists_coordinates hv hl hk
    have h1 : ContDiff ℝ ∞ fun p : ℝ × E3 => (ρ + p.1) ^ 2 + (‖p.2‖ ^ 2) ^ 2 :=
      ((contDiff_const.add contDiff_fst).pow 2).add ((contDiff_snd.norm_sq ℝ).pow 2)
    refine contDiffAt_of_comp hφ (h1.contDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [he] with p hp
    rw [Function.comp_apply, radiusSq, hp, hA.sq_add (hv.1 j), norm_radial_corner hL]

theorem coneScale_pos (h : IsConeChart v mid q) (hx : x ≠ 0) : 0 < coneScale q x :=
  Real.sqrt_pos.2 (div_pos (pow_pos (norm_pos_iff.2 hx) 2) (Real.sqrt_pos.2 (h.radiusSq_pos hx)))

theorem coneScale_smul (h : IsConeChart v mid q) {r : ℝ} (hr : r ≠ 0) (x : Coord 4) :
    coneScale q (r • x) = coneScale q x := by
  rw [coneScale, coneScale, h.radiusSq_smul, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (sq_nonneg _), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

theorem coneScale_signAct (h : IsConeChart v mid q) {s : Fin 4 → ℤˣ}
    (hs : s ∈ signGroup (Finset.univ : Finset (Fin 4))) (x : Coord 4) :
    coneScale q (signAct s x) = coneScale q x := by
  rw [coneScale, coneScale, radiusSq, radiusSq, (h.eq_iff x _).2 ⟨s, hs, rfl⟩, norm_signAct]

theorem contDiffAt_coneScale (h : IsConeChart v mid q) (hv : IsTetrahedralData v mid)
    (hx : x ≠ 0) : ContDiffAt ℝ ∞ (coneScale q) x := by
  have h0 := h.radiusSq_pos hx
  exact ((contDiffAt_id.norm_sq ℝ).div ((h.contDiffAt_radiusSq hv hx).sqrt h0.ne')
    (Real.sqrt_pos.2 h0).ne').sqrt
      (div_pos (pow_pos (norm_pos_iff.2 hx) 2) (Real.sqrt_pos.2 h0)).ne'

/-- **Cone charts that square the distance.** -/
theorem exists_norm_eq (h : IsConeChart v mid q) (hv : IsTetrahedralData v mid) :
    ∃ q', IsConeChart v mid q' ∧ ∀ x, (q' x).1 ^ 2 + ‖(q' x).2‖ ^ 2 = (‖x‖ ^ 2) ^ 2 := by
  let T : Coord 4 → Coord 4 := fun x => coneScale q x • x
  let T' : Coord 4 → Coord 4 := fun x => (coneScale q x)⁻¹ • x
  have hT0 : T 0 = 0 := smul_zero _
  have hT0' : T' 0 = 0 := smul_zero _
  have hTne {x : Coord 4} (hx : x ≠ 0) : T x ≠ 0 := smul_ne_zero (h.coneScale_pos hx).ne' hx
  have hTne' {x : Coord 4} (hx : x ≠ 0) : T' x ≠ 0 :=
    smul_ne_zero (inv_ne_zero (h.coneScale_pos hx).ne') hx
  have hl (x : Coord 4) : T' (T x) = x := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hT0, hT0']
    have h0 := (h.coneScale_pos hx).ne'
    change (coneScale q (coneScale q x • x))⁻¹ • coneScale q x • x = x
    rw [h.coneScale_smul h0, inv_smul_smul₀ h0]
  have hr (x : Coord 4) : T (T' x) = x := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hT0', hT0]
    have h0 := (h.coneScale_pos hx).ne'
    change coneScale q ((coneScale q x)⁻¹ • x) • (coneScale q x)⁻¹ • x = x
    rw [h.coneScale_smul (inv_ne_zero h0), smul_inv_smul₀ h0]
  have hsm (r : ℝ) (x : Coord 4) : T (r • x) = r • T x := by
    rcases eq_or_ne r 0 with rfl | hr
    · rw [zero_smul, zero_smul, hT0]
    · change coneScale q (r • x) • r • x = r • coneScale q x • x
      rw [h.coneScale_smul hr, smul_comm]
  have hsm' (r : ℝ) (x : Coord 4) : T' (r • x) = r • T' x := by
    rw [← hl (r • T' x), hsm, hr]
  have hsign {s : Fin 4 → ℤˣ} (hs : s ∈ signGroup (Finset.univ : Finset (Fin 4))) (x : Coord 4) :
      signAct s (T x) = T (signAct s x) := by
    change signAct s (coneScale q x • x) = coneScale q (signAct s x) • signAct s x
    rw [h.coneScale_signAct hs]
    ext k
    simp [signAct, mul_left_comm]
  have hinj : Function.Injective T := Function.LeftInverse.injective hl
  let Φ : PartialDiffeomorph 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) (Coord 4) (Coord 4) ∞ :=
    { toFun := T
      invFun := T'
      source := {0}ᶜ
      target := {0}ᶜ
      map_source' := fun x hx => hTne hx
      map_target' := fun x hx => hTne' hx
      left_inv' := fun x _ => hl x
      right_inv' := fun x _ => hr x
      open_source := isOpen_compl_singleton
      open_target := isOpen_compl_singleton
      contMDiffOn_toFun := ContDiffOn.contMDiffOn fun x hx =>
        ((h.contDiffAt_coneScale hv hx).smul contDiffAt_id).contDiffWithinAt
      contMDiffOn_invFun := ContDiffOn.contMDiffOn fun x hx =>
        (((h.contDiffAt_coneScale hv hx).inv (h.coneScale_pos hx).ne').smul
          contDiffAt_id).contDiffWithinAt }
  have hTd {x : Coord 4} (hx : x ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) ∞ T x :=
    Φ.isLocalDiffeomorphAt _ _ _ hx
  have hTd' {x : Coord 4} (hx : x ≠ 0) :
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) ∞ T' x :=
    Φ.symm.isLocalDiffeomorphAt _ _ _ hx
  have hn (x : Coord 4) : (q (T x)).1 ^ 2 + ‖(q (T x)).2‖ ^ 2 = (‖x‖ ^ 2) ^ 2 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hT0, h.apply_zero]
    have h0 := h.radiusSq_pos hx
    change radiusSq q (coneScale q x • x) = _
    rw [h.radiusSq_smul, coneScale, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt h0.le,
      div_mul_cancel₀ _ h0.ne']
  have hfree (x : Coord 4) : IsFree (Finset.univ : Finset (Fin 4)) (T x) ↔
      IsFree (Finset.univ : Finset (Fin 4)) x := forall₂_congr fun s hs => by
    rw [hsign hs, hinj.eq_iff]
  refine ⟨q ∘ T, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hn⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · rw [ContinuousAt, Function.comp_apply, hT0, h.apply_zero]
      refine squeeze_zero_norm (a := fun x => ‖x‖ ^ 2) (fun x => ?_) ?_
      · have h1 := hn x
        refine max_le ?_ ?_ <;>
          refine (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).1 (h1 ▸ ?_)
        · rw [Real.norm_eq_abs, sq_abs]
          exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      · exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    · exact h.continuous.continuousAt.comp (hTd hx).contMDiffAt.continuousAt
  · exact h.surjective.comp fun x => ⟨_, hr x⟩
  · exact fun r hr x => by rw [Function.comp_apply, Function.comp_apply, hsm, h.smul r hr]
  · intro x y
    rw [Function.comp_apply, Function.comp_apply, h.eq_iff]
    refine exists_congr fun s => and_congr_right fun hs => ?_
    rw [hsign hs, hinj.eq_iff]
  · exact fun x => (h.mem_iff _).trans (not_congr (hfree x))
  · intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact FurtherTheorems.DottedFoams.isFree_iff_forall_pair.1 hx 0 (Finset.mem_univ _) 1
        (Finset.mem_univ _) (by decide) rfl rfl
    exact (hTd hx0).comp _ _ (h.isLocalDiffeomorphAt _ ((hfree x).2 hx))
  · rintro x J rfl hJ
    have hx : x ≠ 0 := by
      rintro rfl
      simp at hJ
    refine (SameChart.of_coordinates (f := q) (hTd hx)).symm.isNormalAt
      (h.isNormalAt (T x) _ (Finset.filter_congr fun k _ => ?_) hJ)
    simp [T, (h.coneScale_pos hx).ne']
  · intro i
    obtain ⟨k, c, φ, A, L, h0, hM, hA, hL, hq⟩ := h.seam i
    have hφ : φ 0 ≠ 0 := fun h1 => by
      have h2 := hq.self_of_nhds
      rw [h1, h.apply_zero] at h2
      have h3 : v i = 0 := by simpa [corner_zero, radial] using (congrArg Prod.snd h2).symm
      simpa [h3] using hv.1 i
    refine ⟨k, (coneScale q (φ 0))⁻¹ * c, T' ∘ φ, A, L, ?_, ?_, hA, hL, ?_⟩
    · rw [mul_smul, ← h0]
      rfl
    · have e : (fun p : ℝ × E3 => p.1 • (T' ∘ φ) p.2) = T' ∘ fun p : ℝ × E3 => p.1 • φ p.2 :=
        funext fun p => (hsm' p.1 (φ p.2)).symm
      rw [e]
      exact hM.comp _ _ (hTd' (by simpa using hφ))
    · filter_upwards [hq] with y hy
      rw [← hy, Function.comp_apply, Function.comp_apply, hr]

end IsConeChart

end WebFoams
