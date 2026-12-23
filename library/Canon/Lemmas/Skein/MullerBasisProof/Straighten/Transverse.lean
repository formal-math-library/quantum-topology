/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndNormal.Coords
import Canon.Lemmas.Skein.EndNormal.Window
import Canon.Lemmas.Skein.MullerBasisProof.Straighten.ArcMove
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# Making the ends of disjoint arcs transverse to the boundary

An arc of a surface may leave the boundary tangentially.  Near such an end it is a graph over
the boundary coordinate of a chart, and adding to its other coordinate a small multiple of the
parameter makes it transverse.  The change is supported in a neighbourhood of the end which no
other point of the arcs, and no point of a given closed set, meets.

## Main definition

* `Skein.MullerSmoothing.IsTransverseEnd`: an end of an arc is transverse to the boundary.

## Main statements

* `Skein.MullerSmoothing.IsArcFamily.exists_family_transverse_end`: one end.
* `Skein.MullerSmoothing.IsArcFamily.exists_mk_eq_transverse`: all ends, with the isotopy of the
  vertical bands.
-/

open scoped Manifold ContDiff Topology
open Set Skein.KRel

noncomputable section

namespace Skein.MullerSmoothing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {m : ℕ}

/-- The end `q` of the arcs `γ` is transverse to the boundary: in an oriented chart at the
boundary it has coordinates `(X, Y)` with `deriv X 0 ≠ 0`. -/
def IsTransverseEnd (o : Manifold.Orientation (𝓡∂ 2) S) (γ : Fin m → ℝ → S) (q : Fin m × Bool) :
    Prop :=
  ∃ (ψ : EuclideanHalfSpace 2 → S) (w : ℝ) (X Y : ℝ → ℝ), IsOrientedHalfDisc o ψ ∧ 0 < w ∧
    ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧ X 0 = 0 ∧ deriv X 0 ≠ 0 ∧
    ∀ τ ∈ Icc (0 : ℝ) w, 0 ≤ X τ ∧ γ q.1 (fromEnd q.2 τ) = ψ (halfPlanePt (X τ) (Y τ))

/-- A transverse end stays transverse when the arcs are changed away from it. -/
theorem IsTransverseEnd.congr {γ γ' : Fin m → ℝ → S} {q : Fin m × Bool}
    (h : IsTransverseEnd o γ q) {r : ℝ} (hr : 0 < r)
    (he : ∀ τ ∈ Icc (0 : ℝ) r, γ' q.1 (fromEnd q.2 τ) = γ q.1 (fromEnd q.2 τ)) :
    IsTransverseEnd o γ' q := by
  obtain ⟨ψ, w, X, Y, hψ, hw, hX, hY, hX0, hX', hwin⟩ := h
  refine ⟨ψ, min w r, X, Y, hψ, lt_min hw hr, hX, hY, hX0, hX', fun τ hτ => ?_⟩
  rw [he τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩]
  exact hwin τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩

/-- A curve read in a chart at the boundary is regular exactly where its coordinates are. -/
theorem mfderivWithin_fromEnd_ne_zero_iff {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) {g : ℝ → S} {e : Bool} {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hg : ∀ τ ∈ Icc (0 : ℝ) w, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) (fromEnd e τ))
    {X Y : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hwin : ∀ τ ∈ Icc (0 : ℝ) w, 0 ≤ X τ ∧ g (fromEnd e τ) = ψ (halfPlanePt (X τ) (Y τ)))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) w) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) (fromEnd e τ) ≠ 0 ↔
      deriv X τ ≠ 0 ∨ deriv Y τ ≠ 0 := by
  set D : Set ℝ := Icc 0 w
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) D τ :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc hw τ hτ)
  obtain ⟨s, hs, hder⟩ := exists_hasDerivAt_fromEnd e
  have hφ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fromEnd e) D τ
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) s) :=
    (hder τ).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hmaps : D ⊆ fromEnd e ⁻¹' Icc (0 : ℝ) 1 := fun x hx =>
    fromEnd_mem_Icc e ⟨hx.1, hx.2.trans hw1⟩
  have hcomp := HasMFDerivWithinAt.comp τ (hg τ hτ).hasMFDerivWithinAt hφ hmaps
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasFDerivWithinAt f
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f τ)) D τ := fun hf =>
    (hf.differentiable (by simp) τ).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  have hq := HalfPlaneBand.hasMFDerivWithinAt_pt hτ (hd hX) (hd hY) fun x hx => (hwin x hx).1
  have hG := (hψ.1.mdifferentiableAt (by simp)
    (x := HalfPlaneBand.pt (X τ) (Y τ))).hasMFDerivAt.comp_hasMFDerivWithinAt τ hq
  have heq : ∀ x ∈ D, (g ∘ fromEnd e) x = (ψ ∘ fun x => HalfPlaneBand.pt (X x) (Y x)) x := by
    intro x hx
    show g (fromEnd e x) = _
    rw [(hwin x hx).2, halfPlanePt_eq_pt]
    rfl
  have e1 := DFunLike.congr_fun
    (hu.eq hcomp (hG.congr_of_eventuallyEq (Filter.mem_inf_of_right heq) (heq τ hτ))) (1 : ℝ)
  set D₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) (fromEnd e τ) with hD₁
  set v : EuclideanSpace ℝ (Fin 2) := HalfPlaneBand.planeMap
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv X τ))
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv Y τ)) (1 : ℝ) with hv
  set M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (HalfPlaneBand.pt (X τ) (Y τ)) with hM
  have hMi : Function.Injective M :=
    (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hψ.2.1 _).1
  have e2 : D₁ s = M v := by
    have h1 : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) s) 1 = s := by simp
    rw [← h1]
    exact e1
  have e3 : D₁ s = s • D₁ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have hv0 : v = 0 ↔ deriv X τ = 0 ∧ deriv Y τ = 0 := by
    constructor
    · intro h
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
      simp [hv, HalfPlaneBand.planeMap_apply_zero, HalfPlaneBand.planeMap_apply_one] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i <;>
        simp [hv, h0, h1, HalfPlaneBand.planeMap_apply_zero, HalfPlaneBand.planeMap_apply_one]
  have key : D₁ = 0 ↔ v = 0 := by
    constructor
    · intro h
      exact hMi ((e2.symm.trans (by rw [h]; rfl)).trans (map_zero M).symm)
    · intro h
      rw [h, map_zero] at e2
      rw [e2] at e3
      exact ContinuousLinearMap.ext_ring (by simpa using (smul_eq_zero.1 e3.symm).resolve_left hs)
  show D₁ ≠ 0 ↔ _
  rw [Ne, key, hv0, not_and_or]

/-- **One end is made transverse.** -/
theorem IsArcFamily.exists_family_transverse_end [T2Space S] {C : Set S} (hC : IsClosed C)
    {γ : Fin m → ℝ → S} (hγ : IsArcFamily (𝓡∂ 2) C γ) {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) (q : Fin m × Bool)
    (hq : γ q.1 (fromEnd q.2 0) = ψ (halfPlanePt 0 0)) :
    ∃ Γ : ℝ → Fin m → ℝ → S, Γ 0 = γ ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Γ p.1 k p.2) (univ ×ˢ Icc 0 1)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsArcFamily (𝓡∂ 2) C (Γ u)) ∧
      (∀ u k, Γ u k 0 = γ k 0 ∧ Γ u k 1 = γ k 1) ∧ IsTransverseEnd o (Γ 1) q ∧
      ∀ q' ≠ q, ∀ τ ∈ Icc (0 : ℝ) (1 / 3),
        Γ 1 q'.1 (fromEnd q'.2 τ) = γ q'.1 (fromEnd q'.2 τ) := by
  classical
  obtain ⟨k₀, e₀⟩ := q
  simp only at hq
  have hfm : ∀ τ ∈ Icc (0 : ℝ) 1, fromEnd e₀ τ ∈ Icc (0 : ℝ) 1 := fun τ => fromEnd_mem_Icc e₀
  have hstart : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun τ => γ k₀ (fromEnd e₀ τ)) (Icc 0 1) :=
    (hγ.contMDiffOn k₀).comp (contDiff_fromEnd e₀).contMDiff.contMDiffOn hfm
  obtain ⟨w₀, X, Y, hw₀, hw₀1, hX, hY, hX0, hY0, hwin⟩ := hψ.exists_coords one_pos hstart hq
  have hmd : ∀ τ ∈ Icc (0 : ℝ) w₀,
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k₀) (Icc 0 1) (fromEnd e₀ τ) := fun τ hτ =>
    (hγ.contMDiffOn k₀ _ (hfm τ ⟨hτ.1, hτ.2.trans hw₀1⟩)).mdifferentiableWithinAt (by simp)
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ Icc 0 1) :=
    contDiff_snd.contMDiff.contMDiffOn
  by_cases hX' : deriv X 0 ≠ 0
  · exact ⟨fun _ => γ, rfl, fun k => (hγ.contMDiffOn k).comp hfst fun p hp => hp.2,
      fun _ _ => hγ, fun _ _ => ⟨rfl, rfl⟩, ⟨ψ, w₀, X, Y, hψ, hw₀, hX, hY, hX0, hX', hwin⟩,
      fun _ _ _ _ => rfl⟩
  rw [not_not] at hX'
  -- the boundary coordinate is monotone near the end
  have hreg := (mfderivWithin_fromEnd_ne_zero_iff hψ hw₀ hw₀1 hmd hX hY hwin ⟨le_rfl, hw₀.le⟩).1
    (hγ.mfderivWithin_ne_zero k₀ _ (hfm 0 ⟨le_rfl, zero_le_one⟩))
  have hY' : deriv Y 0 ≠ 0 := hreg.resolve_left (not_not.2 hX')
  have hcont : ∀ {f : ℝ → ℝ}, Continuous f → ∀ {ε : ℝ}, 0 < ε → f 0 = 0 →
      ∀ᶠ τ in 𝓝 (0 : ℝ), |f τ| ≤ ε := by
    intro f hf ε hε h0
    have h1 : ContinuousAt (fun τ => |f τ|) 0 := by fun_prop
    exact (h1.eventually_lt continuousAt_const (by simpa [h0] using hε)).mono fun τ h => h.le
  obtain ⟨r₁, hr₁, hnear⟩ := exists_pos_forall_Icc_of_eventually
    ((((hY.continuous_deriv (by simp)).continuousAt.eventually_ne hY').and
      ((hcont hX.continuous one_pos hX0).and (hcont hY.continuous one_pos hY0))))
  set w : ℝ := min (min w₀ r₁) (1 / 3) with hw_def
  have hw : 0 < w := lt_min (lt_min hw₀ hr₁) (by norm_num)
  have hww₀ : w ≤ w₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hw3 : w ≤ 1 / 3 := min_le_right _ _
  have hw1 : w ≤ 1 := hw3.trans (by norm_num)
  have hwr : w ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hYd : ∀ τ ∈ Icc (0 : ℝ) w, deriv Y τ ≠ 0 := fun τ hτ => (hnear τ ⟨hτ.1, hτ.2.trans hwr⟩).1
  have hYi : InjOn Y (Icc (0 : ℝ) w) := injOn_Icc_of_deriv_ne_zero hY hYd
  have hwin' : ∀ τ ∈ Icc (0 : ℝ) w,
      0 ≤ X τ ∧ γ k₀ (fromEnd e₀ τ) = ψ (halfPlanePt (X τ) (Y τ)) :=
    fun τ hτ => hwin τ ⟨hτ.1, hτ.2.trans hww₀⟩
  -- the rest of the arcs and the closed set stay away from the end
  set W : Set S := C ∪ ((⋃ k : {k : Fin m // k ≠ k₀}, γ k.1 '' Icc 0 1) ∪
    (fun τ => γ k₀ (fromEnd e₀ τ)) '' Icc w 1) with hW
  have hWc : IsClosed W := hC.union ((isClosed_iUnion_of_finite fun k : {k : Fin m // k ≠ k₀} =>
    (isCompact_Icc.image_of_continuousOn (hγ.contMDiffOn k.1).continuousOn).isClosed).union
    (isCompact_Icc.image_of_continuousOn
      (hstart.continuousOn.mono (Icc_subset_Icc hw.le le_rfl))).isClosed)
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpW : ψ (halfPlanePt 0 0) ∉ W := by
    rw [← hq]
    rintro (h | h | ⟨τ, hτ, h⟩)
    · exact hγ.notMem k₀ _ (hfm 0 h00) h
    · obtain ⟨⟨k, hk⟩, x, hx, h⟩ := mem_iUnion.1 h
      exact hk (hγ.eq_imp k k₀ x hx _ (hfm 0 h00) h).1
    · have h2 := (hγ.eq_imp k₀ k₀ _ (hfm τ ⟨hw.le.trans hτ.1, hτ.2⟩) _ (hfm 0 h00) h).2
      have h3 := congrArg (fromEnd e₀) h2
      rw [fromEnd_fromEnd, fromEnd_fromEnd] at h3
      linarith [hτ.1]
  obtain ⟨δ, hδ, hbox⟩ := Metric.eventually_nhds_iff.1
    (((hψ.1.continuous.comp continuous_halfPlanePt).continuousAt
      (x := ((0 : ℝ), (0 : ℝ)))).eventually (hWc.isOpen_compl.mem_nhds hpW))
  obtain ⟨r₂, hr₂, hsmall⟩ := exists_pos_forall_Icc_of_eventually
    ((hcont hX.continuous (show (0 : ℝ) < δ / 4 by positivity) hX0).and
      (hcont hY.continuous (show (0 : ℝ) < δ / 4 by positivity) hY0))
  set v : ℝ := min (min (w / 2) r₂) (δ / 4) with hv_def
  have hv : 0 < v := lt_min (lt_min (by positivity) hr₂) (by positivity)
  have hvw : v < w := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hvr : v ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hvδ : v ≤ δ / 4 := min_le_right _ _
  obtain ⟨β, hβ, hβ01, hβ1, hβ0⟩ := exists_contDiff_cutoff hv
  -- the family
  set B : ℝ → ℝ → ℝ := fun u τ => X τ + Real.smoothTransition u * (β τ * τ) with hB
  set Γ : ℝ → Fin m → ℝ → S := fun u k t =>
    if k = k₀ ∧ fromEnd e₀ t ∈ Icc 0 w then
      ψ (halfPlanePt (B u (fromEnd e₀ t)) (Y (fromEnd e₀ t)))
    else γ k t with hΓ
  have hΓin : ∀ u, ∀ τ ∈ Icc (0 : ℝ) w,
      Γ u k₀ (fromEnd e₀ τ) = ψ (halfPlanePt (B u τ) (Y τ)) := fun u τ hτ => by
    simp only [hΓ, fromEnd_fromEnd, hτ, and_self, if_true]
  have hBv : ∀ u τ, v ≤ τ → B u τ = X τ := fun u τ hτ => by simp [hB, hβ0 τ hτ]
  have hout : ∀ u k t, (k = k₀ → v ≤ fromEnd e₀ t) → Γ u k t = γ k t := by
    intro u k t hk
    by_cases hc : k = k₀ ∧ fromEnd e₀ t ∈ Icc 0 w
    · obtain ⟨rfl, hc⟩ := hc
      have h1 := (hwin' (fromEnd e₀ t) hc).2
      rw [fromEnd_fromEnd] at h1
      simp only [hΓ, hc, and_self, if_true, hBv u _ (hk rfl), ← h1]
    · simp only [hΓ, hc, if_false]
  have hΓ0 : Γ 0 = γ := by
    funext k t
    by_cases hc : k = k₀ ∧ fromEnd e₀ t ∈ Icc 0 w
    · obtain ⟨rfl, hc⟩ := hc
      have h1 := (hwin' (fromEnd e₀ t) hc).2
      rw [fromEnd_fromEnd] at h1
      simp only [hΓ, hc, and_self, if_true, hB, Real.smoothTransition.zero, zero_mul, add_zero,
        ← h1]
    · simp only [hΓ, hc, if_false]
  have hs0 : ∀ u, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one
  have hBnn : ∀ u, ∀ τ ∈ Icc (0 : ℝ) w, 0 ≤ B u τ ∧ (0 < τ → 0 < B u τ) := by
    intro u τ hτ
    have hadd : 0 ≤ Real.smoothTransition u * (β τ * τ) :=
      mul_nonneg (hs0 u) (mul_nonneg (hβ01 τ).1 hτ.1)
    refine ⟨add_nonneg (hwin' τ hτ).1 hadd, fun hpos => ?_⟩
    suffices h : 0 < X τ by
      show 0 < X τ + _
      linarith
    refine lt_of_le_of_ne (hwin' τ hτ).1 fun h0 => ?_
    have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hw1⟩
    have hb : γ k₀ (fromEnd e₀ τ) ∈ (𝓡∂ 2).boundary S := by
      rw [(hwin' τ hτ).2, hψ.2.2.2, halfPlanePt_val_zero, ← h0, max_self]
    rcases (hγ.mem_boundary_iff k₀ _ (hfm τ hτ1)).1 hb with h | h <;>
      cases e₀ <;> simp at h <;> linarith [hτ.2, hw3]
  have hmove : ∀ u, ∀ τ ∈ Icc (0 : ℝ) v, ψ (halfPlanePt (B u τ) (Y τ)) ∉ W := by
    intro u τ hτ
    refine hbox (y := (B u τ, Y τ)) ?_
    obtain ⟨h1, h2⟩ := hsmall τ ⟨hτ.1, hτ.2.trans hvr⟩
    have h3 : Real.smoothTransition u * (β τ * τ) ≤ v :=
      (mul_le_of_le_one_left (mul_nonneg (hβ01 τ).1 hτ.1) (hs1 u)).trans
        ((mul_le_of_le_one_left hτ.1 (hβ01 τ).2).trans hτ.2)
    have h4 : 0 ≤ Real.smoothTransition u * (β τ * τ) :=
      mul_nonneg (hs0 u) (mul_nonneg (hβ01 τ).1 hτ.1)
    have h5 := abs_le.1 h1
    have h6 : |B u τ| ≤ δ / 2 := by
      rw [abs_le]
      constructor <;> simp only [hB] <;> linarith
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (by linarith) (by linarith)
  have hdisc : ∀ u, ∀ τ ∈ Icc (0 : ℝ) w, halfPlanePt (B u τ) (Y τ) ∈ standardHalfDisc := by
    intro u τ hτ
    obtain ⟨-, h1, h2⟩ := hnear τ ⟨hτ.1, hτ.2.trans hwr⟩
    refine halfPlanePt_mem_standardHalfDisc ?_ (h2.trans (by norm_num))
    have h3 : Real.smoothTransition u * (β τ * τ) ≤ 1 :=
      mul_le_one₀ (hs1 u) (mul_nonneg (hβ01 τ).1 hτ.1)
        (mul_le_one₀ (hβ01 τ).2 hτ.1 (hτ.2.trans hw1))
    simp only [hB]
    linarith [(abs_le.1 h1).2]
  -- smoothness
  have hsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Γ p.1 k p.2)
      (univ ×ˢ Icc 0 1) := by
    intro k
    by_cases hk : k = k₀
    swap
    · exact ((hγ.contMDiffOn k).comp hfst fun p hp => hp.2).congr
        fun p _ => hout p.1 k p.2 fun h => absurd h hk
    subst hk
    intro p hp
    have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => fromEnd e₀ p.2 :=
      (contDiff_fromEnd e₀).comp contDiff_snd
    by_cases hpv : fromEnd e₀ p.2 ≤ v
    · have hnhds : ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) ∩ {p | fromEnd e₀ p.2 < w} ∈
          𝓝[univ ×ˢ Icc 0 1] p := inter_mem_nhdsWithin _
        ((isOpen_lt hφ.continuous continuous_const).mem_nhds (show fromEnd e₀ p.2 < w by linarith))
      refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_ hnhds
      have hBs : ContDiff ℝ ∞ fun p : ℝ × ℝ => B p.1 (fromEnd e₀ p.2) :=
        (hX.comp hφ).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
          ((hβ.comp hφ).mul hφ))
      have hΓeq : ∀ x ∈ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) ∩ {p | fromEnd e₀ p.2 < w},
          Γ x.1 k x.2 =
            (ψ ∘ fun x => HalfPlaneBand.pt (B x.1 (fromEnd e₀ x.2)) (Y (fromEnd e₀ x.2))) x := by
        intro x hx
        have h1 := hΓin x.1 (fromEnd e₀ x.2) ⟨(fromEnd_mem_Icc e₀ hx.1.2).1, hx.2.le⟩
        rw [fromEnd_fromEnd] at h1
        rw [h1, halfPlanePt_eq_pt]
        rfl
      refine ((hψ.1.comp_contMDiffOn (HalfPlaneBand.contMDiffOn_pt hBs.contDiffOn
        (hY.comp hφ).contDiffOn fun x hx =>
          (hBnn x.1 _ ⟨(fromEnd_mem_Icc e₀ hx.1.2).1, hx.2.le⟩).1)).congr hΓeq)
        p ⟨hp, show fromEnd e₀ p.2 < w by linarith⟩
    · have hnhds : ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) ∩ {p | v < fromEnd e₀ p.2} ∈
          𝓝[univ ×ˢ Icc 0 1] p := inter_mem_nhdsWithin _
        ((isOpen_lt continuous_const hφ.continuous).mem_nhds
            (show v < fromEnd e₀ p.2 from not_le.1 hpv))
      refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_ hnhds
      exact (((hγ.contMDiffOn k).comp hfst fun p hp => hp.2).mono inter_subset_left).congr
        (fun p hp' => hout p.1 k p.2 fun _ => hp'.2.le) p ⟨hp, not_le.1 hpv⟩
  have hwv : v ≤ w := hvw.le
  have hend0 : ∀ u, Γ u k₀ (fromEnd e₀ 0) = γ k₀ (fromEnd e₀ 0) := fun u => by
    rw [hΓin u 0 ⟨le_rfl, hw.le⟩, hq]
    simp [hB, hX0, hY0]
  -- the moved arcs and the rest
  have hrest : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ¬ (k = k₀ ∧ fromEnd e₀ t ∈ Icc 0 w) → γ k t ∈ W := by
    intro k t ht hc
    by_cases hk : k = k₀
    · subst hk
      refine Or.inr (Or.inr ⟨fromEnd e₀ t, ⟨?_, (fromEnd_mem_Icc e₀ ht).2⟩, ?_⟩)
      · exact (not_le.1 fun h => hc ⟨rfl, (fromEnd_mem_Icc e₀ ht).1, h⟩).le
      · simp only [fromEnd_fromEnd]
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨⟨k, hk⟩, t, ht, rfl⟩))
  have hsmu : ∀ u k, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Γ u k) (Icc 0 1) := fun u k =>
    (hsm k).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨mem_univ u, ht⟩
  have harc : ∀ u, IsArcFamily (𝓡∂ 2) C (Γ u) := by
    intro u
    refine ⟨hsmu u, fun k t ht => ?_, fun k t ht => ?_, fun k k' t ht t' ht' he => ?_,
      fun k t ht => ?_⟩
    · by_cases hc : k = k₀ ∧ fromEnd e₀ t ≤ w
      · obtain ⟨rfl, hc⟩ := hc
        have hτ : fromEnd e₀ t ∈ Icc (0 : ℝ) w := ⟨(fromEnd_mem_Icc e₀ ht).1, hc⟩
        have hBs : ContDiff ℝ ∞ (B u) := hX.add (contDiff_const.mul (hβ.mul contDiff_id))
        have h1 := (mfderivWithin_fromEnd_ne_zero_iff hψ hw hw1
          (fun τ hτ => (hsmu u k _ (hfm τ ⟨hτ.1, hτ.2.trans hw1⟩)).mdifferentiableWithinAt
            (by simp)) hBs hY (fun τ hτ => ⟨(hBnn u τ hτ).1, hΓin u τ hτ⟩) hτ).2
          (Or.inr (hYd _ hτ))
        rwa [fromEnd_fromEnd] at h1
      · have hev : Γ u k =ᶠ[𝓝[Icc 0 1] t] γ k := by
          by_cases hk : k = k₀
          · filter_upwards [mem_nhdsWithin_of_mem_nhds
              ((isOpen_lt continuous_const (contDiff_fromEnd e₀).continuous).mem_nhds
                (show v < fromEnd e₀ t from hvw.trans (not_le.1 fun h => hc ⟨hk, h⟩)))] with x hx
            exact hout u k x fun _ => le_of_lt hx
          · exact Filter.Eventually.of_forall fun x => hout u k x fun h => absurd h hk
        rw [hev.mfderivWithin_eq_of_mem ht]
        exact hγ.mfderivWithin_ne_zero k t ht
    · by_cases hc : k = k₀ ∧ fromEnd e₀ t ∈ Icc 0 w
      · obtain ⟨rfl, hc⟩ := hc
        have h1 := hΓin u _ hc
        rw [fromEnd_fromEnd] at h1
        rw [h1, hψ.2.2.2, halfPlanePt_val_zero, max_eq_left (hBnn u _ hc).1]
        constructor
        · intro h0
          rcases hc.1.eq_or_lt with h | h
          · have h2 := congrArg (fromEnd e₀) h
            rw [fromEnd_fromEnd] at h2
            rw [← h2]
            cases e₀ <;> simp
          · exact absurd h0 ((hBnn u _ hc).2 h).ne'
        · intro h0
          have h2 : fromEnd e₀ t = 0 := by
            rcases h0 with rfl | rfl <;> cases e₀ <;> simp at hc ⊢ <;> linarith
          simp [hB, h2, hX0]
      · rw [hout u k t fun hk => le_of_lt (hvw.trans (not_le.1 fun h =>
          hc ⟨hk, (fromEnd_mem_Icc e₀ ht).1, h⟩))]
        exact hγ.mem_boundary_iff k t ht
    · -- simple and disjoint
      have key : ∀ k k' t t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → Γ u k t = Γ u k' t' →
          (k = k₀ ∧ fromEnd e₀ t ∈ Icc 0 w) → ¬ (k' = k₀ ∧ fromEnd e₀ t' ∈ Icc 0 w) →
          k = k' ∧ t = t' := by
        rintro k k' t t' ht ht' he ⟨rfl, hτ⟩ hc'
        rw [hout u k' t' fun hk => le_of_lt (hvw.trans (not_le.1 fun h =>
          hc' ⟨hk, (fromEnd_mem_Icc e₀ ht').1, h⟩))] at he
        rcases le_or_gt (fromEnd e₀ t) v with hτv | hτv
        · refine absurd (hrest k' t' ht' hc') ?_
          have h1 := hΓin u _ hτ
          rw [fromEnd_fromEnd] at h1
          rw [← he, h1]
          exact hmove u _ ⟨hτ.1, hτv⟩
        · rw [hout u k t fun _ => hτv.le] at he
          exact hγ.eq_imp k k' t ht t' ht' he
      by_cases hc : k = k₀ ∧ fromEnd e₀ t ∈ Icc 0 w <;>
        by_cases hc' : k' = k₀ ∧ fromEnd e₀ t' ∈ Icc 0 w
      · obtain ⟨rfl, hτ⟩ := hc
        obtain ⟨rfl, hτ'⟩ := hc'
        have h1 := hΓin u _ hτ
        have h2 := hΓin u _ hτ'
        rw [fromEnd_fromEnd] at h1 h2
        rw [h1, h2] at he
        have h3 := congrArg (fun z : EuclideanHalfSpace 2 => z.val 1)
          (hψ.2.2.1 (hdisc u _ hτ) (hdisc u _ hτ') he)
        simp only [halfPlanePt_val_one] at h3
        have h4 := congrArg (fromEnd e₀) (hYi hτ hτ' h3)
        rw [fromEnd_fromEnd, fromEnd_fromEnd] at h4
        exact ⟨rfl, h4⟩
      · exact key k k' t t' ht ht' he hc hc'
      · obtain ⟨h1, h2⟩ := key k' k t' t ht' ht he.symm hc' hc
        exact ⟨h1.symm, h2.symm⟩
      · rw [hout u k t fun hk => le_of_lt (hvw.trans (not_le.1 fun h =>
            hc ⟨hk, (fromEnd_mem_Icc e₀ ht).1, h⟩)),
          hout u k' t' fun hk => le_of_lt (hvw.trans (not_le.1 fun h =>
            hc' ⟨hk, (fromEnd_mem_Icc e₀ ht').1, h⟩))] at he
        exact hγ.eq_imp k k' t ht t' ht' he
    · by_cases hc : k = k₀ ∧ fromEnd e₀ t ≤ v
      · obtain ⟨rfl, hc⟩ := hc
        have hτ : fromEnd e₀ t ∈ Icc (0 : ℝ) v := ⟨(fromEnd_mem_Icc e₀ ht).1, hc⟩
        have h1 := hΓin u _ ⟨hτ.1, hτ.2.trans hwv⟩
        rw [fromEnd_fromEnd] at h1
        rw [h1]
        exact fun h => hmove u _ hτ (Or.inl h)
      · rw [hout u k t fun hk => (not_le.1 fun h => hc ⟨hk, h⟩).le]
        exact hγ.notMem k t ht
  refine ⟨Γ, hΓ0, hsm, fun u _ => harc u, fun u k => ?_, ?_, ?_⟩
  · have hboth : ∀ e, Γ u k (fromEnd e 0) = γ k (fromEnd e 0) := by
      intro e
      by_cases hk : k = k₀ ∧ e = e₀
      · obtain ⟨rfl, rfl⟩ := hk
        exact hend0 u
      · refine hout u k _ fun h => ?_
        have he : e ≠ e₀ := fun h' => hk ⟨h, h'⟩
        cases e <;> cases e₀ <;> simp at he ⊢ <;> linarith
    exact ⟨by simpa using hboth false, by simpa using hboth true⟩
  · refine ⟨ψ, w, B 1, Y, hψ, hw, hX.add (contDiff_const.mul (hβ.mul contDiff_id)), hY,
      by simp [hB, hX0], ?_, fun τ hτ => ⟨(hBnn 1 τ hτ).1, hΓin 1 τ hτ⟩⟩
    have hev : B 1 =ᶠ[𝓝 (0 : ℝ)] fun τ => X τ + τ := by
      filter_upwards [Iic_mem_nhds (show (0 : ℝ) < v / 2 by positivity)] with τ hτ
      simp [hB, hβ1 τ hτ, Real.smoothTransition.one]
    have hd : HasDerivAt (fun τ => X τ + τ) (deriv X 0 + 1) 0 :=
      (hX.differentiable (by simp) 0).hasDerivAt.add (hasDerivAt_id 0)
    rw [hev.deriv_eq, hd.deriv, hX']
    norm_num
  · rintro ⟨k', e'⟩ hne τ hτ
    refine hout 1 k' _ fun h => ?_
    have he : e' ≠ e₀ := fun h' => hne (Prod.ext h h')
    cases e' <;> cases e₀ <;> simp at he ⊢ <;> linarith [hτ.2, hτ.1, hw3]

/-- **All ends are made transverse.**  Vertical bands over disjoint arcs are isotopic to vertical
bands with the same heights over arcs with transverse ends and the same end points, each
homotopic with fixed ends to the old one. -/
theorem IsArcFamily.exists_mk_eq_transverse [T2Space S] {n : ℕ}
    (hchart : ∀ p ∈ (𝓡∂ 2).boundary S,
      ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧ ψ (halfPlanePt 0 0) = p)
    {cb : Fin n → ℝ × ℝ → S × ℝ} {C : Set S} (hC : IsClosed C) (hcb : ∀ p ∈ bandSet cb, p.1 ∈ C)
    {γ : Fin m → ℝ → S} (hγ : IsArcFamily (𝓡∂ 2) C γ) {η : Fin m → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hη : ∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cb fun k => verticalBand (γ k) (η k) ρ) :
    ∃ (γ' : Fin m → ℝ → S)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cb fun k => verticalBand (γ' k) (η k) ρ),
      IsArcFamily (𝓡∂ 2) C γ' ∧ (∀ q, IsTransverseEnd o γ' q) ∧
      (∀ k, γ' k 0 = γ k 0 ∧ γ' k 1 = γ k 1) ∧ (∀ k, HomotopicRelEnds (γ k) (γ' k)) ∧
      ∀ {L : Type} (σ : Fin m → Bool → L),
        Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h σ) =
          Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h' σ) := by
  classical
  suffices key : ∀ s : Finset (Fin m × Bool), ∃ (γ' : Fin m → ℝ → S)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cb fun k => verticalBand (γ' k) (η k) ρ),
      IsArcFamily (𝓡∂ 2) C γ' ∧ (∀ q ∈ s, IsTransverseEnd o γ' q) ∧
      (∀ k, γ' k 0 = γ k 0 ∧ γ' k 1 = γ k 1) ∧ (∀ k, HomotopicRelEnds (γ k) (γ' k)) ∧
      ∀ {L : Type} (σ : Fin m → Bool → L),
        Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h σ) =
          Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h' σ) by
    obtain ⟨γ', h', h1, h2, h3⟩ := key Finset.univ
    exact ⟨γ', h', h1, fun q => h2 q (Finset.mem_univ q), h3⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨γ, h, hγ, fun q hq => absurd hq (Finset.notMem_empty q), fun _ => ⟨rfl, rfl⟩,
      fun k => HomotopicRelEnds.refl (hγ.contMDiffOn k).continuousOn, fun _ => rfl⟩
  | @insert q s hqs ih =>
    obtain ⟨γ', h', hγ', htr, hends, hhom, hq⟩ := ih
    have hmem : γ' q.1 (fromEnd q.2 0) ∈ (𝓡∂ 2).boundary S :=
      (hγ'.mem_boundary_iff q.1 _ (fromEnd_mem_Icc q.2 ⟨le_rfl, zero_le_one⟩)).2
        (by cases q.2 <;> simp)
    obtain ⟨ψ, hψ, hp⟩ := hchart _ hmem
    obtain ⟨Γ, h0, hsm, harc, hend, htq, hoth⟩ :=
      hγ'.exists_family_transverse_end hC hψ q hp.symm
    obtain ⟨h'', hiso, hhom'⟩ := exists_isotopicB_of_arcFamily hcb hρ hη h' h0 hsm harc hend
    refine ⟨Γ 1, h'', harc 1 ⟨zero_le_one, le_rfl⟩, fun q' hq' => ?_,
      fun k => ⟨(hend 1 k).1.trans (hends k).1, (hend 1 k).2.trans (hends k).2⟩,
      fun k => (hhom k).trans (hhom' k), fun σ => (hq σ).trans (Quot.sound (hiso σ))⟩
    by_cases hqq : q' = q
    · exact hqq ▸ htq
    · exact (htr q' ((Finset.mem_insert.1 hq').resolve_left hqq)).congr (by norm_num)
        (hoth q' hqq)

end Skein.MullerSmoothing
