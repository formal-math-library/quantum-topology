/-
Isotopies of plane tangles are carried out by diffeomorphisms.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Ambient
import Canon.Lemmas.PlaneTangle.Movie

/-!
# Isotopies of plane tangles are carried out by diffeomorphisms

A diffeomorphism of the plane takes a framed tangle to any isotopic one.  The sides to which the
normal vectors point are carried along.

## Main result

* `PlaneTangle.exists_diffeo`: the diffeomorphism.
-/

open Set Filter Topology HigherBord FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PlaneTangle

variable {a b : List Bool}

/-- The plane of framed tangles. -/
abbrev Plane := EuclideanSpace ℝ (Fin (0 + 2))

/-- A family of diffeomorphisms that starts with the identity and carries a framed tangle along does
not turn its normal vectors around. -/
theorem exists_adjoint_eq_smul {M : FramedCurves 0 a b} {T : Set (Plane × ℝ)}
    {f : Plane × ℝ → Fin (0 + 1) → Plane} (hT : IsFamily a b T f) (hM : Has T f 0 M)
    {Θ Ξ : ℝ → Plane → Plane} (hΘ : ContDiff ℝ ∞ fun p : ℝ × Plane => Θ p.1 p.2)
    (hΞ : ContDiff ℝ ∞ fun p : ℝ × Plane => Ξ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hΞΘ : ∀ u x, Ξ u (Θ u x) = x) (hΘΞ : ∀ u x, Θ u (Ξ u x) = x)
    (hΘT : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, (Θ u x, u) ∈ T ↔ (x, 0) ∈ T) {x : Plane} (hx : x ∈ M.carrier) :
    ∃ r : ℝ, 0 < r ∧ ∀ v, ⟪f (Θ 1 x, 1) 0, fderiv ℝ (Θ 1) x v⟫ = r * ⟪M.frameAt x 0, v⟫ := by
  let s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  let Ψ : Plane × ℝ → Plane := fun y => Θ (s y.2) y.1
  have hΨ : ContDiff ℝ ∞ Ψ := hΘ.comp ((hs.comp contDiff_snd).prodMk contDiff_fst)
  have hΨT : ∀ y, (Ψ y, s y.2) ∈ T ↔ y.1 ∈ M.carrier := fun y =>
    (hΘT _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _).trans (hM.1 _)
  have hd : ∀ (u : ℝ) (x v : Plane),
      fderiv ℝ Ψ (x, u) (v, 0) = fderiv ℝ (Θ (s u)) x v := fun u x v => by
    have h1 := (hΨ.differentiable (by simp) (x, u)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x u)
    exact (congrArg (fun L => L v) h1.fderiv).symm
  have hsurj : ∀ (u : ℝ) (x v : Plane), ∃ w, fderiv ℝ (Θ (s u)) x w = v := fun u x v => by
    have h1 : Differentiable ℝ (Θ (s u)) :=
      (hΘ.comp (contDiff_prodMk_right (s u))).differentiable (by simp)
    have h2 : Differentiable ℝ (Ξ (s u)) :=
      (hΞ.comp (contDiff_prodMk_right (s u))).differentiable (by simp)
    have h3 := (h1 (Ξ (s u) (Θ (s u) x))).hasFDerivAt.comp _ (h2 (Θ (s u) x)).hasFDerivAt
    have h4 := h3.unique ((hasFDerivAt_id _).congr_of_eventuallyEq (.of_forall (hΘΞ (s u))))
    refine ⟨fderiv ℝ (Ξ (s u)) (Θ (s u) x) v, ?_⟩
    have h5 := DFunLike.congr_fun h4 v
    rwa [hΞΘ] at h5
  -- the normal vectors, carried back to the tangle at time `0`
  have hfr : ∀ u, IsFramedAt {z : Plane × ℝ | (Ψ z, s z.2) ∈ T}
      (fun z j => ContinuousLinearMap.adjoint ((fderiv ℝ Ψ z).comp
        (ContinuousLinearMap.inl ℝ Plane ℝ)) (f (Ψ z, s z.2) j)) (x, u) := fun u =>
    (hT.framed (Ψ (x, u), s u) ((hΨT _).2 hx)).preimage hΨ hs fun w => by
      obtain ⟨w', hw'⟩ := hsurj u x w
      exact ⟨w', 0, fun c F _ => by rw [Prod.mk_zero_zero, map_zero], by rw [hd, hw', add_zero]⟩
  let m : ℝ → Plane := fun u => ContinuousLinearMap.adjoint
    ((fderiv ℝ Ψ (x, u)).comp (ContinuousLinearMap.inl ℝ Plane ℝ)) (f (Ψ (x, u), s u) 0)
  have hmv : ∀ u v, ⟪m u, v⟫ = ⟪f (Ψ (x, u), s u) 0, fderiv ℝ (Θ (s u)) x v⟫ := fun u v => by
    rw [← hd]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have hm : Continuous m := continuous_iff_continuousAt.2 fun u =>
    (continuousWithinAt_pi.1 (hfr u).continuousWithinAt 0).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(continuous_const.prodMk continuous_id).continuousAt, .of_forall fun t => (hΨT _).2 hx⟩)
  have hrange : range (M.frameAt x) = {M.frameAt x 0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_range_self 0))
    rintro _ ⟨j, rfl⟩
    rw [show j = 0 from Fin.ext (by simp)]
    rfl
  have hspan : ∀ u, ∃ r : ℝ, r • M.frameAt x 0 = m u := fun u => by
    have h1 : m u ∈ (tangentSpace M.carrier x)ᗮ := fun e he => by
      rw [real_inner_comm]
      refine (hfr u).inner_eq_zero 0 ((hfr u).mem_tangentSpace_iff.1 ?_)
      have h2 : {x | (x, u) ∈ {z : Plane × ℝ | (Ψ z, s z.2) ∈ T}} = M.carrier :=
        ext fun x => hΨT (x, u)
      rwa [h2]
    rw [← M.framing.span_frame ⟨x, hx⟩, ← M.frameAt_eq hx, hrange] at h1
    exact Submodule.mem_span_singleton.1 h1
  have hne : M.frameAt x 0 ≠ 0 := by
    rw [M.frameAt_eq hx]
    exact (M.framing.linearIndependent_frame ⟨x, hx⟩).ne_zero 0
  have hpos : ∀ u, 0 < ⟪m u, M.frameAt x 0⟫ := by
    have h1 : ∀ u, ⟪m u, M.frameAt x 0⟫ ≠ 0 := fun u hu => by
      obtain ⟨r, hr⟩ := hspan u
      rw [← hr, real_inner_smul_left, mul_eq_zero] at hu
      refine (hfr u).linearIndependent.ne_zero 0 ?_
      change m u = 0
      rw [← hr, hu.resolve_right (inner_self_ne_zero.2 hne), zero_smul]
    have h2 : 0 < ⟪m 0, M.frameAt x 0⟫ := by
      have h3 : s 0 = 0 := Real.smoothTransition.zero
      have h4 : fderiv ℝ (Θ 0) x = .id ℝ Plane := by
        rw [show Θ 0 = id from funext h0]
        exact fderiv_id
      have h5 : Ψ (x, 0) = x := by
        change Θ (s 0) x = x
        rw [h3, h0]
      rw [hmv, h3, h4, h5, hM.2 x hx, ← M.frameAt_eq hx]
      exact real_inner_self_pos.2 hne
    intro u
    by_contra hu
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
      (hm.inner continuous_const : Continuous fun u => ⟪m u, M.frameAt x 0⟫) ⟨u, not_lt.1 hu⟩
      ⟨0, h2.le⟩
    exact h1 t ht
  obtain ⟨r, hr⟩ := hspan 1
  have h1 : s 1 = 1 := Real.smoothTransition.one
  refine ⟨r, ?_, fun v => ?_⟩
  · have h2 := hpos 1
    rw [← hr, real_inner_smul_left] at h2
    exact pos_of_mul_pos_left h2 real_inner_self_nonneg
  · have h2 := hmv 1 v
    rw [h1, ← hr, real_inner_smul_left] at h2
    rw [h2]
    change _ = ⟪f (Θ (s 1) x, 1) 0, _⟫
    rw [h1]

/-- **Isotopic framed tangles are carried onto each other by a diffeomorphism** which respects the
sides to which the normal vectors point.  It keeps the heights far up and moves no point far to the
left or right. -/
theorem exists_diffeo {M N : FramedCurves 0 a b} (h : M.IsIsotopic N) :
    ∃ θ : ℂ ≃ₜ ℂ, Differentiable ℝ θ ∧ θ '' pic M = pic N ∧
      (∀ z : ℂ, 2 < z.im → (θ z).im = z.im) ∧ (∀ z : ℂ, 2 < |z.re| → θ z = z) ∧
      ∀ z ∈ pic M, ∃ r : ℝ, 0 < r ∧ ∀ v, ⟪nor N (θ z), fderiv ℝ θ z v⟫ = r * ⟪nor M z, v⟫ := by
  obtain ⟨T, f, hT, hM, hN⟩ := h.exists_isFamily
  obtain ⟨Θ, Ξ, hΘ, hΞ, h0, hΞΘ, hΘΞ, hΘT, hhigh, hside⟩ := hT.exists_ambient
  have hpoint : Continuous point := flat.continuous.comp (continuous_id.add continuous_const)
  let θ : ℂ ≃ₜ ℂ :=
    { toFun := fun z => spot (Θ 1 (point z))
      invFun := fun z => spot (Ξ 1 (point z))
      left_inv := fun z => by
        beta_reduce
        rw [point_spot, hΞΘ, spot_point]
      right_inv := fun z => by
        beta_reduce
        rw [point_spot, hΘΞ, spot_point]
      continuous_toFun := contDiff_spot.continuous.comp
        ((hΘ.comp (contDiff_prodMk_right 1)).continuous.comp hpoint)
      continuous_invFun := contDiff_spot.continuous.comp
        ((hΞ.comp (contDiff_prodMk_right 1)).continuous.comp hpoint) }
  have hθ : ∀ z, θ z = spot (Θ 1 (point z)) := fun _ => rfl
  have hmem : ∀ z, θ z ∈ pic N ↔ z ∈ pic M := fun z => by
    change point (θ z) ∈ N.carrier ↔ point z ∈ M.carrier
    rw [hθ, point_spot, ← hN.1, ← hM.1]
    exact hΘT 1 ⟨zero_le_one, le_rfl⟩ _
  have hd : ∀ z, HasFDerivAt θ ((flat.symm : Plane →L[ℝ] ℂ).comp
      ((fderiv ℝ (Θ 1) (point z)).comp (flat : ℂ →L[ℝ] Plane))) z := fun z => by
    have h1 : HasFDerivAt point (flat : ℂ →L[ℝ] Plane) z :=
      (flat : ℂ →L[ℝ] Plane).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const _)
    have h2 := ((hΘ.comp (contDiff_prodMk_right 1)).differentiable (by simp) (point z)).hasFDerivAt
    exact ((flat.symm : Plane →L[ℝ] ℂ).hasFDerivAt.comp z (h2.comp z h1)).sub_const _
  refine ⟨θ, fun z => (hd z).differentiableAt, ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · ext z
    obtain ⟨z, rfl⟩ := θ.surjective z
    rw [θ.injective.mem_set_image, hmem]
  · rw [hθ, spot_im, hhigh, point_height]
    rw [point_height]
    exact fun h => hz.not_ge h.2
  · rw [hθ, hside 1 _ (Fin.last 0), spot_point]
    change ¬(point z) row ∈ _
    rw [point_row]
    intro h
    rcases lt_abs.1 hz with h' | h'
    · linarith [h.2]
    · linarith [h.1]
  · obtain ⟨r, hr, h1⟩ := exists_adjoint_eq_smul hT hM hΘ hΞ h0 hΞΘ hΘΞ hΘT hz
    refine ⟨r, hr, fun v => ?_⟩
    have h2 : point (θ z) ∈ N.carrier := (hmem z).2 hz
    have h3 : nor N (θ z) = flat.symm (f (Θ 1 (point z), 1) 0) := by
      rw [nor, N.frameAt_eq h2, ← hN.2 _ h2, hθ, point_spot]
    rw [h3, (hd z).fderiv]
    refine (flat.symm.inner_map_map _ _).trans ((h1 _).trans ?_)
    rw [nor, ← flat.inner_map_map, flat.apply_symm_apply]
    rfl

end PlaneTangle
