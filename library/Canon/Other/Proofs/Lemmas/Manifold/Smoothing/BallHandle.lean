import Canon.Other.Proofs.Lemmas.Knot.Alexander.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Handle
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.GermExtension

/-!
# Straightening three-handles

An open embedding of space in itself which is a local diffeomorphism outside a ball can be changed
inside the ball to one which is a local diffeomorphism everywhere: by Alexander's theorem the
image of the sphere is round up to a diffeomorphism of space, and a germ of a diffeomorphism
along the round sphere that keeps it extends to a diffeomorphism of space.

## Main results

* `Canon.Smoothing.handleStraightens_three`
-/

noncomputable section

open Set Filter Function Metric Module Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An open embedding of space which keeps the round sphere and is a local diffeomorphism on an
open set about its outside agrees there with an open embedding of the same range which is a local
diffeomorphism everywhere. -/
private theorem exists_regular_of_keeps_sphere {g : E3 → E3} (hg : IsOpenEmbedding g)
    (hS : g '' sphere 0 1 = sphere 0 1) {V : Set E3} (hV : IsOpen V)
    (hout : ∀ x, 1 ≤ ‖x‖ → x ∈ V) (hreg : V ⊆ regularSet g) :
    ∃ g' : E3 → E3, IsOpenEmbedding g' ∧ range g' = range g ∧
      EqOn g' g (closedBall 0 1)ᶜ ∧ ∀ x, x ∈ regularSet g' := by
  obtain ⟨G, hG⟩ := exists_diffeomorph_eventuallyEq_nhdsSet_sphere hV
    (fun y hy => hout y (mem_sphere_zero_iff_norm.1 hy).ge) hreg hg.injective.injOn hS
    (.of_forall fun y hy => mem_ball_zero_iff.1 ((image_ball_eq_of_image_sphere_eq hg hS).subset
      (mem_image_of_mem g (mem_ball_zero_iff.2 hy))))
  have hGS : G '' sphere 0 1 = sphere 0 1 :=
    (image_congr fun y hy => hG.self_of_nhdsSet y hy).trans hS
  have hGB := image_ball_eq_of_image_sphere_eq G.toHomeomorph.isOpenEmbedding hGS
  have hgB := image_ball_eq_of_image_sphere_eq hg hS
  set g' : E3 → E3 := fun x => if ‖x‖ < 1 then G x else g x with hg'
  have hge : ∀ x, 1 ≤ ‖x‖ → g' x = g x := fun x hx => if_neg (not_lt.2 hx)
  have hlt : ∀ x, ‖x‖ < 1 → g' x = G x := fun x hx => if_pos hx
  have hgood : ∀ x, x ∈ regularSet g' := fun x => by
    rcases lt_trichotomy ‖x‖ 1 with hx | hx | hx
    · exact IsLocalDiffeomorphAt.congr_of_eventuallyEq (G.isLocalDiffeomorph x)
        (eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hx) hlt)
    · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (hreg (hout x hx.ge)) ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hG x (mem_sphere_zero_iff_norm.2 hx)]
        with y hy
      rcases lt_or_ge ‖y‖ 1 with h | h
      · rw [hlt y h, hy]
      · exact hge y h
    · exact IsLocalDiffeomorphAt.congr_of_eventuallyEq (hreg (hout x hx.le))
        (eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
          fun y hy => hge y (le_of_lt hy))
  have hinside : ∀ x, g' x ∈ ball (0 : E3) 1 ↔ ‖x‖ < 1 := fun x => by
    constructor
    · intro h
      by_contra hx
      rw [hge x (not_lt.1 hx), ← hgB, hg.injective.mem_set_image, mem_ball_zero_iff] at h
      exact hx h
    · intro hx
      rw [hlt x hx, ← hGB]
      exact mem_image_of_mem _ (mem_ball_zero_iff.2 hx)
  have hinj : Injective g' := fun a b h => by
    by_cases ha : ‖a‖ < 1
    · have hb := (hinside b).1 (h ▸ (hinside a).2 ha)
      rw [hlt a ha, hlt b hb] at h
      exact G.injective h
    · have hb : ¬‖b‖ < 1 := fun hb => ha ((hinside a).1 (h ▸ (hinside b).2 hb))
      rw [hge a (not_lt.1 ha), hge b (not_lt.1 hb)] at h
      exact hg.injective h
  have hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g' := hgood
  refine ⟨g', .of_continuous_injective_isOpenMap hld.contMDiff.continuous hinj hld.isOpenMap,
    ?_, fun x hx => hge x (by simpa using le_of_lt (show 1 < ‖x‖ by simpa using hx)), hgood⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : ‖x‖ < 1
    · exact image_subset_range g _ (hgB.symm ▸ (hinside x).2 hx)
    · exact ⟨x, (hge x (not_lt.1 hx)).symm⟩
  · rintro ⟨x, rfl⟩
    by_cases hx : ‖x‖ < 1
    · obtain ⟨z, hz, hzx⟩ :=
        hGB.symm.subset (hgB.subset (mem_image_of_mem g (mem_ball_zero_iff.2 hx)))
      exact ⟨z, (hlt z (mem_ball_zero_iff.1 hz)).trans hzx⟩
    · exact ⟨x, hge x (not_lt.1 hx)⟩

/-- Every three-handle can be straightened. -/
theorem handleStraightens_three : HandleStraightens 3 := by
  intro h hh hreg
  let D : E3 ≃ₘ[ℝ] E3 :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)).toDiffeomorph
  have hD : ∀ x, D x = (2 : ℝ) • x := fun _ => rfl
  set V := D ⁻¹' regularSet h
  have hVo : IsOpen V := (isOpen_regularSet h).preimage D.continuous
  have hout : ∀ x, 1 ≤ ‖x‖ → x ∈ V := fun x hx => hreg <| by
    by_contra hcon
    simp only [handleEnd, mem_ofPred_eq, not_exists, not_and, not_le] at hcon
    have hb : ∀ i : Fin 3, (D x i) ^ 2 < 1 := fun i =>
      (sq_lt_one_iff_abs_lt_one _).2 (hcon i i.isLt)
    have hs : ‖D x‖ ^ 2 < 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith [hb 0, hb 1, hb 2]
    rw [hD, norm_smul, Real.norm_two, mul_pow] at hs
    nlinarith
  set f := h ∘ D
  have hfo : IsOpenEmbedding f := hh.comp D.toHomeomorph.isOpenEmbedding
  have hfV : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x hx =>
    (D.isLocalDiffeomorph x).comp (g := h) (hg := hx)
  have hKV : ∀ x ∈ sphere (0 : E3) 1, x ∈ V := fun x hx =>
    hout x (mem_sphere_zero_iff_norm.1 hx).ge
  obtain ⟨Ψ, hΨ⟩ := Alexander.exists_isotopy_image_sphere (f := f)
    (fun x hx => contMDiffAt_iff_contDiffAt.1 (hfV x (hKV x hx)).contMDiffAt)
    hfo.injective.injOn fun x hx v _ hv => by
      have hb := ((hfV x (hKV x hx)).mfderivToContinuousLinearEquiv (by simp)).injective
      rw [← mfderiv_eq_fderiv] at hv
      exact hb (hv.trans (map_zero _).symm)
  let P : E3 ≃ₘ[ℝ] E3 := ⟨⟨Ψ.toFun 1, Ψ.invFun 1, Ψ.left_inv 1, Ψ.right_inv 1⟩,
    (Ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    (Ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩
  set g := P.symm ∘ f
  have hgo : IsOpenEmbedding g := P.symm.toHomeomorph.isOpenEmbedding.comp hfo
  have hgS : g '' sphere 0 1 = sphere 0 1 := by
    rw [image_comp, ← hΨ]
    exact P.toHomeomorph.symm_image_image _
  obtain ⟨g', hg'o, hrange, hEq, hgood⟩ := exists_regular_of_keeps_sphere hgo hgS hVo hout
    fun x hx => (hfV x hx).comp (g := P.symm) (hg := P.symm.isLocalDiffeomorph _)
  refine ⟨P ∘ g' ∘ D.symm, P.toHomeomorph.isOpenEmbedding.comp
    (hg'o.comp D.symm.toHomeomorph.isOpenEmbedding), ?_, ⟨D '' closedBall 0 1,
      (isCompact_closedBall _ _).image D.continuous, fun x hx => ?_⟩, fun x _ => ?_⟩
  · have hDr : range (g' ∘ D.symm) = range g' := D.symm.surjective.range_comp g'
    rw [range_comp, hDr, hrange, range_comp, ← image_comp,
      show range f = range h from D.surjective.range_comp h]
    exact (image_congr fun y _ => P.apply_symm_apply y).trans (image_id' _)
  · have hx' : D.symm x ∉ closedBall (0 : E3) 1 := fun h' =>
      hx ⟨_, h', D.apply_symm_apply x⟩
    show P (g' (D.symm x)) = h x
    rw [hEq hx']
    show P (P.symm (h (D (D.symm x)))) = h x
    rw [P.apply_symm_apply, D.apply_symm_apply]
  · exact ((D.symm.isLocalDiffeomorph x).comp (g := g') (hg := hgood _)).comp (g := P)
      (hg := P.isLocalDiffeomorph _)

end Canon.Smoothing

end
