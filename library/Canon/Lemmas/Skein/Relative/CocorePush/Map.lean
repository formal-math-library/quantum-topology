/-
The push of a thickened surface away from a vertical segment over a disc.
-/
import Canon.Lemmas.Skein.Relative.CocorePush.Radial
import Canon.Lemmas.Skein.Relative.Dent
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.WideStrip

/-!
# Pushing a thickened surface away from a cocore

Let `D` be an embedding of the plane in a surface `F` and `w` a point of the open unit disc.  The
*cocore* over `w` is the vertical segment `{D w} × [3/4, 1]` of the thickened surface
`F × [0, 1]`: a cocore of the handle `D (closed disc) × [3/4, 1]`.

`Skein.CocorePush.pushMap D w τ`, for `0 ≤ τ < 1`, is the map of `F × [0, 1]` which at every
height `t` pushes the surface away from `D w`, by the radial push `pushPlane w (τ χ(t))` of the
plane read through `D`, where `χ` vanishes for `t ≤ 5/8` and is `1` for `t ≥ 3/4`.  It preserves
the heights, it is the identity at the heights up to `5/8` and outside the image of the disc of
radius `4`, and it is a diffeomorphism with inverse `Skein.CocorePush.pullMap D w τ`.

## Main results

* `Skein.CocorePush.pushMap_mem_outer`: the push keeps the complement of the open disc times
  `[0, 1]` in itself.
* `Skein.CocorePush.pushMap_mem_outer_of_notMem_tube`: a point of the dented thickened surface
  outside the tube `D (closedBall w (2 (1 - τ))) × [3/4, 1]` around the cocore is pushed into
  the complement of the open disc times `[0, 1]`.
* `Skein.CocorePush.pushMap_mem_diff_cocore`: the push keeps the complement of the cocore in
  the dented thickened surface in itself.
* `Skein.CocorePush.contMDiff_pushMap_comp`, `contMDiff_pullMap_comp`: the pushes and their
  inverses are smooth in the parameters and the point together.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace Dent

variable {F : Type*}

/-- The cocore over the point `D w` of the disc: the vertical segment `{D w} × [3/4, 1]` of the
thickened surface `F × [0, 1]`. -/
def cocore (D : EuclideanSpace ℝ (Fin 2) → F) (w : EuclideanSpace ℝ (Fin 2)) :
    Set (F × unitInterval) :=
  {x | x.1 = D w ∧ 3 / 4 ≤ (x.2 : ℝ)}

/-- The complement of the open disc `D (open unit disc)` times `[0, 1]` in the thickened surface
`F × [0, 1]`: the thickened surface without the open solid cylinder over the disc. -/
abbrev outer (D : EuclideanSpace ℝ (Fin 2) → F) : Set (F × unitInterval) :=
  (D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval)

/-- The dented thickened surface: the union of `Skein.Dent.outer` and the handle
`D (closed unit disc) × [3/4, 1]`, as in `Skein.isTwoHandleAttachment_dent`. -/
abbrev dented (D : EuclideanSpace ℝ (Fin 2) → F) : Set (F × unitInterval) :=
  outer D ∪ (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}

end Dent

namespace CocorePush

/-! ### The cut-off in the height -/

/-- The cut-off in the height: a smooth function with values in `[0, 1]` which vanishes for
`t ≤ 5/8` and is `1` for `t ≥ 3/4`. -/
def heightCut (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * t - 5)

/-- The cut-off takes its values in `[0, 1]`. -/
theorem heightCut_mem (t : ℝ) : heightCut t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off vanishes at the heights up to `5/8`. -/
theorem heightCut_of_le {t : ℝ} (ht : t ≤ 5 / 8) : heightCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off is `1` at the heights from `3/4` on. -/
theorem heightCut_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : heightCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off is smooth. -/
theorem contDiff_heightCut : ContDiff ℝ ∞ heightCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- A parameter in `[0, c]` multiplied by the cut-off stays in `[0, c]`. -/
theorem mul_heightCut_mem_Icc {τ c : ℝ} (hτ : τ ∈ Icc (0 : ℝ) c) (t : ℝ) :
    τ * heightCut t ∈ Icc (0 : ℝ) c := by
  have h := heightCut_mem t
  exact ⟨mul_nonneg hτ.1 h.1, (mul_le_of_le_one_right hτ.1 h.2).trans hτ.2⟩

/-- A parameter in `[0, 1)` multiplied by the cut-off stays in `[0, 1)`. -/
theorem mul_heightCut_mem {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) (t : ℝ) :
    τ * heightCut t ∈ Ico (0 : ℝ) 1 := by
  have h := heightCut_mem t
  exact ⟨mul_nonneg hτ.1 h.1, (mul_le_of_le_one_right hτ.1 h.2).trans_lt hτ.2⟩

/-! ### The push and its inverse -/

variable {F : Type*} {D : EuclideanSpace ℝ (Fin 2) → F} {w : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}

/-- The push of the thickened surface `F × [0, 1]` away from the cocore over `D w`: at the
height `t` it is the radial push `pushPlane w (τ * heightCut t)` of the plane, read through `D`,
and the identity outside the image of `D`. -/
def pushMap (D : EuclideanSpace ℝ (Fin 2) → F) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
    (x : F × unitInterval) : F × unitInterval :=
  (Manifold.implant D (invFun D) (pushPlane w (τ * heightCut x.2)) x.1, x.2)

/-- The inverse of the push: at the height `t` it is the radial pull
`pullPlane w (τ * heightCut t)` of the plane, read through `D`. -/
def pullMap (D : EuclideanSpace ℝ (Fin 2) → F) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
    (x : F × unitInterval) : F × unitInterval :=
  (Manifold.implant D (invFun D) (pullPlane w (τ * heightCut x.2)) x.1, x.2)

/-- The push at a point over the image of `D`. -/
theorem pushMap_apply (hD : Injective D) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (t : unitInterval) :
    pushMap D w τ (D v, t) = (D (pushPlane w (τ * heightCut t) v), t) := by
  rw [pushMap, Manifold.implant_apply (leftInverse_invFun hD)]

/-- The push is the identity outside the image of `D`. -/
theorem pushMap_of_notMem (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) {x : F × unitInterval}
    (hx : x.1 ∉ range D) : pushMap D w τ x = x := by
  rw [pushMap, Manifold.implant_of_notMem _ hx]

/-- Pushing and then pulling gives the identity. -/
theorem pullMap_pushMap (hD : Injective D) (w : EuclideanSpace ℝ (Fin 2))
    (hτ : τ ∈ Ico (0 : ℝ) 1) (x : F × unitInterval) : pullMap D w τ (pushMap D w τ x) = x :=
  Prod.ext (Manifold.implant_implant (leftInverse_invFun hD)
    (fun q => pullPlane_pushPlane w (mul_heightCut_mem hτ _) q) x.1) rfl

/-- Pulling and then pushing gives the identity. -/
theorem pushMap_pullMap (hD : Injective D) (w : EuclideanSpace ℝ (Fin 2))
    (hτ : τ ∈ Ico (0 : ℝ) 1) (x : F × unitInterval) : pushMap D w τ (pullMap D w τ x) = x :=
  Prod.ext (Manifold.implant_implant (leftInverse_invFun hD)
    (fun q => pushPlane_pullPlane w (mul_heightCut_mem hτ _) q) x.1) rfl

/-- The push with parameter `0` at a height is the identity. -/
theorem pushMap_of_mul_eq_zero (hD : Injective D) (w : EuclideanSpace ℝ (Fin 2))
    {x : F × unitInterval} (h : τ * heightCut x.2 = 0) : pushMap D w τ x = x := by
  by_cases hx : x.1 ∈ range D
  · obtain ⟨v, hv⟩ := hx
    have hx' : x = (D v, x.2) := Prod.ext hv.symm rfl
    rw [hx', pushMap_apply hD, h, pushPlane_zero]
  · exact pushMap_of_notMem w τ hx

/-- At the parameter `0` the push is the identity. -/
theorem pushMap_zero (hD : Injective D) (w : EuclideanSpace ℝ (Fin 2)) (x : F × unitInterval) :
    pushMap D w 0 x = x :=
  pushMap_of_mul_eq_zero hD w (zero_mul _)

/-- The push is the identity at the heights up to `5/8`. -/
theorem pushMap_of_le (hD : Injective D) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
    {x : F × unitInterval} (hx : (x.2 : ℝ) ≤ 5 / 8) : pushMap D w τ x = x :=
  pushMap_of_mul_eq_zero hD w (by rw [heightCut_of_le hx, mul_zero])

/-! ### The push and the dented thickened surface -/

/-- The tube around the cocore over `D w`: the image of the closed disc of radius `2 (1 - τ)`
about `w`, times `[3/4, 1]`.  The tubes shrink to the cocore as `τ` tends to `1`. -/
def tube (D : EuclideanSpace ℝ (Fin 2) → F) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    Set (F × unitInterval) :=
  (D '' Metric.closedBall w (2 * (1 - τ))) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}

/-- The tubes decrease as the parameter increases. -/
theorem tube_subset_tube (D : EuclideanSpace ℝ (Fin 2) → F) (w : EuclideanSpace ℝ (Fin 2))
    {τ τ' : ℝ} (h : τ ≤ τ') : tube D w τ' ⊆ tube D w τ :=
  prod_mono (image_mono (Metric.closedBall_subset_closedBall (by linarith))) subset_rfl

/-- The push keeps the complement of the open disc times `[0, 1]` in itself. -/
theorem pushMap_mem_outer (hD : Injective D) (hw : ‖w‖ < 1) (hτ : τ ∈ Ico (0 : ℝ) 1)
    {x : F × unitInterval} (hx : x ∈ Dent.outer D) : pushMap D w τ x ∈ Dent.outer D := by
  by_cases hr : x.1 ∈ range D
  · obtain ⟨v, hv⟩ := hr
    have hx' : x = (D v, x.2) := Prod.ext hv.symm rfl
    have hv1 : 1 ≤ ‖v‖ := (Dent.notMem_image_ball_iff hD).1 (hv ▸ hx.1)
    rw [hx', pushMap_apply hD]
    exact ⟨(Dent.notMem_image_ball_iff hD).2
      (one_le_norm_pushPlane hw (mul_heightCut_mem hτ _) hv1), mem_univ _⟩
  · rwa [pushMap_of_notMem w τ hr]

/-- A point of the dented thickened surface outside the tube around the cocore is pushed into
the complement of the open disc times `[0, 1]`. -/
theorem pushMap_mem_outer_of_notMem_tube (hD : Injective D) (hw : ‖w‖ < 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) {x : F × unitInterval}
    (hx : x ∈ Dent.dented D) (hxt : x ∉ tube D w τ) : pushMap D w τ x ∈ Dent.outer D := by
  by_cases hout : x.1 ∈ D '' Metric.ball 0 1
  · have hout' := hout
    obtain ⟨v, -, hv⟩ := hout'
    have hx' : x = (D v, x.2) := Prod.ext hv.symm rfl
    have ht : 3 / 4 ≤ (x.2 : ℝ) := by
      rcases Dent.mem_dent_iff.1 hx with h | h
      · exact absurd hout h
      · exact h
    have hvw : 2 * (1 - τ) < ‖v - w‖ := by
      by_contra hcon
      refine hxt ⟨⟨v, ?_, hv⟩, ht⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact not_lt.1 hcon
    rw [hx', pushMap_apply hD, heightCut_of_ge ht, mul_one]
    exact ⟨(Dent.notMem_image_ball_iff hD).2 (one_lt_norm_pushPlane hw hτ hvw).le, mem_univ _⟩
  · exact pushMap_mem_outer hD hw hτ ⟨hout, mem_univ _⟩

/-- The push keeps the complement of the cocore in the dented thickened surface in itself. -/
theorem pushMap_mem_diff_cocore (hD : Injective D) (hw : ‖w‖ < 1) (hτ : τ ∈ Ico (0 : ℝ) 1)
    {x : F × unitInterval} (hx : x ∈ Dent.dented D \ Dent.cocore D w) :
    pushMap D w τ x ∈ Dent.dented D \ Dent.cocore D w := by
  have hwb : D w ∈ D '' Metric.ball 0 1 := mem_image_of_mem D (mem_ball_zero_iff.2 hw)
  by_cases hout : x.1 ∈ D '' Metric.ball 0 1
  · have hout' := hout
    obtain ⟨v, -, hv⟩ := hout'
    have hx' : x = (D v, x.2) := Prod.ext hv.symm rfl
    have ht : 3 / 4 ≤ (x.2 : ℝ) := by
      rcases Dent.mem_dent_iff.1 hx.1 with h | h
      · exact absurd hout h
      · exact h
    have hvw : v ≠ w := fun h => hx.2 ⟨by rw [← hv, h], ht⟩
    rw [hx', pushMap_apply hD]
    refine ⟨Dent.mem_dent_iff.2 (Or.inr ht), fun hc => ?_⟩
    exact pushPlane_ne (mul_heightCut_mem hτ _) hvw (hD hc.1)
  · have h1 := pushMap_mem_outer hD hw hτ (x := x) ⟨hout, mem_univ _⟩
    exact ⟨Or.inl h1, fun hc => h1.1 (hc.1 ▸ hwb)⟩

/-! ### Smoothness -/

section Smooth

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace F] [ChartedSpace H' F]

/-- The left inverse `Function.invFun D` of a smooth embedding `D` of the plane in a surface is
smooth at the points of the image of `D`. -/
theorem contMDiffAt_invFun_of_isSmoothEmbedding [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    ∀ x ∈ range D, ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (invFun D) x := by
  have hinj : Injective D := hD.isEmbedding.injective
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  rintro _ ⟨q, rfl⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ E' := by
    rw [hJ, finrank_euclideanSpace_fin]
  have hi : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J D q) :=
    injective_mfderiv_of_isImmersion (by simp) hD.isImmersion q
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D q :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hD.contMDiff y)
      ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
        (V := EuclideanSpace ℝ (Fin 2)) (V₂ := E') hdim
        (f := (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J D q).toLinearMap)).1 hi⟩
  refine hloc.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with y hy
  have h2 : D (hloc.localInverse y) = y := hloc.localInverse_right_inv hy
  calc invFun D y = invFun D (D (hloc.localInverse y)) := by rw [h2]
    _ = hloc.localInverse y := leftInverse_invFun hinj _

/-- The coordinates of the family of pushes: the time and the height as parameters, and the
point of the surface. -/
theorem contMDiff_paramHeight :
    ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) (𝓘(ℝ, ℝ × ℝ).prod J) ∞
      (fun p : ℝ × (F × unitInterval) => ((p.1, (p.2.2 : ℝ)), p.2.1)) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (F × unitInterval) => (p.2.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)
  exact (contMDiff_fst.prodMk_space h1).prodMk (contMDiff_fst.comp contMDiff_snd)

/-- The inclusion of the thickened surface at a fixed time is smooth. -/
theorem contMDiff_prodMk_time (u : ℝ) :
    ContMDiff (J.prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) ∞
      (fun x : F × unitInterval => (u, x)) := by
  have h1 : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun _ : F × unitInterval => u) :=
    contMDiff_const
  have h2 : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ (fun x : F × unitInterval => x) :=
    contMDiff_id
  exact h1.prodMk h2

variable [T2Space F] [IsManifold J ∞ F]

/-- The pushes away from a moving cocore are smooth in the time and the point together: the
centre `γ u` stays in the closed unit disc and the parameter `θ u` in a compact part of
`[0, 1)`. -/
theorem contMDiff_pushMap_comp (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ) (hγ1 : ∀ u, ‖γ u‖ ≤ 1)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {c : ℝ} (hc : c < 1) (hθc : ∀ u, θ u ∈ Icc (0 : ℝ) c) :
    ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) (J.prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (F × unitInterval) => pushMap D (γ p.1) (θ p.1) p.2) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hθ' : ∀ v : ℝ × ℝ, θ v.1 * heightCut v.2 ∈ Icc (0 : ℝ) c := fun v =>
    mul_heightCut_mem_Icc (hθc v.1) v.2
  have hh : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) =>
      pushPlane (γ z.1.1) (θ z.1.1 * heightCut z.1.2) z.2 :=
    contDiff_pushPlane_comp (V := ℝ × ℝ) (γ := fun v => γ v.1)
      (θ := fun v => θ v.1 * heightCut v.2) (hγ.comp contDiff_fst)
      ((hθ.comp contDiff_fst).mul (contDiff_heightCut.comp contDiff_snd)) hc hθ'
  have hid : ∀ v : ℝ × ℝ, ∀ q ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4,
      pushPlane (γ v.1) (θ v.1 * heightCut v.2) q = q := by
    intro v q hq
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
    refine pushPlane_of_le_norm_sub ⟨(hθ' v).1, (hθ' v).2.trans_lt hc⟩ ?_
    have h1 := norm_sub_norm_le q (γ v.1)
    have h2 := hγ1 v.1
    linarith
  have key := Manifold.contMDiff_implant (I := J) (V := ℝ × ℝ) hD.contMDiff
    (isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range (leftInverse_invFun hinj)
    (contMDiffAt_invFun_of_isSmoothEmbedding hJ hD) (isCompact_closedBall 0 4) hh hid
  exact (key.comp contMDiff_paramHeight).prodMk (contMDiff_snd.comp contMDiff_snd)

/-- The inverses of the pushes away from a moving cocore are smooth in the time and the point
together. -/
theorem contMDiff_pullMap_comp (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ) (hγ1 : ∀ u, ‖γ u‖ ≤ 1)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) (J.prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (F × unitInterval) => pullMap D (γ p.1) (θ p.1) p.2) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hh : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) =>
      pullPlane (γ z.1.1) (θ z.1.1 * heightCut z.1.2) z.2 :=
    contDiff_pullPlane_comp (V := ℝ × ℝ) (γ := fun v => γ v.1)
      (θ := fun v => θ v.1 * heightCut v.2) (hγ.comp contDiff_fst)
      ((hθ.comp contDiff_fst).mul (contDiff_heightCut.comp contDiff_snd))
  have hid : ∀ v : ℝ × ℝ, ∀ q ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4,
      pullPlane (γ v.1) (θ v.1 * heightCut v.2) q = q := by
    intro v q hq
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
    refine pullPlane_of_le_norm_sub _ ?_
    have h1 := norm_sub_norm_le q (γ v.1)
    have h2 := hγ1 v.1
    linarith
  have key := Manifold.contMDiff_implant (I := J) (V := ℝ × ℝ) hD.contMDiff
    (isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range (leftInverse_invFun hinj)
    (contMDiffAt_invFun_of_isSmoothEmbedding hJ hD) (isCompact_closedBall 0 4) hh hid
  exact (key.comp contMDiff_paramHeight).prodMk (contMDiff_snd.comp contMDiff_snd)

/-- The push away from a cocore is smooth. -/
theorem contMDiff_pushMap (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hw : ‖w‖ ≤ 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) :
    ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ (pushMap D w τ) := by
  have h := contMDiff_pushMap_comp hJ hD (γ := fun _ => w) (θ := fun _ => τ) contDiff_const
    (fun _ => hw) contDiff_const hτ.2 fun _ => ⟨hτ.1, le_rfl⟩
  have h2 := h.comp (contMDiff_prodMk_time 0)
  exact h2

/-- The inverse of the push away from a cocore is smooth. -/
theorem contMDiff_pullMap (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hw : ‖w‖ ≤ 1)
    (τ : ℝ) : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ (pullMap D w τ) := by
  have h := contMDiff_pullMap_comp hJ hD (γ := fun _ => w) (θ := fun _ => τ) contDiff_const
    (fun _ => hw) contDiff_const
  have h2 := h.comp (contMDiff_prodMk_time 0)
  exact h2

end Smooth

end CocorePush

end Skein
