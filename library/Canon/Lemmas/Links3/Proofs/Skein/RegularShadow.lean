import Canon.Export.Skein.ShadowDiagram
import Canon.Lemmas.SurfaceDiagram.LocalModels
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Shadow
import Canon.Topology.Knot.Kontsevich.QTangle

/-!
# Regular shadows of framed links

The shadow of a framed link along a map `p` to a surface is regular
(`Canon.FramedLink.IsRegularShadow`) when it lies in the interior of the surface, is immersed, and
has transverse double points only.  This file compares it with the two official notions.

* For links in space and the projection to a plane it is the generic position of tangles
  (`Tangle.IsInGeneralPosition`), for tangles without arcs.
* For a map that is a vertical projection near every interior point it is the regular projection of
  links (`Export.IsRegularProjection`), for links in the interior.

## Main results

* `Published3.Links.isRegularShadow_iff_isInGeneralPosition`: links in space and tangles.
* `Published3.Links.isRegularShadow_iff_hasRegularShadows`: links over any surface.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Published3.Links

/-! ### Links in space -/

/-- The projection of space along the second axis. -/
def planeShadow : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 2)

/-- The projection keeps the first and the third coordinate. -/
theorem planeShadow_apply (q : EuclideanSpace ℝ (Fin 3)) : planeShadow q = (q 0, q 2) := rfl

/-- The curves of a framed link of space are differentiable. -/
theorem differentiable_curve (L : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (i : Fin L.numComponents) : Differentiable ℝ (L.curve i) :=
  (L.isFramedLinkBand.contMDiff_proj i).contDiff.differentiable (by simp)

/-- The velocity of the shadow is the shadow of the velocity. -/
theorem shadowVelocity_planeShadow (L : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (i : Fin L.numComponents) (t : ℝ) :
    (L.shadowVelocity 𝓘(ℝ, ℝ × ℝ) planeShadow i t : ℝ × ℝ) = planeShadow (deriv (L.curve i) t) :=
  (Canon.curveVelocity_eq_deriv _ t).trans
    (planeShadow.hasFDerivAt.comp_hasDerivAt t (differentiable_curve L i t).hasDerivAt).deriv

/-- Two vectors of the plane are independent exactly when their determinant is not zero. -/
theorem linearIndependent_pair_iff_det (a b : ℝ × ℝ) :
    LinearIndependent ℝ ![a, b] ↔ a.1 * b.2 ≠ a.2 * b.1 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h e
    obtain ⟨-, h2⟩ := h b.2 (-a.2) (Prod.ext
      (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]; linarith)
      (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]; ring))
    obtain ⟨-, h1⟩ := h b.1 (-a.1) (Prod.ext
      (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]; ring)
      (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]; linarith))
    exact one_ne_zero (h 1 0 (by
      rw [zero_smul, add_zero, one_smul]
      exact Prod.ext (neg_eq_zero.1 h1) (neg_eq_zero.1 h2))).1
  · intro h s t e
    have e1 : s * a.1 + t * b.1 = 0 := congrArg Prod.fst e
    have e2 : s * a.2 + t * b.2 = 0 := congrArg Prod.snd e
    have h' := sub_ne_zero.2 h
    exact ⟨(mul_eq_zero.1 (by linear_combination b.2 * e1 - b.1 * e2 :
        s * (a.1 * b.2 - a.2 * b.1) = 0)).resolve_right h',
      (mul_eq_zero.1 (by linear_combination a.1 * e2 - a.2 * e1 :
        t * (a.1 * b.2 - a.2 * b.1) = 0)).resolve_right h'⟩

/-- **Regular shadows in space.**  Let `T` be a tangle without arcs whose circles are the curves of
the framed link `L`, run through once.  The shadow of `L` on the plane of the first and the third
coordinate is regular exactly when `T` is in general position. -/
theorem isRegularShadow_iff_isInGeneralPosition {X : TangleSkeleton} (hX : X.arcs = 0)
    (T : Tangle X) (L : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (e : Fin L.numComponents ≃ Fin X.circles)
    (hL : ∀ i t, L.curve i t = T.circ (e i) (Circle.exp (2 * π * t))) :
    L.IsRegularShadow 𝓘(ℝ, ℝ × ℝ) planeShadow ↔ T.IsInGeneralPosition := by
  have hπ : 2 * π ≠ 0 := by positivity
  -- the points of the tangle and their velocities
  have hpt : ∀ p : X.Point, ∃ i t, p = .inl (e i, Circle.exp (2 * π * t)) := by
    rintro (⟨i, z⟩ | ⟨j, -⟩)
    · refine ⟨e.symm i, (2 * π)⁻¹ * Complex.arg z, ?_⟩
      rw [Equiv.apply_symm_apply, mul_inv_cancel_left₀ hπ, Circle.exp_arg]
    · exact absurd j.2 (by omega)
  have hd : ∀ i t, HasDerivAt (fun s => T.circ (e i) (Circle.exp s))
      ((2 * π)⁻¹ • deriv (L.curve i) t) (2 * π * t) := by
    intro i t
    have h := (differentiable_curve L i ((2 * π)⁻¹ * (2 * π * t))).hasDerivAt.scomp (2 * π * t)
      ((hasDerivAt_id (2 * π * t)).const_mul (2 * π)⁻¹)
    rw [inv_mul_cancel_left₀ hπ, mul_one] at h
    refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp only [comp_apply, hL, mul_inv_cancel_left₀ hπ]
  have hv : ∀ i t, T.velocity (.inl (e i, Circle.exp (2 * π * t))) =
      (2 * π)⁻¹ • deriv (L.curve i) t := by
    intro i t
    have h := ((add_zero (2 * π * t)).symm ▸ hd i t).comp_const_add (2 * π * t) 0
    simp only [Circle.exp_add] at h
    exact h.deriv
  have hfun : ∀ i t, T.toFun (.inl (e i, Circle.exp (2 * π * t))) = L.curve i t :=
    fun i t => (hL i t).symm
  have hproj : ∀ i t, T.projection (.inl (e i, Circle.exp (2 * π * t))) =
      planeShadow (L.curve i t) := fun i t => congrArg planeShadow (hfun i t)
  have hdet : ∀ i j s t, LinearIndependent ℝ ![L.shadowVelocity 𝓘(ℝ, ℝ × ℝ) planeShadow i s,
      L.shadowVelocity 𝓘(ℝ, ℝ × ℝ) planeShadow j t] ↔
      T.velocity (.inl (e i, Circle.exp (2 * π * s))) 0 *
        T.velocity (.inl (e j, Circle.exp (2 * π * t))) 2 ≠
      T.velocity (.inl (e i, Circle.exp (2 * π * s))) 2 *
        T.velocity (.inl (e j, Circle.exp (2 * π * t))) 0 := by
    intro i j s t
    refine (linearIndependent_pair_iff_det _ _).trans ?_
    rw [shadowVelocity_planeShadow, shadowVelocity_planeShadow, hv, hv]
    simp only [planeShadow_apply, PiLp.smul_apply, smul_eq_mul, ne_eq]
    have hc := inv_ne_zero hπ
    refine not_congr ⟨fun h => by linear_combination (2 * π)⁻¹ * (2 * π)⁻¹ * h, fun h => ?_⟩
    exact mul_left_cancel₀ (mul_ne_zero hc hc) (by linear_combination h)
  have hext : ∀ {y z : EuclideanSpace ℝ (Fin 3)}, planeShadow y = planeShadow z → y 1 = z 1 →
      y = z := fun h h1 => by
    ext k
    fin_cases k
    exacts [congrArg Prod.fst h, h1, congrArg Prod.snd h]
  constructor
  · intro h
    refine ⟨fun i t c hc => ?_, fun j => absurd j.2 (by omega), fun p q hpq => ?_,
      fun p q r hpq hqr => ?_⟩
    · have hd' := hd (e.symm i) ((2 * π)⁻¹ * t)
      rw [e.apply_symm_apply, mul_inv_cancel_left₀ hπ] at hd'
      rw [hd'.deriv, smul_smul] at hc
      set a := c * (2 * π)⁻¹
      have ha : a ≠ 0 := fun ha => by
        have := congrArg (· 1) hc
        simp [ha] at this
      refine h.immersed (e.symm i) ((2 * π)⁻¹ * t) ((shadowVelocity_planeShadow L _ _).trans ?_)
      refine (smul_eq_zero.1 ?_).resolve_left ha
      rw [← map_smul, ← hc, planeShadow_apply]
      simp
    · obtain ⟨i, s, rfl⟩ := hpt p
      obtain ⟨j, t, rfl⟩ := hpt q
      refine (hdet i j s t).1 (h.transverse i j s t ?_ fun e => ?_)
      · rw [← hproj, ← hproj]
        exact hpq.1
      · have := hpq.2
        rw [hfun, hfun, e] at this
        exact lt_irrefl _ this
    · have hmem : ∀ p, T.toFun p ∈ L.image := fun p => by
        obtain ⟨i, s, rfl⟩ := hpt p
        exact hfun i s ▸ Canon.FramedLink.proj_band_mem_image L i s
      have h1 := hpq.2
      have h2 := hqr.2
      rcases h.noTriple _ (hmem p) _ (hmem q) _ (hmem r) hpq.1 (hpq.1.trans hqr.1) with e | e | e
      · exact h1.ne (congrArg (· 1) e)
      · exact (h1.trans h2).ne (congrArg (· 1) e)
      · exact h2.ne (congrArg (· 1) e)
  · intro h
    have hpass : ∀ i j s t, planeShadow (L.curve i s) = planeShadow (L.curve j t) →
        L.curve i s 1 < L.curve j t 1 →
        T.PassesOver (.inl (e i, Circle.exp (2 * π * s))) (.inl (e j, Circle.exp (2 * π * t))) :=
      fun i j s t h1 h2 => ⟨by rwa [hproj, hproj], by rwa [hfun, hfun]⟩
    refine ⟨fun i t => BoundarylessManifold.isInteriorPoint, fun i t h0 => ?_,
      fun i j s t hst hne => ?_, fun y hy z hz w hw hyz hyw => ?_⟩
    · have h0' : planeShadow (deriv (L.curve i) t) = 0 :=
        (shadowVelocity_planeShadow L i t).symm.trans h0
      have h1 : deriv (L.curve i) t 1 ≠ 0 := fun h1 => by
        refine T.circ_deriv_ne_zero (e i) (2 * π * t) ?_
        rw [(hd i t).deriv, hext (h0'.trans (map_zero _).symm) h1, smul_zero]
      refine h.circ_regular (e i) (2 * π * t) (2 * π * (deriv (L.curve i) t 1)⁻¹) ?_
      rw [(hd i t).deriv, smul_smul]
      refine hext ?_ ?_
      · rw [map_smul, h0', smul_zero, planeShadow_apply]
        simp
      · show (1 : ℝ) = 2 * π * (deriv (L.curve i) t 1)⁻¹ * (2 * π)⁻¹ * deriv (L.curve i) t 1
        field_simp
    · rcases lt_or_gt_of_ne fun h1 => hne (hext hst h1) with h1 | h1
      · exact (hdet i j s t).2 (h.transverse _ _ (hpass i j s t hst h1))
      · refine (hdet i j s t).2 fun h2 => h.transverse _ _ (hpass j i t s hst.symm h1) ?_
        linear_combination -h2
    · obtain ⟨i, r, rfl⟩ := Canon.FramedLink.mem_image_iff.1 hy
      obtain ⟨j, s, rfl⟩ := Canon.FramedLink.mem_image_iff.1 hz
      obtain ⟨k, t, rfl⟩ := Canon.FramedLink.mem_image_iff.1 hw
      by_contra! hne
      have hzw := hyz.symm.trans hyw
      have key : ∀ i j k r s t, planeShadow (L.curve i r) = planeShadow (L.curve j s) →
          planeShadow (L.curve j s) = planeShadow (L.curve k t) → L.curve i r 1 < L.curve j s 1 →
          L.curve j s 1 < L.curve k t 1 → False := fun i j k r s t h1 h2 h3 h4 =>
        h.no_triple _ _ _ (hpass i j r s h1 h3) (hpass j k s t h2 h4)
      rcases lt_or_gt_of_ne fun h1 => hne.1 (hext hyz h1) with h1 | h1 <;>
      rcases lt_or_gt_of_ne fun h1 => hne.2.1 (hext hyw h1) with h2 | h2 <;>
      rcases lt_or_gt_of_ne fun h1 => hne.2.2 (hext hzw h1) with h3 | h3
      · exact key i j k r s t hyz hzw h1 h3
      · exact key i k j r t s hyw hzw.symm h2 h3
      · linarith
      · exact key k i j t r s hyw.symm hyz h2 h1
      · exact key j i k s r t hyz.symm hyw h1 h2
      · linarith
      · exact key j k i s t r hzw hyw.symm h3 h2
      · exact key k j i t s r hzw.symm hyz.symm h3 h1

/-! ### Links over a surface -/

open Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- In smooth coordinates of the surface the velocity of a curve is its velocity as a tangent
vector, moved by an injective linear map that depends on the point alone. -/
theorem exists_injective_deriv_eq {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsSmoothChart (𝓡 2) e) {y : F} (hy : y ∈ e.source) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2), Injective D ∧
      ∀ (γ : ℝ → F) (t : ℝ), γ t = y → MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) γ t →
        deriv (fun s => e (γ s)) t = D (Canon.curveVelocity (𝓡∂ 2) γ t) := by
  have hl := he.isLocalDiffeomorphAt hy
  refine ⟨(hl.mfderivToContinuousLinearEquiv (by simp)).toLinearMap,
    (hl.mfderivToContinuousLinearEquiv (by simp)).injective, ?_⟩
  rintro γ t rfl hγ
  have h : mfderiv 𝓘(ℝ) (𝓡 2) (e ∘ γ) t =
      (mfderiv (𝓡∂ 2) (𝓡 2) e (γ t)).comp (mfderiv 𝓘(ℝ) (𝓡∂ 2) γ t) :=
    mfderiv_comp t (hl.mdifferentiableAt (by simp)) hγ
  refine Eq.trans ?_ (congrArg (fun D => D (1 : ℝ)) h)
  rw [mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv.symm

/-- An injective linear map keeps and reflects the independence of two vectors. -/
theorem linearIndependent_pair_map_iff {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {D : V →ₗ[ℝ] W} (hD : Injective D) (a b : V) :
    LinearIndependent ℝ ![D a, D b] ↔ LinearIndependent ℝ ![a, b] := by
  have h : ![D a, D b] = D ∘ ![a, b] := funext fun i => by fin_cases i <;> rfl
  rw [h, D.linearIndependent_iff (LinearMap.ker_eq_bot.2 hD)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Regular shadows.**  Let `p : M → F` be smooth and a vertical projection near every interior
point of the oriented three-manifold `M`.  A framed link in the interior of `M` has a regular
shadow exactly when its curves have regular shadows in the official sense. -/
theorem isRegularShadow_iff_hasRegularShadows {o : Manifold.Orientation I M} {p : M → F}
    (hp : ContMDiff I (𝓡∂ 2) ∞ p) (h : Export.IsVerticallyFibred o p) (L : Canon.FramedLink I M)
    (hL : ∀ i t, I.IsInteriorPoint (L.curve i t)) :
    L.IsRegularShadow (𝓡∂ 2) p ↔ Export.HasRegularShadows o p L.curve := by
  have hinj : ∀ i j s t, L.curve i s = L.curve j t → i = j ∧ ∃ k : ℤ, t = s + k :=
    L.isFramedLinkBand.injective
  have heq : ∀ i j (s t : ℝ), (i = j ∧ ∃ k : ℤ, t = s + k) → L.curve i s = L.curve j t := by
    rintro i - s - ⟨rfl, k, rfl⟩
    have h1 := (L.isFramedLinkBand.periodic i).int_mul k s
    rw [mul_one] at h1
    exact congrArg Bundle.TotalSpace.proj h1.symm
  have hd : ∀ i t, MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => p (L.curve i u)) t := fun i t =>
    (hp.comp (L.isFramedLinkBand.contMDiff_proj i)).mdifferentiable (by simp) t
  constructor
  · intro hr
    refine ⟨fun e ψ he i s hs h0 => ?_, fun e ψ he i j s t hs hst hne => ?_,
      fun i j k s t u hst htu => ?_⟩
    · obtain ⟨D, hD, hDe⟩ := exists_injective_deriv_eq (h.2 e ψ he) hs
      rw [hDe _ s rfl (hd i s)] at h0
      exact hr.immersed i s (hD (h0.trans (map_zero D).symm))
    · obtain ⟨D, hD, hDe⟩ := exists_injective_deriv_eq (h.2 e ψ he) hs
      rw [hDe _ s rfl (hd i s), hDe _ t hst.symm (hd j t)]
      exact (linearIndependent_pair_map_iff hD _ _).2
        (hr.transverse i j s t hst fun e => hne (hinj _ _ _ _ e))
    · rcases hr.noTriple _ (Canon.FramedLink.proj_band_mem_image L i s) _
        (Canon.FramedLink.proj_band_mem_image L j t) _
        (Canon.FramedLink.proj_band_mem_image L k u) hst (hst.trans htu) with e | e | e
      exacts [.inl (hinj _ _ _ _ e), .inr (.inr (hinj _ _ _ _ e)), .inr (.inl (hinj _ _ _ _ e))]
  · intro hr
    refine ⟨fun i t => ?_, fun i t h0 => ?_, fun i j s t hst hne => ?_,
      fun y hy z hz w hw hyz hyw => ?_⟩
    · obtain ⟨e, ψ, he, hs⟩ := h.1 _ (hL i t)
      exact isInteriorPoint_of_isSmoothChart (h.2 e ψ he) hs
    · obtain ⟨e, ψ, he, hs⟩ := h.1 _ (hL i t)
      obtain ⟨D, -, hDe⟩ := exists_injective_deriv_eq (h.2 e ψ he) hs
      exact hr.1 e ψ he i t hs ((hDe _ t rfl (hd i t)).trans ((congrArg D h0).trans (map_zero D)))
    · obtain ⟨e, ψ, he, hs⟩ := h.1 _ (hL i s)
      obtain ⟨D, hD, hDe⟩ := exists_injective_deriv_eq (h.2 e ψ he) hs
      have hli := hr.2.1 e ψ he i j s t hs hst fun e => hne (heq _ _ _ _ e)
      rw [hDe _ s rfl (hd i s), hDe _ t hst.symm (hd j t)] at hli
      exact (linearIndependent_pair_map_iff hD _ _).1 hli
    · obtain ⟨i, r, rfl⟩ := Canon.FramedLink.mem_image_iff.1 hy
      obtain ⟨j, s, rfl⟩ := Canon.FramedLink.mem_image_iff.1 hz
      obtain ⟨k, t, rfl⟩ := Canon.FramedLink.mem_image_iff.1 hw
      rcases hr.2.2 i j k r s t hyz (hyz.symm.trans hyw) with e | e | e
      exacts [.inl (heq _ _ _ _ e), .inr (.inr (heq _ _ _ _ e)), .inr (.inl (heq _ _ _ _ e))]

end Published3.Links
