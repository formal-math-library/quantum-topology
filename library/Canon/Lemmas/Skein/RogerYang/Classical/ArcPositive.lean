/-
The signs of the values of arcs for gauged end models.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcChord
import Canon.Lemmas.Skein.RogerYang.Classical.ArcEndSign
import Canon.Lemmas.Skein.RogerYang.Classical.ArcFlatten
import Canon.Lemmas.Skein.RogerYang.Classical.ArcLogEnd
import Canon.Lemmas.Skein.RogerYang.Classical.ArcMagnitude
import Canon.Lemmas.Skein.RogerYang.Classical.ArcSecants
import Canon.Skein.RogerYang.Simple

/-!
# The signs of the values of arcs

A lift of an arc between two punctures runs from one cusp to another.  Its chords are followed
from a long one near the first end to a short one, along the arc, and from a short one near the
second end to a long one.  In gauged coordinates the signs at the two ends are those of the frames
at the punctures, so the value of a vertical band, whose core may cross itself, has the sign of
the lift.  In particular crossingless arcs have nonnegative values.

## Main definitions

* `Skein.RogerYang.Classical.AreSigned`: models that give bands the signs of their lifts.

## Main statements

* `Skein.RogerYang.Classical.exists_areSigned`: such models exist.
* `Skein.RogerYang.Classical.AreSigned.nonneg_of_injOn`: bands without curls.
* `Skein.RogerYang.Classical.AreSigned.nonneg_of_isCrossingless`: crossingless arcs.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ}
  {Φ : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → ℂ}
  {Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)}
  {Γ : Subgroup SL(2, ℝ)} {v : Puncture ι} {h : ℝ} {δ : ℝ} {w w' : ℝ → ℂ}

omit [TopologicalSpace S] in
/-- The velocity of a curve given by its logarithm in the coordinate of an end. -/
theorem EndModel.velocity_log (E : EndModel ι j N p Γ v h) {k : ℝ → Sbar}
    (hd : ∀ t ∈ Ioc 0 δ, HasDerivAt w (w' t) t)
    (hrad : ∀ t ∈ Ioc 0 δ, (w t).re < Real.log E.radius)
    (hk : ∀ t ∈ Ioc 0 δ, k t = chartPoint v.1 E.coord (Complex.exp (w t))) {t : ℝ}
    (ht : t ∈ Ioo 0 δ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) k t ∧
    (⟨k t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k t (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar) =
      chartVec v.1 (chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1 + E.coord (Complex.exp (w t)),
        E.coord (Complex.exp (w t) * w' t)) := by
  have htI : t ∈ Ioc 0 δ := Ioo_subset_Ioc_self ht
  have hγ : HasDerivAt
      (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1 + E.coord (Complex.exp (w t)))
      (E.coord (Complex.exp (w t) * w' t)) t :=
    (E.coord.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hd t htI).cexp).const_add _
  obtain ⟨h1, h2⟩ := chartVec_eq_velocity (x₀ := v.1)
    (γ := fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1 + E.coord (Complex.exp (w t)))
    (E.mem_target (hrad t htI)) hγ
  have he : k =ᶠ[𝓝 t] fun t => chartPoint v.1 E.coord (Complex.exp (w t)) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => hk s (Ioo_subset_Ioc_self hs)
  refine ⟨MDifferentiableAt.congr_of_eventuallyEq h1 he, ?_⟩
  rw [← h2, he.mfderiv_eq, hk t htI]
  rfl

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- The frame of a velocity given in the logarithmic coordinate. -/
theorem EndModel.vectorFrame_log (E : EndModel ι j N p Γ v h) {z q : ℂ} {φ : ℝ}
    {V : PuncturedTangentBundle (𝓡 2) Sbar} {s : ℝ} (hs : 0 < s)
    (hφ : Complex.exp z * q = (s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    (hV : E.IsLogVec z q V) :
    vectorFrame j N V = chartFrame j N v.1 E.coord (Complex.exp z, φ) := by
  rw [vectorFrame, show V.1 = _ from hV]
  refine immersionFrame_chartVec_eq_chartFrame hs ?_
  rw [hφ, planeDir, ← map_smul, Circle.coe_exp, Complex.real_smul]

omit [TopologicalSpace S] in
/-- The sign of the frames from the puncture along the end of an arc. -/
theorem EndModel.seg_endFrames (E : EndModel ι j N p Γ v h)
    (hF : Continuous (vectorFrame j N)) (hw' : ContinuousOn w' (Ioc 0 δ))
    (hd : ∀ t ∈ Ioc 0 δ, HasDerivAt w (w' t) t) (hpos : ∀ t ∈ Ioc 0 δ, 0 < (w' t).re)
    (hrad : ∀ t ∈ Ioc 0 δ, (w t).re < Real.log E.radius)
    (hbot : Tendsto (fun t => (w t).re) (𝓝[>] 0) atBot) {θ : ℝ}
    (him : Tendsto (fun t => (w t).im) (𝓝[>] 0) (𝓝 θ))
    (harg : Tendsto (fun t => Complex.arg (w' t)) (𝓝[>] 0) (𝓝 0)) {φ : ℝ}
    {U : ℝ → PuncturedTangentBundle (𝓡 2) Sbar} {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 δ)
    (h0 : vectorFrame j N (U 0) = chartFrame j N v.1 E.coord (0, θ + φ))
    (hU : ∀ t ∈ Ioc 0 t₁, vectorFrame j N (U t) =
      chartFrame j N v.1 E.coord (Complex.exp (w t), (w t).im + φ + Complex.arg (w' t))) :
    punctureSign j N v.1 E.coord (θ + φ) 0 * seg (fun t => vectorFrame j N (U t)) 0 t₁ =
      chartSign j N v.1 E.coord (Complex.exp (w t₁))
        ((w t₁).im + φ + Complex.arg (w' t₁)) := by
  classical
  let c : ℝ → ℂ × ℝ := fun t => if t = 0 then (0, θ + φ) else
    (Complex.exp (w t), (w t).im + φ + Complex.arg (w' t))
  have hc : ContinuousOn c (Icc 0 t₁) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h0'
    · rw [← Ioc_insert_left ht.2, continuousWithinAt_insert_self]
      have he : Tendsto (fun t => Complex.exp (w t)) (𝓝[>] 0) (𝓝 0) :=
        Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 hbot)
      have := he.prodMk_nhds ((him.add_const φ).add harg)
      rw [add_zero] at this
      rw [ContinuousWithinAt, show c 0 = (0, θ + φ) from if_pos rfl,
        nhdsWithin_Ioc_eq_nhdsGT ht₁.1]
      exact this.congr' (eventually_nhdsWithin_of_forall fun t ht => (if_neg (ne_of_gt ht)).symm)
    · have htI : t ∈ Ioo 0 δ := ⟨h0', ht.2.trans_lt ht₁.2⟩
      have hnhds : Ioc 0 δ ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds htI) Ioo_subset_Ioc_self
      have hwt : ContinuousAt w t := (hd t (Ioo_subset_Ioc_self htI)).continuousAt
      refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_
        ((isOpen_ne.eventually_mem h0'.ne').mono fun s hs => (if_neg hs).symm))
      refine (Complex.continuous_exp.continuousAt.comp hwt).prodMk
        (((Complex.continuous_im.continuousAt.comp hwt).add_const φ).add ?_)
      exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg
        (Complex.mem_slitPlane_iff.2 (Or.inl (hpos t (Ioo_subset_Ioc_self htI)))))
        (hw'.continuousAt hnhds)
  have key := chartSign_mul_seg (j := j) (N := N) hF E.ball_subset_target (κ := E.coord)
    (v := v.1) ht₁.1.le hc fun t ht => by
      rcases ht.1.eq_or_lt with rfl | h0'
      · simpa [c] using E.radius_pos
      · rw [show (c t).1 = Complex.exp (w t) by simp [c, h0'.ne'], Complex.norm_exp,
          ← Real.exp_log E.radius_pos]
        exact Real.exp_lt_exp.2 (hrad t ⟨h0', ht.2.trans ht₁.2.le⟩)
  rw [show c 0 = (0, θ + φ) from if_pos rfl, chartSign_zero,
    show c t₁ = (Complex.exp (w t₁), (w t₁).im + φ + Complex.arg (w' t₁)) from if_neg ht₁.1.ne']
    at key
  rw [← key]
  refine congrArg _ (segValue_congr fun t ht => ?_)
  rw [uIcc_of_le ht₁.1.le] at ht
  rcases ht.1.eq_or_lt with rfl | h0'
  · rw [show c 0 = (0, θ + φ) from if_pos rfl]
    exact h0
  · rw [show c t = _ from if_neg h0'.ne']
    exact hU t ⟨h0', ht.2⟩

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- The scaled velocity of a curve given by its logarithm in the coordinate of an end. -/
theorem coe_scaleVec_chartVec {κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} {ζ q : ℂ} {r : ℝ}
    {U : PuncturedTangentBundle (𝓡 2) Sbar} (hr : r ≠ 0)
    (hU : U.1 = chartVec v.1 (chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1 + κ ζ, κ (ζ * q))) :
    (scaleVec r U).1 = chartVec v.1 (chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1 + κ ζ,
      κ (ζ * ((r : ℂ) * q))) := by
  rw [coe_scaleVec hr, hU, mul_left_comm, ← Complex.real_smul, map_smul]
  exact Bundle.TotalSpace.ext rfl (heq_of_eq
    (map_smul (mfderiv (𝓡 2) (𝓡 2) (chartAt (EuclideanSpace ℝ (Fin 2)) v.1).symm _) r
      (κ (ζ * q))).symm)

variable {E : EndModel ι j N p (spinLifts ι p Ψ) v h} {g M : SL(2, ℝ)} {α : ℝ → ℍ} {θ : ℝ}
  {V : ℝ → PuncturedTangentBundle (𝓡 2) Sbar}

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- A lift that follows the disc of an end along a logarithm does not come back to its points. -/
theorem EndModel.lift_ne (hd : ∀ t ∈ Ioc 0 δ, HasDerivAt w (w' t) t)
    (hpos : ∀ t ∈ Ioc 0 δ, 0 < (w' t).re)
    (hrad : ∀ t ∈ Ioc 0 δ, (w t).re < Real.log E.radius)
    (hα : ∀ t ∈ Ioc 0 δ, α t = M • E.lift (w t)) {s t : ℝ} (hs : s ∈ Ioc 0 δ) (ht : t ∈ Ioc 0 δ)
    (hst : s < t) : α s ≠ α t := fun e => by
  rw [hα s hs, hα t ht] at e
  exact (strictMonoOn_re hd hpos hs ht hst).ne
    (congrArg Complex.re (E.injOn_lift (hrad s hs) (hrad t ht) (MulAction.injective M e)))

omit [TopologicalSpace S] in
/-- **The sign at the start of an arc**: the chords from deep points, with the frames of the
velocity from the puncture on. -/
theorem EndModel.IsGaugeCoord.start_sign (hE : E.IsGaugeCoord Φ Ψ g) (hΨ : IsSpinor ι j N p D Ψ)
    (hΦ : IsChordField ι p D Φ) (hF : Continuous (vectorFrame j N)) (hM : M ∈ spinLifts ι p Ψ)
    (hw' : ContinuousOn w' (Ioc 0 δ)) (hd : ∀ t ∈ Ioc 0 δ, HasDerivAt w (w' t) t)
    (hpos : ∀ t ∈ Ioc 0 δ, 0 < (w' t).re)
    (hrad : ∀ t ∈ Ioc 0 δ, (w t).re < Real.log E.radius)
    (hα : ∀ t ∈ Ioc 0 δ, α t = M • E.lift (w t))
    (hbot : Tendsto (fun t => (w t).re) (𝓝[>] 0) atBot)
    (him : Tendsto (fun t => (w t).im) (𝓝[>] 0) (𝓝 θ))
    (harg : Tendsto (fun t => Complex.arg (w' t)) (𝓝[>] 0) (𝓝 0))
    (hV0 : vectorFrame j N (V 0) = chartFrame j N v.1 E.coord (0, θ))
    (hV : ∀ t ∈ Ioo 0 δ, (V t).1 = chartVec v.1 (chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1 +
      E.coord (Complex.exp (w t)), E.coord (Complex.exp (w t) * w' t))) {d : ℝ}
    (hdδ : d ∈ Ioo 0 δ) :
    ∀ᶠ t₀ in 𝓝[>] (0 : ℝ), t₀ < d ∧ ∀ X, IsChordEnd ι p Φ Ψ (fun u => α (t₀ + u * (d - t₀)))
      (scaleVec (d - t₀) (V t₀)) X →
        0 < ((punctureSign j N v.1 E.coord θ 0 *
          seg (fun t => vectorFrame j N (V t)) 0 t₀ : ℤˣ) : ℤ) * ((M * g)⁻¹ * X) 1 0 := by
  have hI : Ioc 0 d ⊆ Ioc 0 δ := Ioc_subset_Ioc_right hdδ.2.le
  filter_upwards [hE.start_pos hΨ hΦ hF hdδ.1 (hw'.mono hI) (fun t ht => hd t (hI ht))
    (fun t ht => hpos t (hI ht)) (fun t ht => hrad t (hI ht)) hbot,
    eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t₀ ⟨ht₀d, h⟩ h0
  replace h0 : 0 < t₀ := h0
  refine ⟨ht₀d, fun X hX => ?_⟩
  have ht₀ : t₀ ∈ Ioo 0 δ := ⟨h0, ht₀d.trans hdδ.2⟩
  have h1 := h (scaleVec (d - t₀) (V t₀)) (M⁻¹ * X)
    (coe_scaleVec_chartVec (sub_pos.2 ht₀d).ne' (hV t₀ ht₀))
    (hX.smul hΦ ((spinLifts ι p Ψ).inv_mem hM) fun u hu => by
      rw [hα _ (hI ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩), inv_smul_smul])
  rw [← mul_assoc, ← mul_inv_rev] at h1
  have h2 := E.seg_endFrames hF hw' hd hpos hrad hbot him harg (φ := 0) (U := V) ht₀
    (by rw [hV0, add_zero]) fun t ht => by
      have hq : w' t ≠ 0 := fun e => (hpos t ⟨ht.1, ht.2.trans ht₀.2.le⟩).ne' (by simp [e])
      rw [add_zero]
      exact E.vectorFrame_log (mul_pos (Real.exp_pos _) (norm_pos_iff.2 hq))
        (exp_mul_eq_arg (w t) (w' t)) (hV t ⟨ht.1, ht.2.trans_lt ht₀.2⟩)
  simp only [add_zero] at h2
  rwa [h2]

omit [TopologicalSpace S] in
/-- **The sign at the end of an arc**, read backwards from its puncture: the chords to deep
points, with the frames of the velocity from the puncture on. -/
theorem EndModel.IsGaugeCoord.finish_sign (hE : E.IsGaugeCoord Φ Ψ g) (hΨ : IsSpinor ι j N p D Ψ)
    (hΦ : IsChordField ι p D Φ) (hF : Continuous (vectorFrame j N)) (hM : M ∈ spinLifts ι p Ψ)
    (hw' : ContinuousOn w' (Ioc 0 δ)) (hd : ∀ t ∈ Ioc 0 δ, HasDerivAt w (w' t) t)
    (hpos : ∀ t ∈ Ioc 0 δ, 0 < (w' t).re)
    (hrad : ∀ t ∈ Ioc 0 δ, (w t).re < Real.log E.radius)
    (hα : ∀ t ∈ Ioc 0 δ, α t = M • E.lift (w t))
    (hbot : Tendsto (fun t => (w t).re) (𝓝[>] 0) atBot)
    (him : Tendsto (fun t => (w t).im) (𝓝[>] 0) (𝓝 θ))
    (harg : Tendsto (fun t => Complex.arg (w' t)) (𝓝[>] 0) (𝓝 0))
    (hV0 : vectorFrame j N (V 0) = chartFrame j N v.1 E.coord (0, θ + Real.pi))
    (hV : ∀ t ∈ Ioo 0 δ, (V t).1 = chartVec v.1 (chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1 +
      E.coord (Complex.exp (w t)), E.coord (Complex.exp (w t) * -w' t))) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 δ) :
    ∀ᶠ τ' in 𝓝[>] (0 : ℝ), τ' < τ ∧ ∀ X, IsChordEnd ι p Φ Ψ (fun u => α (τ - u * (τ - τ')))
      (scaleVec (τ - τ') (V τ)) X →
        0 < ((punctureSign j N v.1 E.coord (θ + Real.pi) 0 *
          seg (fun t => vectorFrame j N (V t)) 0 τ : ℤˣ) : ℤ) * ((M * g)⁻¹ * X) 1 1 := by
  filter_upwards [hE.finish_pos hΨ hΦ hF hw' hd hpos hrad hbot ⟨hτ.1, hτ.2.le⟩,
    eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with τ' ⟨hτ', h⟩ h0
  replace h0 : 0 < τ' := h0
  refine ⟨hτ', fun X hX => ?_⟩
  have h1 := h (scaleVec (τ - τ') (V τ)) (M⁻¹ * X)
    (by
      rw [← mul_neg]
      exact coe_scaleVec_chartVec (sub_pos.2 hτ').ne' (hV τ hτ))
    (hX.smul hΦ ((spinLifts ι p Ψ).inv_mem hM) fun u hu => by
      rw [hα _ ⟨by nlinarith [hu.2], by nlinarith [hu.1, hτ.2]⟩, inv_smul_smul])
  rw [← mul_assoc, ← mul_inv_rev] at h1
  have h2 := E.seg_endFrames hF hw' hd hpos hrad hbot him harg (φ := Real.pi) (U := V) hτ hV0
    fun t ht => by
      have hq : w' t ≠ 0 := fun e => (hpos t ⟨ht.1, ht.2.trans hτ.2.le⟩).ne' (by simp [e])
      refine E.vectorFrame_log (mul_pos (Real.exp_pos (w t).re) (norm_pos_iff.2 hq)) ?_
        (hV t ⟨ht.1, ht.2.trans_lt hτ.2⟩)
      rw [mul_neg, exp_mul_eq_arg]
      push_cast
      rw [add_right_comm (((w t).im : ℂ)) (Real.pi : ℂ), add_mul _ (Real.pi : ℂ),
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
  rwa [h2]

variable {H : Puncture ι → ℝ}

/-- **The sign of the value of a vertical band.**  For gauged models the value of a vertical band,
whose core may cross itself, has the sign of a lift of its core. -/
theorem exists_arcBandValue_eq_mul [T2Space Sbar] (hι : IsEmbedding ι)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hΨ : IsSpinor ι j N p D Ψ) (hΦ : IsChordField ι p D Φ)
    (hΓ : IsSpinGroup ι j N p (spinLifts ι p Ψ))
    (E : ∀ v, EndModel ι j N p (spinLifts ι p Ψ) v (H v)) {g : Puncture ι → SL(2, ℝ)}
    (hE : ∀ v, (E v).IsGaugeCoord Φ Ψ (g v)) (hfin : (range ι)ᶜ.Finite) {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β))
    (hvert : ∀ q ∈ bandRect, (β q).1 = (β (q.1, 0)).1) {α : ℝ → ℍ}
    (hα : ContinuousOn α (Ioo 0 1)) (hp : ∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α t)) = (β (t, 0)).1)
    {g₀ g₁ : SL(2, ℝ)} (hr₀ : Tendsto (fun t => g₀⁻¹ • α t) (𝓝[>] 0) atImInfty)
    (hr₁ : Tendsto (fun t => g₁⁻¹ • α t) (𝓝[<] 1) atImInfty) {e : ℤˣ}
    (he : IsArcSign (𝓝[>] 0) (𝓝[<] 1) α g₀ g₁ e) :
    ∃ r : ℝ, 0 ≤ r ∧ arcBandValue E β = ((e : ℤ) : ℂ) * r := by
  have hF : Continuous (vectorFrame j N) := continuous_immersionFrame hj hN hinj htr
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect := by
    obtain ⟨-, -, hs, -⟩ := id hβ
    exact hs 0
  set k : ℝ → Sbar := fun t => (β (t, 0)).1
  have hk : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ k (Icc 0 1) :=
    contMDiff_fst.comp_contMDiffOn (hsm.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ))
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun t ht => core_mem_bandRect ht)
  obtain ⟨-, -, v₀, v₁, e₀, e₁, -⟩ := exists_isArcData (E := E) hι hfin hΓ hβ
  obtain ⟨V, hVc, hVk, hflat⟩ := exists_flatten hj hN hinj htr hβ hvert
  have hV : ∀ t ∈ Ioo (0 : ℝ) 1, (V t).1 =
      (⟨k t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k t (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar) := fun t ht => by
    rw [hVk t (Ioo_subset_Icc_self ht), (hasMFDerivAt_core hsm ht).2]
  -- the two ends
  set k' : ℝ → Sbar := fun t => k (1 - t)
  have hk' : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ k' (Icc 0 1) :=
    hk.comp (f := fun t : ℝ => 1 - t) (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hv₀ : k 0 = v₀.1 := e₀.symm
  have hv₁ : k' 0 = v₁.1 := by simpa [k', k] using e₁.symm
  have hd₀ := hasDerivWithinAt_chart_core hsm (c := fun t => t) (c' := 1)
    (hasDerivWithinAt_id _ _) (mapsTo_id _)
  have hd₁ := hasDerivWithinAt_chart_core hsm (c := fun t => 1 - t) (c' := -1)
    ((hasDerivWithinAt_id _ _).const_sub 1) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [one_smul] at hd₀
  simp only [sub_zero] at hd₁
  rw [neg_one_smul ℝ] at hd₁
  change HasDerivWithinAt (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) (k 0) (k t)) _ _ _ at hd₀
  have hd₁' : HasDerivWithinAt (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) (k' 0) (k' t))
      (-(coreVelocity β 1).1) (Icc 0 1) 0 := by
    rw [show k' 0 = (β (1, 0)).1 by simp [k', k]]
    exact hd₁
  rw [hv₀] at hd₀
  rw [hv₁] at hd₁'
  have h01 : ∀ t ∈ Icc (0 : ℝ) 1, (coreVelocity β t).1 ≠ 0 := fun t ht e => by
    have h := (V t).2
    rw [hVk t ht] at h
    exact h e
  have hu := uniqueDiffOn_Icc zero_lt_one (0 : ℝ) (left_mem_Icc.2 zero_le_one)
  obtain ⟨δ₀, θ₀, w₀, w₀', M₀, hδ₀, -, hδ₀', hM₀, hw₀', H₀, hbot₀, him₀, harg₀, ⟨a₀, ha₀, hθ₀⟩,
      hvec₀⟩ := (E v₀).exists_logEnd hΓ hι.injective hk hv₀
    (by rw [hd₀.derivWithin hu]; exact h01 0 (left_mem_Icc.2 zero_le_one)) (α := α) hh
    (hα.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
    fun t ht => hp t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨δ₁, θ₁, w₁, w₁', M₁, hδ₁, -, hδ₁', hM₁, hw₁', H₁, hbot₁, him₁, harg₁, ⟨a₁, ha₁, hθ₁⟩,
      hvec₁⟩ := (E v₁).exists_logEnd hΓ hι.injective hk' hv₁
    (by rw [hd₁'.derivWithin hu]; exact neg_ne_zero.2 (h01 1 (right_mem_Icc.2 zero_le_one)))
    (α := fun t => α (1 - t)) hh
    (hα.comp (Continuous.continuousOn (by fun_prop))
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    fun t ht => hp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hvel₀ : (coreVelocity β 0).1 = a₀ • planeDir (E v₀).coord θ₀ :=
    (hd₀.derivWithin hu).symm.trans hθ₀
  have hvel₁ : (coreVelocity β 1).1 = a₁ • planeDir (E v₁).coord (θ₁ + Real.pi) := by
    rw [planeDir_add_pi, smul_neg, ← hθ₁, hd₁'.derivWithin hu, neg_neg]
  -- the value
  set G₀ := M₀ * g v₀
  set G₁ := M₁ * g v₁
  set A := G₀⁻¹ * G₁
  set σ : ℤˣ := seg (fun t => vectorFrame j N (V t)) 0 1 *
    punctureSign j N v₀.1 (E v₀).coord θ₀ 0 * punctureSign j N v₁.1 (E v₁).coord (θ₁ + Real.pi) 0
  have hval : arcBandValue E β =
      ((((σ : ℤ) : ℝ) * ((√(H v₀))⁻¹ * (√(H v₁))⁻¹ * A 1 0) : ℝ) : ℂ) := by
    have hdata : IsArcData E β
        (((punctureSign j N v₀.1 (E v₀).coord (θ₀ + 0) (endSlope β 0) : ℤˣ) : ℤ) •
            mobVec M₀ (E v₀).vec,
          ((punctureSign j N v₁.1 (E v₁).coord (θ₁ + Real.pi) (endSlope β 1) : ℤˣ) : ℤ) •
            mobVec M₁ (E v₁).vec) :=
      ⟨α, v₀, v₁, e₀, e₁, hα, hp, hvec₀ _ _, hvec₁ _ _⟩
    have hs := hflat (E v₀).coord (E v₁).coord θ₀ (θ₁ + Real.pi) a₀ a₁ ha₀ ha₁ hvel₀ hvel₁
    rw [← e₀, ← e₁] at hs
    have hsm : ∀ (σ : ℤˣ) (X Y : ℝ × ℝ), vecDet ((σ : ℤ) • X) Y = ((σ : ℤ) : ℝ) * vecDet X Y ∧
        vecDet X ((σ : ℤ) • Y) = ((σ : ℤ) : ℝ) * vecDet X Y := fun σ X Y => by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> constructor <;> simp [vecDet] <;> ring
    rw [arcBandValue_eq hΓ hι.injective hinj htr hdata]
    dsimp only
    rw [(hsm _ _ _).1, (hsm _ _ _).2, (hE v₀).vec_eq, (hE v₁).vec_eq, ← cuspVec_mul,
      ← cuspVec_mul, vecDet_cuspVec, add_zero]
    simp only [σ, ← hs]
    push_cast
    ring
  -- the lifts near the ends
  have hrev : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(((continuous_const (y := (1 : ℝ))).sub continuous_id).tendsto' 1 0
      (sub_self _)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => sub_pos.2 (show t < 1 from ht)⟩
  have hrev' : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨(((continuous_const (y := (1 : ℝ))).sub continuous_id).tendsto' 0 1
      (sub_zero _)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => sub_lt_self _ (show 0 < t from ht)⟩
  have hrise₀ : Tendsto (fun t => G₀⁻¹ • α t) (𝓝[>] 0) atImInfty := by
    refine ((hE v₀).tendsto.comp (tendsto_comap_iff.2 hbot₀)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hδ₀] with t ht
    simp only [Function.comp_apply, G₀, (H₀ t ht).2.2.2.2, mul_inv_rev, mul_smul, inv_smul_smul]
  have hrise₁ : Tendsto (fun t => G₁⁻¹ • α (1 - t)) (𝓝[>] 0) atImInfty := by
    refine ((hE v₁).tendsto.comp (tendsto_comap_iff.2 hbot₁)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hδ₁] with t ht
    simp only [Function.comp_apply, G₁, (H₁ t ht).2.2.2.2, mul_inv_rev, mul_smul, inv_smul_smul]
  have hrise₁' : Tendsto (fun t => G₁⁻¹ • α t) (𝓝[<] 1) atImInfty :=
    (hrise₁.comp hrev).congr fun t => by simp
  replace he := he.of_coord (lower_left_eq_zero_of_tendsto hrise₀ hr₀)
    (lower_left_eq_zero_of_tendsto hrise₁' hr₁)
  have hk0 := hk.mono Ioo_subset_Icc_self
  -- the velocity read backwards
  have hV0 : vectorFrame j N (V 0) = chartFrame j N v₀.1 (E v₀).coord (0, θ₀) := by
    rw [vectorFrame, hVk 0 (left_mem_Icc.2 zero_le_one), hvel₀,
      show ((β (0, 0)).1 : Sbar) = v₀.1 from e₀.symm, ← chartVec_center]
    rw [immersionFrame_chartVec_smul ha₀, chartFrame, map_zero, add_zero]
  have hV1 : vectorFrame j N (V (1 - 0)) =
      chartFrame j N v₁.1 (E v₁).coord (0, θ₁ + Real.pi) := by
    rw [sub_zero, vectorFrame, hVk 1 (right_mem_Icc.2 zero_le_one), hvel₁,
      show ((β (1, 0)).1 : Sbar) = v₁.1 from e₁.symm, ← chartVec_center]
    rw [immersionFrame_chartVec_smul ha₁, chartFrame, map_zero, add_zero]
  have hm₀ : ∀ t ∈ Ioo 0 δ₀, (V t).1 = chartVec v₀.1
      (chartAt (EuclideanSpace ℝ (Fin 2)) v₀.1 v₀.1 + (E v₀).coord (Complex.exp (w₀ t)),
        (E v₀).coord (Complex.exp (w₀ t) * w₀' t)) := fun t ht => by
    rw [hV t ⟨ht.1, by linarith [ht.2]⟩]
    exact ((E v₀).velocity_log (fun t ht => (H₀ t ht).1) (fun t ht => (H₀ t ht).2.2.1)
      (fun t ht => (H₀ t ht).2.2.2.1) ht).2
  have hm₁ : ∀ t ∈ Ioo 0 δ₁, (V (1 - t)).1 = chartVec v₁.1
      (chartAt (EuclideanSpace ℝ (Fin 2)) v₁.1 v₁.1 + (E v₁).coord (Complex.exp (w₁ t)),
        (E v₁).coord (Complex.exp (w₁ t) * -w₁' t)) := fun t ht => by
    obtain ⟨-, h⟩ := (E v₁).velocity_log (fun t ht => (H₁ t ht).1) (fun t ht => (H₁ t ht).2.2.1)
      (fun t ht => (H₁ t ht).2.2.2.1) ht
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) k (1 - t) :=
      (hasMFDerivAt_core hsm ⟨by linarith [ht.2], by linarith [ht.1]⟩).1
    have hf : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have e : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k' t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k (1 - t) (-1 : ℝ) := by
      show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (k ∘ fun t : ℝ => 1 - t) t (1 : ℝ) = _
      rw [mfderiv_comp t hd (mdifferentiableAt_iff_differentiableAt.2 hf.differentiableAt),
        mfderiv_eq_fderiv]
      exact congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k (1 - t))
        (by rw [hf.hasFDerivAt.fderiv]; exact one_smul ℝ (-1 : ℝ))
    rw [hV (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, mul_neg, map_neg]
    have h0 : (⟨k (1 - t), -mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k (1 - t) (1 : ℝ)⟩ :
        TangentBundle (𝓡 2) Sbar) = ⟨k' t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k' t (1 : ℝ)⟩ :=
      Bundle.TotalSpace.ext rfl (heq_of_eq
        ((map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k (1 - t)) (1 : ℝ)).symm.trans e.symm))
    have h' := h0.trans h
    have hneg := congrArg (fun X : TangentBundle (𝓡 2) Sbar =>
      (⟨X.1, -X.2⟩ : TangentBundle (𝓡 2) Sbar)) h'
    simp only [neg_neg] at hneg
    exact hneg.trans (Bundle.TotalSpace.ext rfl (heq_of_eq (map_neg _ _).symm))
  -- the times
  obtain ⟨d₀, he, hd₀⟩ := (he.and (Ioo_mem_nhdsGT hδ₀)).exists
  obtain ⟨t₀, ⟨he, ht₀δ, hstart⟩, ht₀0⟩ := ((he.and ((hE v₀).start_sign hΨ hΦ hF hM₀ hw₀'
    (fun t ht => (H₀ t ht).1) (fun t ht => (H₀ t ht).2.1) (fun t ht => (H₀ t ht).2.2.1)
    (fun t ht => (H₀ t ht).2.2.2.2) hbot₀ him₀ harg₀ hV0 hm₀ hd₀)).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  replace ht₀0 : 0 < t₀ := ht₀0
  obtain ⟨τ, he, hτI⟩ := ((hrev'.eventually he).and (Ioo_mem_nhdsGT
    (lt_min hδ₁ (show 0 < 1 - d₀ by linarith [hd₀.2])))).exists
  obtain ⟨hτδ, hτd⟩ := lt_min_iff.1 hτI.2
  obtain ⟨τ', ⟨he, hττ', hfinish⟩, hτ'0⟩ := (((hrev'.eventually he).and ((hE v₁).finish_sign hΨ hΦ
    hF hM₁ hw₁' (fun t ht => (H₁ t ht).1) (fun t ht => (H₁ t ht).2.1)
    (fun t ht => (H₁ t ht).2.2.1) (fun t ht => (H₁ t ht).2.2.2.2) hbot₁ him₁ harg₁
    (V := fun t => V (1 - t)) hV1 hm₁ ⟨hτI.1, hτδ⟩)).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  replace hτ'0 : 0 < τ' := hτ'0
  set s₁ := 1 - τ
  set t₁ := 1 - τ'
  have hs₁ : d₀ < s₁ := by simp only [s₁]; linarith
  have ht₁ : s₁ < t₁ ∧ t₁ < 1 := ⟨by simp only [s₁, t₁]; linarith, by simp only [t₁]; linarith⟩
  obtain ⟨ε, ⟨⟨R₀, R, R₁, M, kR₀, kR, kR₁, kM, hpos⟩, hne⟩, hε⟩ := ((he.and
    (eventually_forall_ne hΦ hk0 hα hp hV ht₀0 (ht₁.1.trans ht₁.2))).and
      (Ioo_mem_nhdsGT (lt_min (sub_pos.2 ht₀δ) (sub_pos.2 ht₁.1)))).exists
  obtain ⟨hε₀, hε₁⟩ := lt_min_iff.1 hε.2
  have ht₀s : t₀ ≤ s₁ := ht₀δ.le.trans hs₁.le
  -- the chord ends at the two ends
  obtain ⟨Q, hQ⟩ : ∃ Q, IsChordEnd ι p Φ Ψ (fun u => α (t₀ + u * (t₀ + ε - t₀)))
      (scaleVec (t₀ + ε - t₀) (V t₀)) Q := by
    obtain ⟨Q, -, h⟩ := exists_chordFamily hΨ hΦ hF hk0 hα hp hVc hV (le_refl (0 : ℝ))
      (s := fun _ => t₀) (t := fun _ => t₀ + ε) continuousOn_const continuousOn_const
      (fun _ _ => ⟨ht₀0, by linarith [hε.1], by linarith [ht₁.2]⟩)
      fun _ _ => hne t₀ ⟨le_rfl, ht₀s⟩
    exact ⟨_, (h 0 (left_mem_Icc.2 le_rfl)).2⟩
  set m := seg (fun t => vectorFrame j N (V t)) t₀ s₁
  have hMs := hQ.follow hΨ hΦ hF hk0 hα hp hVc hV (show t₀ + ε ≤ d₀ by linarith)
    (s := fun _ => t₀) (t := fun x => x) continuousOn_const continuousOn_id
    (fun x hx => ⟨ht₀0, by linarith [hx.1, hε.1], by linarith [hx.2, ht₁.2, ht₁.1]⟩)
    (fun x hx y hy => (EndModel.lift_ne (fun t ht => (H₀ t ht).1) (fun t ht => (H₀ t ht).2.1)
      (fun t ht => (H₀ t ht).2.2.1) (fun t ht => (H₀ t ht).2.2.2.2)
      ⟨ht₀0, (ht₀δ.trans hd₀.2).le⟩ ⟨ht₀0.trans hy.1, (hy.2.trans hx.2).trans hd₀.2.le⟩
      hy.1).symm) kR₀
  have hMd := hQ.follow hΨ hΦ hF hk0 hα hp hVc hV ht₀s (s := fun x => x) (t := fun x => x + ε)
    continuousOn_id (by fun_prop)
    (fun x hx => ⟨ht₀0.trans_le hx.1, by linarith [hε.1], by linarith [hx.2, ht₁.2]⟩) hne kR
  have hMe := hMd.follow hΨ hΦ hF hk0 hα hp hVc hV (show s₁ + ε ≤ t₁ by linarith)
    (s := fun _ => s₁) (t := fun x => x) continuousOn_const continuousOn_id
    (fun x hx => ⟨ht₀0.trans_le ht₀s, by linarith [hx.1, hε.1], hx.2.trans_lt ht₁.2⟩)
    (fun x hx y hy => by
      have hy1 : 1 - y ∈ Ioc 0 δ₁ := ⟨by linarith [hy.2, hx.2, ht₁.2],
        by linarith [hy.1, hτδ, show s₁ = 1 - τ from rfl]⟩
      have h := EndModel.lift_ne (α := fun t => α (1 - t)) (fun t ht => (H₁ t ht).1)
        (fun t ht => (H₁ t ht).2.1) (fun t ht => (H₁ t ht).2.2.1) (fun t ht => (H₁ t ht).2.2.2.2)
        hy1 ⟨hτI.1, hτδ.le⟩ (by linarith [hy.1, show s₁ = 1 - τ from rfl])
      simpa using h) kR₁
  simp only [seg, segValue_self, map_one, one_mul] at hMs hMe
  have p₁ := hstart _ hMs
  have p₄ := hfinish (R₁ * (signMatrix m * (R * Q))) (by
    have hτs : t₁ - s₁ = τ - τ' := by simp only [s₁, t₁]; ring
    rw [← hτs]
    refine hMe.congr hΦ fun u _ => congrArg α ?_
    simp only [s₁, t₁]
    ring)
  -- the whole sign
  have hord := ordConnected_Icc (a := (0 : ℝ)) (b := 1)
  have hc : ContinuousOn (fun t => vectorFrame j N (V t)) (Icc 0 1) := hF.comp_continuousOn hVc
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have mt : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀0.le, by linarith [ht₁.1, ht₁.2]⟩
  have ms : s₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₀0.le.trans ht₀s, (ht₁.1.trans ht₁.2).le⟩
  have hback : seg (fun t => vectorFrame j N (V (1 - t))) 0 τ =
      seg (fun t => vectorFrame j N (V t)) 1 s₁ := by
    have h := segValue_comp (φ := spin) (η := spider) (a := 0) (b := τ) (s := Icc (0 : ℝ) 1)
      hord hc (θ := fun t : ℝ => 1 - t) (by fun_prop) (fun t ht => by
        rw [uIcc_of_le hτI.1.le] at ht
        exact ⟨by linarith [ht.2, ms.1, show s₁ = 1 - τ from rfl], by linarith [ht.1]⟩)
    rwa [sub_zero] at h
  have hσ : σ = punctureSign j N v₀.1 (E v₀).coord θ₀ 0 *
      seg (fun t => vectorFrame j N (V t)) 0 t₀ * m *
      (punctureSign j N v₁.1 (E v₁).coord (θ₁ + Real.pi) 0 *
        seg (fun t => vectorFrame j N (V (1 - t))) 0 τ) := by
    rw [hback]
    simp only [σ, m, seg, ← segValue_mul_segValue (φ := spin) (η := spider) hord hc m0 mt m1,
      ← segValue_mul_segValue (φ := spin) (η := spider) hord hc mt ms m1,
      segValue_symm (φ := spin) (η := spider) (fun t => vectorFrame j N (V t)) s₁ 1,
      Int.units_inv_eq_self]
    ac_rfl
  replace hpos : 0 < ((e : ℤ) : ℝ) * (A 1 0 * (G₀⁻¹ * (R₀ * Q)) 1 0 *
      (G₁⁻¹ * R₁ * (R * Q)) 1 1) := by
    have hc := hQ.carries
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hc
    rw [mul_assoc G₁⁻¹]
    rcases hc.eq_or_eq_neg kM Complex.I_ne_zero with e' | e' <;> rw [e']
    · exact hpos
    · simp only [mul_neg, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_mul, neg_neg]
      exact hpos
  rw [← mul_assoc (M₁ * g v₁)⁻¹, entry_mul_signMatrix_mul] at p₄
  have key : 0 < ((e : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * A 1 0) := by
    have h := mul_pos (mul_pos p₁ p₄) hpos
    refine pos_of_mul_pos_left (b := ((G₀⁻¹ * (R₀ * Q)) 1 0 * (G₁⁻¹ * R₁ * (R * Q)) 1 1) ^ 2)
      (lt_of_lt_of_eq h ?_) (sq_nonneg _)
    rw [hσ]
    simp only [G₀, G₁]
    push_cast
    ring
  refine ⟨((e : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * ((√(H v₀))⁻¹ * (√(H v₁))⁻¹ * A 1 0)), ?_, ?_⟩
  · rw [mul_left_comm (((σ : ℤ) : ℝ)), mul_left_comm]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
      (inv_nonneg.2 (Real.sqrt_nonneg _))) key.le
  · rw [hval]
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp

/-- The models `E` give to vertical bands the signs of the lifts of their cores. -/
def AreSigned {Γ : Subgroup SL(2, ℝ)} (E : ∀ v, EndModel ι j N p Γ v (H v)) : Prop :=
  ∀ β : ℝ × ℝ → Sbar × ℝ, IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β) →
    (∀ q ∈ bandRect, (β q).1 = (β (q.1, 0)).1) →
    ∀ α : ℝ → ℍ, ContinuousOn α (Ioo 0 1) → (∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α t)) = (β (t, 0)).1) →
    ∀ g₀ g₁ : SL(2, ℝ), Tendsto (fun t => g₀⁻¹ • α t) (𝓝[>] 0) atImInfty →
      Tendsto (fun t => g₁⁻¹ • α t) (𝓝[<] 1) atImInfty →
    ∀ e : ℤˣ, IsArcSign (𝓝[>] 0) (𝓝[<] 1) α g₀ g₁ e →
      ∃ r : ℝ, 0 ≤ r ∧ arcBandValue E β = ((e : ℤ) : ℂ) * r

/-- **Gauged models.**  After changing the signs of some vectors of end models, all vertical bands
have the signs of the lifts of their cores. -/
theorem exists_areSigned [T2Space Sbar] (hι : IsEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hD : IsDirectionTransfer ι p D) (hΨ : IsSpinor ι j N p D Ψ)
    (hΓ : IsSpinGroup ι j N p (spinLifts ι p Ψ))
    (E : ∀ v, EndModel ι j N p (spinLifts ι p Ψ) v (H v)) :
    ∃ E' : ∀ v, EndModel ι j N p (spinLifts ι p Ψ) v (H v), AreSigned E' := by
  obtain ⟨Φ, hΦ⟩ := hD.exists_chordField
  have hF : Continuous (vectorFrame j N) := continuous_immersionFrame hj hN hinj htr
  have hg : ∀ v, ∃ E' : EndModel ι j N p (spinLifts ι p Ψ) v (H v),
      ∃ g, E'.IsGaugeCoord Φ Ψ g := fun v => by
    obtain ⟨g, h | h⟩ := (E v).exists_isGaugeCoord_or_neg hΨ hΦ hF
    exacts [⟨_, g, h⟩, ⟨_, g, h⟩]
  choose E' g hE using hg
  exact ⟨E', fun β hβ hvert α hα hp g₀ g₁ h₀ h₁ e he => exists_arcBandValue_eq_mul hι hj hN hinj
    htr hΨ hΦ hΓ E' hE hfin hβ hvert hα hp h₀ h₁ he⟩

/-- **Bands without curls**: a vertical band whose core has a lift without double points has a
nonnegative value. -/
theorem AreSigned.nonneg_of_injOn [T2Space Sbar] {Γ : Subgroup SL(2, ℝ)}
    {E : ∀ v, EndModel ι j N p Γ v (H v)} (hE : AreSigned E) (hι : IsEmbedding ι)
    (hfin : (range ι)ᶜ.Finite) (hΓ : IsSpinGroup ι j N p Γ)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    {β : ℝ × ℝ → Sbar × ℝ} (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β))
    (hvert : ∀ q ∈ bandRect, (β q).1 = (β (q.1, 0)).1)
    (hα : ∀ α : ℝ → ℍ, ContinuousOn α (Ioo 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α t)) = (β (t, 0)).1) → InjOn α (Ioo 0 1)) :
    ∃ r : ℝ, 0 ≤ r ∧ arcBandValue E β = (r : ℂ) := by
  obtain ⟨u, hu⟩ := exists_isArcData (E := E) hι hfin hΓ hβ
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect := by
    obtain ⟨-, -, hs, -⟩ := id hβ
    exact hs 0
  obtain ⟨α, v₀, v₁, g₀, g₁, -, -, hαc, hp, -, -, hu₀, hu₁, h₀, h₁⟩ :=
    hu.exists_cuspCoordinates hΓ.isUniformization
      ((continuous_fst.comp_continuousOn hsm.continuousOn).comp
        (continuous_id.prodMk continuous_const).continuousOn fun t ht => core_mem_bandRect ht)
  by_cases hA : (g₀⁻¹ * g₁) 1 0 = 0
  · refine ⟨0, le_rfl, ?_⟩
    have h0 : vecDet u.1 u.2 = 0 := by
      have hneg : ∀ X Y : ℝ × ℝ, vecDet (-X) Y = -vecDet X Y ∧ vecDet X (-Y) = -vecDet X Y :=
        fun X Y => by constructor <;> simp only [vecDet, Prod.fst_neg, Prod.snd_neg] <;> ring
      rcases hu₀ with e | e <;> rcases hu₁ with e' | e' <;> rw [e, e'] <;>
        simp only [hneg, vecDet_cuspVec, hA, mul_zero, neg_zero]
    rw [arcBandValue_eq hΓ hι.injective hinj htr hu, h0]
    simp
  · obtain ⟨r, hr, h⟩ := hE β hβ hvert α hαc hp g₀ g₁ h₀ h₁ 1
      (isArcSign_one hαc (hα α hαc hp) h₀ h₁ hA)
    exact ⟨r, hr, by simpa using h⟩

/-- Crossingless arcs have nonnegative real values. -/
theorem AreSigned.nonneg_of_isCrossingless [T2Space Sbar] {Γ : Subgroup SL(2, ℝ)}
    {E : ∀ v, EndModel ι j N p Γ v (H v)} (hE : AreSigned E) (hι : IsEmbedding ι)
    (hfin : (range ι)ᶜ.Finite) (hΓ : IsSpinGroup ι j N p Γ)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    {L : Link (range ι)ᶜ} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (hL : L.IsCrossingless c a) (i : Fin m) :
    ∃ r : ℝ, 0 ≤ r ∧ arcBandValue E (a i) = (r : ℂ) := by
  obtain ⟨hP, -, -, hvert, hsimple⟩ := hL
  have hA := hP.isArcParam i
  refine hE.nonneg_of_injOn hι hfin hΓ hinj htr (IsLinkParam.single_rect hP i) (hvert i)
    fun α _ hp s hs t ht e => ?_
  have hs' := Ioo_subset_Icc_self hs
  have hmem : (a i (s, 0)).1 ∈ range ι := ⟨_, hp s hs⟩
  have he : a i (s, 0) = a i (t, 0) :=
    hsimple _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hs'⟩))
      _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (Ioo_subset_Icc_self ht)⟩))
      ((hp s hs).symm.trans ((congrArg (fun z => ι (p z)) e).trans (hp t ht)))
      fun hn => hn hmem
  exact congrArg Prod.fst (hA.injOn (core_mem_bandRect hs')
    (core_mem_bandRect (Ioo_subset_Icc_self ht)) he)

end Skein.RogerYang.Classical
