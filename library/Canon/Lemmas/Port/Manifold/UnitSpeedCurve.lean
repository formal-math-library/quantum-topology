import Canon.Lemmas.Port.Notions.TQFT.Extended.Submanifold
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-dimensional submanifolds run through at unit speed

Near each point a one-dimensional submanifold of an inner product space has a parametrisation by
arc length. A curve of unit speed in the submanifold is, in such a parametrisation, a translation
or a reflection, so it is determined by a point and its velocity there. If the submanifold is
closed in a complete space such curves extend to the whole line, and then they cover a component,
either periodically or as a closed embedding of the line.

## Main results

* `IsSubmanifold.exists_isUnitCurve`: a curve of unit speed on the line through each point;
* `IsUnitCurve.range_eq_connectedComponentIn`: its image is the component of any of its points;
* `IsUnitCurve.periodic_or_injective`: it is injective or periodic with a least period;
* `IsUnitCurve.tendsto_cocompact`: if injective, it leaves every compact set.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E} {p : E}
  {γ δ : ℝ → E} {I : Set ℝ}

/-- A smooth curve of unit speed in `S`, defined on `I`. -/
structure IsUnitCurve (S : Set E) (γ : ℝ → E) (I : Set ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ γ I
  mapsTo : MapsTo γ I S
  norm_deriv : ∀ t ∈ I, ‖deriv γ t‖ = 1

/-- A parametrisation by arc length of the part of `S` in an open set, with its retraction. -/
structure UnitSpeedChart (S : Set E) where
  /-- The half length. -/
  radius : ℝ
  /-- The curve. -/
  curve : ℝ → E
  /-- The arc length. -/
  coord : E → ℝ
  /-- The open set. -/
  source : Set E
  radius_pos : 0 < radius
  isOpen_source : IsOpen source
  isUnitCurve : IsUnitCurve S curve (Ioo (-radius) radius)
  mapsTo_source : MapsTo curve (Ioo (-radius) radius) source
  contDiffOn_coord : ContDiffOn ℝ ∞ coord source
  coord_mem : MapsTo coord source (Ioo (-radius) radius)
  coord_curve : ∀ s ∈ Ioo (-radius) radius, coord (curve s) = s
  curve_coord : ∀ q ∈ S ∩ source, curve (coord q) = q

namespace IsSubmanifold

/-- Every point is the middle of a parametrisation by arc length. -/
theorem exists_unitSpeedChart (hS : IsSubmanifold 1 S) (hp : p ∈ S) :
    ∃ c : UnitSpeedChart S, p ∈ c.source ∧ c.coord p = 0 := by
  obtain ⟨c, hc⟩ := hS p hp
  let ι : ℝ → Fin 1 → ℝ := fun x _ ↦ x
  have hι : ∀ y : Fin 1 → ℝ, ι (y 0) = y := fun y ↦ funext fun i ↦ by
    rw [Fin.fin_one_eq_zero i]
  have hιd : ∀ x, HasDerivAt ι (fun _ ↦ (1 : ℝ)) x := fun x ↦
    hasDerivAt_pi.2 fun _ ↦ hasDerivAt_id x
  set D : Set ℝ := ι ⁻¹' c.domain
  have hιc : Continuous ι := continuous_pi fun _ ↦ continuous_id
  have hD : IsOpen D := c.isOpen_domain.preimage hιc
  set u : ℝ → E := c.param ∘ ι
  have hu : ContDiffOn ℝ ∞ u D :=
    c.contDiffOn_param.comp (contDiff_pi.2 fun _ ↦ contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have hud : ∀ x ∈ D, deriv u x ≠ 0 := fun x hx h0 ↦ by
    rw [((c.differentiableAt_param hx).hasFDerivAt.comp_hasDerivAt x (hιd x)).deriv] at h0
    have h1 := c.fderiv_coord_param hx fun _ ↦ (1 : ℝ)
    rw [h0, map_zero] at h1
    exact zero_ne_one (congrFun h1 0)
  set g : ℝ → ℝ := fun x ↦ ‖deriv u x‖
  have hg : ContDiffOn ℝ ∞ g D := (hu.deriv_of_isOpen hD (m := ∞) le_rfl).norm ℝ hud
  set x₀ : ℝ := c.coord p 0
  have hx₀ : x₀ ∈ D := by
    show ι x₀ ∈ c.domain
    rw [hι]
    exact c.coord_mem p hc
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hD x₀ hx₀
  set J : Set ℝ := Metric.ball x₀ ρ
  have hJD : J ⊆ D := hρD
  set σ : ℝ → ℝ := fun x ↦ ∫ t in x₀..x, g t
  have hσd : ∀ x ∈ J, HasDerivAt σ (g x) x := fun x hx ↦ by
    have hsub : uIcc x₀ x ⊆ D :=
      ((convex_ball x₀ ρ).ordConnected.uIcc_subset (Metric.mem_ball_self hρ) hx).trans hJD
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.continuousOn.mono hsub).intervalIntegrable
      (hg.continuousOn.stronglyMeasurableAtFilter hD x (hJD hx))
      (hg.continuousOn.continuousAt (hD.mem_nhds (hJD hx)))
  have hσ : ContDiffOn ℝ ∞ σ J := (contDiffOn_infty_iff_deriv_of_isOpen Metric.isOpen_ball).2
    ⟨fun x hx ↦ (hσd x hx).differentiableAt.differentiableWithinAt,
      (hg.mono hJD).congr fun x hx ↦ (hσd x hx).deriv⟩
  have hx₀J : x₀ ∈ J := Metric.mem_ball_self hρ
  have hgpos : ∀ x ∈ J, 0 < g x := fun x hx ↦ norm_pos_iff.2 (hud x (hJD hx))
  have hσat : ∀ x ∈ J, ContDiffAt ℝ ∞ σ x := fun x hx ↦
    hσ.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hf := (hσd x₀ hx₀J).hasFDerivAt_equiv (hgpos x₀ hx₀J).ne'
  set e := (hσat x₀ hx₀J).toOpenPartialHomeomorph σ hf (by simp)
  have he : ⇑e = σ := (hσat x₀ hx₀J).toOpenPartialHomeomorph_coe hf (by simp)
  have hex₀ : x₀ ∈ e.source := (hσat x₀ hx₀J).mem_toOpenPartialHomeomorph_source hf (by simp)
  have h0T : (0 : ℝ) ∈ e.target ∩ e.symm ⁻¹' J := by
    have h0 : e x₀ = 0 := by rw [he]; exact intervalIntegral.integral_same
    exact h0 ▸ ⟨e.map_source hex₀, by rw [mem_preimage, e.left_inv hex₀]; exact hx₀J⟩
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1
    (e.isOpen_inter_preimage_symm Metric.isOpen_ball) 0 h0T
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hrT
  have hτ : ∀ s ∈ Ioo (-r) r, HasDerivAt e.symm (g (e.symm s))⁻¹ s ∧
      ContDiffAt ℝ ∞ e.symm s := fun s hs ↦ by
    have hd : HasDerivAt e (g (e.symm s)) (e.symm s) := he ▸ hσd _ (hrT hs).2
    exact ⟨e.hasDerivAt_symm (hrT hs).1 (hgpos _ (hrT hs).2).ne' hd,
      e.contDiffAt_symm_deriv (hgpos _ (hrT hs).2).ne' (hrT hs).1 hd
        (he ▸ hσat _ (hrT hs).2)⟩
  set T : Set ℝ := (J ∩ e.source) ∩ σ ⁻¹' Ioo (-r) r with hTdef
  have hT : IsOpen T := (hσ.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (Metric.isOpen_ball.inter e.open_source) isOpen_Ioo
  have hcoord : ContDiffOn ℝ ∞ (fun q ↦ c.coord q 0) c.source :=
    (contDiffOn_pi.1 c.contDiffOn_coord) 0
  have hsymT : ∀ s ∈ Ioo (-r) r, e.symm s ∈ T := fun s hs ↦
    ⟨⟨(hrT hs).2, e.map_target (hrT hs).1⟩, by
      show σ (e.symm s) ∈ Ioo (-r) r
      rw [← congrFun he, e.right_inv (hrT hs).1]; exact hs⟩
  have hparam : ∀ x ∈ J, c.coord (u x) = ι x := fun x hx ↦ c.coord_param _ (hJD hx)
  refine ⟨{ radius := r
            curve := u ∘ e.symm
            coord := fun q ↦ σ (c.coord q 0)
            source := c.source ∩ (fun q ↦ c.coord q 0) ⁻¹' T
            radius_pos := hr
            isOpen_source := hcoord.continuousOn.isOpen_inter_preimage c.isOpen_source hT
            isUnitCurve := ⟨?_, ?_, ?_⟩
            mapsTo_source := ?_
            contDiffOn_coord := ?_
            coord_mem := fun q hq ↦ hq.2.2
            coord_curve := ?_
            curve_coord := ?_ }, ⟨hc, ⟨hx₀J, hex₀⟩, ?_⟩, intervalIntegral.integral_same⟩
  · exact fun s hs ↦ ((hu.contDiffAt (hD.mem_nhds (hJD (hrT hs).2))).comp s
      (hτ s hs).2).contDiffWithinAt
  · exact fun s hs ↦ (c.param_mem _ (hJD (hrT hs).2)).1
  · intro s hs
    have hx := (hrT hs).2
    rw [((((hu.differentiableOn (by simp)) _ (hJD hx)).differentiableAt
      (hD.mem_nhds (hJD hx))).hasDerivAt.scomp s (hτ s hs).1).deriv, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos (hgpos _ hx)]
    exact inv_mul_cancel₀ (hgpos _ hx).ne'
  · intro s hs
    refine ⟨(c.param_mem _ (hJD (hrT hs).2)).2, ?_⟩
    show c.coord (u (e.symm s)) 0 ∈ T
    rw [hparam _ (hrT hs).2]
    exact hsymT s hs
  · exact hσ.comp (hcoord.mono inter_subset_left) fun q hq ↦ hq.2.1.1
  · intro s hs
    show σ (c.coord (u (e.symm s)) 0) = s
    rw [hparam _ (hrT hs).2, ← he]
    exact e.right_inv (hrT hs).1
  · rintro q ⟨hq, hqc, hqT⟩
    show u (e.symm (σ (c.coord q 0))) = q
    rw [← he, e.left_inv hqT.1.2]
    show c.param (ι (c.coord q 0)) = q
    rw [hι, c.param_coord q ⟨hq, hqc⟩]
  · show σ x₀ ∈ Ioo (-r) r
    simp [σ, hr]

end IsSubmanifold

namespace IsUnitCurve

/-- The restriction to a smaller open set has unit speed. -/
theorem mono (h : IsUnitCurve S γ I) {J : Set ℝ} (hJ : J ⊆ I) : IsUnitCurve S γ J :=
  ⟨h.contDiffOn.mono hJ, h.mapsTo.mono hJ subset_rfl, fun t ht ↦ h.norm_deriv t (hJ ht)⟩

theorem differentiableAt (h : IsUnitCurve S γ I) (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    DifferentiableAt ℝ γ t :=
  ((h.contDiffOn.differentiableOn (by simp)) t ht).differentiableAt (hI.mem_nhds ht)

/-- The reversed curve has unit speed. -/
theorem comp_neg (h : IsUnitCurve S γ I) (hI : IsOpen I) :
    IsUnitCurve S (fun t ↦ γ (-t)) (Neg.neg ⁻¹' I) where
  contDiffOn := h.contDiffOn.comp contDiff_neg.contDiffOn (mapsTo_preimage _ _)
  mapsTo t ht := h.mapsTo ht
  norm_deriv t ht := by
    have hd : HasDerivAt (fun t ↦ γ (-t)) ((-1 : ℝ) • deriv γ (-t)) t :=
      (h.differentiableAt hI (ht : -t ∈ I)).hasDerivAt.scomp t (hasDerivAt_neg t)
    rw [hd.deriv, norm_smul, norm_neg, norm_one, one_mul]
    exact h.norm_deriv _ ht

/-- In a parametrisation by arc length a curve of unit speed is a translation or a reflection. -/
theorem exists_coord_eq (h : IsUnitCurve S γ I) (c : UnitSpeedChart S) (hI : IsOpen I)
    (hI' : IsPreconnected I) {t : ℝ} (ht : t ∈ I) (hU : MapsTo γ I c.source) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ deriv γ t = σ • deriv c.curve (c.coord (γ t)) ∧
      EqOn (fun x ↦ c.coord (γ x)) (fun x ↦ σ * (x - t) + c.coord (γ t)) I := by
  set a : ℝ → ℝ := fun x ↦ c.coord (γ x)
  have ha : ContDiffOn ℝ ∞ a I := c.contDiffOn_coord.comp h.contDiffOn hU
  have hd : ∀ x ∈ I, deriv γ x = deriv a x • deriv c.curve (a x) := fun x hx ↦ by
    have hm : a x ∈ Ioo (-c.radius) c.radius := c.coord_mem (hU hx)
    have h1 : HasDerivAt (c.curve ∘ a) (deriv a x • deriv c.curve (a x)) x :=
      (c.isUnitCurve.differentiableAt isOpen_Ioo hm).hasDerivAt.scomp x
        (((ha.differentiableOn (by simp)) x hx).differentiableAt (hI.mem_nhds hx)).hasDerivAt
    exact (h1.congr_of_eventuallyEq (eventuallyEq_of_mem (hI.mem_nhds hx)
      fun y hy ↦ (c.curve_coord _ ⟨h.mapsTo hy, hU hy⟩).symm)).deriv
  have habs : ∀ x ∈ I, deriv a x = 1 ∨ deriv a x = -1 := fun x hx ↦ by
    have := congrArg norm (hd x hx)
    rw [h.norm_deriv x hx, norm_smul, c.isUnitCurve.norm_deriv _ (c.coord_mem (hU hx)), mul_one,
      Real.norm_eq_abs] at this
    exact abs_eq zero_le_one |>.1 this.symm
  have hconst : ∀ x ∈ I, deriv a x = deriv a t := fun x hx ↦ by
    by_contra hne
    have hc : ContinuousOn (deriv a) I := ha.continuousOn_deriv_of_isOpen hI (by simp)
    have h0 : ∃ y ∈ I, deriv a y = 0 := by
      rcases habs x hx with h₁ | h₁ <;> rcases habs t ht with h₂ | h₂
      · exact absurd (h₁.trans h₂.symm) hne
      · exact hI'.intermediate_value ht hx hc (by simp [h₁, h₂])
      · exact hI'.intermediate_value hx ht hc (by simp [h₁, h₂])
      · exact absurd (h₁.trans h₂.symm) hne
    obtain ⟨y, hy, hy0⟩ := h0
    rcases habs y hy with h₁ | h₁ <;> simp [h₁] at hy0
  refine ⟨deriv a t, habs t ht, hd t ht, hI.eqOn_of_deriv_eq hI' (ha.differentiableOn (by simp))
    ((((differentiable_id.sub_const t).const_mul _).add_const _).differentiableOn) ?_ ht
      (by simp [a])⟩
  intro x hx
  simpa using hconst x hx

/-- Curves of unit speed with the same position and velocity at one time are equal. -/
theorem eqOn (hS : IsSubmanifold 1 S) (h : IsUnitCurve S γ I) (h' : IsUnitCurve S δ I)
    (hI : IsOpen I) (hI' : IsPreconnected I) {t : ℝ} (ht : t ∈ I) (h₀ : γ t = δ t)
    (h₁ : deriv γ t = deriv δ t) : EqOn γ δ I := by
  let A : Set ℝ := {x ∈ I | γ x = δ x ∧ deriv γ x = deriv δ x}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun x hx ↦ by
    obtain ⟨c, hc, hc0⟩ := hS.exists_unitSpeedChart (h.mapsTo hx.1)
    have hev : ∀ᶠ y in 𝓝 x, y ∈ I ∧ γ y ∈ c.source ∧ δ y ∈ c.source :=
      (hI.eventually_mem hx.1).and <|
        ((h.differentiableAt hI hx.1).continuousAt.eventually (c.isOpen_source.mem_nhds hc)).and
          ((h'.differentiableAt hI hx.1).continuousAt.eventually
            (c.isOpen_source.mem_nhds (hx.2.1 ▸ hc)))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hB : Metric.ball x η ⊆ I := fun y hy ↦ (hball y hy).1
    obtain ⟨s, hs, hds, hes⟩ := (h.mono hB).exists_coord_eq c Metric.isOpen_ball
      (convex_ball x η).isPreconnected (Metric.mem_ball_self hη) fun y hy ↦ (hball y hy).2.1
    obtain ⟨s', hs', hds', hes'⟩ := (h'.mono hB).exists_coord_eq c Metric.isOpen_ball
      (convex_ball x η).isPreconnected (Metric.mem_ball_self hη) fun y hy ↦ (hball y hy).2.2
    have hcurve : deriv c.curve (c.coord (γ x)) ≠ 0 := fun e ↦ by
      simpa [e] using c.isUnitCurve.norm_deriv _ (c.coord_mem hc)
    have hss : s = s' := by
      rw [hx.2.2, hds', ← hx.2.1] at hds
      exact (smul_left_injective ℝ hcurve hds).symm
    have heq : EqOn γ δ (Metric.ball x η) := fun y hy ↦ by
      rw [← c.curve_coord _ ⟨h.mapsTo (hB hy), (hball y hy).2.1⟩,
        ← c.curve_coord _ ⟨h'.mapsTo (hB hy), (hball y hy).2.2⟩]
      have e₁ : c.coord (γ y) = s * (y - x) + c.coord (γ x) := hes hy
      have e₂ : c.coord (δ y) = s' * (y - x) + c.coord (δ x) := hes' hy
      rw [e₁, e₂, hss, hx.2.1]
    filter_upwards [Metric.ball_mem_nhds x hη] with y hy
    exact ⟨hB hy, heq hy,
      (eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy) heq).deriv_eq⟩
  have hsub : I ⊆ A := hI'.subset_of_closure_inter_subset hA ⟨t, ht, ht, h₀, h₁⟩ <| by
    rintro x ⟨hxA, hx⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 hxA
    refine ⟨hx, ?_, ?_⟩
    · exact tendsto_nhds_unique_of_eventuallyEq
        ((h.differentiableAt hI hx).continuousAt.mono_left nhdsWithin_le_nhds)
        ((h'.differentiableAt hI hx).continuousAt.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun y (hy : y ∈ A) ↦ hy.2.1)
    · exact tendsto_nhds_unique_of_eventuallyEq
        (((h.contDiffOn.continuousOn_deriv_of_isOpen hI (by simp)).continuousAt
          (hI.mem_nhds hx)).mono_left nhdsWithin_le_nhds)
        (((h'.contDiffOn.continuousOn_deriv_of_isOpen hI (by simp)).continuousAt
          (hI.mem_nhds hx)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun y (hy : y ∈ A) ↦ hy.2.2)
  exact fun x hx ↦ (hsub hx).2.1

variable [CompleteSpace E]

/-- A curve of unit speed extends beyond a finite upper end. -/
theorem exists_extend (hS : IsSubmanifold 1 S) (hcl : IsClosed S) {a b : ℝ} (hab : a < b)
    (h : IsUnitCurve S γ (Ioo a b)) :
    ∃ r > 0, ∃ δ, IsUnitCurve S δ (Ioo a (b + r)) ∧ EqOn δ γ (Ioo a b) := by
  have hlip : LipschitzOnWith 1 γ (Ioo a b) :=
    (convex_Ioo a b).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x hx ↦ h.differentiableAt isOpen_Ioo hx) fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnnorm, h.norm_deriv x hx]; simp
  have := right_nhdsWithin_Ioo_neBot hab
  obtain ⟨q, hq⟩ : ∃ q, Tendsto γ (𝓝[Ioo a b] b) (𝓝 q) :=
    cauchy_map_iff_exists_tendsto.1
      ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hlip.uniformContinuousOn
        (le_principal_iff.2 self_mem_nhdsWithin))
  have hqS : q ∈ S := hcl.mem_of_tendsto hq (eventually_nhdsWithin_of_forall fun x hx ↦ h.mapsTo hx)
  obtain ⟨c, hc, hc0⟩ := hS.exists_unitSpeedChart hqS
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ x ∈ Metric.ball b η ∩ Ioo a b, γ x ∈ c.source := by
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hq (c.isOpen_source.mem_nhds hc))
    exact ⟨η, hη, fun x hx ↦ hsub hx⟩
  set t₁ := max a (b - min η c.radius) with ht₁def
  have ht₁ : t₁ < b := max_lt hab (by linarith [lt_min hη c.radius_pos])
  have hJU : MapsTo γ (Ioo t₁ b) c.source := fun x hx ↦ hη' x
    ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;>
        linarith [hx.1, hx.2, le_max_right a (b - min η c.radius), min_le_left η c.radius],
      (le_max_left _ _).trans_lt hx.1, hx.2⟩
  have hJI : Ioo t₁ b ⊆ Ioo a b := Ioo_subset_Ioo_left (le_max_left _ _)
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 ht₁
  obtain ⟨σ, hσ, -, he⟩ :=
    (h.mono hJI).exists_coord_eq c isOpen_Ioo isPreconnected_Ioo hm hJU
  have hval : σ * (b - m) + c.coord (γ m) = 0 := by
    have := right_nhdsWithin_Ioo_neBot ht₁
    rw [← hc0]
    refine tendsto_nhds_unique (l := 𝓝[Ioo t₁ b] b)
      (f := fun x ↦ σ * (x - m) + c.coord (γ m)) ?_ ?_
    · exact (((continuous_id.sub continuous_const).const_mul σ).add continuous_const).continuousAt
        |>.mono_left nhdsWithin_le_nhds
    · exact (((c.contDiffOn_coord.continuousOn.continuousAt (c.isOpen_source.mem_nhds hc)).tendsto.comp
        (hq.mono_left (nhdsWithin_mono _ hJI))).congr' (eventually_nhdsWithin_of_forall he))
  have hform : ∀ x ∈ Ioo t₁ b, γ x = c.curve (σ * (x - b)) := fun x hx ↦ by
    rw [← c.curve_coord _ ⟨h.mapsTo (hJI hx), hJU hx⟩]
    have e : c.coord (γ x) = σ * (x - m) + c.coord (γ m) := he hx
    rw [e]
    congr 1
    linarith
  have hmem : ∀ x ∈ Ioo t₁ (b + c.radius), σ * (x - b) ∈ Ioo (-c.radius) c.radius := fun x hx ↦ by
    have h1 : -c.radius < x - b := by
      linarith [hx.1, le_max_right a (b - min η c.radius), min_le_right η c.radius]
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hx.2]
  set δ : ℝ → E := fun x ↦ if x < b then γ x else c.curve (σ * (x - b)) with hδ
  have heq₁ : ∀ x < b, δ =ᶠ[𝓝 x] γ := fun x hx ↦
    eventuallyEq_of_mem (Iio_mem_nhds hx) fun y (hy : y < b) ↦ if_pos hy
  have heq₂ : ∀ x ∈ Ioo t₁ (b + c.radius), δ =ᶠ[𝓝 x] fun y ↦ c.curve (σ * (y - b)) :=
    fun x hx ↦ eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
      by_cases hyb : y < b
      · exact (if_pos hyb).trans (hform y ⟨hy.1, hyb⟩)
      · exact if_neg hyb
  have hlate : ∀ x ∈ Ioo a (b + c.radius), ¬ x < b → x ∈ Ioo t₁ (b + c.radius) :=
    fun x hx hxb ↦ ⟨ht₁.trans_le (not_lt.1 hxb), hx.2⟩
  refine ⟨c.radius, c.radius_pos, δ, ⟨?_, ?_, ?_⟩, fun x hx ↦ if_pos hx.2⟩
  · intro x hx
    by_cases hxb : x < b
    · exact ((h.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ⟨hx.1, hxb⟩)).congr_of_eventuallyEq
        (heq₁ x hxb)).contDiffWithinAt
    · have hx' := hlate x hx hxb
      exact (((c.isUnitCurve.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (hmem x hx'))).comp x
        (by fun_prop)).congr_of_eventuallyEq (heq₂ x hx')).contDiffWithinAt
  · intro x hx
    by_cases hxb : x < b
    · simpa [hδ, hxb] using h.mapsTo ⟨hx.1, hxb⟩
    · simpa [hδ, hxb] using c.isUnitCurve.mapsTo (hmem x (hlate x hx hxb))
  · intro x hx
    by_cases hxb : x < b
    · rw [(heq₁ x hxb).deriv_eq]
      exact h.norm_deriv x ⟨hx.1, hxb⟩
    · have hx' := hlate x hx hxb
      have hd : HasDerivAt (fun y ↦ σ * (y - b)) σ x := by
        simpa using ((hasDerivAt_id x).sub_const b).const_mul σ
      have hd' : HasDerivAt (fun y ↦ c.curve (σ * (y - b)))
          (σ • deriv c.curve (σ * (x - b))) x :=
        (c.isUnitCurve.differentiableAt isOpen_Ioo (hmem x hx')).hasDerivAt.scomp x hd
      rw [(heq₂ x hx').deriv_eq, hd'.deriv,
        norm_smul, c.isUnitCurve.norm_deriv _ (hmem x hx'), mul_one]
      rcases hσ with rfl | rfl <;> simp

omit [CompleteSpace E] in
/-- Curves on nested symmetric intervals through one position and velocity glue. -/
theorem exists_glue (hS : IsSubmanifold 1 S) (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) {v : E}
    (h : ∀ x ∈ I, ∃ b, |x| < b ∧
      ∃ γ, IsUnitCurve S γ (Ioo (-b) b) ∧ γ 0 = p ∧ deriv γ 0 = v) :
    ∃ δ, IsUnitCurve S δ I ∧ δ 0 = p ∧ deriv δ 0 = v := by
  classical
  choose b hb γ hγ hγ0 hγv using h
  let δ : ℝ → E := fun x ↦ if hx : x ∈ I then γ x hx x else p
  have heq : ∀ x (hx : x ∈ I), ∀ᶠ y in 𝓝 x, y ∈ I → δ y = γ x hx y := fun x hx ↦ by
    filter_upwards [continuous_abs.continuousAt.eventually (Iio_mem_nhds (hb x hx))] with y hy hyI
    simp only [δ, dif_pos hyI]
    have hm : 0 < min (b x hx) (b y hyI) :=
      lt_min ((abs_nonneg x).trans_lt (hb x hx)) ((abs_nonneg y).trans_lt (hb y hyI))
    have hy' : |y| < min (b x hx) (b y hyI) := lt_min hy (hb y hyI)
    exact ((hγ y hyI).mono (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))).eqOn
      hS ((hγ x hx).mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)))
      isOpen_Ioo isPreconnected_Ioo ⟨neg_lt_zero.2 hm, hm⟩ ((hγ0 y hyI).trans (hγ0 x hx).symm)
      ((hγv y hyI).trans (hγv x hx).symm) (abs_lt.1 hy')
  have heq' : ∀ x (hx : x ∈ I), δ =ᶠ[𝓝 x] γ x hx := fun x hx ↦
    ((heq x hx).and (hI.eventually_mem hx)).mono fun _ hy ↦ hy.1 hy.2
  refine ⟨δ, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩, ?_, ?_⟩
  · exact (((hγ x hx).contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.1 (hb x hx))))
      |>.congr_of_eventuallyEq (heq' x hx)).contDiffWithinAt
  · simpa [δ, hx] using (hγ x hx).mapsTo (abs_lt.1 (hb x hx))
  · rw [(heq' x hx).deriv_eq]
    exact (hγ x hx).norm_deriv x (abs_lt.1 (hb x hx))
  · simp [δ, h0, hγ0]
  · rw [(heq' 0 h0).deriv_eq, hγv]

end IsUnitCurve

namespace IsSubmanifold

variable [CompleteSpace E]

/-- Through each point of a closed one-dimensional submanifold runs a curve of unit speed defined
on the line. -/
theorem exists_isUnitCurve (hS : IsSubmanifold 1 S) (hcl : IsClosed S) (hp : p ∈ S) :
    ∃ γ : ℝ → E, IsUnitCurve S γ univ ∧ γ 0 = p := by
  obtain ⟨c, hc, hc0⟩ := hS.exists_unitSpeedChart hp
  have hcp : c.curve 0 = p := hc0 ▸ c.curve_coord p ⟨hp, hc⟩
  let P : Set ℝ := {b | ∃ γ, IsUnitCurve S γ (Ioo (-b) b) ∧ γ 0 = p ∧ deriv γ 0 = deriv c.curve 0}
  have hP : c.radius ∈ P := ⟨c.curve, c.isUnitCurve, hcp, rfl⟩
  suffices hunb : ¬ BddAbove P by
    obtain ⟨γ, hγ, h0, -⟩ := IsUnitCurve.exists_glue (v := deriv c.curve 0) hS isOpen_univ
      (mem_univ _) fun x _ ↦ by
        obtain ⟨b, hb, hxb⟩ := not_bddAbove_iff.1 hunb |x|
        exact ⟨b, hxb, hb⟩
    exact ⟨γ, hγ, h0⟩
  intro hbdd
  set B := sSup P
  have hB : 0 < B := c.radius_pos.trans_le (le_csSup hbdd hP)
  obtain ⟨γ, hγ, h0, h1⟩ := IsUnitCurve.exists_glue (p := p) (v := deriv c.curve 0) hS
    (isOpen_Ioo (a := -B) (b := B)) ⟨neg_lt_zero.2 hB, hB⟩ fun x hx ↦ by
      obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup ⟨_, hP⟩ (abs_lt.2 hx)
      exact ⟨b, hxb, hb⟩
  obtain ⟨r, hr, δ, hδ, hδγ⟩ := hγ.exists_extend hS hcl (by linarith)
  have hneg : Neg.neg ⁻¹' Ioo (-B) (B + r) = Ioo (-(B + r)) B := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hδn := hδ.comp_neg isOpen_Ioo
  rw [hneg] at hδn
  obtain ⟨r', hr', δ', hδ', hδ'δ⟩ := hδn.exists_extend hS hcl (by linarith)
  have hn := hδ'.comp_neg isOpen_Ioo
  have hm : 0 < min r r' := lt_min hr hr'
  have hsub : Ioo (-(B + min r r')) (B + min r r') ⊆ Neg.neg ⁻¹' Ioo (-(B + r)) (B + r') := by
    intro x hx
    simp only [mem_preimage, mem_Ioo] at hx ⊢
    constructor <;> linarith [min_le_left r r', min_le_right r r']
  have hev : (fun t ↦ δ' (-t)) =ᶠ[𝓝 0] γ := by
    filter_upwards [Ioo_mem_nhds (show -B < 0 by linarith) hB] with t ht
    rw [hδ'δ (show -t ∈ Ioo (-(B + r)) B from ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
    simp only [neg_neg]
    exact hδγ ht
  have hmem : B + min r r' ∈ P :=
    ⟨_, hn.mono hsub, hev.eq_of_nhds.trans h0, hev.deriv_eq.trans h1⟩
  linarith [le_csSup hbdd hmem]

end IsSubmanifold

namespace IsUnitCurve

variable (hS : IsSubmanifold 1 S) (h : IsUnitCurve S γ univ)
include hS h

omit hS in
theorem continuous : Continuous γ :=
  continuousOn_univ.1 h.contDiffOn.continuousOn

/-- Near a point of the image a smooth function gives the time of each point. -/
theorem exists_local_inverse (t : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ U τ, IsOpen U ∧ γ t ∈ U ∧ ContDiffOn ℝ ∞ τ U ∧ τ (γ t) = t ∧
      ∀ q ∈ S ∩ U, τ q ∈ Metric.ball t e ∧ γ (τ q) = q := by
  obtain ⟨c, hc, hc0⟩ := hS.exists_unitSpeedChart (h.mapsTo (mem_univ t))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((h.continuous.continuousAt.eventually (c.isOpen_source.mem_nhds hc)).and
      (Metric.ball_mem_nhds t he))
  obtain ⟨σ, hσ, -, he'⟩ := (h.mono (subset_univ (Metric.ball t η))).exists_coord_eq c
    Metric.isOpen_ball (convex_ball t η).isPreconnected (Metric.mem_ball_self hη)
    fun x hx ↦ (hball x hx).1
  refine ⟨c.source ∩ c.coord ⁻¹' Ioo (-η) η, fun q ↦ t + σ * c.coord q,
    c.contDiffOn_coord.continuousOn.isOpen_inter_preimage c.isOpen_source isOpen_Ioo,
    ⟨hc, by simp [hc0, hη]⟩,
    contDiffOn_const.add (contDiffOn_const.mul (c.contDiffOn_coord.mono inter_subset_left)),
    by simp [hc0], fun q hq ↦ ?_⟩
  have hm : t + σ * c.coord q ∈ Metric.ball t η := by
    have hq' : c.coord q ∈ Ioo (-η) η := hq.2.2
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul]
    rcases hσ with rfl | rfl <;> simpa [abs_lt] using hq'
  refine ⟨(hball _ hm).2, ?_⟩
  have e : c.coord (γ (t + σ * c.coord q)) = σ * (t + σ * c.coord q - t) + c.coord (γ t) := he' hm
  rw [← c.curve_coord _ ⟨h.mapsTo (mem_univ _), (hball _ hm).1⟩, e, hc0]
  conv_rhs => rw [← c.curve_coord q ⟨hq.1, hq.2.1⟩]
  congr 1
  rcases hσ with rfl | rfl <;> ring

/-- Near a point of the image the submanifold consists of the images of the nearby times. -/
theorem exists_isOpen_inter_subset (t : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ U, IsOpen U ∧ γ t ∈ U ∧ S ∩ U ⊆ γ '' Metric.ball t e :=
  let ⟨U, τ, hU, ht, _, _, hτ⟩ := h.exists_local_inverse hS t he
  ⟨U, hU, ht, fun q hq ↦ ⟨τ q, (hτ q hq).1, (hτ q hq).2⟩⟩

/-- The points of the submanifold near a limit of the image are in the image. -/
theorem mem_range_of_mem_closure {q : E} (hqS : q ∈ S) (hq : q ∈ closure (range γ)) :
    q ∈ range γ := by
  obtain ⟨c, hc, hc0⟩ := hS.exists_unitSpeedChart hqS
  obtain ⟨_, hU, t, rfl⟩ := mem_closure_iff.1 hq c.source c.isOpen_source hc
  have hv : c.coord (γ t) ∈ Ioo (-c.radius) c.radius := c.coord_mem hU
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h.continuous.continuousAt.eventually (c.isOpen_source.mem_nhds hU))
  obtain ⟨σ, hσ, hd, -⟩ := (h.mono (subset_univ (Metric.ball t η))).exists_coord_eq c
    Metric.isOpen_ball (convex_ball t η).isPreconnected (Metric.mem_ball_self hη) hball
  set J : Set ℝ := (fun x ↦ σ * (x - t) + c.coord (γ t)) ⁻¹' Ioo (-c.radius) c.radius with hJ
  have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  have hJo : IsOpen J := isOpen_Ioo.preimage (by fun_prop)
  have hJp : IsPreconnected J := by
    refine (Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_)
    have := convex_Ioo (-c.radius) c.radius hx hy ha hb hab
    simp only [hJ, mem_preimage, smul_eq_mul] at this ⊢
    convert this using 1
    linear_combination (σ * t - c.coord (γ t)) * hab
  have hd' : ∀ x ∈ J, HasDerivAt (fun x ↦ c.curve (σ * (x - t) + c.coord (γ t)))
      (σ • deriv c.curve (σ * (x - t) + c.coord (γ t))) x := fun x hx ↦
    (c.isUnitCurve.differentiableAt isOpen_Ioo hx).hasDerivAt.scomp x
      (by simpa using (((hasDerivAt_id x).sub_const t).const_mul σ).add_const (c.coord (γ t)))
  have hu : IsUnitCurve S (fun x ↦ c.curve (σ * (x - t) + c.coord (γ t))) J :=
    ⟨fun x hx ↦ ((c.isUnitCurve.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds hx)).comp x
      (by fun_prop)).contDiffWithinAt, fun x hx ↦ c.isUnitCurve.mapsTo hx, fun x hx ↦ by
      rw [(hd' x hx).deriv, norm_smul, c.isUnitCurve.norm_deriv _ hx]
      rcases hσ with rfl | rfl <;> simp⟩
  have htJ : t ∈ J := by simpa [hJ] using hv
  have heq := (h.mono (subset_univ J)).eqOn hS hu hJo hJp htJ
    (by simp [c.curve_coord _ ⟨h.mapsTo (mem_univ t), hU⟩])
    (by rw [(hd' t htJ).deriv, hd]; simp)
  have hm : t - σ * c.coord (γ t) ∈ J := by
    show σ * (t - σ * c.coord (γ t) - t) + c.coord (γ t) ∈ Ioo (-c.radius) c.radius
    rw [show σ * (t - σ * c.coord (γ t) - t) = -(σ * σ * c.coord (γ t)) by ring, hsq]
    simp [c.radius_pos]
  refine ⟨t - σ * c.coord (γ t), (heq hm).trans ?_⟩
  show c.curve _ = q
  rw [show σ * (t - σ * c.coord (γ t) - t) = -(σ * σ * c.coord (γ t)) by ring, hsq]
  simpa [hc0] using c.curve_coord q ⟨hqS, hc⟩

/-- The image of the line is closed when the submanifold is. -/
theorem isClosed_range (hcl : IsClosed S) : IsClosed (range γ) :=
  isClosed_of_closure_subset fun _ hq ↦ h.mem_range_of_mem_closure hS
    (hcl.closure_subset_iff.2 (range_subset_iff.2 fun s ↦ h.mapsTo (mem_univ s)) hq) hq

/-- The image of the line is a component of the submanifold. -/
theorem range_eq_connectedComponentIn (t : ℝ) : range γ = connectedComponentIn S (γ t) := by
  classical
  refine ((isPreconnected_range h.continuous).subset_connectedComponentIn
    (mem_range_self t) (range_subset_iff.2 fun s ↦ h.mapsTo (mem_univ s))).antisymm fun q hq ↦ ?_
  choose U hUo hU hUs using fun s ↦ h.exists_isOpen_inter_subset hS s one_pos
  have hsub := connectedComponentIn_subset S (γ t)
  by_contra hne
  obtain ⟨r, hr, hr₁, hr₂⟩ := isPreconnected_connectedComponentIn (⋃ s, U s) (closure (range γ))ᶜ
    (isOpen_iUnion hUo) isClosed_closure.isOpen_compl
    (fun r hr ↦ if hrc : r ∈ closure (range γ) then
      let ⟨s, hs⟩ := h.mem_range_of_mem_closure hS (hsub hr) hrc
      Or.inl (mem_iUnion.2 ⟨s, hs ▸ hU s⟩) else Or.inr hrc)
    ⟨γ t, mem_connectedComponentIn (h.mapsTo (mem_univ t)), mem_iUnion.2 ⟨t, hU t⟩⟩
    ⟨q, hq, fun hc ↦ hne (h.mem_range_of_mem_closure hS (hsub hq) hc)⟩
  obtain ⟨s, hs⟩ := mem_iUnion.1 hr₁
  exact hr₂ (subset_closure (image_subset_range _ _ (hUs s ⟨hsub hr, hs⟩)))

/-- A coincidence of two times makes the difference a period. -/
theorem periodic_sub {s t : ℝ} (hst : γ s = γ t) : Periodic γ (t - s) := by
  have hγ : ∀ x, HasDerivAt γ (deriv γ x) x := fun x ↦
    (h.differentiableAt isOpen_univ (mem_univ x)).hasDerivAt
  have hn : ∀ x, ‖deriv γ x‖ = 1 := fun x ↦ h.norm_deriv x (mem_univ x)
  obtain ⟨c, hc, -⟩ := hS.exists_unitSpeedChart (h.mapsTo (mem_univ s))
  have hdir : ∀ x, γ x = γ s → deriv γ x = deriv c.curve (c.coord (γ s)) ∨
      deriv γ x = -deriv c.curve (c.coord (γ s)) := fun x hx ↦ by
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (h.continuous.continuousAt.eventually (c.isOpen_source.mem_nhds (hx ▸ hc : γ x ∈ c.source)))
    obtain ⟨σ, hσ, hd, -⟩ := (h.mono (subset_univ (Metric.ball x η))).exists_coord_eq c
      Metric.isOpen_ball (convex_ball x η).isPreconnected (Metric.mem_ball_self hη) hball
    rw [hx] at hd
    rcases hσ with rfl | rfl
    · exact Or.inl (by simpa using hd)
    · exact Or.inr (by simpa using hd)
  have hsign : deriv γ t = deriv γ s ∨ deriv γ t = -deriv γ s := by
    rcases hdir s rfl with e | e <;> rcases hdir t hst.symm with e' | e' <;> simp [e, e']
  rcases hsign with e | e
  · have hd : ∀ x, HasDerivAt (fun x ↦ γ (x + (t - s))) (deriv γ (x + (t - s))) x := fun x ↦
      (hγ _).comp_add_const x (t - s)
    have hu : IsUnitCurve S (fun x ↦ γ (x + (t - s))) univ :=
      ⟨h.contDiffOn.comp (by fun_prop) (mapsTo_univ _ _), fun x _ ↦ h.mapsTo (mem_univ _),
        fun x _ ↦ by rw [(hd x).deriv, hn]⟩
    exact fun x ↦ hu.eqOn hS h isOpen_univ isPreconnected_univ (mem_univ s)
      (by simp [hst.symm]) (by rw [(hd s).deriv]; simp [e]) (mem_univ x)
  · have hd : ∀ x, HasDerivAt (fun x ↦ γ (s + t - x)) (-deriv γ (s + t - x)) x := fun x ↦
      (hγ _).comp_const_sub (s + t) x
    have hu : IsUnitCurve S (fun x ↦ γ (s + t - x)) univ :=
      ⟨h.contDiffOn.comp (by fun_prop) (mapsTo_univ _ _), fun x _ ↦ h.mapsTo (mem_univ _),
        fun x _ ↦ by rw [(hd x).deriv, norm_neg, hn]⟩
    have heq := hu.eqOn hS h isOpen_univ isPreconnected_univ (mem_univ s)
      (by simp [hst.symm]) (by rw [(hd s).deriv]; simp [e])
    have hm := (eventuallyEq_of_mem (isOpen_univ.mem_nhds (mem_univ ((s + t) / 2))) heq).deriv_eq
    rw [(hd _).deriv, show s + t - (s + t) / 2 = (s + t) / 2 by ring] at hm
    have h2 : (2 : ℝ) • deriv γ ((s + t) / 2) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 hm.symm
    exact absurd (hn ((s + t) / 2))
      (by simp [(smul_eq_zero.1 h2).resolve_left (two_ne_zero (α := ℝ))])

/-- A curve of unit speed on the line is injective or periodic with a least period. -/
theorem periodic_or_injective :
    Injective γ ∨ ∃ T > 0, Periodic γ T ∧ InjOn γ (Ico 0 T) := by
  refine or_iff_not_imp_left.2 fun hi ↦ ?_
  obtain ⟨s, t, hst, hne⟩ := not_injective_iff.1 hi
  obtain ⟨T₀, hT₀, hp₀⟩ : ∃ T > 0, Periodic γ T := by
    rcases hne.lt_or_gt with hlt | hlt
    · exact ⟨t - s, by linarith, h.periodic_sub hS hst⟩
    · exact ⟨s - t, by linarith, h.periodic_sub hS hst.symm⟩
  obtain ⟨c, hc, hc0⟩ := hS.exists_unitSpeedChart (h.mapsTo (mem_univ (0 : ℝ)))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h.continuous.continuousAt.eventually (c.isOpen_source.mem_nhds hc))
  obtain ⟨σ, hσ, -, he⟩ := (h.mono (subset_univ (Metric.ball (0 : ℝ) η))).exists_coord_eq c
    Metric.isOpen_ball (convex_ball (0 : ℝ) η).isPreconnected (Metric.mem_ball_self hη) hball
  have hlow : ∀ T > 0, Periodic γ T → η ≤ T := fun T hT hp ↦ by
    by_contra hlt
    have hTb : T ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hT]; exact not_le.1 hlt
    have e : c.coord (γ T) = σ * (T - 0) + c.coord (γ 0) := he hTb
    rw [show γ T = γ 0 by simpa using hp 0] at e
    rcases hσ with rfl | rfl <;> linarith
  have hclosed : IsClosed {T | Periodic γ T} := by
    simp only [Periodic, ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq
      (h.continuous.comp (continuous_const.add continuous_id)) continuous_const
  obtain ⟨T, ⟨hT, hTη⟩, hmin⟩ : ∃ T, IsLeast ({T | Periodic γ T} ∩ Ici η) T :=
    ⟨_, (hclosed.inter isClosed_Ici).isLeast_csInf ⟨T₀, hp₀, hlow T₀ hT₀ hp₀⟩
      ⟨η, fun _ hx ↦ hx.2⟩⟩
  have hTpos : 0 < T := hη.trans_le hTη
  have hleast : ∀ T' > 0, Periodic γ T' → T ≤ T' := fun T' hT' hp ↦
    hmin ⟨hp, hlow T' hT' hp⟩
  refine ⟨T, hTpos, hT, fun x hx y hy hxy ↦ ?_⟩
  by_contra hne'
  rcases Ne.lt_or_gt hne' with hlt | hlt
  · linarith [hleast _ (by linarith) (h.periodic_sub hS hxy), hx.1, hy.2]
  · linarith [hleast _ (by linarith) (h.periodic_sub hS hxy.symm), hy.1, hx.2]

/-- An injective curve of unit speed leaves every compact set. -/
theorem tendsto_cocompact (hcl : IsClosed S) (hi : Injective γ) :
    Tendsto γ (cocompact ℝ) (cocompact E) := by
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK ↦ ?_
  choose U hUo hU hUs using fun s ↦ h.exists_isOpen_inter_subset hS s one_pos
  obtain ⟨F, hF⟩ := (hK.inter_right (h.isClosed_range hS hcl)).elim_finite_subcover U hUo
    fun _ ⟨_, s, hs⟩ ↦ mem_iUnion.2 ⟨s, hs ▸ hU s⟩
  filter_upwards [(F.finite_toSet.isCompact_biUnion fun s _ ↦
    isCompact_closedBall s 1).compl_mem_cocompact] with x hx hxK
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hF ⟨hxK, mem_range_self x⟩)
  obtain ⟨y, hy, hyx⟩ := hUs s ⟨h.mapsTo (mem_univ x), hxs⟩
  exact hx (mem_iUnion₂.2 ⟨s, hs, Metric.ball_subset_closedBall (hi hyx ▸ hy)⟩)

end IsUnitCurve

end Port
