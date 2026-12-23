/-
The linearised equation of a holomorphic curve in coordinates in which the curve is a graph.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphChange
import Canon.Lemmas.EmbeddedContact.WeightedCurve.HolomorphicChange
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChart
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Normal fields in other coordinates

A normal field of a holomorphic curve is a function in coordinates in which the curve is
`ℂ × {0}`. We show that it is also a function in coordinates in which the curve is a graph, and that
this function solves the linearised equation for graphs if the field solves that of the curve.

## Main results

* `SeibergWitten.VortexPosition.boxQuaternion_eq_of_boxDeriv_eq`: a vector in two coordinates.
* `SeibergWitten.VortexPosition.IsNormalFunction.fderiv_add_eq`: **the equation for graphs**.
-/

open Complex EmbeddedContact Filter Function Manifold Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open StableMappingClass.Moduli (wirtingerBar)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}

/-- A tangent vector in two coordinates. -/
theorem boxQuaternion_eq_of_boxDeriv_eq {Φ Φ' : ℂ × ℂ → ℝ × Y} {p p' x x' : ℂ × ℂ}
    (h : Φ p = Φ' p') (hd : boxDeriv Φ p x = boxDeriv Φ' p' x') :
    boxQuaternion he Φ p x = boxQuaternion he Φ' p' x' := by
  have h1 {y y' : Y} (h : y = y') (w : EuclideanSpace ℝ (Fin 3)) :
      (he.toBasisAt (mem_univ y)).equivFun w = (he.toBasisAt (mem_univ y')).equivFun w := by
    subst h
    rfl
  have h2 (i : Option (Fin 3)) : boxComponent he Φ p i x = boxComponent he Φ' p' i x' := by
    rcases i with _ | k
    · exact congrArg Prod.fst hd
    · exact congrFun ((h1 (congrArg Prod.snd h) _).trans (congrArg (fun w =>
        (he.toBasisAt (mem_univ (Φ' p').2)).equivFun w.2) hd)) k
  simp only [boxQuaternion, sum_apply, ContinuousLinearMap.smulRight_apply, h2]

variable {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {Z : Set (ℝ × Y)} {Ψ Q : ℂ × ℂ → ℝ × Y}
  {J S S' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {W : Set (ℂ × ℂ)} {f : ℂ → ℂ} {x : ℂ}
  {X : Y → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}

/-- The axis of one of the coordinates is the graph in the others. -/
private theorem exists_axis_eq_graph (h : MovingPath.IsAxisChart he v K Z Ψ J)
    (hQ : IsBox (fun _ => .id ℝ _) W Q fun _ => .id ℝ _) (hW : IsOpen W)
    (hS : ∀ p ∈ W, ∀ u, boxQuaternion he Q p (S p u) =
      imQ (v (Q p).1 (Q p).2) * boxQuaternion he Q p u) (hx : (x, f x) ∈ W) (hΨ : Ψ 0 = Q (x, f x))
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hfZ : ∀ᶠ y in 𝓝 x, Q (y, f y) ∈ Z) :
    ∃ (Θ : ℂ × ℂ → ℂ × ℂ) (τ : ℂ → ℂ), Θ 0 = (x, f x) ∧ τ x = 0 ∧
      (∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ Θ p ∧ Θ p ∈ W ∧ Q (Θ p) = Ψ p ∧
        boxDeriv Ψ p = boxDeriv Q (Θ p) ∘L fderiv ℝ Θ p ∧ Injective (fderiv ℝ Θ p) ∧
          ∀ u, fderiv ℝ Θ p (J p u) = S (Θ p) (fderiv ℝ Θ p u)) ∧
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ τ y ∧ Θ (τ y, 0) = (y, f y)) ∧
      ∀ᶠ ζ in 𝓝 (0 : ℂ), (Θ (ζ, 0)).2 = f (Θ (ζ, 0)).1 := by
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  obtain ⟨Θ, hΘ0, hΘ₁⟩ := h.isBox.exists_change isOpen_ball hQ hW h0 hx hΨ
  have hΘ : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ Θ p ∧ Θ p ∈ W ∧ Q (Θ p) = Ψ p ∧
      boxDeriv Ψ p = boxDeriv Q (Θ p) ∘L fderiv ℝ Θ p ∧ Injective (fderiv ℝ Θ p) ∧
        ∀ u, fderiv ℝ Θ p (J p u) = S (Θ p) (fderiv ℝ Θ p u) := by
    filter_upwards [hΘ₁, isOpen_ball.mem_nhds h0] with p ⟨k1, k2, k3, k4, k5, _⟩ hp
    refine ⟨k1, k2, k3, k4, k5, fun u =>
      boxQuaternion_injective (he := he) (hQ.injective_boxDeriv _ k2) ?_⟩
    have k6 (u : ℂ × ℂ) : boxQuaternion he Q (Θ p) (fderiv ℝ Θ p u) = boxQuaternion he Ψ p u :=
      boxQuaternion_eq_of_boxDeriv_eq k3 (DFunLike.congr_fun k4 u).symm
    rw [hS _ k2, k6, k6, h.boxQuaternion_apply p hp, k3]
  obtain ⟨Θ', hΘ'0, hΘ'⟩ := hQ.exists_change hW h.isBox isOpen_ball hx h0 hΨ.symm
  have hg : ContinuousAt (fun y => (y, f y)) x :=
    continuousAt_id.prodMk hf.self_of_nhds.continuousAt
  set τ : ℂ → ℂ := fun y => (Θ' (y, f y)).1 with hτ
  have hτx : τ x = 0 := by rw [hτ]; simp only [hΘ'0]; rfl
  have h1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun y => Θ' (y, f y)) y ∧ Θ' (y, f y) = (τ y, 0) ∧
      Ψ (τ y, 0) = Q (y, f y) := by
    filter_upwards [hg.eventually hΘ', hf, hfZ] with y k1 k2 k3
    have k4 : (Θ' (y, f y)).2 = 0 := (h.mem_iff _ k1.2.1).1 (by rwa [k1.2.2.1])
    have k5 : Θ' (y, f y) = (τ y, 0) := Prod.ext rfl k4
    refine ⟨k1.1.comp y (contDiffAt_id.prodMk k2), k5, ?_⟩
    rw [← k5, k1.2.2.1]
  have h2 : ContDiffAt ℝ ∞ τ x := h1.self_of_nhds.1.fst
  have h3 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ τ y ∧ Θ (τ y, 0) = (y, f y) := by
    have k1 : Tendsto (fun y => ((τ y, 0) : ℂ × ℂ)) (𝓝 x) (𝓝 0) := by
      have k2 : ContinuousAt (fun y => ((τ y, 0) : ℂ × ℂ)) x :=
        h2.continuousAt.prodMk continuousAt_const
      have k3 := k2.tendsto
      rwa [hτx] at k3
    filter_upwards [h1, k1.eventually hΘ, hg.eventually (hW.eventually_mem hx)] with y k1 k2 k3
    exact ⟨k1.1.fst, hQ.injOn k2.2.1 k3 (k2.2.2.1.trans k1.2.2)⟩
  refine ⟨Θ, τ, hΘ0, hτx, hΘ, h3, ?_⟩
  -- the graph is mapped onto the axis
  have h4 : Injective (fderiv ℝ τ x) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have k1 := hΘ'.self_of_nhds
    have k2 := (k1.1.differentiableAt (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk
      (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)
    have k3 : HasFDerivAt (fun y => ((τ y, 0) : ℂ × ℂ)) _ x :=
      (h2.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const 0 x)
    have k4 := congrArg (fun L => L c) (k2.unique (k3.congr_of_eventuallyEq
      (h1.mono fun y hy => hy.2.1)))
    have k5 : fderiv ℝ Θ' (x, f x) (c, fderiv ℝ f x c) = 0 := by
      refine k4.trans (Prod.ext hc rfl)
    exact congrArg Prod.fst ((injective_iff_map_eq_zero _).1 k1.2.2.2.2.1 _ k5)
  have h5 := (h2.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 h4))
  rw [hτx] at h5
  rw [← h5, eventually_map]
  filter_upwards [h3] with y hy
  rw [hy.2]

/-- A field along the graph in both coordinates. -/
private theorem exists_eq_axis {V : ℝ × Y → ℍ[ℝ]} {g η : ℂ → ℂ} (hg : IsNormalFunction he Ψ J V g)
    (hQ : IsBox X W Q S) (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hη : ∀ᶠ y in 𝓝 x, ∃ c, boxQuaternion he Q (y, f y) (c, fderiv ℝ f y c + η y) = V (Q (y, f y)))
    {Θ : ℂ × ℂ → ℂ × ℂ} (hΘ0 : Θ 0 = (x, f x))
    (hΘ : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ Θ p ∧ Θ p ∈ W ∧ Q (Θ p) = Ψ p ∧
        boxDeriv Ψ p = boxDeriv Q (Θ p) ∘L fderiv ℝ Θ p)
    (hax : ∀ᶠ ζ in 𝓝 (0 : ℂ), (Θ (ζ, 0)).2 = f (Θ (ζ, 0)).1) :
    ∀ᶠ ζ in 𝓝 (0 : ℂ), η (Θ (ζ, 0)).1 = (fderiv ℝ Θ (ζ, 0) (0, g ζ)).2 -
      fderiv ℝ f (Θ (ζ, 0)).1 (fderiv ℝ Θ (ζ, 0) (0, g ζ)).1 := by
  have h1 : Tendsto (fun ζ : ℂ => (ζ, (0 : ℂ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have h2 : Tendsto (fun ζ : ℂ => (Θ (ζ, 0)).1) (𝓝 0) (𝓝 x) := by
    have k1 := (hΘ.self_of_nhds.1.continuousAt.tendsto.comp h1).fst_nhds
    rwa [hΘ0] at k1
  filter_upwards [h1.eventually hΘ, hax.eventually_nhds, h2.eventually hf, h2.eventually hη,
    ball_mem_nhds (0 : ℂ) one_pos] with ζ k1 k2 k3 ⟨c, hc⟩ k5
  obtain ⟨a, ha⟩ := hg.exists_eq ζ k5
  have k6 : Θ (ζ, 0) = ((Θ (ζ, 0)).1, f (Θ (ζ, 0)).1) := Prod.ext rfl k2.self_of_nhds
  set D := fderiv ℝ Θ (ζ, 0)
  have k7 : D (a, g ζ) = (c, fderiv ℝ f (Θ (ζ, 0)).1 c + η (Θ (ζ, 0)).1) := by
    refine boxQuaternion_injective (he := he) (hQ.injective_boxDeriv _ k1.2.1) ?_
    have m1 : boxQuaternion he Ψ (ζ, 0) (a, g ζ) = boxQuaternion he Q (Θ (ζ, 0)) (D (a, g ζ)) :=
      boxQuaternion_eq_of_boxDeriv_eq k1.2.2.1.symm (DFunLike.congr_fun k1.2.2.2 _)
    rw [← k6] at hc
    rw [← m1, ha, hc, k1.2.2.1]
  have k8 : (D (a, 0)).2 = fderiv ℝ f (Θ (ζ, 0)).1 (D (a, 0)).1 := by
    have m1 : HasFDerivAt (fun ζ : ℂ => Θ (ζ, 0)) (D ∘L .inl ℝ ℂ ℂ) ζ :=
      (k1.1.differentiableAt (by simp)).hasFDerivAt.comp ζ (hasFDerivAt_prodMk_left ζ 0)
    exact congrArg (fun L => L a) (m1.snd.unique (((k3.differentiableAt
      (by simp)).hasFDerivAt.comp ζ m1.fst).congr_of_eventuallyEq k2))
  have k9 : D (0, g ζ) = D (a, g ζ) - D (a, 0) := by
    rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]
  rw [k9, k7, Prod.snd_sub, Prod.fst_sub, k8, map_sub]
  exact eq_sub_iff_add_eq'.2 (sub_add_eq_add_sub _ _ _)

/-- **The linearised equation for graphs**: if a normal field of a holomorphic curve solves the
linearised equation, then so does the function that it gives in coordinates in which the curve is
the graph of `f`. -/
theorem IsNormalFunction.fderiv_add_eq (h : MovingPath.IsAxisChart he v K Z Ψ J)
    {V : ℝ × Y → ℍ[ℝ]} {g η : ℂ → ℂ} (hg : IsNormalFunction he Ψ J V g) (hQ : IsBox X W Q S')
    (hW : IsOpen W) (hv1 : ∀ p ∈ W, v (Q p).1 (Q p).2 ⬝ᵥ v (Q p).1 (Q p).2 = 1)
    (hSd : ContDiffOn ℝ ∞ S W) (hS : ∀ p ∈ W, ∀ u, boxQuaternion he Q p (S p u) =
      imQ (v (Q p).1 (Q p).2) * boxQuaternion he Q p u) (hx : (x, f x) ∈ W) (hΨ : Ψ 0 = Q (x, f x))
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hfZ : ∀ᶠ y in 𝓝 x, Q (y, f y) ∈ Z)
    (hη : ∀ᶠ y in 𝓝 x,
      ∃ c, boxQuaternion he Q (y, f y) (c, fderiv ℝ f y c + η y) = V (Q (y, f y))) :
    (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ η y) ∧ fderiv ℝ η x 1 + I * fderiv ℝ η x I =
      fderiv ℝ (fun q : ℂ × ℂ × ℂ => planeTerm (S (x, q.1)) q.2)
        (f x, fderiv ℝ f x 1, fderiv ℝ f x I) (η x, fderiv ℝ η x 1, fderiv ℝ η x I) := by
  obtain ⟨Θ, τ, hΘ0, hτ0, hΘ, hτ, hax⟩ := exists_axis_eq_graph h ⟨hQ.contMDiffOn, hQ.injOn,
    hQ.injective_boxDeriv, contDiffOn_const, fun _ _ _ => rfl⟩ hW hS hx hΨ hf hfZ
  have hR := exists_eq_axis hg hQ hf hη hΘ0
    (hΘ.mono fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩) hax
  have h0 : Tendsto (fun ζ : ℂ => (ζ, (0 : ℂ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have hτc : Tendsto τ (𝓝 x) (𝓝 0) := by
    have k1 := hτ.self_of_nhds.1.continuousAt.tendsto
    rwa [hτ0] at k1
  -- the function is smooth
  have hηs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ η y := by
    have k1 : ∀ᶠ y in 𝓝 x, η y = (fderiv ℝ Θ (τ y, 0) (0, g (τ y))).2 -
        fderiv ℝ f y (fderiv ℝ Θ (τ y, 0) (0, g (τ y))).1 := by
      filter_upwards [hτc.eventually hR, hτ] with y k1 k2
      rwa [k2.2] at k1
    filter_upwards [k1.eventually_nhds, hf, hτ, (h0.comp hτc).eventually hΘ,
      hτc.eventually_mem (ball_mem_nhds (0 : ℂ) one_pos)] with y k1 k2 k3 k4 k5
    have k6 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ Θ (τ y, 0) (0, g (τ y))) y :=
      ((k4.1.fderiv_right (m := ∞) (by simp)).comp y (k3.1.prodMk contDiffAt_const)).clm_apply
        (contDiffAt_const.prodMk ((hg.contDiffOn.contDiffAt (isOpen_ball.mem_nhds k5)).comp y k3.1))
    exact (k6.snd.sub ((k2.fderiv_right (m := ∞) (by simp)).clm_apply k6.fst)).congr_of_eventuallyEq
      k1
  refine ⟨hηs, ?_⟩
  -- a small disc
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 (hf.and hηs)
  have hΘx : Tendsto (fun ζ : ℂ => (Θ (ζ, 0)).1) (𝓝 0) (𝓝 x) := by
    have k1 := (hΘ.self_of_nhds.1.continuousAt.tendsto.comp h0).fst_nhds
    rwa [hΘ0] at k1
  obtain ⟨s₁, hs₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 hΘ
  obtain ⟨s₂, hs₂, h2⟩ := Metric.eventually_nhds_iff_ball.1
    (hax.and (hR.and (hΘx.eventually_mem (hUo.mem_nhds hxU))))
  obtain ⟨s, hs, hs1, hss₁, hss₂⟩ : ∃ s > 0, s ≤ 1 ∧ s ≤ s₁ ∧ s ≤ s₂ :=
    ⟨min 1 (min s₁ s₂), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {r : ℝ} (hr : s ≤ r)
      (hp : p ∈ ball (0 : E) 1) : s • p ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_lt_of_lt_one_right hs hp).trans_le hr
  have hsζ (ζ : ℂ) : s • ((ζ, 0) : ℂ × ℂ) = (s • ζ, 0) := by rw [Prod.smul_mk, smul_zero]
  have hS2 : ∀ p ∈ W, ∀ u, S p (S p u) = -u := fun p hp u => by
    refine boxQuaternion_injective (he := he) (hQ.injective_boxDeriv p hp) ?_
    rw [hS p hp, hS p hp, ← mul_assoc, imQ_mul_self_of_dotProduct_self (hv1 p hp), neg_one_mul,
      map_neg]
  have key := fderiv_add_eq_fderiv_planeTerm hW hSd hS2 (Ψ := fun p => Θ (s • p))
    (J' := fun p => J (s • p)) (h := fun ζ => s⁻¹ • g (s • ζ)) (f := f) (η := η)
    (fun p hp => ((h1 _ (hb hss₁ hp)).1.comp p (contDiffAt_id.const_smul s)).contDiffWithinAt)
    (fun p hp => (h1 _ (hb hss₁ hp)).2.1)
    (fun p hp => by
      rw [fderiv_comp_smul]
      exact (smul_right_injective _ hs.ne').comp (h1 _ (hb hss₁ hp)).2.2.2.2.1)
    (fun p hp => ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds
      (hb (hs1.trans one_le_two) hp))).comp p (contDiffAt_id.const_smul s)).contDiffWithinAt)
    (fun p hp u => by
      rw [fderiv_comp_smul]
      change s • fderiv ℝ Θ (s • p) (J (s • p) u) = S (Θ (s • p)) (s • fderiv ℝ Θ (s • p) u)
      rw [map_smul, (h1 _ (hb hss₁ hp)).2.2.2.2.2])
    (fun ζ hζ u => by
      rw [hsζ]
      exact h.isAlongAxis.apply_eq _ (mem_ball_zero_iff.1 (hb (hs1.trans one_le_two) hζ)) u)
    hUo (fun y hy => (hU y hy).1.contDiffWithinAt)
    (fun ζ hζ => by
      rw [hsζ]
      exact ⟨(h2 _ (hb hss₂ hζ)).2.2, (h2 _ (hb hss₂ hζ)).1⟩)
    (fun ζ hζ => ((hg.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hb hs1 hζ))).comp ζ
      (contDiffAt_id.const_smul s)).const_smul s⁻¹ |>.contDiffWithinAt)
    (fun y hy => (hU y hy).2.contDiffWithinAt)
    (fun ζ hζ => by
      rw [fderiv_comp_smul, hsζ]
      have k1 : (s • fderiv ℝ Θ (s • ζ, 0)) (0, s⁻¹ • g (s • ζ)) =
          fderiv ℝ Θ (s • ζ, 0) (0, g (s • ζ)) := by
        rw [smul_apply, ← map_smul, Prod.smul_mk, smul_zero, smul_inv_smul₀ hs.ne']
      rw [k1]
      exact (h2 _ (hb hss₂ hζ)).2.1)
    (fun ζ hζ => by
      have k1 : fderiv ℝ (fun ζ => s⁻¹ • g (s • ζ)) ζ = fderiv ℝ g (s • ζ) := by
        rw [fderiv_fun_const_smul, fderiv_comp_smul, inv_smul_smul₀ hs.ne']
        exact ((hg.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hb hs1 hζ))).comp ζ
          (contDiffAt_id.const_smul s)).differentiableAt (by simp)
      have k2 : fderiv ℝ (fun p => J (s • p)) (ζ, 0) (0, s⁻¹ • g (s • ζ)) =
          fderiv ℝ J (s • ζ, 0) (0, g (s • ζ)) := by
        rw [fderiv_comp_smul, smul_apply, hsζ, ← map_smul, Prod.smul_mk, smul_zero,
          smul_inv_smul₀ hs.ne']
      have k3 := hg.wirtingerBar_eq (s • ζ) (hb hs1 hζ)
      rw [wirtingerBar] at k3 ⊢
      rw [k1, k2, k3]) 0 (mem_ball_self one_pos)
  have k1 : (Θ (s • ((0 : ℂ), (0 : ℂ)))).1 = x := by
    rw [hsζ, smul_zero]
    exact congrArg Prod.fst hΘ0
  dsimp only at key
  rwa [k1] at key

end SeibergWitten.VortexPosition
