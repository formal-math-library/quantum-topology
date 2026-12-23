import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandSide
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.StarCurve
import Canon.Other.Proofs.Lemmas.Topology.LocalPotential
import Mathlib.Analysis.Convex.Contractible

/-!
# A null-homotopic loop keeps orientations

In a smooth three-manifold, if a loop which spans a singular disc is the image of a path under a
local diffeomorphism from space, and a deck transformation of that map carries the first end of
the path to the last, then the deck transformation preserves orientation: the signs of the
Jacobians of the chart changes along the disc have a potential.

## Main results

* `Canon.DehnLemma.exists_orientation_potential`
* `Canon.DehnLemma.det_pos_of_loop_disc`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace Canon.DehnLemma

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev D2 : Set E2 := closedBall 0 1

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- The Jacobian of a map of space. -/
def jacobian (f : E3 → E3) (x : E3) : ℝ := (fderiv ℝ f x).det

theorem jacobian_comp {f g : E3 → E3} {x : E3} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) : jacobian (g ∘ f) x = jacobian g (f x) * jacobian f x := by
  rw [jacobian, fderiv_comp x hg hf]
  exact LinearMap.det_comp _ _

theorem jacobian_ne_zero {f : E3 → E3} {x : E3}
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) : jacobian f x ≠ 0 := by
  intro h
  have hd : DifferentiableAt ℝ f x := hf.contMDiffAt.contDiffAt.differentiableAt (by simp)
  have hi : DifferentiableAt ℝ hf.localInverse (f x) :=
    hf.localInverse_contMDiffAt.contDiffAt.differentiableAt (by simp)
  have h1 : jacobian (hf.localInverse ∘ f) x = 1 := by
    rw [jacobian, hf.localInverse_eventuallyEq_left.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  rw [jacobian_comp hi hd, h, mul_zero] at h1
  exact zero_ne_one h1

/-- The inverse of a chart is a local diffeomorphism on its target. -/
theorem isLocalDiffeomorphAt_chartAt_symm (x : N) {y : E3} (hy : y ∈ (chartAt E3 x).target) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 x).symm y :=
  ⟨{ toPartialEquiv := (chartAt E3 x).symm.toPartialEquiv
     open_source := (chartAt E3 x).open_target
     open_target := (chartAt E3 x).open_source
     contMDiffOn_toFun :=
       contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
     contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) },
    hy, fun _ _ ↦ rfl⟩

/-- The Jacobian of the change from the chart at `x` to that at `x'`, at a point. -/
def chartJacobian (x x' y : N) : ℝ :=
  jacobian (chartAt E3 x' ∘ (chartAt E3 x).symm) (chartAt E3 x y)

theorem isLocalDiffeomorphAt_chartChange {x x' y : N} (hy : y ∈ (chartAt E3 x).source)
    (hy' : y ∈ (chartAt E3 x').source) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 x' ∘ (chartAt E3 x).symm) (chartAt E3 x y) := by
  refine (isLocalDiffeomorphAt_chartAt_symm x ((chartAt E3 x).map_source hy)).comp (K := 𝓡 3)
    (P := E3) (Smoothing.isLocalDiffeomorphAt_of_mem_atlas (chart_mem_atlas E3 x') ?_)
  rwa [(chartAt E3 x).left_inv hy]

theorem chartJacobian_ne_zero {x x' y : N} (hy : y ∈ (chartAt E3 x).source)
    (hy' : y ∈ (chartAt E3 x').source) : chartJacobian x x' y ≠ 0 :=
  jacobian_ne_zero (isLocalDiffeomorphAt_chartChange hy hy')

/-- The chain rule for a change of chart after a map into the manifold. -/
theorem jacobian_chartAt_comp {x x' : N} {Ψ : E3 → N} {q : E3}
    (hΨ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ q) (hx : Ψ q ∈ (chartAt E3 x).source)
    (hx' : Ψ q ∈ (chartAt E3 x').source) :
    jacobian (chartAt E3 x' ∘ Ψ) q = chartJacobian x x' (Ψ q) * jacobian (chartAt E3 x ∘ Ψ) q := by
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 x ∘ Ψ) q :=
    hΨ.comp (K := 𝓡 3) (P := E3)
      (Smoothing.isLocalDiffeomorphAt_of_mem_atlas (chart_mem_atlas E3 x) hx)
  refine Eq.trans ?_ (jacobian_comp
    ((isLocalDiffeomorphAt_chartChange hx hx').contMDiffAt.contDiffAt.differentiableAt (by simp))
    (hd.contMDiffAt.contDiffAt.differentiableAt (by simp)))
  refine congrArg ContinuousLinearMap.det (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [hΨ.contMDiffAt.continuousAt.preimage_mem_nhds
    ((chartAt E3 x).open_source.mem_nhds hx)] with z hz
  simp [(chartAt E3 x).left_inv hz]

theorem chartJacobian_mul {x x' x'' y : N} (hy : y ∈ (chartAt E3 x).source)
    (hy' : y ∈ (chartAt E3 x').source) (hy'' : y ∈ (chartAt E3 x'').source) :
    chartJacobian x x'' y = chartJacobian x' x'' y * chartJacobian x x' y := by
  have hsymm := isLocalDiffeomorphAt_chartAt_symm x ((chartAt E3 x).map_source hy)
  have h := jacobian_chartAt_comp (x := x') (x' := x'') hsymm
    (by rwa [(chartAt E3 x).left_inv hy]) (by rwa [(chartAt E3 x).left_inv hy])
  rwa [(chartAt E3 x).left_inv hy] at h

theorem continuousAt_chartJacobian {x x' y : N} (hy : y ∈ (chartAt E3 x).source)
    (hy' : y ∈ (chartAt E3 x').source) : ContinuousAt (chartJacobian x x') y :=
  ContinuousLinearMap.continuous_det.continuousAt.comp
    (((isLocalDiffeomorphAt_chartChange hy hy').contMDiffAt.contDiffAt.continuousAt_fderiv
      (by simp)).comp ((chartAt E3 x).continuousAt hy))

/-- The sign of a real number other than zero, as a unit. -/
def unitSign (x : ℝ) : ℤˣ := if 0 < x then 1 else -1

theorem unitSign_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitSign (x * y) = unitSign x * unitSign y := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy <;>
    simp [unitSign, hx, hy, hx.not_gt, hy.not_gt, mul_pos_iff]

theorem unitSign_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {h : X → ℝ} (hc : ContinuousOn h S) (h0 : ∀ x ∈ S, h x ≠ 0) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : unitSign (h x) = unitSign (h y) := by
  rcases (h0 x hx).lt_or_gt with h1 | h1 <;> rcases (h0 y hy).lt_or_gt with h2 | h2
  · simp [unitSign, h1.not_gt, h2.not_gt]
  · obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hx hy hc ⟨h1.le, h2.le⟩
    exact absurd hz0 (h0 z hz)
  · obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hy hx hc ⟨h2.le, h1.le⟩
    exact absurd hz0 (h0 z hz)
  · simp [unitSign, h1, h2]

/-- On a singular disc the orientations of the charts at its points can be chosen coherently: a
sign at each point, multiplied by that of the change to the chart at a centre, is the same at all
points near the centre. -/
theorem exists_orientation_potential (G : C(D2, N)) :
    ∃ (ψ : D2 → ℤˣ) (U : D2 → Set D2), ∀ z, IsOpen (U z) ∧ z ∈ U z ∧ ∀ a ∈ U z,
      G a ∈ (chartAt E3 (G z)).source ∧
        ψ a * unitSign (chartJacobian (G a) (G z) (G a)) =
          ψ z * unitSign (chartJacobian (G z) (G z) (G z)) := by
  classical
  choose r hr hrsub using fun z ↦ Metric.isOpen_iff.1
    ((chartAt E3 (G z)).open_source.preimage G.continuous) z (mem_chart_source E3 (G z))
  set U : D2 → Set D2 := fun z ↦ ball z (r z)
  have hmem : ∀ z, z ∈ U z := fun z ↦ mem_ball_self (hr z)
  have hsrc : ∀ z, ∀ a ∈ U z, G a ∈ (chartAt E3 (G z)).source := fun z a ha ↦ hrsub z ha
  have hown : ∀ a, G a ∈ (chartAt E3 (G a)).source := fun a ↦ mem_chart_source E3 (G a)
  have hval : ∀ z : D2, Subtype.val '' U z = closedBall (0 : E2) 1 ∩ ball (z : E2) (r z) :=
      fun z ↦ by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, ha⟩
    · exact fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hUU : ∀ z z', IsPreconnected (U z ∩ U z') := fun z z' ↦ by
    refine IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_
    rw [image_inter Subtype.val_injective, hval, hval]
    exact (((convex_closedBall _ _).inter (convex_ball _ _)).inter
      ((convex_closedBall _ _).inter (convex_ball _ _))).isPreconnected
  let sg : D2 → D2 → ℤˣ := fun z a ↦ unitSign (chartJacobian (G a) (G z) (G a))
  have hsg : ∀ z z', ∀ a ∈ U z ∩ U z', ∀ b ∈ U z ∩ U z',
      sg z a * sg z b = sg z' a * sg z' b := fun z z' a ha b hb ↦ by
    have hs := unitSign_eq_of_isPreconnected (hUU z z')
      (h := fun c ↦ chartJacobian (G z) (G z') (G c))
      (fun c hc ↦ ((continuousAt_chartJacobian (hsrc z c hc.1) (hsrc z' c hc.2)).comp
        G.continuous.continuousAt).continuousWithinAt)
      (fun c hc ↦ chartJacobian_ne_zero (hsrc z c hc.1) (hsrc z' c hc.2)) ha hb
    have hmul : ∀ c ∈ U z ∩ U z',
        sg z' c = unitSign (chartJacobian (G z) (G z') (G c)) * sg z c := fun c hc ↦ by
      simp only [sg]
      rw [chartJacobian_mul (hown c) (hsrc z c hc.1) (hsrc z' c hc.2), unitSign_mul
        (chartJacobian_ne_zero (hsrc z c hc.1) (hsrc z' c hc.2))
        (chartJacobian_ne_zero (hown c) (hsrc z c hc.1))]
    rw [hmul a ha, hmul b hb, hs, mul_mul_mul_comm, Int.units_mul_self, one_mul]
  let τ : D2 → D2 → ℤˣ := fun a b ↦
    if h : ∃ z, a ∈ U z ∧ b ∈ U z then sg h.choose a * sg h.choose b else 1
  have hτv : ∀ z, ∀ a ∈ U z, ∀ b ∈ U z, τ a b = sg z a * sg z b := fun z a ha b hb ↦ by
    have hex : ∃ w, a ∈ U w ∧ b ∈ U w := ⟨z, ha, hb⟩
    simp only [τ, hex, dite_true]
    exact hsg _ _ a ⟨hex.choose_spec.1, ha⟩ b ⟨hex.choose_spec.2, hb⟩
  have : ContractibleSpace D2 :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  obtain ⟨ψ, hψ⟩ := exists_potential_of_localCocycle (fun z ↦ isOpen_ball) hmem τ
    fun z a ha b hb c hc ↦ by
      rw [hτv z a ha b hb, hτv z b hb c hc, hτv z a ha c hc, mul_assoc, ← mul_assoc (sg z b),
        Int.units_mul_self, one_mul]
  refine ⟨ψ, U, fun z ↦ ⟨isOpen_ball, hmem z, fun a ha ↦ ⟨hsrc z a ha, ?_⟩⟩⟩
  have hm : ∀ t : unitInterval,
      (1 - (t : ℝ)) • (z : E2) + (t : ℝ) • (a : E2) ∈ closedBall (0 : E2) 1 ∩ ball (z : E2) (r z) :=
    fun t ↦ ((convex_closedBall _ _).inter (convex_ball _ _))
      (hval z ▸ mem_image_of_mem _ (hmem z)) (hval z ▸ mem_image_of_mem _ ha)
      (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  let P : Path z a :=
    { toFun := fun t ↦ ⟨_, (hm t).1⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have h := hψ z z a P (range_subset_iff.2 fun t ↦ (hm t).2)
  rw [hτv z z (hmem z) a ha] at h
  rw [← h, mul_assoc, mul_assoc, Int.units_mul_self, mul_one]

/-- A deck transformation along a loop that spans a singular disc preserves orientation. -/
theorem det_pos_of_loop_disc (G : C(D2, N)) {Ψ : E3 → N} {p : ℝ → E3} (hp : Continuous p)
    (hΨ : ∀ t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ (p t))
    (hG : ∀ t (h : turnPolar (t, 1) ∈ D2), G ⟨_, h⟩ = Ψ (p t))
    {T : E3 → E3} {L : E3 →L[ℝ] E3} (hT : HasFDerivAt T L (p 0)) (hT0 : T (p 0) = p 1)
    (hdeck : Ψ ∘ T =ᶠ[𝓝 (p 0)] Ψ) : 0 < L.det := by
  obtain ⟨ψ, U, hU⟩ := exists_orientation_potential G
  have hu : ∀ t : ℝ, turnPolar (t, 1) ∈ D2 := fun t ↦ by simp [norm_turnPolar]
  let u : ℝ → D2 := fun t ↦ ⟨turnPolar (t, 1), hu t⟩
  have huc : Continuous u :=
    (contDiff_turnPolar.continuous.comp (by fun_prop : Continuous fun t : ℝ ↦ (t, (1 : ℝ)))
      ).subtype_mk _
  have hGu : ∀ t, G (u t) = Ψ (p t) := fun t ↦ hG t (hu t)
  have hd : ∀ x t, Ψ (p t) ∈ (chartAt E3 x).source →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 x ∘ Ψ) (p t) := fun x t h ↦
    (hΨ t).comp (K := 𝓡 3) (P := E3)
      (Smoothing.isLocalDiffeomorphAt_of_mem_atlas (chart_mem_atlas E3 x) h)
  have hown : ∀ t, Ψ (p t) ∈ (chartAt E3 (G (u t))).source := fun t ↦ by
    rw [hGu]
    exact mem_chart_source E3 _
  let K : ℝ → ℤˣ := fun t ↦ ψ (u t) * unitSign (jacobian (chartAt E3 (G (u t)) ∘ Ψ) (p t))
  have hKloc : IsLocallyConstant K := (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ ↦ by
    set z := u t₀
    obtain ⟨hUo, hUz, hUψ⟩ := hU z
    set h := fun t ↦ jacobian (chartAt E3 (G z) ∘ Ψ) (p t)
    have hc : ContinuousAt h t₀ := ContinuousLinearMap.continuous_det.continuousAt.comp
      (((hd _ t₀ (hown t₀)).contMDiffAt.contDiffAt.continuousAt_fderiv (by simp)).comp
        hp.continuousAt)
    have key : ∀ t, u t ∈ U z →
        K t = ψ z * unitSign (chartJacobian (G z) (G z) (G z)) * unitSign (h t) := fun t ht ↦ by
      obtain ⟨hs, he⟩ := hUψ _ ht
      have hs' : Ψ (p t) ∈ (chartAt E3 (G z)).source := by
        rw [← hGu]
        exact hs
      rw [← he]
      simp only [K, h]
      rw [jacobian_chartAt_comp (hΨ t) (hown t) hs', unitSign_mul
        (chartJacobian_ne_zero (hown t) hs') (jacobian_ne_zero (hd _ t (hown t))),
        hGu, mul_assoc, ← mul_assoc (unitSign _), Int.units_mul_self, one_mul]
    have h0 : h t₀ ≠ 0 := jacobian_ne_zero (hd _ t₀ (hown t₀))
    have hsame : ∀ᶠ t in 𝓝 t₀, unitSign (h t) = unitSign (h t₀) := by
      rcases h0.lt_or_gt with h1 | h1
      · filter_upwards [hc.eventually_lt continuousAt_const h1] with t ht
        simp [unitSign, ht.not_gt, h1.not_gt]
      · filter_upwards [continuousAt_const.eventually_lt hc h1] with t ht
        simp [unitSign, ht, h1]
    filter_upwards [huc.continuousAt.preimage_mem_nhds (hUo.mem_nhds hUz), hsame] with t ht hts
    rw [key t ht, key t₀ hUz, hts]
  have hu01 : u 0 = u 1 := Subtype.ext (by
    show turnPolar (0, 1) = turnPolar (1, 1)
    rw [← turnPolar_add_one, zero_add])
  set x := G (u 1)
  have hd1 := hd x 1 (hown 1)
  have hchain : jacobian (chartAt E3 x ∘ Ψ) (p 0) =
      jacobian (chartAt E3 x ∘ Ψ) (p 1) * L.det := by
    rw [← hT0, ← show jacobian T (p 0) = L.det by rw [jacobian, hT.fderiv],
      ← jacobian_comp (hT0.symm ▸ hd1.contMDiffAt.contDiffAt.differentiableAt (by simp))
        hT.differentiableAt]
    exact congrArg ContinuousLinearMap.det (Filter.EventuallyEq.fderiv_eq
      (hdeck.symm.fun_comp (chartAt E3 x)))
  have h1 := jacobian_ne_zero hd1
  have heq := hKloc.apply_eq_of_preconnectedSpace 0 1
  simp only [K, hu01, mul_right_inj] at heq
  rw [hchain] at heq
  have hL0 : L.det ≠ 0 := fun h0 ↦ jacobian_ne_zero (hd x 0 (by
    have := hown 0
    rwa [hu01] at this)) (by rw [hchain, h0, mul_zero])
  rw [unitSign_mul h1 hL0, mul_eq_left] at heq
  by_contra! hL
  simp [unitSign, hL.not_gt] at heq

end Canon.DehnLemma
