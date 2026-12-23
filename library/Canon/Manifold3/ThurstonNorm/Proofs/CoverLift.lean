/-
Lifts of circle maps and of their forward flows to the universal cover.
-/
import Canon.Lemmas.CircleFibration.ForwardCone
import Canon.Lemmas.CircleFibration.TransversePair
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Topology.Grid.Flow
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Contractible

/-!
# The universal cover with the lifts of a transverse pair

A compact connected manifold with boundary has a simply connected metrisable covering space, on
which maps to the circle lift to real functions.  Some field tangent to the boundary turns both maps
of a transverse pair forward near their fibres over one, and its flow lifts to a flow along which
both lifts rise near the integers.

## Main results

* `Manifold3.exists_universalCover`
* `Circle.exists_lift_of_simplyConnected`
* `Circle.IsTransversePair.exists_field`
* `Circle.hasDerivAt_lift`
* `Circle.exists_flow_lift`, `Circle.exists_flow_isRising`
-/

open scoped Topology Manifold ContDiff Real
open Set Filter Function

universe u

namespace Manifold3

variable {N : Type u} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- A connected manifold with boundary has a universal cover, and it is metrisable. -/
theorem exists_universalCover :
    ∃ (X : Type u) (_ : TopologicalSpace X) (p : X → N), IsCoveringMap p ∧ Surjective p ∧
      SimplyConnectedSpace X ∧ LocallyPathConnectedSpace X ∧ SecondCountableTopology X ∧
      TopologicalSpace.MetrizableSpace X := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  obtain ⟨X, tX, p, hp, hps, hX⟩ := SemilocallySimplyConnected.exists_isCoveringMap_simplyConnectedSpace
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) N)
  have := Canon.t2Space_of_isCoveringMap hp
  have := Canon.secondCountableTopology_of_isCoveringMap hp
  have : LocallyCompactSpace (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) N
  choose φ hφ hφp using fun x => hp.isLocalHomeomorph x
  let _ : ChartedSpace (EuclideanHalfSpace 3) X :=
    { atlas := range fun x => (φ x).trans (chartAt (EuclideanHalfSpace 3) (φ x x))
      chartAt := fun x => (φ x).trans (chartAt (EuclideanHalfSpace 3) (φ x x))
      mem_chart_source := fun x => ⟨hφ x, mem_chart_source _ _⟩
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) X
  exact ⟨X, tX, p, hp, hps, hX, hp.isLocalHomeomorph.locallyPathConnectedSpace, inferInstance,
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X⟩

end Manifold3

namespace Circle

/-- Over a simply connected space a map to the circle has a real lift. -/
theorem exists_lift_of_simplyConnected {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (G : C(X, Circle)) :
    ∃ L : C(X, ℝ), ∀ x, Circle.exp (2 * π * L x) = G x := by
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨t, ht⟩ := Circle.exp_surjective (G x₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G x₀ t ht
  refine ⟨⟨fun x => F x / (2 * π), by fun_prop⟩, fun x => ?_⟩
  show Circle.exp (2 * π * (F x / (2 * π))) = G x
  rw [mul_div_cancel₀ _ (by positivity)]
  exact congrFun hF x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The lift of a map to the circle along an integral curve has the angular speed, in turns, as
derivative. -/
theorem hasDerivAt_lift {g : M → Circle} (hg : ContMDiff I 𝓘(ℝ, ℂ) 1 fun y => (g y : ℂ))
    {v : (x : M) → TangentSpace I x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) {L : ℝ → ℝ}
    (hL : Continuous L) (hLg : ∀ s, Circle.exp (2 * π * L s) = g (γ s)) (s : ℝ) :
    HasDerivAt L (angularSpeed I g (γ s) (v (γ s)) / (2 * π)) s := by
  have hd : ∀ {h : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) 1 h →
      HasDerivAt (fun r => h (γ r)) (realDifferential I h (γ s) (v (γ s))) s := by
    intro h hh
    have h1 := ((hh (γ s)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp s (hγ s)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have h2 : HasFDerivAt (fun r => h (γ r)) ((realDifferential I h (γ s)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from v (γ s)))) s := h1
    refine h2.hasDerivAt.congr_deriv ?_
    show realDifferential I h (γ s) ((1 : ℝ) • (show E from v (γ s))) = _
    rw [one_smul]
  set a := (g (γ s) : ℂ).re
  set b := (g (γ s) : ℂ).im
  have hm : HasDerivAt (fun r => a * (g (γ r) : ℂ).im - b * (g (γ r) : ℂ).re)
      (angularSpeed I g (γ s) (v (γ s))) s :=
    ((hd (contMDiff_im hg)).const_mul a).sub ((hd (contMDiff_re hg)).const_mul b)
  -- near `s` the lift is the arcsine of this function
  have hsin : ∀ r, a * (g (γ r) : ℂ).im - b * (g (γ r) : ℂ).re =
      Real.sin (2 * π * (L r - L s)) := fun r => by
    simp only [a, b, ← hLg, coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      mul_sub, Real.sin_sub]
    ring
  have hπ := Real.pi_pos
  have hev : (fun r => L s + Real.arcsin (a * (g (γ r) : ℂ).im - b * (g (γ r) : ℂ).re) / (2 * π))
      =ᶠ[𝓝 s] L := by
    filter_upwards [hL.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (show L s - 1 / 4 < L s by linarith) (show L s < L s + 1 / 4 by linarith))] with r hr
    rw [hsin, Real.arcsin_sin (by nlinarith [hr.1]) (by nlinarith [hr.2])]
    field_simp
    ring
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hev.symm)
  have h0 : a * (g (γ s) : ℂ).im - b * (g (γ s) : ℂ).re = 0 := by rw [hsin]; simp
  have has := (Real.hasDerivAt_arcsin (x := a * (g (γ s) : ℂ).im - b * (g (γ s) : ℂ).re)
    (by rw [h0]; norm_num) (by rw [h0]; norm_num)).comp s hm
  rw [h0] at has
  simpa using ((has.div_const (2 * π)).const_add (L s))

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

/-- The flow of a field tangent to the boundary lifts to a simply connected covering space. -/
theorem exists_flow_lift {v : (x : W) → TangentSpace (𝓡∂ n) x}
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (htan : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0)
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → W} (hp : IsCoveringMap p) :
    ∃ Φ : Flow ℝ X, ∀ x, IsMIntegralCurve (I := 𝓡∂ n) (fun s => p (Φ s x)) v := by
  obtain ⟨Θ, hΘc, hΘ0, hΘ, hΘadd⟩ :=
    Manifold.exists_continuous_flow_of_tangent (hv.of_le (by simp)) htan
  -- the lift of the flow
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  have : SimplyConnectedSpace (ℝ × X) := SimplyConnectedSpace.prod
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  let θ : C(ℝ × X, W) := ⟨fun q => Θ q.1 (p q.2),
    hΘc.comp (continuous_fst.prodMk (hp.continuous.comp continuous_snd))⟩
  obtain ⟨Φ, ⟨hΦ₀, hΦp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts θ (0, x₀) x₀ (hΘ0 _).symm
  have hΦp' : ∀ s x, p (Φ (s, x)) = Θ s (p x) := fun s x => congrFun hΦp (s, x)
  have h0 : ∀ x, Φ (0, x) = x := congrFun (hp.eq_of_comp_eq
    (Φ.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
    (funext fun x => (hΦp' 0 x).trans (hΘ0 _)) x₀ hΦ₀)
  have hadd : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)) := fun s t x =>
    congrFun (hp.eq_of_comp_eq (g₁ := fun r => Φ (r + t, x)) (g₂ := fun r => Φ (r, Φ (t, x)))
      (by fun_prop) (by fun_prop)
      (funext fun r => by
        simp only [comp_apply, hΦp', hΘadd]) 0 (by rw [zero_add, h0])) s
  let Ψ : Flow ℝ X := ⟨fun s x => Φ (s, x), Φ.continuous, hadd, h0⟩
  exact ⟨Ψ, fun x => (funext fun s => (hΦp' s x).symm : (fun s => Θ s (p x)) = _) ▸ hΘ (p x)⟩

/-- **The lifted flow rises.**  Let two maps to the circle turn forward along a field tangent to
the boundary where they are one.  On a simply connected covering space the flow of the field lifts
to a flow along which the lifts of both rise near the integers. -/
theorem exists_flow_isRising {f g : C(W, Circle)}
    (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    {v : (x : W) → TangentSpace (𝓡∂ n) x}
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (htan : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0)
    (hfv : ∀ x, f x = 1 → 0 < angularSpeed (𝓡∂ n) f x (v x))
    (hgv : ∀ x, g x = 1 → 0 < angularSpeed (𝓡∂ n) g x (v x))
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → W} (hp : IsCoveringMap p) (τ : C(X, ℝ × ℝ))
    (hτf : ∀ x, Circle.exp (2 * π * (τ x).1) = f (p x))
    (hτg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (p x)) :
    ∃ (Φ : Flow ℝ X) (δ α : ℝ), 0 < δ ∧ 0 < α ∧
      ∀ x, Topology.Grid.IsRising δ α (fun s => (τ (Φ s x)).1) ∧
        Topology.Grid.IsRising δ α (fun s => (τ (Φ s x)).2) := by
  obtain ⟨Ψ, hΨ⟩ := exists_flow_lift hv htan hp
  -- the speeds near the fibres
  have hone : ∀ (G : C(W, Circle)), ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ (fun y => (G y : ℂ)) →
      (∀ x, G x = 1 → 0 < angularSpeed (𝓡∂ n) G x (v x)) → ∀ (u : C(X, ℝ)),
      (∀ x, Circle.exp (2 * π * u x) = G (p x)) → ∃ δ α : ℝ, 0 < δ ∧ 0 < α ∧
      ∀ δ' α' : ℝ, δ' ≤ δ → α' ≤ α → ∀ x,
        Topology.Grid.IsRising δ' α' (fun s => u (Ψ s x)) := by
    intro G hG hGv u hu
    have hs : Continuous fun y => angularSpeed (𝓡∂ n) G y (v y) :=
      (contMDiff_angularSpeed hG hv).continuous
    obtain ⟨a, ha, haS⟩ : ∃ a > (0 : ℝ), ∀ y, G y = 1 → a < angularSpeed (𝓡∂ n) G y (v y) := by
      rcases ((G ⁻¹' {1}) : Set W).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun y hy => ((he.subset (show y ∈ G ⁻¹' {1} from hy))).elim⟩
      · obtain ⟨y₀, hy₀, hmin⟩ := (isClosed_singleton.preimage G.continuous).isCompact.exists_isMinOn
          hne hs.continuousOn
        exact ⟨_, half_pos (hGv y₀ hy₀), fun y hy =>
          (half_lt_self (hGv y₀ hy₀)).trans_le (hmin hy)⟩
    have hK : IsClosed (G '' {y | angularSpeed (𝓡∂ n) G y (v y) ≤ a}) :=
      ((isClosed_le hs continuous_const).isCompact.image G.continuous).isClosed
    have h1 : (1 : Circle) ∉ G '' {y | angularSpeed (𝓡∂ n) G y (v y) ≤ a} :=
      fun ⟨y, hy, hy1⟩ => (haS y hy1).not_ge hy
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 <|
      (Circle.exp.continuous.comp (continuous_const.mul continuous_id)).continuousAt (x := (0 : ℝ))
        |>.preimage_mem_nhds (show _ ∈ 𝓝 (Circle.exp (2 * π * 0)) from by
          rw [mul_zero, Circle.exp_zero]; exact hK.isOpen_compl.mem_nhds h1)
    refine ⟨δ, a / (2 * π), hδ, by positivity, fun δ' α' hδ' hα' x => ?_⟩
    refine Topology.Grid.IsRising.of_hasDerivAt (fun s => hasDerivAt_lift (hG.of_le (by simp))
      (hΨ x) (L := fun r => u (Ψ r x)) (u.continuous.comp (Ψ.continuous continuous_id
        continuous_const)) (fun r => hu _) s) fun k s hks => ?_
    refine hα'.trans ?_
    rw [div_le_div_iff_of_pos_right (by positivity)]
    by_contra hlt
    refine hball (show u (Ψ s x) - k ∈ Metric.ball (0 : ℝ) δ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact hks.trans_le hδ') ⟨p (Ψ s x), ?_, ?_⟩
    · exact (not_le.1 hlt).le
    · show G (p (Ψ s x)) = Circle.exp (2 * π * (u (Ψ s x) - k))
      rw [← hu, show 2 * π * (u (Ψ s x) - k) = 2 * π * u (Ψ s x) - k * (2 * π) by ring,
        Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
  obtain ⟨δ₁, α₁, hδ₁, hα₁, h1⟩ := hone f hf hfv ⟨fun x => (τ x).1, by fun_prop⟩ hτf
  obtain ⟨δ₂, α₂, hδ₂, hα₂, h2⟩ := hone g hg hgv ⟨fun x => (τ x).2, by fun_prop⟩ hτg
  exact ⟨Ψ, min δ₁ δ₂, min α₁ α₂, lt_min hδ₁ hδ₂, lt_min hα₁ hα₂, fun x =>
    ⟨h1 _ _ (min_le_left _ _) (min_le_left _ _) x, h2 _ _ (min_le_right _ _) (min_le_right _ _) x⟩⟩

/-- **The field of a transverse pair**: one field tangent to the boundary turns each map forward
where it is one. -/
theorem IsTransversePair.exists_field {N : Type*} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    {f g : C(N, Circle)} (h : IsTransversePair f g) :
    ∃ v : (x : N) → TangentSpace (𝓡∂ 3) x,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)) ∧
      (∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0) ∧
      (∀ x, f x = 1 → 0 < angularSpeed (𝓡∂ 3) f x (v x)) ∧
      ∀ x, g x = 1 → 0 < angularSpeed (𝓡∂ 3) g x (v x) := by
  let G : Bool → C(N, Circle) := fun b => if b then f else g
  have hG : ∀ b, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G b y : ℂ) := fun b => by
    cases b
    exacts [h.contMDiff_right, h.contMDiff_left]
  obtain ⟨v, hv, htan, hpos⟩ := exists_field_pos_on_family
    (ℓ := fun b x X => angularSpeed (𝓡∂ 3) (G b) x X)
    (fun b x => ⟨fun X Y => by simp only [angularSpeed, map_add]; ring,
      fun c X => by simp only [angularSpeed, map_smul, smul_eq_mul]; ring⟩)
    (fun b _ _ hU hσ => continuousOn_angularSpeed (hG b) hU hσ)
    (A := fun b => G b ⁻¹' {1}) (fun b => isClosed_singleton.preimage (G b).continuous) fun x => by
      by_cases hf : f x = 1
      · obtain ⟨X, hX0, hX, hX'⟩ := h.exists_pos_left x hf
        by_cases hg : g x = 1
        · obtain ⟨Y, hY0, hY, hY'⟩ := h.exists_pos_right x hg
          refine ⟨X + Y, fun hb => by simp [hX0 hb, hY0 hb], fun b _ => ?_⟩
          have hadd : ∀ K : C(N, Circle), angularSpeed (𝓡∂ 3) K x (X + Y) =
              angularSpeed (𝓡∂ 3) K x X + angularSpeed (𝓡∂ 3) K x Y := fun K => by
            simp only [angularSpeed, map_add]; ring
          cases b
          · show 0 < angularSpeed (𝓡∂ 3) g x (X + Y)
            rw [hadd, hX' hg, zero_add]
            exact hY
          · show 0 < angularSpeed (𝓡∂ 3) f x (X + Y)
            rw [hadd, hY' hf, add_zero]
            exact hX
        · refine ⟨X, hX0, fun b hb => ?_⟩
          cases b
          exacts [absurd hb hg, hX]
      · by_cases hg : g x = 1
        · obtain ⟨Y, hY0, hY, -⟩ := h.exists_pos_right x hg
          refine ⟨Y, hY0, fun b hb => ?_⟩
          cases b
          exacts [hY, absurd hb hf]
        · refine ⟨0, fun _ => rfl, fun b hb => ?_⟩
          cases b
          exacts [absurd hb hg, absurd hb hf]
  exact ⟨v, hv, htan, fun x hx => hpos true x hx, fun x hx => hpos false x hx⟩

end Circle
