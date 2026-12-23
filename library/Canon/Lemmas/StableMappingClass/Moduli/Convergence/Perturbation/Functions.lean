/-
Functions with simple poles persist on curves near a nodal curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarTestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Limit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Perturbation of functions with simple poles

Let glued surfaces converge to a glued surface on which the functions with simple poles at given
points form a space no larger than the corresponding spaces of the converging surfaces.  Then
every such function is the limit of such functions on the converging surfaces, uniformly on
compact sets off the special points and the poles and with uniformly converging numerators at the
poles; and these spaces are eventually of the same dimension.

## Main results

* `StableMappingClass.Moduli.PoleCoordinates.eventually_exists_linearEquiv`.
* `StableMappingClass.Moduli.PoleCoordinates.exists_tendsto`.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.PoleCoordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]
  {α : Type*} {Y : α → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)]
  [∀ a, CompactSpace (Y a)] [∀ a, T2Space (Y a)] [∀ a, IsManifold 𝓘(ℂ) ω (Y a)]
  {κ : Type*} {κ' : α → Type*} {ι : Type*} [Finite ι] [Nonempty ι]
  {l : Filter α} {h : ∀ a, X → Y a} {node : κ → X × X} {nodeY : ∀ a, κ' a → Y a × Y a}
  {p : ι → X} {B : Set X} (P : PoleCoordinates l h p B) {q : ∀ a, ι → Y a}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- Eventually a nonzero function with simple poles at the tending points has a positive
largest absolute value on the circles. -/
private theorem eventually_exists_max (H : IsCurveLimit l node nodeY h B)
    (hq : IsPoleFamily l h p q) :
    ∀ᶠ a in l, ∀ F ∈ polarFunctions (nodeY a) (q a), F ≠ 0 →
      ∃ M > 0, P.IsBoundedOnCircles a F M ∧ ∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
        ‖F ((P.coord j a).symm w)‖ = M := by
  filter_upwards [P.eventually_pole H hq, P.eventually_norm_le_outside H hq,
    P.eventually_exists_eq_div H hq] with a ha hout hdiv F hF hne
  have hcont : ∀ j, ContinuousOn (fun w => ‖F ((P.coord j a).symm w)‖)
      (sphere (P.centre j) (P.radius j / 4)) := fun j => by
    have hr := (P.isLimit j).pos
    have hsub : sphere (P.centre j) (P.radius j / 4) ⊆ ball (P.centre j) (P.radius j / 2) :=
      sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith))
    refine (hF.1.continuousOn.comp ((P.coord j a).continuousOn_symm.mono
      (hsub.trans (ha j).2.1)) fun w hw => ?_).norm
    rintro ⟨i, hi⟩
    have hb : dist (P.pole q j a) (P.centre j) < P.radius j / 8 := (ha j).2.2.2.1
    have hwc : dist w (P.centre j) = P.radius j / 4 := hw
    rw [((ha j).2.2.2.2 w (hsub hw)).1 i hi.symm |>.2] at hwc
    linarith
  choose w hw hwmax using fun j => (isCompact_sphere (P.centre j) (P.radius j / 4)).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 (by linarith [(P.isLimit j).pos])) (hcont j)
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j => ‖F ((P.coord j a).symm (w j))‖
  have hbd : P.IsBoundedOnCircles a F ‖F ((P.coord j₀ a).symm (w j₀))‖ := fun j v hv =>
    (hwmax j hv).trans (hj₀ j)
  refine ⟨_, (norm_nonneg _).lt_of_ne fun h0 => hne (funext fun y => ?_), hbd, j₀, w j₀, hw j₀, rfl⟩
  rw [← h0] at hbd
  by_cases hy : ∀ j, y ∉ (P.coord j a).symm '' ball (P.centre j) (P.radius j / 4)
  · exact norm_le_zero_iff.1 (hout F hF 0 hbd y hy)
  · obtain ⟨j, u, hu, rfl⟩ := not_forall_not.1 hy
    obtain ⟨G, -, hG, hGM⟩ := hdiv F hF 0 hbd j
    have hu2 : u ∈ ball (P.centre j) (P.radius j / 2) :=
      ball_subset_ball (by linarith [(P.isLimit j).pos]) hu
    by_cases hb : u = P.pole q j a
    · rw [hb, pole, (P.coord j a).left_inv (ha j).2.2.1]
      exact hF.2.1 j
    · have h1 := hGM u (ball_subset_closedBall hu)
      rw [mul_zero] at h1
      rw [hG u hu2 hb, norm_le_zero_iff.1 h1, zero_div]
      rfl

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [∀ a, CompactSpace (Y a)] [∀ a, T2Space (Y a)]
  [∀ a, IsManifold 𝓘(ℂ) ω (Y a)] [Nonempty ι] in
/-- A limit of functions attaining absolute value `1` on the circles is not zero. -/
private theorem ne_zero_of_attained {u : Ultrafilter α} (hu : (u : Filter α) ≤ l)
    {F : ∀ a, Y a → ℂ} {G : X → ℂ}
    (hG : ∀ K, IsCompact K → Disjoint K (B ∪ range p) →
      TendstoUniformlyOn (fun a x => F a (h a x)) G (u : Filter α) K)
    (hatt : ∀ᶠ a in (u : Filter α), ∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
      ‖F a ((P.coord j a).symm w)‖ = 1) : G ≠ 0 := by
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 hatt
  have hr := (P.isLimit j).pos
  set c := P.centre j with hc
  set r := P.radius j with hr'
  have hsub : closedBall c (3 * r / 8) ⊆ closedBall c r :=
    closedBall_subset_closedBall (by linarith)
  let K : Set X := (P.chart j).symm '' (closedBall c (3 * r / 8) \ ball c (r / 8))
  have hK : IsCompact K := ((isCompact_closedBall c _).diff isOpen_ball).image_of_continuousOn
    ((P.chart j).continuousOn_symm.mono
      ((sdiff_subset.trans hsub).trans (P.isLimit j).subset_target))
  have hKd : Disjoint K (B ∪ range p) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hb
    have hd : (P.chart j).symm v ∈ P.disc j := mem_image_of_mem _ (hsub hv.1)
    rcases hb with hb | ⟨i, hi⟩
    · exact Set.disjoint_left.1 (P.disjoint_special j) hd hb
    · obtain rfl : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (P.pairwise_disjoint hij) (P.mem_disc i) (hi ▸ hd)
      refine hv.2 ?_
      rw [← (P.chart i).right_inv ((P.isLimit i).subset_target (hsub hv.1)), ← hi]
      exact mem_ball_self (by linarith)
  intro h0
  obtain ⟨a, ⟨w, hw, hw1⟩, hc', hclose, hu1⟩ :=
    (hj.and (((P.isLimit j).eventually_chart.filter_mono hu).and
      (((Metric.tendstoUniformlyOn_iff.1 (P.isLimit j).tendsto (r / 8)
        (by linarith)).filter_mono hu).and
        (Metric.tendstoUniformlyOn_iff.1 (hG K hK hKd) 1 one_pos)))).exists
  have hwc : dist w c = r / 4 := hw
  have hw2 : w ∈ ball c (r / 2) := mem_ball.2 (by linarith)
  obtain ⟨_, ⟨v, hv, rfl⟩, hvw⟩ := hc'.2.2.2 (mem_image_of_mem _ hw2)
  have h1 := hclose v hv
  rw [id, show P.coord j a (h a ((P.chart j).symm v)) = w by
    rw [hvw, (P.coord j a).right_inv (hc'.2.2.1 hw2)]] at h1
  have hvK : (P.chart j).symm v ∈ K := ⟨v, ⟨mem_closedBall.2
    (by linarith [dist_triangle v w c]), fun hvb => by
      linarith [dist_triangle w v c, dist_comm w v, mem_ball.1 hvb]⟩, rfl⟩
  have h2 := hu1 _ hvK
  rw [hvw, h0, Pi.zero_apply, dist_zero_left] at h2
  exact h2.ne hw1

/-- **The spaces of functions eventually match.**  Let the values at points `y i` off the special
points and the poles be coordinates on the space of functions with simple poles at the points,
and its dimension eventually at most that of the spaces on the converging surfaces.  Then
eventually the functions on these are those with prescribed values at the images of the `y i`:
the maps `e a` keep these values, and when functions `f a` converge pointwise to `f`, the
`e a (f a)` converge to `f`, uniformly on compact sets off the special points and the poles, with
uniformly converging numerators. -/
theorem eventually_exists_linearEquiv (H : IsCurveLimit l node nodeY h B)
    (hq : IsPoleFamily l h p q) {τ : Type*} [Fintype τ] {y : τ → X}
    (hy : ∀ i, y i ∉ B ∪ range p)
    (hev : Function.Bijective fun (f : polarFunctions node p) i => (f : X → ℂ) (y i))
    (hdim : ∀ᶠ a in l, Module.finrank ℂ (polarFunctions node p) ≤
      Module.finrank ℂ (polarFunctions (nodeY a) (q a))) :
    ∃ e : ∀ a, polarFunctions node p →ₗ[ℂ] polarFunctions (nodeY a) (q a),
      (∀ᶠ a in l, Function.Bijective (e a) ∧
        ∀ (f : polarFunctions node p) i, (e a f : Y a → ℂ) (h a (y i)) = (f : X → ℂ) (y i)) ∧
      ∀ (f : α → polarFunctions node p) (f₀ : polarFunctions node p),
        (∀ x, Tendsto (fun a => (f a : X → ℂ) x) l (𝓝 ((f₀ : X → ℂ) x))) →
        (∀ K, IsCompact K → Disjoint K (B ∪ range p) →
          TendstoUniformlyOn (fun a x => (e a (f a) : Y a → ℂ) (h a x)) f₀ l K) ∧
        ∀ j, ∀ ρ < P.radius j / 4,
          TendstoUniformlyOn
            (fun a => numerator (P.coord j a) (P.pole q j a) (e a (f a) : Y a → ℂ))
            (numerator (P.chart j) (P.centre j) (f₀ : X → ℂ)) l
            (closedBall (P.centre j) ρ) := by
  classical
  let V := polarFunctions node p
  let evT : V →ₗ[ℂ] (τ → ℂ) := (LinearMap.funLeft ℂ ℂ y).comp V.subtype
  let evE : V ≃ₗ[ℂ] (τ → ℂ) := LinearEquiv.ofBijective evT hev
  have := Module.Finite.equiv evE.symm
  let π : (τ → ℂ) →ₗ[ℂ] V := evE.symm.toLinearMap
  have hπ : π.comp evT = LinearMap.id := LinearMap.ext evE.symm_apply_apply
  let Ψ : ∀ a, polarFunctions (nodeY a) (q a) →ₗ[ℂ] V := fun a =>
    π.comp ((LinearMap.funLeft ℂ ℂ fun t => h a (y t)).comp (Submodule.subtype _))
  -- limits commute with the sampling
  have hlim : ∀ (u : Ultrafilter α) (F : ∀ a, polarFunctions (nodeY a) (q a)) (G : V),
      (∀ K, IsCompact K → Disjoint K (B ∪ range p) →
        TendstoUniformlyOn (fun a x => (F a : Y a → ℂ) (h a x)) (G : X → ℂ) (u : Filter α) K) →
      ∀ x, Tendsto (fun a => (Ψ a (F a) : X → ℂ) x) (u : Filter α) (𝓝 ((G : X → ℂ) x)) := by
    intro u F G hG x
    have hv : Tendsto (fun a t => (F a : Y a → ℂ) (h a (y t))) (u : Filter α) (𝓝 (evT G)) :=
      tendsto_pi_nhds.2 fun t => (hG _ isCompact_singleton
        (Set.disjoint_singleton_left.2 (hy t))).tendsto_at rfl
    have := ((((LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp (V.subtype.comp π)
      ).continuous_of_finiteDimensional).tendsto _).comp hv
    have h1 : Tendsto (fun a => ((π fun t => (F a : Y a → ℂ) (h a (y t)) : V) : X → ℂ) x)
        (u : Filter α) (𝓝 (((π (evT G) : V) : X → ℂ) x)) := this
    rw [show π (evT G) = G from LinearMap.congr_fun hπ G] at h1
    exact h1
  -- normalised functions whose samples tend to zero do not exist
  have hkey : ∀ (u : Ultrafilter α), (u : Filter α) ≤ l →
      ∀ F : ∀ a, polarFunctions (nodeY a) (q a),
      (∀ᶠ a in (u : Filter α), P.IsBoundedOnCircles a (F a : Y a → ℂ) 1 ∧
        ∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
          ‖(F a : Y a → ℂ) ((P.coord j a).symm w)‖ = 1) →
      ¬ ∀ x, Tendsto (fun a => (Ψ a (F a) : X → ℂ) x) (u : Filter α) (𝓝 0) := by
    intro u hu F hF hzero
    obtain ⟨G, hG, hK, -⟩ := P.exists_limit H hq hu
      (F := fun a => (F a : Y a → ℂ)) (hF.mono fun a ha => ⟨(F a).2, ha.1⟩)
    refine P.ne_zero_of_attained hu hK (hF.mono fun a ha => ha.2) (funext fun x => ?_)
    exact tendsto_nhds_unique (hlim u F ⟨G, hG⟩ hK x) (hzero x)
  have hscale : ∀ (a : α) (F : polarFunctions (nodeY a) (q a)) (M : ℝ), 0 < M →
      P.IsBoundedOnCircles a (F : Y a → ℂ) M →
      (∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
        ‖(F : Y a → ℂ) ((P.coord j a).symm w)‖ = M) →
      P.IsBoundedOnCircles a (((M : ℂ)⁻¹ • F : polarFunctions _ _) : Y a → ℂ) 1 ∧
        ∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
          ‖(((M : ℂ)⁻¹ • F : polarFunctions _ _) : Y a → ℂ) ((P.coord j a).symm w)‖ = 1 := by
    intro a F M hM hb hatt
    have hn : ‖((M : ℂ))⁻¹‖ = M⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hM.le]
    refine ⟨fun j w hw => ?_, ?_⟩
    · show ‖(M : ℂ)⁻¹ • (F : Y a → ℂ) _‖ ≤ 1
      rw [norm_smul, hn, inv_mul_le_iff₀ hM, mul_one]
      exact hb j w hw
    · obtain ⟨j, w, hw, hwM⟩ := hatt
      refine ⟨j, w, hw, ?_⟩
      show ‖(M : ℂ)⁻¹ • (F : Y a → ℂ) _‖ = 1
      rw [norm_smul, hn, hwM, inv_mul_cancel₀ hM.ne']
  have hinj : ∀ᶠ a in l, Function.Injective (Ψ a) := by
    by_contra hnot
    obtain ⟨u, hu⟩ := Ultrafilter.exists_le (f := l ⊓ 𝓟 {a | ¬ Function.Injective (Ψ a)})
      (h := frequently_iff_neBot.1 (not_eventually.1 hnot))
    have hev : ∀ᶠ a in (u : Filter α), ∃ F : polarFunctions (nodeY a) (q a),
        (P.IsBoundedOnCircles a (F : Y a → ℂ) 1 ∧ ∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
          ‖(F : Y a → ℂ) ((P.coord j a).symm w)‖ = 1) ∧ Ψ a F = 0 := by
      filter_upwards [(P.eventually_exists_max H hq).filter_mono (hu.trans inf_le_left),
        le_principal_iff.1 (hu.trans inf_le_right)] with a ha hni
      obtain ⟨F, hF, hF0⟩ : ∃ F, Ψ a F = 0 ∧ F ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hni (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hall))
      obtain ⟨M, hM, hb, hatt⟩ := ha F F.2 fun h0 => hF0 (Subtype.ext h0)
      exact ⟨(M : ℂ)⁻¹ • F, hscale a F M hM hb hatt, by rw [map_smul, hF, smul_zero]⟩
    let F : ∀ a, polarFunctions (nodeY a) (q a) := fun a =>
      if hh : ∃ F : polarFunctions (nodeY a) (q a),
        (P.IsBoundedOnCircles a (F : Y a → ℂ) 1 ∧ ∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
          ‖(F : Y a → ℂ) ((P.coord j a).symm w)‖ = 1) ∧ Ψ a F = 0 then hh.choose else 0
    have hF : ∀ᶠ a in (u : Filter α), (P.IsBoundedOnCircles a (F a : Y a → ℂ) 1 ∧
        ∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
          ‖(F a : Y a → ℂ) ((P.coord j a).symm w)‖ = 1) ∧ Ψ a (F a) = 0 := by
      filter_upwards [hev] with a ha
      simp only [F, dif_pos ha]
      exact ha.choose_spec
    exact hkey u (hu.trans inf_le_left) F (hF.mono fun a ha => ha.1) fun x =>
      tendsto_const_nhds.congr' (hF.mono fun a ha =>
        (congrArg (fun z : V => (z : X → ℂ) x) ha.2).symm)
  have hbij : ∀ᶠ a in l, Function.Bijective (Ψ a) := by
    filter_upwards [hinj, hdim] with a ha hd
    have := FiniteDimensional.of_injective (Ψ a) ha
    exact ⟨ha, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((LinearMap.finrank_le_finrank_of_injective ha).antisymm hd)).1 ha⟩
  let e : ∀ a, V →ₗ[ℂ] polarFunctions (nodeY a) (q a) := fun a =>
    if hh : Function.Bijective (Ψ a) then (LinearEquiv.ofBijective (Ψ a) hh).symm.toLinearMap
    else 0
  have he : ∀ᶠ a in l, Function.Bijective (e a) ∧ ∀ f, Ψ a (e a f) = f := by
    filter_upwards [hbij] with a ha
    simp only [e, dif_pos ha]
    exact ⟨(LinearEquiv.ofBijective (Ψ a) ha).symm.bijective,
      fun f => (LinearEquiv.ofBijective (Ψ a) ha).apply_symm_apply f⟩
  have hval : ∀ᶠ a in l, ∀ g i, (e a g : Y a → ℂ) (h a (y i)) = (g : X → ℂ) (y i) :=
    he.mono fun a ha g i => congrFun (evE.symm.injective
      ((ha.2 g).trans (evE.symm_apply_apply g).symm) :
        (fun t => (e a g : Y a → ℂ) (h a (y t))) = evT g) i
  refine ⟨e, (he.and hval).mono fun a ha => ⟨ha.1.1, ha.2⟩, fun f f₀ hf => ?_⟩
  -- along every ultrafilter the functions converge
  have hconv : ∀ u : Ultrafilter α, (u : Filter α) ≤ l →
      (∀ K, IsCompact K → Disjoint K (B ∪ range p) →
        TendstoUniformlyOn (fun a x => (e a (f a) : Y a → ℂ) (h a x)) f₀ (u : Filter α) K) ∧
      ∀ j, ∀ ρ < P.radius j / 4,
        TendstoUniformlyOn (fun a => numerator (P.coord j a) (P.pole q j a) (e a (f a) : Y a → ℂ))
          (numerator (P.chart j) (P.centre j) (f₀ : X → ℂ)) (u : Filter α)
          (closedBall (P.centre j) ρ) := by
    intro u hu
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ a in (u : Filter α),
        P.IsBoundedOnCircles a (e a (f a) : Y a → ℂ) M := by
      by_contra hall
      push Not at hall
      have hev : ∀ n : ℕ, ∀ᶠ a in (u : Filter α),
          ∃ M, (n : ℝ) < M ∧ P.IsBoundedOnCircles a (e a (f a) : Y a → ℂ) M ∧
            ∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
              ‖(e a (f a) : Y a → ℂ) ((P.coord j a).symm w)‖ = M := by
        intro n
        filter_upwards [(P.eventually_exists_max H hq).filter_mono hu,
          hall n] with a ha hnb
        obtain ⟨M, -, hb, hatt⟩ := ha _ (e a (f a)).2 fun h0 => hnb fun j w _ => by
          rw [h0, Pi.zero_apply, norm_zero]; exact Nat.cast_nonneg n
        exact ⟨M, not_le.1 fun hle => hnb fun j w hw => (hb j w hw).trans hle, hb, hatt⟩
      let m : α → ℝ := fun a =>
        if hh : ∃ M, 0 < M ∧ P.IsBoundedOnCircles a (e a (f a) : Y a → ℂ) M ∧
            ∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
              ‖(e a (f a) : Y a → ℂ) ((P.coord j a).symm w)‖ = M then hh.choose else 0
      have hm : ∀ n : ℕ, ∀ᶠ a in (u : Filter α), (n : ℝ) < m a ∧
          P.IsBoundedOnCircles a (e a (f a) : Y a → ℂ) (m a) ∧
            ∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
              ‖(e a (f a) : Y a → ℂ) ((P.coord j a).symm w)‖ = m a := by
        intro n
        filter_upwards [hev n] with a ⟨M, hnM, hb, hatt⟩
        have hh : ∃ M, 0 < M ∧ P.IsBoundedOnCircles a (e a (f a) : Y a → ℂ) M ∧
            ∃ j, ∃ w ∈ sphere (P.centre j) (P.radius j / 4),
              ‖(e a (f a) : Y a → ℂ) ((P.coord j a).symm w)‖ = M :=
          ⟨M, (Nat.cast_nonneg n).trans_lt hnM, hb, hatt⟩
        simp only [m, dif_pos hh]
        obtain ⟨-, hb', j', w', hw', hw''⟩ := hh.choose_spec
        obtain ⟨j, w, hw, hwM⟩ := hatt
        exact ⟨hnM.trans_le ((hwM.symm.trans_le (hb' j w hw))), hb', j', w', hw', hw''⟩
      have hmt : Tendsto m (u : Filter α) atTop := tendsto_atTop.2 fun b => by
        obtain ⟨n, hn⟩ := exists_nat_ge b
        exact (hm n).mono fun a ha => hn.trans ha.1.le
      refine hkey u hu (fun a => (m a : ℂ)⁻¹ • e a (f a)) ((hm 0).mono fun a ha => hscale a _ _
        (by simpa using ha.1) ha.2.1 ha.2.2) fun x => ?_
      have h1 : Tendsto (fun a => (m a : ℂ)⁻¹ * (f a : X → ℂ) x) (u : Filter α) (𝓝 0) := by
        have h2 : Tendsto (fun a => ((m a)⁻¹ : ℝ)) (u : Filter α) (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hmt
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp h2).mul ((hf x).mono_left hu)
      refine h1.congr' ((he.filter_mono hu).mono fun a ha => ?_)
      show _ = ((Ψ a ((m a : ℂ)⁻¹ • e a (f a)) : V) : X → ℂ) x
      rw [map_smul, ha.2 (f a)]
      rfl
    obtain ⟨G, hG, hK, hnum⟩ := P.exists_limit H hq hu
      (F := fun a => (e a (f a) : Y a → ℂ)) (hM.mono fun a ha => ⟨(e a (f a)).2, ha⟩)
    have hfG : (f₀ : X → ℂ) = G := funext fun x => (tendsto_nhds_unique
      (hlim u (fun a => e a (f a)) ⟨G, hG⟩ hK x)
      (((hf x).mono_left hu).congr' ((he.filter_mono hu).mono fun a ha =>
        (congrArg (fun z : V => (z : X → ℂ) x) (ha.2 (f a))).symm))).symm
    rw [hfG]
    exact ⟨hK, hnum⟩
  exact ⟨fun K hK hKd U hU => mem_iff_ultrafilter.2 fun u hu => (hconv u hu).1 K hK hKd U hU,
    fun j ρ hρ U hU => mem_iff_ultrafilter.2 fun u hu => (hconv u hu).2 j ρ hρ U hU⟩

/-- **Perturbation of functions with simple poles.**  When the functions with simple poles at the
points form a space of dimension eventually at most those of the converging surfaces, each is
the limit of such functions on these. -/
theorem exists_tendsto (H : IsCurveLimit l node nodeY h B)
    (hq : IsPoleFamily l h p q)
    [FiniteDimensional ℂ (polarFunctions node p)]
    (hdim : ∀ᶠ a in l, Module.finrank ℂ (polarFunctions node p) ≤
      Module.finrank ℂ (polarFunctions (nodeY a) (q a)))
    {f : X → ℂ} (hf : f ∈ polarFunctions node p) :
    ∃ F : ∀ a, Y a → ℂ, (∀ a, F a ∈ polarFunctions (nodeY a) (q a)) ∧
      (∀ K, IsCompact K → Disjoint K (B ∪ range p) →
        TendstoUniformlyOn (fun a x => F a (h a x)) f l K) ∧
      ∀ j, ∀ ρ < P.radius j / 4,
        TendstoUniformlyOn (fun a => numerator (P.coord j a) (P.pole q j a) (F a))
          (numerator (P.chart j) (P.centre j) f) l (closedBall (P.centre j) ρ) := by
  obtain ⟨y, -, hy, hev⟩ := exists_testPoints (node := node) (p := p) H.finite_special
  obtain ⟨e, -, he⟩ := P.eventually_exists_linearEquiv H hq hy hev hdim
  exact ⟨fun a => e a ⟨f, hf⟩, fun a => (e a ⟨f, hf⟩).2,
    he (fun _ => ⟨f, hf⟩) ⟨f, hf⟩ fun _ => tendsto_const_nhds⟩

end StableMappingClass.Moduli.PoleCoordinates
