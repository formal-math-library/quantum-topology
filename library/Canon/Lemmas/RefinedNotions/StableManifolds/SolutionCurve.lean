/-
Curves of solutions with a given velocity.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines
import Canon.Lemmas.Analysis.SemilinearFlow.SolutionFamily
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedConvergence

/-!
# Curves of solutions with a given velocity

The bounded solutions of an equation `z' + D z + f(e(t), s, z) = 0` depend on the parameter `s`.  If
the linearised equation along a solution for `s = 0` is onto, then every solution of the equation
which is linearised in the solution and the parameter is the velocity of a curve of solutions.  The
curve is smooth in the parameter and the time.

## Main result

* `RefinedNotions.exists_solutionCurve`
-/

open Filter Function Set Topology
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open SemilinearFlow
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace RefinedNotions

variable {ι H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}

/-- Projections which move with the translations for small times can be extended to all times. -/
private theorem exists_globalProjection {V : Submodule ℝ (ℝ →ᵇ H)} {M : ℝ → (ℝ →ᵇ H) →L[ℝ] V}
    (hM : ContDiff ℝ ∞ fun p : (ℝ →ᵇ H) × ℝ => M p.2 p.1)
    (hMτ : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ z : ℝ →ᵇ H, M τ (SemilinearFlow.translate z τ) = M 0 z) :
    ∃ N : ℝ → (ℝ →ᵇ H) →L[ℝ] V, (ContDiff ℝ ∞ fun p : (ℝ →ᵇ H) × ℝ => N p.2 p.1) ∧
      N 0 = M 0 ∧ ∀ (τ : ℝ) (z : ℝ →ᵇ H), N τ (SemilinearFlow.translate z τ) = N 0 z := by
  have h1 (z : ℝ →ᵇ H) (a t : ℝ) : SemilinearFlow.translate z a t = z (t + a) := by
    first
    | rfl
    | (rw [add_comm t a]; rfl)
  have h2 (z : ℝ →ᵇ H) (a b : ℝ) : SemilinearFlow.translate (SemilinearFlow.translate z a) b =
      SemilinearFlow.translate z (a + b) := by
    refine DFunLike.ext _ _ fun t => ?_
    rw [h1, h1, h1, add_assoc, add_comm b a]
  have h3 (z : ℝ →ᵇ H) : SemilinearFlow.translate z 0 = z := by
    refine DFunLike.ext _ _ fun t => ?_
    rw [h1, add_zero]
  have hn (z : ℝ →ᵇ H) (a : ℝ) : ‖SemilinearFlow.translate z a‖ ≤ ‖z‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t => ?_
    rw [h1]
    exact z.norm_coe_le_norm _
  have h4 (a : ℝ) : ∃ T : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), ∀ z, T z = SemilinearFlow.translate z a :=
    ⟨LinearMap.mkContinuous
      { toFun := fun z => SemilinearFlow.translate z a
        map_add' := fun x y => DFunLike.ext _ _ fun t => by simp [h1]
        map_smul' := fun c x => DFunLike.ext _ _ fun t => by simp [h1] }
      1 fun z => (hn z a).trans_eq (one_mul _).symm, fun _ => rfl⟩
  choose T hT using h4
  refine ⟨fun τ => (M 0).comp (T (-τ)), ?_, ?_, fun τ z => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun q => ?_
    have h5 : ContDiff ℝ ∞ fun p : (ℝ →ᵇ H) × ℝ => M (p.2 - q.2) (T (-q.2) p.1) :=
      hM.comp (((T (-q.2)).contDiff.comp contDiff_fst).prodMk (contDiff_snd.sub contDiff_const))
    have h6 : Tendsto (fun p : (ℝ →ᵇ H) × ℝ => p.2 - q.2) (𝓝 q) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (sub_self _)
    refine h5.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h6.eventually hMτ] with p hp
    have h7 : M (p.2 - q.2) (SemilinearFlow.translate (SemilinearFlow.translate p.1 (-p.2))
        (p.2 - q.2)) = M 0 (SemilinearFlow.translate p.1 (-p.2)) := hp _
    rw [h2, show -p.2 + (p.2 - q.2) = -q.2 by ring] at h7
    show M 0 (T (-p.2) p.1) = M (p.2 - q.2) (T (-q.2) p.1)
    rw [hT, hT]
    exact h7.symm
  · refine ContinuousLinearMap.ext fun z => ?_
    show M 0 (T (-0) z) = M 0 z
    rw [hT, neg_zero, h3]
  · show M 0 (T (-τ) (SemilinearFlow.translate z τ)) = M 0 (T (-0) z)
    rw [hT, hT, h2, add_neg_cancel, neg_zero]

/-- Local inverses, which are smooth wherever the map is. -/
private theorem exists_localInverse {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {Φ : X → Y} {a : X}
    (hΦ : ContDiffAt ℝ ∞ Φ a) (h : Bijective (fderiv ℝ Φ a)) :
    ∃ (Ψ : Y → X) (D : Y →L[ℝ] X), Ψ (Φ a) = a ∧ (∀ᶠ x in 𝓝 a, Ψ (Φ x) = x) ∧
      HasFDerivAt Ψ D (Φ a) ∧ (∀ v, D (fderiv ℝ Φ a v) = v) ∧
        ∀ᶠ y in 𝓝 (Φ a), Φ (Ψ y) = y ∧ (ContDiffAt ℝ ∞ Φ (Ψ y) → ContDiffAt ℝ ∞ Ψ y) := by
  obtain ⟨L, hL⟩ : ∃ L : X ≃L[ℝ] Y, (L : X →L[ℝ] Y) = fderiv ℝ Φ a :=
    ⟨.ofBijective (fderiv ℝ Φ a) (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2),
      ContinuousLinearMap.ext fun _ => rfl⟩
  have h1 : HasStrictFDerivAt Φ (L : X →L[ℝ] Y) a := by
    rw [hL]
    exact hΦ.hasStrictFDerivAt (by simp)
  let T := h1.toOpenPartialHomeomorph Φ
  have ha : a ∈ T.source := h1.mem_toOpenPartialHomeomorph_source
  have h2 : Tendsto T.symm (𝓝 (Φ a)) (𝓝 a) := T.tendsto_symm ha
  have h3 : ∀ᶠ x in 𝓝 a, fderiv ℝ Φ x ∈ range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y) :=
    (hΦ.continuousAt_fderiv (by simp)).eventually_mem (hL ▸ L.nhds)
  refine ⟨T.symm, (L.symm : Y →L[ℝ] X), T.left_inv ha, T.eventually_left_inverse ha,
    h1.to_localInverse.hasFDerivAt, fun v => ?_, ?_⟩
  · rw [← hL]
    exact L.symm_apply_apply v
  · filter_upwards [T.open_target.mem_nhds (T.map_source ha), h2.eventually h3] with y hy hy'
    obtain ⟨L', hL'⟩ := hy'
    have h4 : (L' : X →L[ℝ] Y) = fderiv ℝ Φ (T.symm y) := hL'
    refine ⟨T.right_inv hy, fun h => T.contDiffAt_symm (f₀' := L') hy ?_ h⟩
    rw [h4]
    exact (h.differentiableAt (by simp)).hasFDerivAt

private theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y u : F) :
    HasDerivAt (fun r : ℝ => y + r • u) u 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y

private theorem uniformContinuous_of_limits {z : ℝ → H} (hz : Continuous z) {x x' : H}
    (hx : Tendsto z atBot (𝓝 x)) (hx' : Tendsto z atTop (𝓝 x')) : UniformContinuous z := by
  let σ : ℝ → ℝ := fun t => max 0 (min t 1)
  have hσ : UniformContinuous σ := ((LipschitzWith.id.min_const 1).const_max 0).uniformContinuous
  have h1 : UniformContinuous fun t => x + σ t • (x' - x) :=
    uniformContinuous_const.add
      ((ContinuousLinearMap.toSpanSingleton ℝ (x' - x)).uniformContinuous.comp hσ)
  have h2 : Tendsto (fun t => z t - (x + σ t • (x' - x))) (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]
    refine Tendsto.sup ?_ ?_
    · have h3 := hx.sub_const x
      rw [sub_self] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      have h4 : σ t = 0 := max_eq_left ((min_le_left t 1).trans ht)
      simp [h4]
    · have h3 := hx'.sub_const x'
      rw [sub_self] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have h4 : σ t = 1 := by simp [σ, min_eq_right ht]
      simp [h4]
  have h3 : UniformContinuous fun t => z t - (x + σ t • (x' - x)) + (x + σ t • (x' - x)) :=
    ((hz.sub h1.continuous).uniformContinuous_of_tendsto_cocompact h2).add h1
  simpa only [sub_add_cancel] using h3

private theorem isSolution_shift {f v : ℝ → H} (h : IsSolution b lam f v) (τ : ℝ) :
    IsSolution b lam (fun t => f (t + τ)) fun t => v (t + τ) := by
  first
  | exact fun t k => (h (t + τ) k).comp_add_const t τ
  | exact fun k t => (h k (t + τ)).comp_add_const t τ

/-- Curves of solutions, if the solutions near the given one stay in compact sets. -/
private theorem exists_curve [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {O : Set ((E × ℝ) × H)} (hO : IsOpen O)
    {f : (E × ℝ) × H → H} (hf : ContDiffOn ℝ ∞ f O) {e : ℝ →ᵇ E} (he : ∀ j, IsBddSmooth j e)
    {z₀ : ℝ →ᵇ H} (hz₀ : IsSolution b lam (fun t => -f ((e t, 0), z₀ t)) z₀)
    {x x' : H} (hx : Tendsto z₀ atBot (𝓝 x)) (hx' : Tendsto z₀ atTop (𝓝 x'))
    (hK : ∀ᶠ q : ℝ × (ℝ →ᵇ H) in 𝓝 (0, z₀),
      IsSolution b lam (fun t => -f ((e t, q.1), q.2 t)) q.2 →
        ∃ K ⊆ O, IsCompact K ∧ ∀ t, ((e t, q.1), q.2 t) ∈ K)
    {B : ℝ →ᵇ (H →L[ℝ] H)} (hB : ∀ t u, B t u = fderiv ℝ f ((e t, 0), z₀ t) (0, u))
    {B₀ B₁ : H →L[ℝ] H} (h₀ : Tendsto B atBot (𝓝 B₀)) (h₁ : Tendsto B atTop (𝓝 B₁))
    (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ)
    (hs : ∀ g : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsSolution b lam (fun t => g t - B t (v t)) v) {w : ℝ →ᵇ H}
    (hw : IsSolution b lam (fun t => -fderiv ℝ f ((e t, 0), z₀ t) ((0, 1), w t)) w) :
    ∃ Z : ℝ → ℝ →ᵇ H, Z 0 = z₀ ∧ HasDerivAt Z w 0 ∧ ∀ᶠ s in 𝓝 0,
      IsSolution b lam (fun t => -f ((e t, s), Z s t)) (Z s) ∧
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => SemilinearFlow.translate (Z p.1) p.2) (s, 0) := by
  -- the parameter as a constant path
  set e' : ℝ → ℝ →ᵇ E × ℝ := fun s => pairPath (e, s • (1 : ℝ →ᵇ ℝ))
  have he' (s t : ℝ) : e' s t = (e t, s) := by simp [e', pairPath_apply]
  have hes : ContDiff ℝ ∞ fun p : ℝ × ℝ => SemilinearFlow.translate (e' p.1) p.2 := by
    have h1 : (fun p : ℝ × ℝ => SemilinearFlow.translate (e' p.1) p.2) = fun p =>
        pairPath (SemilinearFlow.translate e p.2, p.1 • (1 : ℝ →ᵇ ℝ)) :=
      funext fun p => DFunLike.ext _ _ fun t => by simp [he', pairPath_apply]
    rw [h1]
    exact (pairPath (α := ℝ) (E := E) (F := ℝ)).contDiff.comp
      (((contDiff_translate he).comp contDiff_snd).prodMk (contDiff_fst.smul contDiff_const))
  -- the nonlinear term, for each parameter and each translation in time
  let Q : (ℝ →ᵇ H) × (ℝ × ℝ) → (ℝ →ᵇ (E × ℝ) × H) := fun p =>
    pairPath (SemilinearFlow.translate (e' p.2.1) p.2.2, p.1)
  have hQa (p : (ℝ →ᵇ H) × (ℝ × ℝ)) (t : ℝ) : Q p t = ((e (t + p.2.2), p.2.1), p.1 t) := by
    simp [Q, he', pairPath_apply]
  have hQc : ContDiff ℝ ∞ Q := (pairPath (α := ℝ) (E := E × ℝ) (F := H)).contDiff.comp
    ((hes.comp contDiff_snd).prodMk contDiff_fst)
  let S : (ℝ →ᵇ H) × (ℝ × ℝ) → (ℝ →ᵇ H) := fun p => superpose f (Q p)
  have hS {z : ℝ →ᵇ H} {s : ℝ} (h : ∃ K ⊆ O, IsCompact K ∧ ∀ t, ((e t, s), z t) ∈ K) :
      ContDiffAt ℝ ∞ S (z, (s, 0)) ∧ ∀ᶠ p in 𝓝 (z, (s, (0 : ℝ))), ∀ t,
        S p t = f ((e (t + p.2.2), p.2.1), p.1 t) := by
    obtain ⟨K, hKO, hKc, hzK⟩ := h
    have h1 (t : ℝ) : Q (z, (s, 0)) t ∈ K := by
      rw [hQa]
      simpa using hzK t
    have h2 : ContDiffAt ℝ ∞ (superpose f) (Q (z, (s, 0))) :=
      contDiffAt_superpose hO hf hKc hKO h1
    exact ⟨h2.comp (z, (s, (0 : ℝ))) (f := Q) hQc.contDiffAt,
      (hQc.continuous.continuousAt.eventually
        (eventually_superpose_apply hO hf hKc hKO h1)).mono fun p hp t =>
          (hp t).2.trans (congrArg f (hQa p t))⟩
  have hK₀ : ∃ K ⊆ O, IsCompact K ∧ ∀ t, ((e t, 0), z₀ t) ∈ K := hK.self_of_nhds hz₀
  obtain ⟨hS0, hSe⟩ := hS (z := z₀) (s := 0) hK₀
  have hfd (t : ℝ) : DifferentiableAt ℝ f ((e t, 0), z₀ t) := by
    obtain ⟨K, hKO, -, hzK⟩ := hK₀
    exact (hf.contDiffAt (hO.mem_nhds (hKO (hzK t)))).differentiableAt (by simp)
  obtain ⟨S', hSd⟩ : ∃ S', HasFDerivAt S S' (z₀, ((0 : ℝ), (0 : ℝ))) :=
    ⟨_, (hS0.differentiableAt (by simp)).hasFDerivAt⟩
  have hl2 (σ : ℝ) : HasDerivAt (fun r : ℝ => (r * σ, (0 : ℝ))) (σ, 0) 0 :=
    (hasDerivAt_mul_const σ).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hSl (v : ℝ →ᵇ H) (σ : ℝ) :
      HasDerivAt (fun r : ℝ => S (z₀ + r • v, (r * σ, 0))) (S' (v, (σ, 0))) 0 :=
    hSd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_line z₀ v).prodMk (hl2 σ)) (by simp)
  have hS' (v : ℝ →ᵇ H) (σ t : ℝ) :
      S' (v, (σ, 0)) t = fderiv ℝ f ((e t, 0), z₀ t) ((0, σ), v t) := by
    have h1 := (BoundedContinuousFunction.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hSl v σ)
    have h2 : HasDerivAt (fun r : ℝ => S (z₀ + r • v, (r * σ, 0)) t) (S' (v, (σ, 0)) t) 0 := h1
    have h3 : HasDerivAt (fun r : ℝ => ((e t, r * σ), z₀ t + r • v t)) ((0, σ), v t) 0 :=
      ((hasDerivAt_const (0 : ℝ) (e t)).prodMk (hasDerivAt_mul_const σ)).prodMk
        (hasDerivAt_line (z₀ t) (v t))
    have h4 : HasDerivAt (fun r : ℝ => f ((e t, r * σ), z₀ t + r • v t))
        (fderiv ℝ f ((e t, 0), z₀ t) ((0, σ), v t)) 0 :=
      (hfd t).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)
    have h5 : Tendsto (fun r : ℝ => (z₀ + r • v, (r * σ, (0 : ℝ)))) (𝓝 0)
        (𝓝 (z₀, ((0 : ℝ), (0 : ℝ)))) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact h2.unique (h4.congr_of_eventuallyEq ((h5.eventually hSe).mono fun r hr =>
      (hr t).trans (by simp)))
  -- the solutions are fixed points
  obtain ⟨m, G, hG, hfred⟩ := exists_green (b := b) hfin
  have hGs {y z : ℝ →ᵇ H} {g : ℝ → H} (h : ∀ t, y t = g t) :
      IsSolution b lam g z ↔ G (m • z + y) = z := by
    rw [← hG]
    refine iff_of_eq (congrArg (fun g => IsSolution b lam g z) (funext fun t => ?_))
    simp only [BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul,
      Pi.add_apply, h]
    abel
  have hsol {z : ℝ →ᵇ H} {c : ℝ × ℝ} (h : ∀ t, S (z, c) t = f ((e (t + c.2), c.1), z t)) :
      IsSolution b lam (fun t => -f ((e (t + c.2), c.1), z t)) z ↔ G (m • z + -S (z, c)) = z :=
    hGs fun t => congrArg Neg.neg (h t)
  obtain ⟨y₀, hyd⟩ : ∃ y, y = m • z₀ + -S (z₀, ((0 : ℝ), (0 : ℝ))) := ⟨_, rfl⟩
  have hy₀ : G y₀ = z₀ := by
    rw [hyd]
    exact (hsol (c := (0, 0)) hSe.self_of_nhds).1 (by simpa using hz₀)
  -- the linearised equation
  obtain ⟨A, hAfin, hAa⟩ : ∃ A : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), FiniteDimensional ℝ A.ker ∧
      ∀ u t, A u t = u t - m • G u t + B t (G u t) :=
    ⟨_, (hfred B B₀ B₁ h₀ h₁ hB₀ hB₁).finite_ker, fun u t => by first | rfl | simp⟩
  have hA' (u : ℝ →ᵇ H) : A u = u - m • G u + S' (G u, (0, 0)) :=
    DFunLike.ext _ _ fun t => (hAa u t).trans
      (congrArg (u t - m • G u t + ·) ((hB t _).trans (hS' (G u) 0 t).symm))
  have hAs (g : ℝ →ᵇ H) : ∃ u, A u = g := by
    obtain ⟨v, hv⟩ := hs g
    have h1 : G (m • v + (g - S' (v, (0, 0)))) = v :=
      (hGs fun t => congrArg (g t - ·) ((hS' v 0 t).trans (hB t (v t)).symm)).1 hv
    refine ⟨m • v + (g - S' (v, (0, 0))), ?_⟩
    rw [hA', h1]
    abel
  -- coordinates on the kernel of the linearised equation
  obtain ⟨V, hVfin, hV⟩ : ∃ V : Submodule ℝ (ℝ →ᵇ H), FiniteDimensional ℝ V ∧
      ∀ v, v ∈ V ↔ ∃ u, A u = 0 ∧ G u = v :=
    ⟨A.ker.map G.toLinearMap, inferInstance, fun v => by first | exact Iff.rfl | simp⟩
  have hVc : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨Mloc, hMloc, hMV, hMτ⟩ := exists_movingProjection V
  have hMloc' : ContDiff ℝ ∞ fun p : (ℝ →ᵇ H) × ℝ => Mloc p.2 p.1 := by
    first
    | exact (hMloc.comp contDiff_snd).clm_apply contDiff_fst
    | exact hMloc
  obtain ⟨M, hM', hMeq, hMτ'⟩ := exists_globalProjection hMloc' hMτ
  have hMV' (v : ℝ →ᵇ H) (hv : v ∈ V) : (M 0 v : ℝ →ᵇ H) = v := by
    rw [hMeq]
    first
    | exact hMV v hv
    | exact congrArg Subtype.val (hMV ⟨v, hv⟩)
    | exact congrArg Subtype.val (hMV v hv)
    | exact hMV ⟨v, hv⟩
  let Φ : (ℝ →ᵇ H) × (ℝ × ℝ) → ((ℝ →ᵇ H) × V) × (ℝ × ℝ) := fun p =>
    ((p.1 - m • G p.1 + S (G p.1, p.2), M p.2.2 (G p.1)), p.2)
  have hΦ {p : (ℝ →ᵇ H) × (ℝ × ℝ)} (h : ContDiffAt ℝ ∞ S (G p.1, p.2)) : ContDiffAt ℝ ∞ Φ p := by
    have h0 : ContDiff ℝ ∞ fun p : (ℝ →ᵇ H) × (ℝ × ℝ) => G p.1 := G.contDiff.comp contDiff_fst
    have h1 : ContDiff ℝ ∞ fun p : (ℝ →ᵇ H) × (ℝ × ℝ) => (G p.1, p.2) := h0.prodMk contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : (ℝ →ᵇ H) × (ℝ × ℝ) => p.1 - m • G p.1 :=
      contDiff_fst.sub (h0.const_smul m)
    have h3 : ContDiff ℝ ∞ fun p : (ℝ →ᵇ H) × (ℝ × ℝ) => M p.2.2 (G p.1) :=
      hM'.comp (h0.prodMk (contDiff_snd.comp contDiff_snd))
    have h4 : ContDiffAt ℝ ∞ (fun p : (ℝ →ᵇ H) × (ℝ × ℝ) => S (G p.1, p.2)) p :=
      ContDiffAt.comp (g := S) (f := fun p : (ℝ →ᵇ H) × (ℝ × ℝ) => (G p.1, p.2)) p h h1.contDiffAt
    exact ((h2.contDiffAt.add h4).prodMk h3.contDiffAt).prodMk contDiffAt_snd
  have hΦ0 : ContDiffAt ℝ ∞ Φ (y₀, ((0 : ℝ), (0 : ℝ))) := hΦ (by
    show ContDiffAt ℝ ∞ S (G y₀, ((0 : ℝ), (0 : ℝ)))
    rw [hy₀]
    exact hS0)
  have hΦd := (hΦ0.differentiableAt (by simp)).hasFDerivAt
  have hD (u : ℝ →ᵇ H) (σ : ℝ) : fderiv ℝ Φ (y₀, ((0 : ℝ), (0 : ℝ))) (u, (σ, 0)) =
      ((u - m • G u + S' (G u, (σ, 0)), M 0 (G u)), (σ, 0)) := by
    have h1 : HasDerivAt (fun r : ℝ => Φ (y₀ + r • u, (r * σ, 0)))
        (fderiv ℝ Φ (y₀, ((0 : ℝ), (0 : ℝ))) (u, (σ, 0))) 0 :=
      hΦd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_line y₀ u).prodMk (hl2 σ)) (by simp)
    have h2 := ((((hasDerivAt_line y₀ u).sub ((hasDerivAt_line z₀ (G u)).const_smul m)).add
      (hSl (G u) σ)).prodMk ((M 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_line z₀ (G u)))).prodMk (hl2 σ)
    have h3 : HasDerivAt (fun r : ℝ => ((y₀ + r • u - m • (z₀ + r • G u) +
        S (z₀ + r • G u, (r * σ, 0)), M 0 (z₀ + r • G u)), (r * σ, (0 : ℝ))))
        ((u - m • G u + S' (G u, (σ, 0)), M 0 (G u)), (σ, 0)) 0 := h2
    have h4 (r : ℝ) : G (y₀ + r • u) = z₀ + r • G u := by rw [map_add, map_smul, hy₀]
    exact h1.unique (h3.congr_of_eventuallyEq (.of_forall fun r => by simp only [Φ, h4]))
  have hD2 (p : (ℝ →ᵇ H) × (ℝ × ℝ)) : (fderiv ℝ Φ (y₀, ((0 : ℝ), (0 : ℝ))) p).2 = p.2 :=
    DFunLike.congr_fun (hΦd.snd.unique hasFDerivAt_snd) p
  have hDb : Bijective (fderiv ℝ Φ (y₀, ((0 : ℝ), (0 : ℝ)))) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      obtain ⟨u, c⟩ := p
      obtain rfl : c = (0, 0) := (hD2 (u, c)).symm.trans (congrArg Prod.snd hp)
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Prod.ext_iff.1 ((hD u 0).symm.trans hp)).1
      have h3 : A u = 0 := (hA' u).trans h1
      have h2' : M 0 (G u) = 0 := h2
      have h4 : G u = 0 := (hMV' _ ((hV _).2 ⟨u, h3, rfl⟩)).symm.trans (by simp [h2'])
      have h5 := hA' u
      rw [h3, h4] at h5
      have hA0 := hA' 0
      rw [map_zero A, map_zero G] at hA0
      have h6 : u = 0 := sub_left_inj.1 (add_right_cancel (h5.symm.trans hA0))
      exact Prod.ext h6 rfl
    · rintro ⟨⟨g, v⟩, c⟩
      obtain ⟨⟨⟨r₁, r₂⟩, r₃⟩, hr⟩ : ∃ r, fderiv ℝ Φ (y₀, ((0 : ℝ), (0 : ℝ))) (0, c) = r :=
        ⟨_, rfl⟩
      have hr₃ : r₃ = c := (congrArg Prod.snd hr).symm.trans (hD2 (0, c))
      obtain ⟨u₁, h1⟩ := hAs (g - r₁)
      obtain ⟨u₂, h2, h3⟩ := (hV _).1 (v - r₂ - M 0 (G u₁)).2
      have h4 : M 0 (G u₂) = v - r₂ - M 0 (G u₁) :=
        Subtype.ext ((hMV' _ ((hV _).2 ⟨u₂, h2, rfl⟩)).trans h3)
      have h5 : A (u₁ + u₂) = g - r₁ := by rw [map_add, h1, h2, add_zero]
      have h6 : M 0 (G (u₁ + u₂)) = v - r₂ := by
        rw [map_add, map_add, h4]
        abel
      refine ⟨(u₁ + u₂, c), ?_⟩
      have h7 : (u₁ + u₂, c) = (u₁ + u₂, ((0 : ℝ), (0 : ℝ))) + (0, c) := by simp
      rw [h7, map_add, hD (u₁ + u₂) 0, hr, ← hA', h5, h6, hr₃]
      simp
  obtain ⟨Ψ, D', hΨ0, hleft, hD', hDD, hright⟩ := exists_localInverse hΦ0 hDb
  have hΦs {z : ℝ →ᵇ H} {c : ℝ × ℝ} (h : G (m • z + -S (z, c)) = z) :
      Φ (m • z + -S (z, c), c) = ((0, M c.2 z), c) := by
    simp only [Φ, h]
    exact congrArg (fun y : ℝ →ᵇ H => ((y, M c.2 z), c)) (by abel)
  have hΦa : Φ (y₀, ((0 : ℝ), (0 : ℝ))) = ((0, M 0 z₀), (0, 0)) := by
    have h1 := hy₀
    rw [hyd] at h1 ⊢
    exact hΦs h1
  -- the curve and its translates
  let q : ℝ × ℝ → ((ℝ →ᵇ H) × V) × (ℝ × ℝ) := fun c => ((0, M 0 z₀ + c.1 • M 0 w), c)
  have hqc : ContDiff ℝ ∞ q := (contDiff_const.prodMk
    (contDiff_const.add (contDiff_fst.smul contDiff_const))).prodMk contDiff_id
  have hq0 : q (0, 0) = Φ (y₀, ((0 : ℝ), (0 : ℝ))) := by
    rw [hΦa]
    simp [q]
  have hqt : Tendsto q (𝓝 (0, 0)) (𝓝 (Φ (y₀, ((0 : ℝ), (0 : ℝ))))) :=
    hqc.continuous.tendsto' _ _ hq0
  let T : ℝ × ℝ → (ℝ →ᵇ H) := fun c => G (Ψ (q c)).1
  have hT0 : T (0, 0) = z₀ := by
    show G (Ψ (q (0, 0))).1 = z₀
    rw [hq0, hΨ0]
    exact hy₀
  have hTt : Tendsto T (𝓝 (0, 0)) (𝓝 z₀) := by
    have h1 := hD'.continuousAt.tendsto
    rw [hΨ0] at h1
    exact ((G.continuous.comp continuous_fst).tendsto' (y₀, ((0 : ℝ), (0 : ℝ))) z₀ hy₀).comp
      (h1.comp hqt)
  have hT {c : ℝ × ℝ} (h : Φ (Ψ (q c)) = q c) :
      G (m • T c + -S (T c, c)) = T c ∧ M c.2 (T c) = M 0 z₀ + c.1 • M 0 w := by
    have h1 : (Ψ (q c)).2 = c := congrArg Prod.snd h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (Prod.ext_iff.1 h).1
    have h4 : (Ψ (q c)).1 - m • T c + S (T c, (Ψ (q c)).2) = 0 := h2
    have h5 : M (Ψ (q c)).2.2 (T c) = M 0 z₀ + c.1 • M 0 w := h3
    rw [h1] at h4 h5
    have h6 : (Ψ (q c)).1 = m • T c + -S (T c, c) :=
      sub_eq_iff_eq_add'.1 (eq_neg_of_add_eq_zero_left h4)
    exact ⟨(congrArg G h6).symm, h5⟩
  have hgood : ∀ᶠ c in 𝓝 ((0 : ℝ), (0 : ℝ)), Φ (Ψ (q c)) = q c ∧
      (ContDiffAt ℝ ∞ Φ (Ψ (q c)) → ContDiffAt ℝ ∞ Ψ (q c)) ∧
        IsSolution b lam (fun t => -f ((e (t + c.2), c.1), T c t)) (T c) := by
    have h1 : Tendsto (fun c => (T c, c)) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (z₀, ((0 : ℝ), (0 : ℝ)))) :=
      hTt.prodMk_nhds tendsto_id
    filter_upwards [hqt.eventually hright, h1.eventually hSe] with c h2 h3
    exact ⟨h2.1, h2.2, (hsol h3).2 (hT h2.1).1⟩
  have hs0 : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hc0 : Tendsto (fun c : ℝ × ℝ => (c.1, (0 : ℝ))) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have htr (z : ℝ →ᵇ H) (τ : ℝ) : ⇑(SemilinearFlow.translate z τ) = fun t => z (t + τ) :=
    funext fun t => by simp
  have hzt : Tendsto (fun c : ℝ × ℝ => SemilinearFlow.translate (T (c.1, 0)) c.2) (𝓝 (0, 0))
      (𝓝 z₀) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1
      (uniformContinuous_of_limits z₀.continuous hx hx') (ε / 3) hε3
    have h2 : ∀ᶠ c : ℝ × ℝ in 𝓝 (0, 0), dist c.2 0 < δ :=
      Metric.tendsto_nhds.1 (continuous_snd.tendsto' ((0 : ℝ), (0 : ℝ)) 0 rfl) δ hδ
    filter_upwards [Metric.tendsto_nhds.1 (hTt.comp hc0) (ε / 3) hε3, h2] with c h3 h4
    have h3' : dist (T (c.1, 0)) z₀ < ε / 3 := h3
    have h5 : dist (SemilinearFlow.translate (T (c.1, 0)) c.2) z₀ ≤ 2 * (ε / 3) := by
      refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
      have h6 := (BoundedContinuousFunction.dist_coe_le_dist (f := T (c.1, 0)) (g := z₀)
        (t + c.2)).trans h3'.le
      have h7 : dist (t + c.2) t < δ := by simpa [Real.dist_eq] using h4
      have h8 := h1 h7
      simp only [htr]
      linarith [dist_triangle (T (c.1, 0) (t + c.2)) (z₀ (t + c.2)) (z₀ t)]
    linarith
  have hmove : ∀ᶠ c in 𝓝 ((0 : ℝ), (0 : ℝ)),
      SemilinearFlow.translate (T (c.1, 0)) c.2 = T c := by
    have h1 : Tendsto (fun c : ℝ × ℝ => (SemilinearFlow.translate (T (c.1, 0)) c.2, c)) (𝓝 (0, 0))
        (𝓝 (z₀, ((0 : ℝ), (0 : ℝ)))) := hzt.prodMk_nhds tendsto_id
    have h2 : Tendsto (fun c : ℝ × ℝ => (m • SemilinearFlow.translate (T (c.1, 0)) c.2 +
        -S (SemilinearFlow.translate (T (c.1, 0)) c.2, c), c)) (𝓝 (0, 0))
        (𝓝 (y₀, ((0 : ℝ), (0 : ℝ)))) := by
      rw [hyd]
      exact ((hzt.const_smul m).add (hS0.continuousAt.tendsto.comp h1).neg).prodMk_nhds tendsto_id
    filter_upwards [hc0.eventually hgood, h1.eventually hSe, h2.eventually hleft] with c hi hj hk
    have h3 : IsSolution b lam (fun t => -f ((e t, c.1), T (c.1, 0) t)) (T (c.1, 0)) := by
      simpa only [add_zero] using hi.2.2
    have h4 : IsSolution b lam
        (fun t => -f ((e (t + c.2), c.1), SemilinearFlow.translate (T (c.1, 0)) c.2 t))
        (SemilinearFlow.translate (T (c.1, 0)) c.2) := by
      simpa only [htr] using isSolution_shift h3 c.2
    have h5 := (hsol hj).1 h4
    have h6 : M 0 (T (c.1, 0)) = M 0 z₀ + c.1 • M 0 w := (hT hi.1).2
    have h7 : Φ (m • SemilinearFlow.translate (T (c.1, 0)) c.2 +
        -S (SemilinearFlow.translate (T (c.1, 0)) c.2, c), c) = q c :=
      (hΦs h5).trans (congrArg (fun v : V => (((0 : ℝ →ᵇ H), v), c)) ((hMτ' _ _).trans h6))
    rw [h7] at hk
    exact ((congrArg (fun p : (ℝ →ᵇ H) × (ℝ × ℝ) => G p.1) hk).trans h5).symm
  refine ⟨fun s => T (s, 0), hT0, ?_, ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, u = m • w + -S' (w, (1, 0)) := ⟨_, rfl⟩
    have h1 : G u = w := by
      rw [hu]
      exact (hGs fun t => congrArg Neg.neg (hS' w 1 t)).1 hw
    have h2 : fderiv ℝ Φ (y₀, ((0 : ℝ), (0 : ℝ))) (u, (1, 0)) = ((0, M 0 w), (1, 0)) := by
      rw [hD u 1, h1, hu]
      exact congrArg (fun y : ℝ →ᵇ H => ((y, M 0 w), ((1 : ℝ), (0 : ℝ)))) (by abel)
    have h3 : D' ((0, M 0 w), (1, 0)) = (u, (1, 0)) := by
      rw [← h2]
      exact hDD _
    have h4 : HasDerivAt (fun s : ℝ => q (s, 0)) ((0, M 0 w), (1, 0)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ →ᵇ H)).prodMk (hasDerivAt_line (M 0 z₀) (M 0 w))).prodMk
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have h5 := hD'.comp_hasDerivAt_of_eq (0 : ℝ) h4 hq0.symm
    rw [h3] at h5
    have h6 := (G ∘L .fst ℝ (ℝ →ᵇ H) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h5
    have h7 : HasDerivAt (fun s : ℝ => T (s, 0)) (G u) 0 := h6
    rwa [h1] at h7
  · have h0 : Tendsto (fun s : ℝ => (s, T (s, 0))) (𝓝 0) (𝓝 (0, z₀)) :=
      tendsto_id.prodMk_nhds (hTt.comp hs0)
    filter_upwards [hs0.eventually hgood, hs0.eventually hmove.eventually_nhds,
      h0.eventually hK] with s h1 h4 h5
    obtain ⟨h1, h2, h3⟩ := h1
    have h6 : IsSolution b lam (fun t => -f ((e t, s), T (s, 0) t)) (T (s, 0)) := by
      simpa only [add_zero] using h3
    refine ⟨h6, ContDiffAt.congr_of_eventuallyEq ?_ h4⟩
    have h7 : (Ψ (q (s, 0))).2 = (s, 0) := congrArg Prod.snd h1
    have h8 : ContDiffAt ℝ ∞ Ψ (q (s, 0)) := h2 (hΦ (by
      rw [h7]
      exact (hS (z := T (s, 0)) (s := s) (h5 h6)).1))
    have h9 : ContDiffAt ℝ ∞ (fun c => Ψ (q c)) (s, (0 : ℝ)) :=
      ContDiffAt.comp (g := Ψ) (f := q) (s, (0 : ℝ)) h8 hqc.contDiffAt
    exact ContDiffAt.comp (g := G ∘L .fst ℝ (ℝ →ᵇ H) (ℝ × ℝ)) (f := fun c => Ψ (q c))
      (s, (0 : ℝ)) (ContinuousLinearMap.contDiff _).contDiffAt h9

private theorem exists_isBigO_exp [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {B₀ B₁ : H →L[ℝ] H}
    (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ) :
    ∃ η > 0, ∃ μ > 0, ∀ {f v : ℝ → H}, Continuous f → Continuous v → IsSolution b lam f v →
      (∃ C, ∀ t, ‖v t‖ ≤ C) → (∀ᶠ t in atBot, ‖f t + B₀ (v t)‖ ≤ η * ‖v t‖) →
        (∀ᶠ t in atTop, ‖f t + B₁ (v t)‖ ≤ η * ‖v t‖) →
          (v =O[atTop] fun t => Real.exp (-μ * t)) ∧ v =O[atBot] fun t => Real.exp (μ * t) := by
  have key {lam : ι → ℝ} (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {B : H →L[ℝ] H}
      (hB : ∀ τ, ¬ IsEigenvalueAt b lam B 0 τ) : ∃ η > 0, ∃ μ > 0, ∀ {f v : ℝ → H},
        Continuous f → Continuous v → IsSolution b lam f v → (∃ C, ∀ t, ‖v t‖ ≤ C) →
          (∀ᶠ t in atTop, ‖f t + B (v t)‖ ≤ η * ‖v t‖) →
            v =O[atTop] fun t => Real.exp (-μ * t) := by
    have := countable_of_eigenvalues hfin
    obtain ⟨c, hc, h1⟩ := exists_isClear hfin (isCompact_singleton (x := (0 : ℝ))) fun m hm τ => by
      rw [mem_singleton_iff.1 hm]
      exact hB τ
    have h2 := h1 0 rfl
    rw [zero_smul, sub_zero] at h2
    obtain ⟨η, hη, μ, hμ, h3⟩ := exists_isBigO_of_norm_le h2 hc
    refine ⟨η, hη, μ, hμ, fun {f v} hf hv hs ⟨C, hC⟩ h => h3 (f := fun t => f t + B (v t))
      (by fun_prop) hv (by simpa using hs) h ?_⟩
    exact .of_bound C (.of_forall fun t => by simpa using hC t)
  obtain ⟨η₁, hη₁, μ₁, hμ₁, h₁⟩ := key hfin hB₁
  obtain ⟨η₀, hη₀, μ₀, hμ₀, h₀⟩ := key (lam := -lam) (B := -B₀) (by simpa using hfin) fun τ h =>
    hB₀ (-τ) (by simpa using isEigenvalueAt_reverse h)
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, min μ₀ μ₁, lt_min hμ₀ hμ₁, fun {f v} hf hv hs ⟨C, hC⟩ h h' =>
    ⟨(h₁ hf hv hs ⟨C, hC⟩ (h'.mono fun t ht => ht.trans ?_)).trans
      (isBigO_exp_of_le (min_le_right _ _)), ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  · have h2 := (h₀ (f := fun t => -f (-t)) (v := fun t => v (-t)) (by fun_prop) (by fun_prop)
      (isSolution_reverse hs) ⟨C, fun t => hC _⟩ ((tendsto_neg_atTop_atBot.eventually h).mono
        fun t ht => ?_)).trans (isBigO_exp_of_le (min_le_left μ₀ μ₁))
    · simpa [comp_def] using h2.comp_tendsto tendsto_neg_atBot_atTop
    · rw [neg_apply, ← neg_add, norm_neg]
      exact ht.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))

/-- **Curves of solutions** with a given velocity, near a solution at which the linearised equation
is onto.  Near the ends of the line the equation does not depend on the parameter, which is `κ s`
for the solution `Z s`. -/
theorem exists_solutionCurve [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {O : Set ((E × ℝ) × H)} (hO : IsOpen O)
    {f : (E × ℝ) × H → H} (hf : ContDiffOn ℝ ∞ f O) {e : ℝ →ᵇ E} (he : ∀ j, IsBddSmooth j e)
    {e₀ e₁ : E} (he₀ : Tendsto e atBot (𝓝 e₀)) (he₁ : Tendsto e atTop (𝓝 e₁)) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → ∀ s z, f ((e t, s), z) = f ((e t, 0), z)) {z₀ : ℝ →ᵇ H}
    (hz₀ : IsSolution b lam (fun t => -f ((e t, 0), z₀ t)) z₀) (hzO : ∀ t, ((e t, 0), z₀ t) ∈ O)
    {x x' : H} (hx : Tendsto z₀ atBot (𝓝 x)) (hx' : Tendsto z₀ atTop (𝓝 x'))
    (hxO : ((e₀, 0), x) ∈ O) (hxO' : ((e₁, 0), x') ∈ O)
    (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam (fderiv ℝ f ((e₀, 0), x) ∘L .inr ℝ (E × ℝ) H) 0 τ)
    (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam (fderiv ℝ f ((e₁, 0), x') ∘L .inr ℝ (E × ℝ) H) 0 τ)
    (hs : ∀ g : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H,
      IsSolution b lam (fun t => g t - fderiv ℝ f ((e t, 0), z₀ t) (0, v t)) v) {w : ℝ →ᵇ H}
    (hw : IsSolution b lam (fun t => -fderiv ℝ f ((e t, 0), z₀ t) ((0, 1), w t)) w) :
    ∃ (κ : ℝ → ℝ) (Z : ℝ → ℝ →ᵇ H), ContDiff ℝ ∞ κ ∧ κ =ᶠ[𝓝 0] id ∧ Z 0 = z₀ ∧
      HasDerivAt Z w 0 ∧ ∃ μ > 0, ∀ s, IsSolution b lam (fun t => -f ((e t, κ s), Z s t)) (Z s) ∧
        (∀ t, ((e t, κ s), Z s t) ∈ O) ∧
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => SemilinearFlow.translate (Z p.1) p.2) (s, 0) ∧
        ((fun t => Z s t - z₀ t) =O[atTop] fun t => Real.exp (-μ * t)) ∧
          (fun t => Z s t - z₀ t) =O[atBot] fun t => Real.exp (μ * t) := by
  have hf' {p : (E × ℝ) × H} (hp : p ∈ O) : ContDiffAt ℝ ∞ f p := hf.contDiffAt (hO.mem_nhds hp)
  obtain ⟨K, hKO, hKc, hzK⟩ := exists_isCompact_subset_of_tendsto
    (y := fun t => ((e t, (0 : ℝ)), z₀ t)) (by fun_prop)
    ((he₀.prodMk_nhds tendsto_const_nhds).prodMk_nhds hx)
    ((he₁.prodMk_nhds tendsto_const_nhds).prodMk_nhds hx') hzO hxO hxO'
  obtain ⟨η, hη, μ, hμ, hexp⟩ := exists_isBigO_exp hfin hB₀ hB₁
  -- near the ends the equation is almost linear
  have hlin {l : Filter ℝ} {e₀ : E} {x : H} (he₀ : Tendsto e l (𝓝 e₀)) (hx : Tendsto z₀ l (𝓝 x))
      (hxO : ((e₀, 0), x) ∈ O) (hl : ∀ᶠ t in l, R ≤ |t|) : ∃ r > 0, ∀ q : ℝ × (ℝ →ᵇ H),
        ‖q.2 - z₀‖ < r → ∀ᶠ t in l, ‖-f ((e t, q.1), q.2 t) - -f ((e t, 0), z₀ t) +
          (fderiv ℝ f ((e₀, 0), x) ∘L .inr ℝ (E × ℝ) H) (q.2 t - z₀ t)‖ ≤ η * ‖q.2 t - z₀ t‖ := by
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1
      (((hf' hxO).hasStrictFDerivAt (by simp)).isLittleO.bound hη)
    have h2 : ∀ᶠ t in l, R ≤ |t| ∧ dist (e t) e₀ < r ∧ dist (z₀ t) x < r / 2 :=
      hl.and ((Metric.tendsto_nhds.1 he₀ r hr).and (Metric.tendsto_nhds.1 hx _ (half_pos hr)))
    refine ⟨r / 2, half_pos hr, fun q hq => h2.mono fun t ⟨ht, ht1, ht2⟩ => ?_⟩
    have h3 : dist (q.2 t) x < r := by
      have h3 := (BoundedContinuousFunction.dist_coe_le_dist (f := q.2) (g := z₀) t).trans_lt
        ((dist_eq_norm q.2 z₀).trans_lt hq)
      linarith [dist_triangle (q.2 t) (z₀ t) x]
    have h4 := h1 (((e t, 0), q.2 t), ((e t, 0), z₀ t)) (by
      simp only [Metric.mem_ball, Prod.dist_eq, dist_self, sup_lt_iff]
      exact ⟨⟨⟨ht1, hr⟩, h3⟩, ⟨ht1, hr⟩, ht2.trans (half_lt_self hr)⟩)
    rw [hR t ht, ← norm_neg]
    simp only [Prod.mk_sub_mk, sub_self] at h4
    have h5 : fderiv ℝ f ((e₀, 0), x) (0, q.2 t - z₀ t) =
      (fderiv ℝ f ((e₀, 0), x) ∘L .inr ℝ (E × ℝ) H) (q.2 t - z₀ t) := rfl
    rw [h5, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at h4
    refine (congrArg norm ?_).trans_le h4
    abel
  obtain ⟨r₀, hr₀, hl₀⟩ := hlin he₀ hx hxO (tendsto_abs_atBot_atTop.eventually_ge_atTop R)
  obtain ⟨r₁, hr₁, hl₁⟩ := hlin he₁ hx' hxO' (tendsto_abs_atTop_atTop.eventually_ge_atTop R)
  have h0 : Tendsto (fun q : ℝ × (ℝ →ᵇ H) => pairPath (pairPath (e, q.1 • (1 : ℝ →ᵇ ℝ)), q.2))
      (𝓝 (0, z₀)) (𝓝 (pairPath (pairPath (e, 0), z₀))) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hO' {e₀ : E} {x : H} (hxO : ((e₀, 0), x) ∈ O) :
      ∀ᶠ q : ℝ × (ℝ →ᵇ H) in 𝓝 (0, z₀), ((e₀, q.1), x) ∈ O :=
    (Continuous.tendsto' (f := fun q : ℝ × (ℝ →ᵇ H) => ((e₀, q.1), x)) (by fun_prop) (0, z₀) _
      rfl).eventually (hO.mem_nhds hxO)
  have hnear : ∀ᶠ q : ℝ × (ℝ →ᵇ H) in 𝓝 (0, z₀),
      IsSolution b lam (fun t => -f ((e t, q.1), q.2 t)) q.2 → (∀ t, ((e t, q.1), q.2 t) ∈ O) ∧
        ((fun t => q.2 t - z₀ t) =O[atTop] fun t => Real.exp (-μ * t)) ∧
          (fun t => q.2 t - z₀ t) =O[atBot] fun t => Real.exp (μ * t) := by
    filter_upwards [h0.eventually (eventually_superpose_apply hO hf hKc hKO fun t => by
      simpa [pairPath_apply] using hzK t), continuousAt_snd.eventually (Metric.ball_mem_nhds z₀
        (lt_min hr₀ hr₁))] with q hq hqr hqs
    have hqO (t : ℝ) : ((e t, q.1), q.2 t) ∈ O := by
      simpa [pairPath_apply] using (hq t).1
    rw [dist_eq_norm, lt_min_iff] at hqr
    have hfc {s : ℝ} {z : ℝ →ᵇ H} (hz : ∀ t, ((e t, s), z t) ∈ O) :
        Continuous fun t => f ((e t, s), z t) :=
      hf.continuousOn.comp_continuous (by fun_prop) hz
    exact ⟨hqO, hexp ((hfc hqO).neg.sub (hfc hzO).neg) (q.2 - z₀).continuous (hqs.sub hz₀)
      ⟨_, (q.2 - z₀).norm_coe_le_norm⟩ (hl₀ q hqr.1) (hl₁ q hqr.2)⟩
  obtain ⟨B, hB, hB', hB''⟩ : ∃ B : ℝ →ᵇ (H →L[ℝ] H),
      (∀ t, B t = fderiv ℝ f ((e t, 0), z₀ t) ∘L .inr ℝ (E × ℝ) H) ∧
      Tendsto B atBot (𝓝 (fderiv ℝ f ((e₀, 0), x) ∘L .inr ℝ (E × ℝ) H)) ∧
      Tendsto B atTop (𝓝 (fderiv ℝ f ((e₁, 0), x') ∘L .inr ℝ (E × ℝ) H)) := by
    have h1 {p : (E × ℝ) × H} (hp : p ∈ O) :
        ContinuousAt (fun p => fderiv ℝ f p ∘L .inr ℝ (E × ℝ) H) p :=
      ((hf' hp).continuousAt_fderiv (by simp)).clm_comp continuousAt_const
    have h2 : Continuous fun t => fderiv ℝ f ((e t, 0), z₀ t) ∘L .inr ℝ (E × ℝ) H :=
      continuous_iff_continuousAt.2 fun t => (h1 (hzO t)).comp
        (f := fun t => ((e t, (0 : ℝ)), z₀ t)) (by fun_prop)
    have h3 := (h1 hxO).tendsto.comp ((he₀.prodMk_nhds tendsto_const_nhds).prodMk_nhds hx)
    have h4 := (h1 hxO').tendsto.comp ((he₁.prodMk_nhds tendsto_const_nhds).prodMk_nhds hx')
    obtain ⟨C, hC⟩ := exists_norm_le_of_tendsto h2 h4 h3
    exact ⟨.ofNormedAddCommGroup _ h2 C hC, fun t => rfl, h3, h4⟩
  obtain ⟨Z, hZ0, hZw, hZ⟩ := exists_curve hfin hO hf he hz₀ hx hx' (by
    filter_upwards [hnear, hO' hxO, hO' hxO'] with q hq hq₀ hq₁ hqs
    obtain ⟨hqO, h1, h2⟩ := hq hqs
    obtain ⟨h3, h4⟩ := tendsto_of_isBigO_exp (z := fun t => q.2 t - z₀ t) hμ (x := 0) (x' := 0)
      (by simpa using h1) (by simpa using h2)
    exact exists_isCompact_subset_of_tendsto (by fun_prop)
      ((he₀.prodMk_nhds tendsto_const_nhds).prodMk_nhds (by simpa using h3.add hx))
      ((he₁.prodMk_nhds tendsto_const_nhds).prodMk_nhds (by simpa using h4.add hx')) hqO hq₀ hq₁)
    (fun t u => congrArg (· u) (hB t)) hB' hB'' hB₀ hB₁ (fun g => by
      obtain ⟨v, hv⟩ := hs g
      refine ⟨v, ?_⟩
      convert hv using 3 with t
      rw [hB]
      rfl) hw
  have hZc : Tendsto (fun s => (s, Z s)) (𝓝 0) (𝓝 (0, z₀)) := by
    have h1 := hZw.continuousAt.tendsto
    rw [hZ0] at h1
    exact tendsto_id.prodMk_nhds h1
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hZ.and (hZc.eventually hnear))
  let χ : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hχ : (fun s => s * χ s) =ᶠ[𝓝 0] id := χ.eventuallyEq_one.mono fun s hs => by simp [hs]
  refine ⟨fun s => s * χ s, fun s => Z (s * χ s), contDiff_id.mul χ.contDiff, hχ,
    by simpa using hZ0, hZw.congr_of_eventuallyEq (hχ.mono fun s hs => congrArg Z hs), μ, hμ,
    fun s => ?_⟩
  have h2 : dist (s * χ s) 0 < ε := by
    rw [dist_zero_right, norm_mul, Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge ‖s‖ (ε / 2) with hs | hs
    · exact (mul_le_of_le_one_right (norm_nonneg _) χ.le_one).trans_lt (hs.trans (half_lt_self hε))
    · rwa [χ.zero_of_le_dist (by rwa [dist_zero_right]), mul_zero]
  obtain ⟨⟨h3, h4⟩, h5⟩ := h1 h2
  obtain ⟨h6, h7⟩ := h5 h3
  exact ⟨h3, h6, h4.comp (s, 0) (f := fun p : ℝ × ℝ => (p.1 * χ p.1, p.2))
    ((contDiff_fst.mul (χ.contDiff.comp contDiff_fst)).prodMk contDiff_snd).contDiffAt, h7⟩

end RefinedNotions
