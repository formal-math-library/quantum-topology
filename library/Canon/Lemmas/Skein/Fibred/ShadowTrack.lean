/-
Continuation of the double points of the shadows of a family of core systems.
-/
import Canon.Lemmas.Skein.Fibred.Crossings
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Skein.Fibred.HalfTwist
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Continuation of the double points of the shadows

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface and let `C u` be a
smooth family of core systems of `M` whose shadows on `F` are regular: immersed curves with
transversal double points and no triple point.  This file follows the double points through the
time: by the inverse function theorem a transversal double point of the time `u₀` continues to
a double point of every nearby time, its two parameters being smooth functions of the time, and
by the compactness of the cores every double point of a nearby time arises in this way.

## Main definitions and results

* `Skein.Fibred.exists_crossing_track`: the continuation of a transversal crossing of two
  families of plane curves, with uniqueness.
* `Skein.Fibred.IsDoublePoint`: two different parameter points with the same shadow.
* `Skein.Fibred.exists_shadow_track`, `Skein.Fibred.eventually_contDiffAt_track`: the
  continuation of one double point of regular shadows, and its smoothness.
* `Skein.Fibred.finite_setOf_isDoublePoint`: regular shadows have finitely many double points.
* `Skein.Fibred.exists_crossing_continuation`: the continuation of all double points at once.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

/-! ### Continuation of one double point -/

/-- **Continuation of a transversal double point, with uniqueness.**  Let `f₁ (u, s)` and
`f₂ (u, s)` be two families of plane curves, smooth at `(u₁, s₁)` and `(u₁, s₂)`, whose curves of
the time `u₁` meet at the parameters `s₁`, `s₂` with linearly independent velocities.  Then there
are functions `X`, `Y` of the time, smooth at `u₁`, with `X u₁ = s₁` and `Y u₁ = s₂`, such that
the curves of the time `u` meet at the parameters `X u`, `Y u` for all `u` near `u₁`, and these
are the only parameters near `(s₁, s₂)` at which the curves of a time near `u₁` meet. -/
theorem exists_crossing_track {f₁ f₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {u₁ s₁ s₂ : ℝ}
    (h₁ : ContDiffAt ℝ ∞ f₁ (u₁, s₁)) (h₂ : ContDiffAt ℝ ∞ f₂ (u₁, s₂))
    (heq : f₁ (u₁, s₁) = f₂ (u₁, s₂))
    (hli : LinearIndependent ℝ ![fderiv ℝ f₁ (u₁, s₁) (0, 1), fderiv ℝ f₂ (u₁, s₂) (0, 1)]) :
    ∃ (X Y : ℝ → ℝ) (N : Set (ℝ × ℝ × ℝ)), N ∈ 𝓝 (u₁, s₁, s₂) ∧ X u₁ = s₁ ∧ Y u₁ = s₂ ∧
      ContDiffAt ℝ ∞ X u₁ ∧ ContDiffAt ℝ ∞ Y u₁ ∧
      (∀ᶠ u in 𝓝 u₁, f₁ (u, X u) = f₂ (u, Y u)) ∧
      ∀ w ∈ N, f₁ (w.1, w.2.1) = f₂ (w.1, w.2.2) → w.2.1 = X w.1 ∧ w.2.2 = Y w.1 := by
  set A₁ := fderiv ℝ f₁ (u₁, s₁) with hA₁
  set A₂ := fderiv ℝ f₂ (u₁, s₂) with hA₂
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the map `(u, s, t) ↦ (u, f₁ (u, s) - f₂ (u, t))`
  set Θ : ℝ × ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun w => (w.1, f₁ (w.1, w.2.1) - f₂ (w.1, w.2.2)) with hΘ
  set a : ℝ × ℝ × ℝ := (u₁, s₁, s₂) with ha
  have hg₁ : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => (w.1, w.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hg₂ : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => (w.1, w.2.2) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hΘsm : ContDiffAt ℝ ∞ Θ a :=
    contDiffAt_fst.prodMk ((h₁.comp a hg₁.contDiffAt).sub (h₂.comp a hg₂.contDiffAt))
  -- its derivative
  set P₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hP₁
  set P₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hP₂
  set L : ℝ × ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (A₁.comp P₁ - A₂.comp P₂) with hL
  have hd₁ : HasFDerivAt (fun w : ℝ × ℝ × ℝ => f₁ (w.1, w.2.1)) (A₁.comp P₁) a :=
    HasFDerivAt.comp a (f := fun w : ℝ × ℝ × ℝ => (w.1, w.2.1)) (g := f₁)
      (h₁.differentiableAt (by simp)).hasFDerivAt
      ((hasFDerivAt_fst).prodMk ((hasFDerivAt_fst).comp a hasFDerivAt_snd))
  have hd₂ : HasFDerivAt (fun w : ℝ × ℝ × ℝ => f₂ (w.1, w.2.2)) (A₂.comp P₂) a :=
    HasFDerivAt.comp a (f := fun w : ℝ × ℝ × ℝ => (w.1, w.2.2)) (g := f₂)
      (h₂.differentiableAt (by simp)).hasFDerivAt
      ((hasFDerivAt_fst).prodMk ((hasFDerivAt_snd).comp a hasFDerivAt_snd))
  have hΘd : HasFDerivAt Θ L a := (hasFDerivAt_fst).prodMk (hd₁.sub hd₂)
  -- the derivative is injective, hence an isomorphism
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 ?_
    rintro ⟨x, y, z⟩ hxyz
    have h1 : x = 0 := congrArg Prod.fst hxyz
    have h2 : A₁ (x, y) - A₂ (x, z) = 0 := congrArg Prod.snd hxyz
    subst h1
    have h3 : y • A₁ (0, 1) + (-z) • A₂ (0, 1) = 0 := by
      have e1 : A₁ (0, y) = y • A₁ (0, 1) := by
        rw [← map_smul]
        simp
      have e2 : A₂ (0, z) = z • A₂ (0, 1) := by
        rw [← map_smul]
        simp
      rw [neg_smul, ← sub_eq_add_neg, ← e1, ← e2]
      exact h2
    obtain ⟨hy, hz⟩ := LinearIndependent.pair_iff.1 hli y (-z) h3
    simp [hy, neg_eq_zero.1 hz]
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) =
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) := by
    simp
  set L' : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    (LinearMap.linearEquivOfInjective (L : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 2))
      hLinj hdim).toContinuousLinearEquiv with hL'
  have hLL' : (L' : ℝ × ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)) = L := by
    ext w <;> rfl
  have hΘd' : HasFDerivAt Θ (L' : ℝ × ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)) a := by
    rw [hLL']
    exact hΘd
  -- the local inverse
  set g := hΘsm.localInverse hΘd' hn with hg
  have hΘa : Θ a = (u₁, 0) := by
    simp only [hΘ, ha, heq, sub_self]
  have hga : g (u₁, 0) = a := by
    rw [← hΘa]
    exact hΘsm.localInverse_apply_image hΘd' hn
  have hgsm : ContDiffAt ℝ ∞ g (u₁, 0) := by
    rw [← hΘa]
    exact hΘsm.to_localInverse hΘd' hn
  have hright : ∀ᶠ y in 𝓝 (u₁, (0 : EuclideanSpace ℝ (Fin 2))), Θ (g y) = y := by
    rw [← hΘa]
    exact (hΘsm.hasStrictFDerivAt' hΘd' hn).eventually_right_inverse
  have hleft : ∀ᶠ w in 𝓝 a, g (Θ w) = w :=
    (hΘsm.hasStrictFDerivAt' hΘd' hn).eventually_left_inverse
  have hι : ContDiff ℝ ∞ fun u : ℝ => (u, (0 : EuclideanSpace ℝ (Fin 2))) :=
    contDiff_id.prodMk contDiff_const
  have hgι : ContDiffAt ℝ ∞ (fun u : ℝ => g (u, 0)) u₁ :=
    hgsm.comp u₁ hι.contDiffAt
  refine ⟨fun u => (g (u, 0)).2.1, fun u => (g (u, 0)).2.2, {w | g (Θ w) = w}, hleft, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [hga, ha]
  · simp only [hga, ha]
  · exact hgι.snd.fst
  · exact hgι.snd.snd
  · have h1 : Tendsto (fun u : ℝ => (u, (0 : EuclideanSpace ℝ (Fin 2)))) (𝓝 u₁)
        (𝓝 (u₁, 0)) := hι.continuous.continuousAt
    filter_upwards [h1.eventually hright] with u hu
    have h2 : (g (u, 0)).1 = u := congrArg Prod.fst hu
    have h3 : f₁ ((g (u, 0)).1, (g (u, 0)).2.1) - f₂ ((g (u, 0)).1, (g (u, 0)).2.2) = 0 :=
      congrArg Prod.snd hu
    rw [h2] at h3
    exact sub_eq_zero.1 h3
  · intro w hw hww
    have h1 : Θ w = (w.1, 0) := by
      simp only [hΘ, hww, sub_self]
    have h2 : g (w.1, 0) = w := by
      rw [← h1]
      exact hw
    simp only [h2, and_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}

/-! ### Double points of the shadows -/

/-- The parameter points `(i, s)` and `(j, t)` form a **double point** of the shadows of the
curves `c`: they are different parameter points with the same shadow. -/
def IsDoublePoint (p : M → F) (c : Fin n → ℝ → M) (i j : Fin n) (s t : ℝ) : Prop :=
  p (c i s) = p (c j t) ∧ ¬ (i = j ∧ ∃ k : ℤ, t = s + k)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace F] in
/-- The two parameter points of a double point may be exchanged. -/
theorem IsDoublePoint.symm {c : Fin n → ℝ → M} {i j : Fin n} {s t : ℝ}
    (h : IsDoublePoint p c i j s t) : IsDoublePoint p c j i t s := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨rfl, k, rfl⟩
  exact h.2 ⟨rfl, -k, by push_cast; ring⟩

omit [IsManifold I ∞ M] [TopologicalSpace F] in
/-- The parameters of a double point of a core system may be moved by integers. -/
theorem IsDoublePoint.add_intCast {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {i j : Fin n}
    {s t : ℝ} (h : IsDoublePoint p c i j s t) (m m' : ℤ) :
    IsDoublePoint p c i j (s + m) (t + m') := by
  refine ⟨by rw [hc.apply_add_intCast, hc.apply_add_intCast]; exact h.1, ?_⟩
  rintro ⟨rfl, k, hk⟩
  exact h.2 ⟨rfl, k + m - m', by push_cast; linarith⟩

omit [IsManifold I ∞ M] [TopologicalSpace F] in
/-- Moving the parameters by integers does not change whether they form a double point. -/
theorem isDoublePoint_add_intCast_iff {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {i j : Fin n}
    {s t : ℝ} (m m' : ℤ) :
    IsDoublePoint p c i j (s + m) (t + m') ↔ IsDoublePoint p c i j s t := by
  refine ⟨fun h => ?_, fun h => h.add_intCast hc m m'⟩
  have h1 := h.add_intCast hc (-m) (-m')
  simpa using h1

omit [IsManifold I ∞ M] [TopologicalSpace F] in
/-- The parameters of a double point of a core system may be replaced by their fractional
parts. -/
theorem IsDoublePoint.fract {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {i j : Fin n}
    {s t : ℝ} (h : IsDoublePoint p c i j s t) :
    IsDoublePoint p c i j (Int.fract s) (Int.fract t) := by
  have h1 := h.add_intCast hc (-⌊s⌋) (-⌊t⌋)
  have e1 : s + ((-⌊s⌋ : ℤ) : ℝ) = Int.fract s := by
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
  have e2 : t + ((-⌊t⌋ : ℤ) : ℝ) = Int.fract t := by
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
  rwa [e1, e2] at h1

/-! ### The shadows of a family of core systems -/

/-- The derivative of a function of two real variables in the second variable is its derivative
applied to the vector `(0, 1)`. -/
theorem deriv_eq_fderiv_apply_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → V} {u s : ℝ} (hf : DifferentiableAt ℝ f (u, s)) :
    deriv (fun t => f (u, t)) s = fderiv ℝ f (u, s) (0, 1) := by
  have h2 : HasDerivAt (fun t : ℝ => (u, t)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
  exact (hf.hasFDerivAt.comp_hasDerivAt s h2).deriv

variable {C : ℝ → Fin n → ℝ → M}

/-- The shadows of a smooth family of curves in the interior of `M` depend continuously on the
time and the parameter. -/
theorem continuous_shadow_family (hp : IsFibred o p) {i : Fin n}
    (hCsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hint : ∀ u s, I.IsInteriorPoint (C u i s)) :
    Continuous fun q : ℝ × ℝ => p (C q.1 i q.2) :=
  hp.continuous_comp hCsm.continuous fun q => hint q.1 q.2

/-- The shadows of a smooth family of curves, read in the base chart of a fibre chart, are
smooth in the time and the parameter where the curves lie in the interior of `M` and their
shadows in the domain of the chart. -/
theorem IsFibreChart.contDiffAt_shadow_family
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFibreChart o p e ψ) {i : Fin n}
    (hCsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2) {q : ℝ × ℝ}
    (hint : I.IsInteriorPoint (C q.1 i q.2)) (hq : p (C q.1 i q.2) ∈ e.source) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => e (p (C q.1 i q.2))) q := by
  have hx : C q.1 i q.2 ∈ range ψ := h.mem_range _ hint hq
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => fibreInv ψ (C y.1 i y.2)) q :=
    h.contDiffAt_fibreInv_comp hCsm hx
  have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => Reidemeister.shadowL (fibreInv ψ (C y.1 i y.2))) q :=
    Reidemeister.shadowL.contDiff.contDiffAt.comp q h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hCsm.continuous.continuousAt.preimage_mem_nhds
    (h.isOpen_range.mem_nhds hx)] with y hy
  exact h.chart_proj_fibreInv hy

/-- Near a time and a parameter at which the shadow of a core has nonzero velocity, the shadows
of this core at the nearby times are injective: two nearby parameters with the same shadow at
the same time are equal.  The statement is given for parameters near `s₁` and near `s₁ + k`, for
an integer `k`. -/
theorem eventually_eq_add_of_shadow_eq (hp : IsFibred o p)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hcore : ∀ u, IsCoreSystem I (C u)) {u₀ : ℝ} (hreg : IsRegularOver o p (C u₀) univ)
    (i : Fin n) (s₁ : ℝ) (k : ℤ) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 (u₀, s₁, s₁ + k),
      p (C w.1 i w.2.1) = p (C w.1 i w.2.2) → w.2.2 = w.2.1 + k := by
  obtain ⟨e, ψ, h, hsrc⟩ := hp (C u₀ i s₁) ((hcore u₀).2.2.2.2 i s₁)
  set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => e (p (C q.1 i q.2)) with hf
  have hfsm : ContDiffAt ℝ ∞ f (u₀, s₁) := h.contDiffAt_shadow_family (hCsm i)
    ((hcore _).2.2.2.2 i _) hsrc
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f (u₀, s₁)) (u₀, s₁) :=
    hfsm.hasStrictFDerivAt (by simp)
  set v := fderiv ℝ f (u₀, s₁) (0, 1) with hv
  have hv0 : v ≠ 0 := by
    rw [hv, ← deriv_eq_fderiv_apply_snd (hfsm.differentiableAt (by simp))]
    exact hreg.1 e ψ h i s₁ (mem_univ _) hsrc
  have ho := hstrict.isLittleO.def (half_pos (norm_pos_iff.2 hv0))
  have hcts : Tendsto (fun w : ℝ × ℝ × ℝ => ((w.1, w.2.1), (w.1, w.2.2 - (k : ℝ))))
      (𝓝 (u₀, s₁, s₁ + k)) (𝓝 ((u₀, s₁), (u₀, s₁))) := by
    have h1 : ContinuousAt (fun w : ℝ × ℝ × ℝ => ((w.1, w.2.1), (w.1, w.2.2 - (k : ℝ))))
        (u₀, s₁, s₁ + k) := by fun_prop
    have h2 := h1.tendsto
    simpa using h2
  filter_upwards [hcts.eventually ho] with w hw hww
  have hper : C w.1 i (w.2.2 - k) = C w.1 i w.2.2 := by
    have := (hcore w.1).apply_add_intCast i (w.2.2 - k) k
    rw [sub_add_cancel] at this
    exact this.symm
  have hff : f (w.1, w.2.1) = f (w.1, w.2.2 - k) := by
    simp only [hf, hper, hww]
  have hd : ((w.1, w.2.1) : ℝ × ℝ) - (w.1, w.2.2 - k) =
      (w.2.1 - (w.2.2 - k)) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  simp only [hff, sub_self, zero_sub, norm_neg] at hw
  rw [hd, map_smul, norm_smul, norm_smul] at hw
  have hn1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by
    simp [Prod.norm_def]
  rw [hn1, mul_one] at hw
  have h3 : ‖w.2.1 - (w.2.2 - k)‖ ≤ 0 := by
    by_contra hcon
    have := mul_pos (lt_of_not_ge hcon) (half_pos (norm_pos_iff.2 hv0))
    nlinarith [norm_nonneg (w.2.1 - (w.2.2 - k)), norm_nonneg v]
  have h4 := sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  linarith

/-- Parameter points with different shadows at a time have different shadows at the nearby
times, also for nearby parameters. -/
theorem eventually_shadow_ne [T2Space F] (hp : IsFibred o p)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hcore : ∀ u, IsCoreSystem I (C u)) {u₀ : ℝ} {i j : Fin n} {s₁ t₁ : ℝ}
    (hne : p (C u₀ i s₁) ≠ p (C u₀ j t₁)) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 (u₀, s₁, t₁), p (C w.1 i w.2.1) ≠ p (C w.1 j w.2.2) := by
  obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hdisj⟩ := t2_separation hne
  have hc₁ : ContinuousAt (fun w : ℝ × ℝ × ℝ => p (C w.1 i w.2.1)) (u₀, s₁, t₁) :=
    ((continuous_shadow_family hp (hCsm i)
        fun u s => (hcore u).2.2.2.2 i s).comp
      (by fun_prop : Continuous fun w : ℝ × ℝ × ℝ => (w.1, w.2.1))).continuousAt
  have hc₂ : ContinuousAt (fun w : ℝ × ℝ × ℝ => p (C w.1 j w.2.2)) (u₀, s₁, t₁) :=
    ((continuous_shadow_family hp (hCsm j)
        fun u s => (hcore u).2.2.2.2 j s).comp
      (by fun_prop : Continuous fun w : ℝ × ℝ × ℝ => (w.1, w.2.2))).continuousAt
  filter_upwards [hc₁.preimage_mem_nhds (hU₁.mem_nhds h1),
    hc₂.preimage_mem_nhds (hU₂.mem_nhds h2)] with w hw1 hw2 heq
  have hw2' : p (C w.1 i w.2.1) ∈ U₂ := by rw [heq]; exact hw2
  exact Set.disjoint_left.1 hdisj hw1 hw2'

/-! ### Continuation of the double points of the shadows -/

/-- **Continuation of a double point of regular shadows.**  Let `(i, s₁)`, `(j, t₁)` be a double
point of the shadows of a smooth family of core systems at a time `u₀` at which the shadows are
regular.  There are functions `X`, `Y` of the time, smooth at `u₀`, with `X u₀ = s₁` and
`Y u₀ = t₁`, such that `(i, X u)` and `(j, Y u)` have the same shadow at all times `u` near
`u₀`, and an open neighbourhood `N` of `(u₀, s₁, t₁)` in which these are the only pairs of
parameters of the `i`-th and the `j`-th core with the same shadow. -/
theorem exists_shadow_track (hp : IsFibred o p)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hcore : ∀ u, IsCoreSystem I (C u)) {u₀ : ℝ} (hreg : IsRegularOver o p (C u₀) univ)
    {i j : Fin n} {s₁ t₁ : ℝ} (hdp : IsDoublePoint p (C u₀) i j s₁ t₁) :
    ∃ (X Y : ℝ → ℝ) (N : Set (ℝ × ℝ × ℝ)), IsOpen N ∧ (u₀, s₁, t₁) ∈ N ∧ X u₀ = s₁ ∧
      Y u₀ = t₁ ∧ ContDiffAt ℝ ∞ X u₀ ∧ ContDiffAt ℝ ∞ Y u₀ ∧
      (∀ᶠ u in 𝓝 u₀, p (C u i (X u)) = p (C u j (Y u))) ∧
      ∀ w ∈ N, p (C w.1 i w.2.1) = p (C w.1 j w.2.2) → w.2.1 = X w.1 ∧ w.2.2 = Y w.1 := by
  obtain ⟨e, ψ, h, hsrc⟩ := hp (C u₀ i s₁) ((hcore u₀).2.2.2.2 i s₁)
  have hsrc' : p (C u₀ j t₁) ∈ e.source := hdp.1 ▸ hsrc
  set f₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => e (p (C q.1 i q.2)) with hf₁
  set f₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => e (p (C q.1 j q.2)) with hf₂
  have h₁ : ContDiffAt ℝ ∞ f₁ (u₀, s₁) := h.contDiffAt_shadow_family (hCsm i)
    ((hcore _).2.2.2.2 i _) hsrc
  have h₂ : ContDiffAt ℝ ∞ f₂ (u₀, t₁) := h.contDiffAt_shadow_family (hCsm j)
    ((hcore _).2.2.2.2 j _) hsrc'
  have hli : LinearIndependent ℝ ![fderiv ℝ f₁ (u₀, s₁) (0, 1), fderiv ℝ f₂ (u₀, t₁) (0, 1)] := by
    rw [← deriv_eq_fderiv_apply_snd (h₁.differentiableAt (by simp)),
      ← deriv_eq_fderiv_apply_snd (h₂.differentiableAt (by simp))]
    exact hreg.2.1 e ψ h i j s₁ t₁ (mem_univ _) hsrc hdp.1 hdp.2
  obtain ⟨X, Y, N, hN, hX, hY, hXsm, hYsm, hev, huniq⟩ :=
    exists_crossing_track h₁ h₂ (congrArg e hdp.1) hli
  refine ⟨X, Y, interior N, isOpen_interior, mem_interior_iff_mem_nhds.2 hN, hX, hY, hXsm,
    hYsm, ?_, fun w hw hww => huniq w (interior_subset hw) (congrArg e hww)⟩
  have hc₁ : ContinuousAt (fun u : ℝ => p (C u i (X u))) u₀ :=
    ContinuousAt.comp (f := fun u : ℝ => (u, X u)) (g := fun q : ℝ × ℝ => p (C q.1 i q.2))
      (continuous_shadow_family hp (hCsm i)
        fun u s => (hcore u).2.2.2.2 i s).continuousAt
      (continuousAt_id.prodMk hXsm.continuousAt)
  have hc₂ : ContinuousAt (fun u : ℝ => p (C u j (Y u))) u₀ :=
    ContinuousAt.comp (f := fun u : ℝ => (u, Y u)) (g := fun q : ℝ × ℝ => p (C q.1 j q.2))
      (continuous_shadow_family hp (hCsm j)
        fun u s => (hcore u).2.2.2.2 j s).continuousAt
      (continuousAt_id.prodMk hYsm.continuousAt)
  have hm₁ : p (C u₀ i (X u₀)) ∈ e.source := by rw [hX]; exact hsrc
  have hm₂ : p (C u₀ j (Y u₀)) ∈ e.source := by rw [hY]; exact hsrc'
  filter_upwards [hev, hc₁.preimage_mem_nhds (e.open_source.mem_nhds hm₁),
    hc₂.preimage_mem_nhds (e.open_source.mem_nhds hm₂)] with u hu hu1 hu2
  exact e.injOn hu1 hu2 hu

/-- **The continuation of a double point is smooth.**  If the shadows of a smooth family of
core systems are regular at all times, the parameters of the continuation of a double point,
determined near the time `u₀` by the uniqueness in a neighbourhood `N`, are smooth functions of
the time near `u₀`. -/
theorem eventually_contDiffAt_track (hp : IsFibred o p)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hcore : ∀ u, IsCoreSystem I (C u)) (hreg : ∀ u, IsRegularOver o p (C u) univ) {u₀ : ℝ}
    {i j : Fin n} {s₁ t₁ : ℝ} (hdp : IsDoublePoint p (C u₀) i j s₁ t₁) {X Y : ℝ → ℝ}
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hmem : (u₀, s₁, t₁) ∈ N) (hX : X u₀ = s₁)
    (hY : Y u₀ = t₁) (hXc : ContinuousAt X u₀) (hYc : ContinuousAt Y u₀)
    (hev : ∀ᶠ u in 𝓝 u₀, p (C u i (X u)) = p (C u j (Y u)))
    (huniq : ∀ w ∈ N, p (C w.1 i w.2.1) = p (C w.1 j w.2.2) → w.2.1 = X w.1 ∧ w.2.2 = Y w.1) :
    ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ X u ∧ ContDiffAt ℝ ∞ Y u := by
  have hcurve : ContinuousAt (fun u : ℝ => (u, X u, Y u)) u₀ :=
    continuousAt_id.prodMk (hXc.prodMk hYc)
  have hmem' : (u₀, X u₀, Y u₀) ∈ N := by rw [hX, hY]; exact hmem
  have hinN : ∀ᶠ u in 𝓝 u₀, (u, X u, Y u) ∈ N := hcurve.preimage_mem_nhds (hN.mem_nhds hmem')
  -- the two parameters stay different parameter points
  have hdiff : ∀ᶠ u in 𝓝 u₀, ¬ (i = j ∧ ∃ k : ℤ, Y u = X u + k) := by
    by_cases hij : i = j
    · have hcl : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
      have h0 : Y u₀ - X u₀ ∉ range ((↑) : ℤ → ℝ) := by
        rintro ⟨k, hk⟩
        exact hdp.2 ⟨hij, k, by rw [← hX, ← hY]; linarith⟩
      filter_upwards [(hYc.sub hXc).preimage_mem_nhds (hcl.isOpen_compl.mem_nhds h0)] with u hu
      rintro ⟨-, k, hk⟩
      exact hu ⟨k, by simp only [Pi.sub_apply, hk]; ring⟩
    · exact Eventually.of_forall fun u h => hij h.1
  filter_upwards [hinN, hdiff, hev] with u₂ h2N h2d h2e
  have hdp₂ : IsDoublePoint p (C u₂) i j (X u₂) (Y u₂) := ⟨h2e, h2d⟩
  obtain ⟨X', Y', N', -, -, hX', hY', hX'sm, hY'sm, hev', -⟩ :=
    exists_shadow_track hp hCsm hcore (hreg u₂) hdp₂
  have hcurve' : ContinuousAt (fun u : ℝ => (u, X' u, Y' u)) u₂ :=
    continuousAt_id.prodMk (hX'sm.continuousAt.prodMk hY'sm.continuousAt)
  have hmem₂ : (u₂, X' u₂, Y' u₂) ∈ N := by rw [hX', hY']; exact h2N
  have hagree : ∀ᶠ u in 𝓝 u₂, X' u = X u ∧ Y' u = Y u := by
    filter_upwards [hcurve'.preimage_mem_nhds (hN.mem_nhds hmem₂), hev'] with u hu hue
    exact huniq (u, X' u, Y' u) hu hue
  exact ⟨hX'sm.congr_of_eventuallyEq (hagree.mono fun u hu => hu.1.symm),
    hY'sm.congr_of_eventuallyEq (hagree.mono fun u hu => hu.2.symm)⟩

/-- Regular shadows of a core system have finitely many double points with parameters in the
unit square. -/
theorem finite_setOf_isDoublePoint [T2Space F] (hp : IsFibred o p) {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c univ) :
    {z : Fin n × Fin n × ℝ × ℝ | z.2.2.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.2.2 ∈ Icc (0 : ℝ) 1 ∧
      IsDoublePoint p c z.1 z.2.1 z.2.2.1 z.2.2.2}.Finite := by
  set T : Fin n → Fin n → Set (ℝ × ℝ) := fun i j =>
    {w | w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ IsDoublePoint p c i j w.1 w.2} with hT
  have hfin : ∀ i j, (T i j).Finite := by
    intro i j
    choose U hU hUeq using fun w : ℝ × ℝ =>
      hreg.exists_mem_nhds_forall_eq hp hc i j w.1 w.2
    obtain ⟨t, -, ht⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).elim_nhds_subcover U fun w _ => hU w
    refine t.finite_toSet.subset fun w hw => ?_
    obtain ⟨x, hx, hwx⟩ := Set.mem_iUnion₂.1 (ht hw.1)
    have hwx' : w = x := hUeq x w hwx hw.2.1 hw.2.2
    rw [hwx']
    exact hx
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    (hfin i j).image fun w : ℝ × ℝ => ((i, j, w.1, w.2) : Fin n × Fin n × ℝ × ℝ)).subset ?_
  rintro ⟨i, j, s, t⟩ ⟨hs, ht, hdp⟩
  exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, (s, t), ⟨⟨hs, ht⟩, hdp⟩, rfl⟩⟩

/-- **Continuation of the double points of regular shadows.**  Let the shadows of a smooth
family `C u` of core systems be regular at all times, and let `u₀` be a time and `ε > 0`.
There are `δ > 0` and functions `x i s` of the time such that for all `u` with
`|u - u₀| < δ`:

* for every double point `(i, s)`, `(j, t)` of the shadows at the time `u₀` the parameter
  points `(i, x i s u)` and `(j, x j t u)` have the same shadow at the time `u`, `x i s u` is
  within `ε` of `s`, the function `x i s` is smooth at `u`, and `x i s u = s` if `(i, s)` and
  `(j, t)` still have the same shadow at the time `u`;
* `x i s u₀ = s`, and `x i (s + k) u = x i s u + k` for integers `k`;
* every double point of the shadows at the time `u` is of this form;
* the shadow of `(i, x i s u)` stays in the domain of one fibre chart. -/
theorem exists_crossing_continuation [T2Space F] (hp : IsFibred o p)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2)
    (hcore : ∀ u, IsCoreSystem I (C u)) (hreg : ∀ u, IsRegularOver o p (C u) univ) (u₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ x : Fin n → ℝ → ℝ → ℝ,
      (∀ i s u (k : ℤ), x i (s + k) u = x i s u + k) ∧
      (∀ i j s t, IsDoublePoint p (C u₀) i j s t → x i s u₀ = s) ∧
      (∀ i j s t, IsDoublePoint p (C u₀) i j s t → ∀ u, |u - u₀| < δ →
        p (C u i (x i s u)) = p (C u j (x j t u)) ∧ |x i s u - s| < ε ∧
        ContDiffAt ℝ ∞ (x i s) u ∧ (p (C u i s) = p (C u j t) → x i s u = s)) ∧
      (∀ u, |u - u₀| < δ → ∀ i j s' t', IsDoublePoint p (C u) i j s' t' →
        ∃ s t, IsDoublePoint p (C u₀) i j s t ∧ s' = x i s u ∧ t' = x j t u) ∧
      ∀ i j s t, IsDoublePoint p (C u₀) i j s t → ∃ e ψ, IsFibreChart o p e ψ ∧
        ∀ u, |u - u₀| < δ → p (C u i (x i s u)) ∈ e.source := by
  classical
  -- the double points of the time `u₀` with parameters in the half-open unit square
  set Z : Set (Fin n × Fin n × ℝ × ℝ) := {z | z.2.2.1 ∈ Ico (0 : ℝ) 1 ∧ z.2.2.2 ∈ Ico (0 : ℝ) 1 ∧
    IsDoublePoint p (C u₀) z.1 z.2.1 z.2.2.1 z.2.2.2} with hZ
  have hZfin : Z.Finite :=
    (finite_setOf_isDoublePoint hp (hcore u₀) (hreg u₀)).subset fun z hz =>
      ⟨Ico_subset_Icc_self hz.1, Ico_subset_Icc_self hz.2.1, hz.2.2⟩
  -- the continuation of each of them
  have htrack : ∀ z : Fin n × Fin n × ℝ × ℝ, ∃ (X Y : ℝ → ℝ) (N : Set (ℝ × ℝ × ℝ)), IsOpen N ∧
      (IsDoublePoint p (C u₀) z.1 z.2.1 z.2.2.1 z.2.2.2 → (u₀, z.2.2.1, z.2.2.2) ∈ N ∧
        X u₀ = z.2.2.1 ∧ Y u₀ = z.2.2.2 ∧ ContDiffAt ℝ ∞ X u₀ ∧ ContDiffAt ℝ ∞ Y u₀ ∧
        (∀ᶠ u in 𝓝 u₀, p (C u z.1 (X u)) = p (C u z.2.1 (Y u))) ∧
        ∀ w ∈ N, p (C w.1 z.1 w.2.1) = p (C w.1 z.2.1 w.2.2) →
          w.2.1 = X w.1 ∧ w.2.2 = Y w.1) := by
    intro z
    by_cases hz : IsDoublePoint p (C u₀) z.1 z.2.1 z.2.2.1 z.2.2.2
    · obtain ⟨X, Y, N, hN, h⟩ := exists_shadow_track hp hCsm hcore (hreg u₀) hz
      exact ⟨X, Y, N, hN, fun _ => h⟩
    · exact ⟨fun _ => 0, fun _ => 0, univ, isOpen_univ, fun h => (hz h).elim⟩
  choose X Y N hNopen hXY using htrack
  -- a fibre chart about each of them
  choose ech ψch hch hsrcch using fun z : Fin n × Fin n × ℝ × ℝ =>
    hp (C u₀ z.1 z.2.2.1) ((hcore u₀).2.2.2.2 z.1 z.2.2.1)
  -- the double point with the two parameter points exchanged
  set sw : Fin n × Fin n × ℝ × ℝ → Fin n × Fin n × ℝ × ℝ :=
    fun z => (z.2.1, z.1, z.2.2.2, z.2.2.1) with hsw
  have hswZ : ∀ z ∈ Z, sw z ∈ Z := fun z hz => ⟨hz.2.1, hz.1, hz.2.2.symm⟩
  -- what holds for the times near `u₀`, for each of the finitely many double points
  have hgood : ∀ᶠ u in 𝓝 u₀, ∀ z ∈ Z, p (C u z.1 (X z u)) = p (C u z.2.1 (Y z u)) ∧
      |X z u - z.2.2.1| < ε ∧ ContDiffAt ℝ ∞ (X z) u ∧ (u, z.2.2.1, z.2.2.2) ∈ N z ∧
      X z u = Y (sw z) u ∧ p (C u z.1 (X z u)) ∈ (ech z).source := by
    rw [eventually_all_finite hZfin]
    intro z hz
    obtain ⟨hmem, hX, hY, hXsm, hYsm, hev, huniq⟩ := hXY z hz.2.2
    obtain ⟨hmem', hX', hY', hXsm', hYsm', hev', huniq'⟩ := hXY (sw z) (hswZ z hz).2.2
    have hsm := eventually_contDiffAt_track hp hCsm hcore hreg hz.2.2 (hNopen z) hmem hX hY
      hXsm.continuousAt hYsm.continuousAt hev huniq
    have hεev : ∀ᶠ u in 𝓝 u₀, |X z u - z.2.2.1| < ε := by
      have h1 : ContinuousAt (fun u => |X z u - z.2.2.1|) u₀ :=
        (hXsm.continuousAt.sub continuousAt_const).abs
      have h2 : |X z u₀ - z.2.2.1| < ε := by rw [hX]; simpa using hε
      exact h1.eventually_lt continuousAt_const h2
    have hconst : ∀ᶠ u in 𝓝 u₀, (u, z.2.2.1, z.2.2.2) ∈ N z := by
      have h1 : ContinuousAt (fun u : ℝ => (u, z.2.2.1, z.2.2.2)) u₀ := by fun_prop
      exact h1.preimage_mem_nhds ((hNopen z).mem_nhds hmem)
    have hswap : ∀ᶠ u in 𝓝 u₀, (u, Y z u, X z u) ∈ N (sw z) := by
      have h1 : ContinuousAt (fun u : ℝ => (u, Y z u, X z u)) u₀ :=
        continuousAt_id.prodMk (hYsm.continuousAt.prodMk hXsm.continuousAt)
      have h2 : (u₀, Y z u₀, X z u₀) ∈ N (sw z) := by rw [hX, hY]; exact hmem'
      exact h1.preimage_mem_nhds ((hNopen (sw z)).mem_nhds h2)
    have hchart : ∀ᶠ u in 𝓝 u₀, p (C u z.1 (X z u)) ∈ (ech z).source := by
      have h1 : ContinuousAt (fun u : ℝ => p (C u z.1 (X z u))) u₀ :=
        ContinuousAt.comp (f := fun u : ℝ => (u, X z u))
          (g := fun q : ℝ × ℝ => p (C q.1 z.1 q.2))
          (continuous_shadow_family hp (hCsm z.1)
        fun u s => (hcore u).2.2.2.2 z.1 s).continuousAt
          (continuousAt_id.prodMk hXsm.continuousAt)
      have h2 : p (C u₀ z.1 (X z u₀)) ∈ (ech z).source := by rw [hX]; exact hsrcch z
      exact h1.preimage_mem_nhds ((ech z).open_source.mem_nhds h2)
    filter_upwards [hev, hsm, hεev, hconst, hswap, hchart] with u h1 h2 h3 h4 h5 h6
    exact ⟨h1, h3, h2.1, h4, (huniq' (u, Y z u, X z u) h5 h1.symm).2, h6⟩
  -- every double point of a time near `u₀` is a continuation
  have hcomplete : ∀ᶠ u in 𝓝 u₀, ∀ i j s' t', IsDoublePoint p (C u) i j s' t' →
      ∃ z ∈ Z, z.1 = i ∧ z.2.1 = j ∧ ∃ m m' : ℤ, s' = X z u + m ∧ t' = Y z u + m' := by
    have hij : ∀ i j : Fin n, ∀ᶠ u in 𝓝 u₀, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        IsDoublePoint p (C u) i j w.1 w.2 →
          ∃ z ∈ Z, z.1 = i ∧ z.2.1 = j ∧ ∃ m m' : ℤ, w.1 = X z u + m ∧ w.2 = Y z u + m' := by
      intro i j
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
      rintro ⟨s₁, t₁⟩ -
      by_cases heq : p (C u₀ i s₁) = p (C u₀ j t₁)
      swap
      · filter_upwards [eventually_shadow_ne hp hCsm hcore heq] with q hq hdp
        exact (hq hdp.1).elim
      by_cases hsame : i = j ∧ ∃ k : ℤ, t₁ = s₁ + k
      · obtain ⟨rfl, k, rfl⟩ := hsame
        filter_upwards [eventually_eq_add_of_shadow_eq hp hCsm hcore (hreg u₀) i s₁ k]
          with q hq hdp
        exact (hdp.2 ⟨rfl, k, hq hdp.1⟩).elim
      · have hdp₀ : IsDoublePoint p (C u₀) i j s₁ t₁ := ⟨heq, hsame⟩
        have hdp₁ : IsDoublePoint p (C u₀) i j (Int.fract s₁) (Int.fract t₁) :=
          hdp₀.fract (hcore u₀)
        set z : Fin n × Fin n × ℝ × ℝ := (i, j, Int.fract s₁, Int.fract t₁) with hz
        have hzZ : z ∈ Z := ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hdp₁⟩
        obtain ⟨hmem, -, -, -, -, -, huniq⟩ := hXY z hdp₁
        have hg : ContinuousAt
            (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 - (⌊s₁⌋ : ℝ), q.2.2 - (⌊t₁⌋ : ℝ))) (u₀, s₁, t₁) := by
          fun_prop
        have hg0 : ((u₀, s₁ - (⌊s₁⌋ : ℝ), t₁ - (⌊t₁⌋ : ℝ)) : ℝ × ℝ × ℝ) ∈ N z := hmem
        filter_upwards [hg.preimage_mem_nhds ((hNopen z).mem_nhds hg0)] with q hq hdp
        have hper₁ : C q.1 i (q.2.1 - ⌊s₁⌋) = C q.1 i q.2.1 := by
          have := (hcore q.1).apply_add_intCast i (q.2.1 - ⌊s₁⌋) ⌊s₁⌋
          rw [sub_add_cancel] at this
          exact this.symm
        have hper₂ : C q.1 j (q.2.2 - ⌊t₁⌋) = C q.1 j q.2.2 := by
          have := (hcore q.1).apply_add_intCast j (q.2.2 - ⌊t₁⌋) ⌊t₁⌋
          rw [sub_add_cancel] at this
          exact this.symm
        have hshadow : p (C q.1 i (q.2.1 - ⌊s₁⌋)) = p (C q.1 j (q.2.2 - ⌊t₁⌋)) := by
          rw [hper₁, hper₂]
          exact hdp.1
        obtain ⟨e1, e2⟩ := huniq (q.1, q.2.1 - ⌊s₁⌋, q.2.2 - ⌊t₁⌋) hq hshadow
        have e1' : q.2.1 - ⌊s₁⌋ = X z q.1 := e1
        have e2' : q.2.2 - ⌊t₁⌋ = Y z q.1 := e2
        exact ⟨z, hzZ, rfl, rfl, ⌊s₁⌋, ⌊t₁⌋, by linarith, by linarith⟩
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (hij i)] with u hu i j s' t' hdp
    have hdp' : IsDoublePoint p (C u) i j (Int.fract s') (Int.fract t') := hdp.fract (hcore u)
    obtain ⟨z, hzZ, hzi, hzj, m, m', e1, e2⟩ := hu i j (Int.fract s', Int.fract t')
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩ hdp'
    refine ⟨z, hzZ, hzi, hzj, m + ⌊s'⌋, m' + ⌊t'⌋, ?_, ?_⟩
    · have := Int.fract_add_floor s'
      simp only [] at e1
      push_cast
      linarith
    · have := Int.fract_add_floor t'
      simp only [] at e2
      push_cast
      linarith
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 (hgood.and hcomplete)
  have hδ' : ∀ u, |u - u₀| < δ → (∀ z ∈ Z, p (C u z.1 (X z u)) = p (C u z.2.1 (Y z u)) ∧
      |X z u - z.2.2.1| < ε ∧ ContDiffAt ℝ ∞ (X z) u ∧ (u, z.2.2.1, z.2.2.2) ∈ N z ∧
      X z u = Y (sw z) u ∧ p (C u z.1 (X z u)) ∈ (ech z).source) ∧
      ∀ i j s' t', IsDoublePoint p (C u) i j s' t' →
      ∃ z ∈ Z, z.1 = i ∧ z.2.1 = j ∧ ∃ m m' : ℤ, s' = X z u + m ∧ t' = Y z u + m' :=
    fun u hu => hδball (by rwa [Real.dist_eq])
  -- the continuation as a function of the parameter point
  set x : Fin n → ℝ → ℝ → ℝ := fun i s u =>
    if h : ∃ jt : Fin n × ℝ, jt.2 ∈ Ico (0 : ℝ) 1 ∧
        IsDoublePoint p (C u₀) i jt.1 (Int.fract s) jt.2 then
      X (i, (Classical.choose h).1, Int.fract s, (Classical.choose h).2) u + ⌊s⌋
    else s with hx
  -- the value of the continuation at a double point
  have hxeq : ∀ i j s t, IsDoublePoint p (C u₀) i j s t → ∀ u,
      x i s u = X (i, j, Int.fract s, Int.fract t) u + ⌊s⌋ := by
    intro i j s t hdp u
    have hdp₁ : IsDoublePoint p (C u₀) i j (Int.fract s) (Int.fract t) := hdp.fract (hcore u₀)
    have h : ∃ jt : Fin n × ℝ, jt.2 ∈ Ico (0 : ℝ) 1 ∧
        IsDoublePoint p (C u₀) i jt.1 (Int.fract s) jt.2 :=
      ⟨(j, Int.fract t), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hdp₁⟩
    have hch := Classical.choose_spec h
    -- the chosen partner is the given one: there is no triple point
    have hpart : (Classical.choose h).1 = j ∧ (Classical.choose h).2 = Int.fract t := by
      rcases (hreg u₀).2.2 j i (Classical.choose h).1 (Int.fract t) (Int.fract s)
        (Classical.choose h).2 (mem_univ _) hdp₁.1.symm hch.2.1 with h1 | h1 | h1
      · exact (hdp₁.symm.2 h1).elim
      · exact (hch.2.2 h1).elim
      · obtain ⟨hj, m, hm⟩ := h1
        refine ⟨hj.symm, ?_⟩
        have h2 := hch.1
        have h3 : (0 : ℝ) ≤ Int.fract t := Int.fract_nonneg t
        have h4 : Int.fract t < 1 := Int.fract_lt_one t
        have h5 : (m : ℝ) = 0 := by
          have h6 : (-1 : ℝ) < m := by linarith [h2.1, h2.2]
          have h7 : (m : ℝ) < 1 := by linarith [h2.1, h2.2]
          have h8 : (-1 : ℤ) < m := by exact_mod_cast h6
          have h9 : m < 1 := by exact_mod_cast h7
          have : m = 0 := by omega
          simp [this]
        rw [hm, h5, add_zero]
    simp only [hx, dif_pos h, hpart.1, hpart.2]
  refine ⟨δ, hδ, x, fun i s u k => ?_, fun i j s t hdp => ?_, fun i j s t hdp u hu => ?_,
    fun u hu i j s' t' hdp => ?_, fun i j s t hdp => ?_⟩
  · have hfr : Int.fract (s + k) = Int.fract s := Int.fract_add_intCast s k
    have hfl : ⌊s + (k : ℝ)⌋ = ⌊s⌋ + k := Int.floor_add_intCast s k
    simp only [hx]
    rw [hfr, hfl]
    split_ifs
    · push_cast
      ring
    · rfl
  · have hdp₁ : IsDoublePoint p (C u₀) i j (Int.fract s) (Int.fract t) := hdp.fract (hcore u₀)
    rw [hxeq i j s t hdp, (hXY _ hdp₁).2.1]
    exact Int.fract_add_floor s
  · have hdp₁ : IsDoublePoint p (C u₀) i j (Int.fract s) (Int.fract t) := hdp.fract (hcore u₀)
    set z : Fin n × Fin n × ℝ × ℝ := (i, j, Int.fract s, Int.fract t) with hz
    have hzZ : z ∈ Z := ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hdp₁⟩
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := (hδ' u hu).1 z hzZ
    obtain ⟨-, -, -, -, h5', -⟩ := (hδ' u hu).1 (sw z) (hswZ z hzZ)
    have hxi : ∀ v, x i s v = X z v + ⌊s⌋ := hxeq i j s t hdp
    have hxj : ∀ v, x j t v = X (sw z) v + ⌊t⌋ := hxeq j i t s hdp.symm
    have hswsw : sw (sw z) = z := rfl
    rw [hswsw] at h5'
    refine ⟨?_, ?_, ?_, fun hst => ?_⟩
    · rw [hxi, hxj, (hcore u).apply_add_intCast, (hcore u).apply_add_intCast, h5']
      exact h1
    · rw [hxi]
      have := Int.fract_add_floor s
      have h6 : X z u + ⌊s⌋ - s = X z u - Int.fract s := by linarith
      rw [h6]
      exact h2
    · have h6 : x i s = fun v => X z v + ⌊s⌋ := funext hxi
      rw [h6]
      exact h3.add contDiffAt_const
    · obtain ⟨-, -, -, -, -, -, huniq⟩ := hXY z hdp₁
      have h6 : p (C u i (Int.fract s)) = p (C u j (Int.fract t)) := by
        have e1 := (hcore u).apply_add_intCast i (Int.fract s) ⌊s⌋
        have e2 := (hcore u).apply_add_intCast j (Int.fract t) ⌊t⌋
        rw [Int.fract_add_floor] at e1 e2
        rw [← e1, ← e2]
        exact hst
      have h7 := (huniq (u, Int.fract s, Int.fract t) h4 h6).1
      rw [hxi]
      simp only [] at h7
      rw [← h7]
      exact Int.fract_add_floor s
  · obtain ⟨z, hzZ, hzi, hzj, m, m', e1, e2⟩ := (hδ' u hu).2 i j s' t' hdp
    obtain ⟨i', j', sz, tz⟩ := z
    simp only [] at hzi hzj e1 e2
    subst hzi hzj
    have hsz : sz ∈ Ico (0 : ℝ) 1 := hzZ.1
    have htz : tz ∈ Ico (0 : ℝ) 1 := hzZ.2.1
    have hdp₀ : IsDoublePoint p (C u₀) i' j' sz tz := hzZ.2.2
    have hdp₂ : IsDoublePoint p (C u₀) i' j' (sz + m) (tz + m') := hdp₀.add_intCast (hcore u₀) m m'
    have hfs : Int.fract (sz + m) = sz := by
      rw [Int.fract_add_intCast]
      exact Int.fract_eq_self.2 hsz
    have hft : Int.fract (tz + m') = tz := by
      rw [Int.fract_add_intCast]
      exact Int.fract_eq_self.2 htz
    have hfls : ⌊sz + m⌋ = m := by
      rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.2 hsz, zero_add]
    have hflt : ⌊tz + m'⌋ = m' := by
      rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.2 htz, zero_add]
    obtain ⟨-, -, -, -, h5, -⟩ := (hδ' u hu).1 (sw (i', j', sz, tz)) (hswZ _ hzZ)
    refine ⟨sz + m, tz + m', hdp₂, ?_, ?_⟩
    · rw [hxeq i' j' _ _ hdp₂, hfs, hft, hfls]
      exact e1
    · rw [hxeq j' i' _ _ hdp₂.symm, hfs, hft, hflt, e2]
      congr 1
      exact h5.symm
  · have hdp₁ : IsDoublePoint p (C u₀) i j (Int.fract s) (Int.fract t) := hdp.fract (hcore u₀)
    have hzZ : ((i, j, Int.fract s, Int.fract t) : Fin n × Fin n × ℝ × ℝ) ∈ Z :=
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hdp₁⟩
    refine ⟨ech (i, j, Int.fract s, Int.fract t), ψch (i, j, Int.fract s, Int.fract t),
      hch _, fun u hu => ?_⟩
    rw [hxeq i j s t hdp, (hcore u).apply_add_intCast]
    exact ((hδ' u hu).1 _ hzZ).2.2.2.2.2

end Skein.Fibred
