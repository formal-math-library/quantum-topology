/-
Differential forms near a point, read through local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Forms under local diffeomorphisms

If the pull-back of a form along a local diffeomorphism at `p` is a given form near `p`, then the
form is smooth at the image of `p` when the given one is at `p`, and the exterior derivatives
correspond.

## Main results

* `Manifold.contDiffWithinAt_formInChart_of_pullback_eq`
* `Manifold.wedgeOne_extDeriv_apply_of_pullback_eq`
* `Manifold.exists_form_pullback_eq`
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
  {f : M → N} {x : M}

/-- A form is smooth at the image of a point at which its pull-back along a local diffeomorphism
is smooth. -/
theorem contDiffWithinAt_formInChart_of_pullback_eq (hf : IsLocalDiffeomorphAt I I' ∞ f x)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {α : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V}
    (hη : ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x))
    (h : ∀ᶠ y in 𝓝 x, pullback I I' f α y = η y) :
    ContDiffWithinAt ℝ ∞ (formInChartB I' (f x) α) (range I') (extChartAt I' (f x) (f x)) := by
  obtain ⟨Φ, hx, he⟩ := hf
  have hfx : f x ∈ Φ.target := he hx ▸ Φ.map_source hx
  have hgx : Φ.symm (f x) = x := by rw [he hx]; exact Φ.left_inv hx
  have hT : Φ.target ∈ 𝓝 (f x) := Φ.open_target.mem_nhds hfx
  have hgs : ∀ᶠ y in 𝓝 (f x), ContMDiffAt I' I ∞ Φ.symm y :=
    eventually_of_mem hT fun y hy => Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy)
  have hgt : Tendsto Φ.symm (𝓝 (f x)) (𝓝 x) := by
    simpa only [hgx] using hgs.self_of_nhds.continuousAt.tendsto
  have key : ∀ y₁ y₂ : N, y₁ = y₂ → ∀ w : Fin k → E',
      (α y₁ : E' [⋀^Fin k]→L[ℝ] V) w = (α y₂ : E' [⋀^Fin k]→L[ℝ] V) w := by
    rintro y₁ _ rfl w
    rfl
  have hev : ∀ᶠ y in 𝓝 (f x), α y = pullback I' I Φ.symm η y := by
    filter_upwards [hT, hgt.eventually h] with y hy hq
    have hs : Φ.symm y ∈ Φ.source := Φ.map_target hy
    have h1 : f (Φ.symm y) = y := (he hs).trans (Φ.right_inv hy)
    have hd : MDifferentiableAt I I' f (Φ.symm y) :=
      IsLocalDiffeomorphAt.mdifferentiableAt ⟨Φ, hs, he⟩ (by simp)
    have h3 := mfderiv_comp y hd ((Φ.contMDiffOn_invFun.contMDiffAt
      (Φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
    have h4 : f ∘ Φ.symm =ᶠ[𝓝 y] id := eventually_of_mem (Φ.open_target.mem_nhds hy) fun z hz =>
      (he (Φ.map_target hz)).trans (Φ.right_inv hz)
    have h5 : (mfderiv I' I' (f ∘ Φ.symm) y : E' →L[ℝ] E') = ContinuousLinearMap.id ℝ E' :=
      (h4.mfderiv_eq (I := I') (I' := I')).trans mfderiv_id
    refine ContinuousAlternatingMap.ext fun w : Fin k → E' => (key y _ h1.symm w).trans
      (Eq.trans ?_ (congrArg (fun L : E [⋀^Fin k]→L[ℝ] V =>
        L fun i => mfderiv I' I Φ.symm y (w i)) hq))
    refine congrArg (fun u : Fin k → E' => (α (f (Φ.symm y)) : E' [⋀^Fin k]→L[ℝ] V) u)
      (funext fun i => ?_)
    exact (congrArg (fun T : E' →L[ℝ] E' => T (w i)) (h5.symm.trans h3) :)
  have heq : formInChartB I' (f x) α =ᶠ[𝓝[range I'] (extChartAt I' (f x) (f x))]
      formInChartB I' (f x) (pullback I' I Φ.symm η) := by
    have hsymm : Tendsto (extChartAt I' (f x)).symm (𝓝[range I'] (extChartAt I' (f x) (f x)))
        (𝓝 (f x)) := by
      have := (continuousAt_extChartAt_symm (I := I') (f x)).tendsto
      rw [extChartAt_to_inv] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hsymm.eventually hev] with z hz
    simp only [formInChartB, hz]
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin (mem_range_self _))
  exact contDiffWithinAt_formInChart_pullback hgs (by rwa [hgx])

/-- The three-forms `α ∧ dα` correspond under local diffeomorphisms. -/
theorem wedgeOne_extDeriv_apply_of_pullback_eq (hf : IsLocalDiffeomorphAt I I' ∞ f x)
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    {α : (y : N) → TangentSpace I' y [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x))
    (h : ∀ᶠ y in 𝓝 x, pullback I I' f α y = η y) (v : Fin 3 → TangentSpace I x) :
    (wedgeOne I' (ContinuousLinearMap.mul ℝ ℝ) α (extDeriv I' α) (f x) fun i =>
      mfderiv I I' f x (v i)) =
        wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η (extDeriv I η) x v := by
  have hs : ∀ᶠ y in 𝓝 x, ContMDiffAt I I' ∞ f y := by
    obtain ⟨Φ, hx, he⟩ := hf
    exact eventually_of_mem (Φ.open_source.mem_nhds hx) fun y hy =>
      IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hy, he⟩
  have h1 : pullback I I' f (extDeriv I' α) x = extDeriv I η x :=
    (extDeriv_pullback_apply hs ((contDiffWithinAt_formInChart_of_pullback_eq hf hη
      h).differentiableWithinAt (by simp))).symm.trans (extDeriv_congr_of_eventuallyEq h)
  have h2 := congrFun (pullback_wedgeOne (I := I) (I' := I') f (ContinuousLinearMap.mul ℝ ℝ) α
    (extDeriv I' α)) x
  rw [wedgeOne_congr _ h.self_of_nhds h1] at h2
  exact DFunLike.congr_fun h2 v

/-- Whether `α ∧ dα` vanishes is seen through local diffeomorphisms. -/
theorem wedgeOne_extDeriv_eq_zero_iff_of_pullback_eq (hf : IsLocalDiffeomorphAt I I' ∞ f x)
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    {α : (y : N) → TangentSpace I' y [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x))
    (h : ∀ᶠ y in 𝓝 x, pullback I I' f α y = η y) :
    wedgeOne I' (ContinuousLinearMap.mul ℝ ℝ) α (extDeriv I' α) (f x) = 0 ↔
      wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η (extDeriv I η) x = 0 := by
  have h1 := wedgeOne_extDeriv_apply_of_pullback_eq hf hη h
  refine ⟨fun h => ?_, fun h => ContinuousAlternatingMap.ext fun w => ?_⟩
  · refine ContinuousAlternatingMap.ext fun v => ?_
    rw [← h1, h]
    rfl
  · obtain ⟨v, hv⟩ := (hf.mfderivToContinuousLinearEquiv (by simp)).surjective.comp_left
      (α := Fin 3) w
    rw [← hv]
    exact (h1 v).trans (DFunLike.congr_fun h v)

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- A form on the source of a map comes from a form on the target where the map is a local
diffeomorphism, if it does not distinguish vectors with the same image. -/
theorem exists_form_pullback_eq {O : Set M} (hf : ∀ p ∈ O, IsLocalDiffeomorphAt I I' ∞ f p)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (h : ∀ p ∈ O, ∀ q ∈ O, f p = f q → ∀ v w : Fin k → E,
      (∀ i, (mfderiv I I' f p (v i) : E') = mfderiv I I' f q (w i)) → η p v = η q w) :
    ∃ α : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V, ∀ p ∈ O, pullback I I' f α p = η p := by
  have key : ∀ y, ∃ a : TangentSpace I' y [⋀^Fin k]→L[ℝ] V, ∀ p ∈ O, f p = y → ∀ v : Fin k → E,
      (a : E' [⋀^Fin k]→L[ℝ] V) (fun i => mfderiv I I' f p (v i)) = η p v := by
    intro y
    by_cases hy : ∃ p ∈ O, f p = y
    · obtain ⟨p, hp, rfl⟩ := hy
      let e : E ≃L[ℝ] E' := (hf p hp).mfderivToContinuousLinearEquiv (by simp)
      refine ⟨(η p : E [⋀^Fin k]→L[ℝ] V).compContinuousLinearMap (e.symm : E' →L[ℝ] E),
        fun q hq hqp v => h p hp q hq hqp.symm _ _ fun i => e.apply_symm_apply _⟩
    · exact ⟨0, fun p hp h => absurd ⟨p, hp, h⟩ hy⟩
  choose α hα using key
  exact ⟨α, fun p hp => ContinuousAlternatingMap.ext fun v => hα _ p hp rfl v⟩

end Manifold
