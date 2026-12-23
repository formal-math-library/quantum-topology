/-
Differential forms that descend along a surjective submersion.
-/
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Geometry.Manifold.Symplectic.Hamiltonian

/-!
# Descent of differential forms along submersions

Let `π : Z → Q` be a smooth surjection with surjective differentials.

* `Manifold.exists_pullback_eq_of_basic`: a form on `Z` that vanishes when one of the vectors is
  vertical and is preserved by maps over `Q` exchanging any two points of a fibre is a pull-back.
* `Manifold.isSmoothForm_of_pullback_section`: a form with smooth pull-back along a map with
  smooth local sections is smooth, in any dimension.
* `Manifold.isSmoothForm_of_pullback_submersion`: a form with smooth pull-back is smooth.
* `Manifold.extDeriv_eq_zero_of_pullback`: a form with closed pull-back is closed.
* `Manifold.exists_symplecticForm`: a smooth, closed, non-degenerate two-form is symplectic.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section Basic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {W : Type*} [AddCommGroup W] [Module ℝ W] {U : Type*} [AddCommGroup U] [Module ℝ U]
  [TopologicalSpace U] {k : ℕ}

/-- An alternating map that vanishes when one of the vectors is in the kernel of `L` takes equal
values on families with equal images under `L`. -/
theorem apply_eq_of_horizontal (a : V [⋀^Fin k]→L[ℝ] U) (L : V →ₗ[ℝ] W)
    (ha : ∀ v : Fin k → V, (∃ i, L (v i) = 0) → a v = 0) {u u' : Fin k → V}
    (h : ∀ i, L (u i) = L (u' i)) : a u = a u' := by
  classical
  suffices ∀ s : Finset (Fin k), a (s.piecewise u' u) = a u by
    simpa using (this Finset.univ).symm
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.piecewise_insert, ← ih]
    have hz : a (update (s.piecewise u' u) i (u' i - u i)) = 0 :=
      ha _ ⟨i, by simp [h i]⟩
    rw [a.map_update_sub, sub_eq_zero] at hz
    have hu : update (s.piecewise u' u) i (u i) = s.piecewise u' u :=
      update_eq_self_iff.2 (Finset.piecewise_eq_of_notMem _ _ _ hi).symm
    rwa [hu] at hz

end Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace K Z] [IsManifold J ∞ Z]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {k : ℕ} {π : Z → Q}

omit [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold I ∞ Q] [IsManifold J ∞ Z] in
/-- **A basic form is a pull-back.** If `α` vanishes when one of its arguments is vertical and
any two points of a fibre are exchanged by a map over `Q` that preserves `α` at the first, then
`α` is the pull-back of a form on `Q`. -/
theorem exists_pullback_eq_of_basic (hπ : MDifferentiable J I π) (hsurj : Surjective π)
    (hd : ∀ z, Surjective (mfderiv J I π z))
    {α : (z : Z) → TangentSpace J z [⋀^Fin k]→L[ℝ] U}
    (hor : ∀ z (v : Fin k → TangentSpace J z), (∃ i, mfderiv J I π z (v i) = 0) → α z v = 0)
    (hinv : ∀ a b, π a = π b → ∃ g : Z → Z, MDifferentiableAt J J g a ∧ g a = b ∧
      (∀ᶠ z in 𝓝 a, π (g z) = π z) ∧ pullback J J g α a = α a) :
    ∃ η : (q : Q) → TangentSpace I q [⋀^Fin k]→L[ℝ] U, pullback J I π η = α := by
  have hR : ∀ q : Q, ∃ R : E →ₗ[ℝ] F, ∀ w : E,
      mfderiv J I π (surjInv hsurj q) (R w) = w := fun q => by
    obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective
      (show F →ₗ[ℝ] E from (mfderiv J I π (surjInv hsurj q)).toLinearMap)
      (LinearMap.range_eq_top.2 (hd (surjInv hsurj q)))
    exact ⟨R, fun w => congrArg (fun T : E →ₗ[ℝ] E => T w) hR⟩
  choose R hR using hR
  refine ⟨fun q => (α (surjInv hsurj q)).compContinuousLinearMap
    (show E →L[ℝ] F from LinearMap.toContinuousLinearMap (R q)), ?_⟩
  funext a
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨g, hg, hga, hover, hα⟩ := hinv a (surjInv hsurj (π a)) (surjInv_eq hsurj (π a)).symm
  have hcomp : ∀ w : F, mfderiv J I π (surjInv hsurj (π a)) (mfderiv J J g a w) =
      mfderiv J I π a w := fun w => by
    have h1 : mfderiv J I (π ∘ g) a = mfderiv J I π a :=
      Filter.EventuallyEq.mfderiv_eq (f₁ := π ∘ g) hover
    rw [mfderiv_comp a (hπ _) hg] at h1
    have h2 := congrArg (fun T : F →L[ℝ] E => T w) h1
    rw [hga] at h2
    exact h2
  have key : ∀ b, g a = b → ∀ w : Fin k → F,
      (show F [⋀^Fin k]→L[ℝ] U from α (g a)) w = (show F [⋀^Fin k]→L[ℝ] U from α b) w := by
    rintro b rfl w; rfl
  rw [pullback_apply]
  show (show F [⋀^Fin k]→L[ℝ] U from α (surjInv hsurj (π a)))
    (fun i => R (π a) (mfderiv J I π a (v i))) = α a v
  rw [← hα, pullback_apply]
  refine Eq.trans ?_ (key _ hga _).symm
  exact apply_eq_of_horizontal (show F [⋀^Fin k]→L[ℝ] U from α (surjInv hsurj (π a)))
    (show F →ₗ[ℝ] E from (mfderiv J I π (surjInv hsurj (π a))).toLinearMap)
    (hor (surjInv hsurj (π a))) fun i => (hR _ _).trans (hcomp (v i)).symm

/-- A form whose pull-back is smooth is smooth near every point with a smooth local section,
whatever the dimensions are. -/
theorem isSmoothForm_of_pullback_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace K Z] [IsManifold J ∞ Z] {π : Z → Q}
    (hπ : ∀ z, MDifferentiableAt J I π z)
    (hsec : ∀ q : Q, ∃ g : Q → Z, (∀ᶠ y in 𝓝 q, ContMDiffAt I J ∞ g y) ∧
      ∀ᶠ y in 𝓝 q, π (g y) = y)
    {η : (q : Q) → TangentSpace I q [⋀^Fin k]→L[ℝ] U}
    (h : IsSmoothForm J (pullback J I π η)) : IsSmoothForm I η := by
  refine isSmoothForm_of_forall_contDiffWithinAt fun q => ?_
  obtain ⟨g, hgs, hgr⟩ := hsec q
  have key : ∀ y₁ y₂ : Q, y₁ = y₂ → ∀ w : Fin k → E,
      (show E [⋀^Fin k]→L[ℝ] U from η y₁) w = (show E [⋀^Fin k]→L[ℝ] U from η y₂) w := by
    rintro y₁ _ rfl w; rfl
  have hev : ∀ᶠ y in 𝓝 q, η y = pullback I J g (pullback J I π η) y := by
    filter_upwards [hgr, hgs, hgr.eventually_nhds] with y hy hys hy'
    have h3 : mfderiv I I (π ∘ g) y = (mfderiv J I π (g y)).comp (mfderiv I J g y) :=
      mfderiv_comp y (hπ _) (hys.mdifferentiableAt (by simp))
    have h5 : (show E →L[ℝ] E from mfderiv I I (π ∘ g) y) = ContinuousLinearMap.id ℝ E := by
      have := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := I) (f₁ := π ∘ g) (f := id) hy'
      rw [mfderiv_id] at this
      exact this
    have h2 : ∀ w : E, mfderiv J I π (g y) (mfderiv I J g y w) = w := fun w =>
      (congrArg (fun T : E →L[ℝ] E => T w) (h3.symm.trans h5) :)
    ext w
    refine (key y (π (g y)) hy.symm w).trans ?_
    refine congrArg (fun u : Fin k → E => (show E [⋀^Fin k]→L[ℝ] U from η (π (g y))) u)
      (funext fun i => ?_)
    exact (h2 (w i)).symm
  have heq : formInChartB I q η =ᶠ[𝓝[range I] (extChartAt I q q)]
      formInChartB I q (pullback I J g (pullback J I π η)) := by
    have hsymm : Tendsto (extChartAt I q).symm (𝓝[range I] (extChartAt I q q))
        (𝓝 q) := by
      have := (continuousAt_extChartAt_symm (I := I) q).tendsto
      rw [extChartAt_to_inv] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hsymm.eventually hev] with z hz
    show (η ((extChartAt I q).symm z)).compContinuousLinearMap _ =
      (pullback I J g (pullback J I π η) ((extChartAt I q).symm z)).compContinuousLinearMap _
    rw [hz]
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin (mem_range_self _))
  refine contDiffWithinAt_formInChart_pullback hgs ?_
  exact h.contDiffWithinAt (g q)

/-- A form whose pull-back along a surjective submersion is smooth is smooth. -/
theorem isSmoothForm_of_pullback_submersion (hπ : ContMDiff J I ∞ π) (hsurj : Surjective π)
    (hd : ∀ z, Surjective (mfderiv J I π z))
    {η : (q : Q) → TangentSpace I q [⋀^Fin k]→L[ℝ] U}
    (h : IsSmoothForm J (pullback J I π η)) : IsSmoothForm I η :=
  isSmoothForm_of_pullback_section (fun z => (hπ z).mdifferentiableAt (by simp)) (fun q => by
    obtain ⟨x, rfl⟩ := hsurj q
    obtain ⟨g, -, hgs, hgr⟩ := exists_contMDiffAt_section_of_surjective_mfderiv hπ (hd x)
    exact ⟨g, hgs, hgr⟩) h

/-- A form whose pull-back along a surjective submersion is smooth and closed is closed. -/
theorem extDeriv_eq_zero_of_pullback (hπ : ContMDiff J I ∞ π) (hsurj : Surjective π)
    (hd : ∀ z, Surjective (mfderiv J I π z))
    {η : (q : Q) → TangentSpace I q [⋀^Fin k]→L[ℝ] U}
    (h : IsSmoothForm J (pullback J I π η)) (h0 : extDeriv J (pullback J I π η) = 0) :
    extDeriv I η = 0 := by
  refine eq_zero_of_pullback_eq_zero (I := J) hsurj hd ?_
  rw [← extDeriv_pullback (isSmoothForm_of_pullback_submersion hπ hsurj hd h) hπ, h0]

omit [FiniteDimensional ℝ E] in
/-- A smooth, closed, non-degenerate two-form is a symplectic form. -/
theorem exists_symplecticForm {η : (q : Q) → TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ}
    (hs : IsSmoothForm I η) (hc : extDeriv I η = 0)
    (hn : ∀ q (v : TangentSpace I q), (∀ w, η q ![v, w] = 0) → v = 0) :
    ∃ τ : SymplecticForm I Q, τ.toFun = η := by
  have hev : ∀ q : Q, localTwoForm I Q η q =ᶠ[𝓝[range I] (extChartAt I q q)]
      formInChartB I q η := fun q => by
    filter_upwards [extChartAt_target_mem_nhdsWithin q] with z hz
    have hzs := (extChartAt I q).map_target hz
    rw [extChartAt_source] at hzs
    have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hzs
    rw [(extChartAt I q).right_inv hz] at h
    show (η _).compContinuousLinearMap _ = (η _).compContinuousLinearMap _
    rw [h]
  exact ⟨⟨η, fun q => (hs.contDiffWithinAt q).congr_of_eventuallyEq (hev q)
      ((hev q).self_of_nhdsWithin (mem_range_self _)),
    fun q => by
      rw [(hev q).extDerivWithin_eq_of_mem (mem_range_self _)]
      exact congrFun hc q,
    hn⟩, rfl⟩

end Manifold
