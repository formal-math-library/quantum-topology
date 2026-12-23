/-
Forms on a product are detected by their pairings with products of forms on the factors.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Periods
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.Manifold.Integral.TestFunctions
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Canon.Lemmas.Manifold.WedgeAlgebra.ProductDetection
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Detection of forms on a product

The value of a smooth form on `X × Y` at a point `(x, y)` is zero if the form pairs to zero with the
products `pr₁*u ∧ pr₂*v` for `u` with support near `x` and `v` with support near `y`.  The two
manifolds may have a boundary.  If they are embedded in other manifolds, pull-backs of forms on
these are enough.

## Main results

* `Manifold.LocalCohomology.apply_eq_zero_of_forall_pairing_pullback`
* `Manifold.LocalCohomology.apply_eq_zero_of_forall_pairing_externalWedge`
-/

open Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

section OneFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [CompactSpace X]

/-- Moving the first of three forms behind the second changes the integral by a sign. -/
theorem integral_wedgeForms_left_comm [MeasurableSpace E] [BorelSpace E] (o : Orientation I X)
    {p q r : ℕ} (α : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
    (γ : (x : X) → TangentSpace I x [⋀^Fin r]→L[ℝ] ℝ) :
    integral I o (wedgeForms α (wedgeForms β γ)) =
      (-1) ^ (p * q) * integral I o (wedgeForms β (wedgeForms α γ)) := by
  by_cases h : p + (q + r) = finrank ℝ E
  · rw [← integral_castForm o (Nat.add_assoc p q r).symm, ← wedgeForms_assoc, wedgeForms_comm α β,
      wedgeForms_smul_left, integral_smul_form _ _ _ (by omega), wedgeForms_castForm_left,
      integral_castForm, wedgeForms_assoc, integral_castForm]
  · rw [integral, integral, dif_neg h, dif_neg (by omega), mul_zero]

/-- There is a smooth form with a given value at a given point and support near it. -/
theorem exists_isSmoothForm_apply_eq_of_mem_nhds {x : X} {U : Set X} (hU : U ∈ 𝓝 x) {k : ℕ}
    (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    ∃ κ : (y : X) → TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm I κ ∧ κ x = a ∧
      ∀ y ∉ U, κ y = 0 := by
  have hx : x ∈ interior U ∩ (extChartAt I x).source :=
    ⟨mem_interior_iff_mem_nhds.2 hU, mem_extChartAt_source x⟩
  obtain ⟨κ, hκ, heq, h0⟩ := BoundaryKernel.exists_isSmoothForm_eq_outside (O := {x}ᶜ)
    (η := chartForm (I := I) x fun _ => a)
    (isOpen_interior.inter (isOpen_extChartAt_source x)).isClosed_compl
    isClosed_singleton.isOpen_compl (compl_subset_compl.2 (singleton_subset_iff.2 hx)) fun y hy =>
      contDiffWithinAt_chartForm (notMem_compl_iff.1 hy).2 contDiffWithinAt_const
  refine ⟨κ, hκ, (heq x fun h => h rfl).1.trans (ContinuousAlternatingMap.ext fun u =>
    congrArg a (funext fun i => ?_)), fun y hy => (h0 y).resolve_right fun h => ?_⟩
  · exact tangentCoordChange_self (I := I) (v := u i) (mem_extChartAt_source x)
  · exact hy (interior_subset (notMem_compl_iff.1 h.1).1)

/-- Scalars in front of the outer factors of a triple product. -/
theorem wedgeAt_smul_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p q r : ℕ}
    (s t : ℝ) (a : W [⋀^Fin p]→L[ℝ] ℝ) (b : W [⋀^Fin q]→L[ℝ] ℝ) (c : W [⋀^Fin r]→L[ℝ] ℝ) :
    wedgeAt (s • a) (wedgeAt b (t • c)) = (s * t) • wedgeAt a (wedgeAt b c) := by
  rw [WedgeAlgebra.wedgeAt_smul_left, WedgeAlgebra.wedgeAt_smul_right,
    WedgeAlgebra.wedgeAt_smul_right, smul_smul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X] [CompactSpace X] in
/-- The pull-back of an external product to a product of two other manifolds. -/
theorem pullback_prodMap_externalWedge {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
    [TopologicalSpace X'] [ChartedSpace H' X'] {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
    {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace G' Y'] {f : X' → X}
    (hf : MDifferentiable I' I f) {g : Y' → Y} (hg : MDifferentiable J' J g) {p q : ℕ}
    (θ : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (φ : (y : Y) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ) :
    pullback (I'.prod J') (I.prod J) (Prod.map f g) (externalWedge θ φ) =
      externalWedge (pullback I' I f θ) (pullback J' J g φ) := by
  have hfg : MDifferentiable (I'.prod J') (I.prod J) (Prod.map f g) := hf.prodMap hg
  rw [externalWedge, WedgeAlgebra.pullback_wedgeForms, ← pullback_comp mdifferentiable_fst hfg,
    ← pullback_comp mdifferentiable_snd hfg, externalWedge, ← pullback_comp hf mdifferentiable_fst,
    ← pullback_comp hg mdifferentiable_snd]
  rfl

/-- There is a smooth form with small support on the target of an immersion whose pull-back has a
given value, and there are bump functions with small support along the immersion. -/
private theorem exists_pullback_apply_eq {f : Y → X} (hf : Topology.IsInducing f) {y : Y}
    (hd : Function.Injective (mfderiv J I f y)) {U : Set X} (hU : U ∈ 𝓝 (f y)) {k : ℕ}
    (a : F [⋀^Fin k]→L[ℝ] ℝ) :
    ∃ u : (x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm I u ∧
      pullback J I f u y = a ∧ (∀ x ∉ U, u x = 0) ∧ ∀ W ∈ 𝓝 y, ∃ g : X → ℝ,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, 0 ≤ g x) ∧ g (f y) ≠ 0 ∧ ∀ z ∉ W, g (f z) = 0 := by
  let D : F →L[ℝ] E := mfderiv J I f y
  obtain ⟨l, hl⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hd)
  obtain ⟨u, hu, huy, huU⟩ := exists_isSmoothForm_apply_eq_of_mem_nhds (I := I) hU
    (a.compContinuousLinearMap (LinearMap.toContinuousLinearMap l))
  refine ⟨u, hu, ContinuousAlternatingMap.ext fun v => ?_, huU, fun W hW => ?_⟩
  · rw [pullback_apply, huy]
    exact congrArg a (funext fun i => LinearMap.congr_fun hl (v i))
  · rw [hf.nhds_eq_comap] at hW
    obtain ⟨W', hW', hWW⟩ := hW
    obtain ⟨g, -, hg⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (f y)).mem_iff.1 hW'
    exact ⟨g, g.contMDiff, fun x => g.nonneg, g.eq_one.trans_ne one_ne_zero, fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hWW (hg h))⟩

end OneFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [CompactSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
  [CompactSpace Y] {e : ℕ}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {X₁ : Type*} [TopologicalSpace X₁] [ChartedSpace H₁ X₁] [IsManifold I₁ ∞ X₁] [T2Space X₁]
  [CompactSpace X₁]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {G₁ : Type*} [TopologicalSpace G₁] {J₁ : ModelWithCorners ℝ F₁ G₁}
  {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace G₁ Y₁] [IsManifold J₁ ∞ Y₁] [T2Space Y₁]
  [CompactSpace Y₁]

/-- A pairing with an external product is zero if at each pair of points one of the three forms
is. -/
theorem pairing_externalWedge_eq_zero_of_forall {o : Orientation (I.prod J) (X × Y)} {p q : ℕ}
    {ζ : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin e]→L[ℝ] ℝ}
    {θ : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {φ : (y : Y) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ x y, ζ (x, y) = 0 ∨ θ x = 0 ∨ φ y = 0) : pairing o ζ (externalWedge θ φ) = 0 :=
  BoundaryKernel.integral_eq_zero _ fun z => by
    rcases h z.1 z.2 with h | h | h
    · exact BoundaryKernel.wedgeForms_eq_zero_left h
    · exact BoundaryKernel.wedgeForms_eq_zero_right
        (BoundaryKernel.wedgeForms_eq_zero_left (BoundaryKernel.pullback_eq_zero_apply h))
    · exact BoundaryKernel.wedgeForms_eq_zero_right
        (BoundaryKernel.wedgeForms_eq_zero_right (BoundaryKernel.pullback_eq_zero_apply h))

/-- **The value of a form on a product at a point is detected by the pairings with products** of
forms that come from manifolds in which the factors are embedded, with support near the two
coordinates. -/
theorem apply_eq_zero_of_forall_pairing_pullback (oX : Orientation I X) (oY : Orientation J Y)
    {ζ : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin e]→L[ℝ] ℝ} (hζ : IsSmoothForm (I.prod J) ζ)
    {f : X → X₁} (hf : ContMDiff I I₁ ∞ f) (hf' : Topology.IsInducing f) {g : Y → Y₁}
    (hg : ContMDiff J J₁ ∞ g) (hg' : Topology.IsInducing g) {x : X} {y : Y}
    (hfx : Function.Injective (mfderiv I I₁ f x)) (hgy : Function.Injective (mfderiv J J₁ g y))
    {U : Set X₁} {V : Set Y₁} (hU : U ∈ 𝓝 (f x)) (hV : V ∈ 𝓝 (g y))
    (h : ∀ (p q : ℕ), e + (p + q) = finrank ℝ E + finrank ℝ F →
      ∀ (u : (x : X₁) → TangentSpace I₁ x [⋀^Fin p]→L[ℝ] ℝ)
        (v : (y : Y₁) → TangentSpace J₁ y [⋀^Fin q]→L[ℝ] ℝ), IsSmoothForm I₁ u →
      IsSmoothForm J₁ v → (∀ x ∉ U, u x = 0) → (∀ y ∉ V, v y = 0) →
        pairing (oX.prod oY) ζ (externalWedge (pullback I I₁ f u) (pullback J J₁ g v)) = 0) :
    ζ (x, y) = 0 := by
  refine WedgeAlgebra.eq_zero_of_forall_wedgeAt_fst_snd fun p q hpq a c => ?_
  obtain ⟨u, hu, hux, huU, hφ⟩ := exists_pullback_apply_eq hf' hfx hU a
  obtain ⟨v, hv, hvy, hvV, hψ⟩ := exists_pullback_apply_eq hg' hgy hV c
  set u' := pullback I I₁ f u
  set v' := pullback J J₁ g v
  set T := wedgeForms (pullback (I.prod J) I (Prod.fst : X × Y → X) u')
    (wedgeForms ζ (pullback (I.prod J) J (Prod.snd : X × Y → Y) v'))
  have hT : IsSmoothForm (I.prod J) T :=
    WedgeAlgebra.isSmoothForm_wedgeForms ((hu.pullback hf).pullback contMDiff_fst)
      (WedgeAlgebra.isSmoothForm_wedgeForms hζ ((hv.pullback hg).pullback contMDiff_snd))
  have hT0 : T (x, y) = 0 := by
    refine apply_eq_zero_of_forall_exists_integral_smul_eq_zero (oX.prod oY)
      (hpq.trans finrank_prod.symm) (hT.continuousInCharts _) fun W hW => ?_
    obtain ⟨W₁, hW₁, W₂, hW₂, hWW⟩ := mem_nhds_prod_iff.1 hW
    obtain ⟨φ, hφ, hφ0, hφx, hφW⟩ := hφ W₁ hW₁
    obtain ⟨ψ, hψ, hψ0, hψy, hψW⟩ := hψ W₂ hW₂
    refine ⟨fun z => φ (f z.1) * ψ (g z.2),
      ((hφ.continuous.comp hf.continuous).comp continuous_fst).mul
        ((hψ.continuous.comp hg.continuous).comp continuous_snd),
      fun z => mul_nonneg (hφ0 _) (hψ0 _), mul_ne_zero hφx hψy, fun z hz => ?_, ?_⟩
    · by_cases hz₁ : z.1 ∈ W₁
      · exact mul_eq_zero_of_right _ (hψW _ fun hz₂ => hz (hWW ⟨hz₁, hz₂⟩))
      · exact mul_eq_zero_of_left (hφW _ hz₁) _
    · have h0 := h p q (by omega) (fun x => φ x • u x) (fun y => ψ y • v y)
        (IsSmoothForm.fun_smul hφ hu) (IsSmoothForm.fun_smul hψ hv)
        (fun x hx => by rw [huU x hx, smul_zero]) fun y hy => by rw [hvV y hy, smul_zero]
      rw [pairing, externalWedge, integral_wedgeForms_left_comm] at h0
      refine Eq.trans ?_ ((mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num)))
      exact congrArg (integral _ _) (funext fun z => (wedgeAt_smul_smul (W := E × F) (φ (f z.1))
        (ψ (g z.2)) (pullback (I.prod J) I Prod.fst u' z) (ζ z)
          (pullback (I.prod J) J Prod.snd v' z)).symm)
  refine Eq.trans ?_ hT0
  subst hux hvy
  simp only [T, wedgeForms, pullback, mfderiv_fst, mfderiv_snd]
  rfl

/-- **The value of a form on a product at a point is detected by the pairings with products** of
forms on the factors with support near the two coordinates. -/
theorem apply_eq_zero_of_forall_pairing_externalWedge (oX : Orientation I X) (oY : Orientation J Y)
    {ζ : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin e]→L[ℝ] ℝ} (hζ : IsSmoothForm (I.prod J) ζ)
    {x : X} {y : Y} {U : Set X} {V : Set Y} (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 y)
    (h : ∀ (p q : ℕ), e + (p + q) = finrank ℝ E + finrank ℝ F →
      ∀ (u : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
        (v : (y : Y) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ), IsSmoothForm I u → IsSmoothForm J v →
      (∀ x ∉ U, u x = 0) → (∀ y ∉ V, v y = 0) →
        pairing (oX.prod oY) ζ (externalWedge u v) = 0) : ζ (x, y) = 0 :=
  apply_eq_zero_of_forall_pairing_pullback oX oY hζ (f := id) (g := id) contMDiff_id .id
    contMDiff_id .id (by rw [mfderiv_id]; exact Function.injective_id)
    (by rw [mfderiv_id]; exact Function.injective_id) hU hV
    fun p q hpq u v hu hv huU hvV => by
      rw [pullback_id, pullback_id]
      exact h p q hpq u v hu hv huU hvV

end Manifold.LocalCohomology
