/-
Poincaré duality on compact manifolds without boundary.
-/
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.LocalCohomology.BumpForm
import Canon.Lemmas.Manifold.LocalCohomology.ClosedBox
import Canon.Lemmas.Manifold.LocalCohomology.Duality

/-!
# Poincaré duality in de Rham cohomology

Every compact subset of a compact oriented manifold without boundary is duality determined for
forms without condition; for the whole manifold this is Poincaré duality, by
`Manifold.LocalCohomology.mem_coboundariesOn_of_pairing_eq_zero` and
`Manifold.LocalCohomology.exists_pairing_eq`.

## Main results

* `Manifold.LocalCohomology.isStokesPair_unrestricted`
* `Manifold.LocalCohomology.isDualityDetermined_of_isCompact`
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

/-- On a closed manifold the forms without condition form a Stokes pair. -/
theorem isStokesPair_unrestricted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (o : Orientation I M) :
    IsStokesPair (unrestricted (I := I) (M := M)) unrestricted o :=
  fun _ _ hpq _ hα _ hβ => integral_extDeriv_eq_zero o hpq (WedgeAlgebra.isSmoothForm_wedgeForms
    (isSmoothForm_of_forall_contDiffWithinAt fun x => (hα x (mem_univ x)).1)
    (isSmoothForm_of_forall_contDiffWithinAt fun x => (hβ x (mem_univ x)).1))

/-- Near a point where a map agrees with the identity its pull-back does not change a form. -/
theorem pullback_apply_of_eventuallyEq_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {q : ℕ} {f : M → M} {x : M} (h : ∀ᶠ y in 𝓝 x, f y = y)
    (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) : pullback I I f η x = η x := by
  have he : f =ᶠ[𝓝 x] id := h
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply]
  have hd : mfderiv I I f x = ContinuousLinearMap.id ℝ E := he.mfderiv_eq.trans mfderiv_id
  rw [hd, h.self_of_nhds]
  rfl

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {o : Orientation (𝓡 n) M}

/-- Near any point there is a closed form of top degree with compact support and non-zero
integral. -/
theorem exists_compactCocycle_integral_ne_zero_closed {V : Set M} (hV : IsOpen V) {x : M}
    (hx : x ∈ V) : ∃ θ ∈ compactCocyclesIn (I := 𝓡 n) unrestricted V n,
      integral (𝓡 n) o θ ≠ 0 := by
  obtain ⟨θ, K, hθ, hK, hKV, -, h0, hne⟩ := exists_integral_ne_zero o
    finrank_euclideanSpace_fin.symm hV hx (by
      rw [(isOpen_extChartAt_target x).interior_eq]
      exact mem_extChartAt_target x)
  have hs := IsSmoothForm.mem_smoothFormsOn_unrestricted hθ univ
  refine ⟨θ, ⟨⟨hs, K, hK, hKV, h0⟩, hs, fun y _ => eq_zero_of_finrank_lt ?_ _⟩, hne⟩
  rw [finrank_euclideanSpace_fin]
  omega

open Classical in
/-- The preimage of a closed box of a chart is duality determined. -/
theorem isDualityDetermined_closedBox {c : M} {l r : Fin n → ℝ}
    (hsub : closedBox l r ⊆ (extChartAt (𝓡 n) c).target) :
    IsDualityDetermined o unrestricted unrestricted
      ((extChartAt (𝓡 n) c).symm '' closedBox l r) := by
  rcases (closedBox l r).eq_empty_or_nonempty with he | hne
  · rw [he, image_empty]
    exact isDualityDetermined_empty
  intro p q hpq U hU hCU
  set e := extChartAt (𝓡 n) c
  obtain ⟨a, b, hab, hCO, hBG⟩ := exists_openBox_closedBox_between hne
    ((continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) hU)
    fun z hz => ⟨hsub hz, hCU (mem_image_of_mem _ hz)⟩
  obtain ⟨z₀, hz₀⟩ := hne
  have hOB : openBox a b ⊆ closedBox a b := fun z hz i => ⟨(hz i).1.le, (hz i).2.le⟩
  have hOt : openBox a b ⊆ e.target := fun z hz => (hBG (hOB hz)).1
  obtain ⟨G, V₁, hG, hV₁, hBV₁, hV₁U, hGU, hG0, hG1⟩ := exists_contraction (I := 𝓡 n)
    (isCompact_closedBox a b) (convex_closedBox a b) (hOB (hCO hz₀)) (fun z hz => (hBG hz).1) hU
    (image_subset_iff.2 fun z hz => (hBG hz).2)
  set V := e.source ∩ e ⁻¹' openBox a b
  have hV : IsOpen V := (continuousOn_extChartAt c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) (isOpen_openBox a b)
  have hVV₁ : V ⊆ V₁ := fun x hx => hBV₁ ⟨e x, hOB hx.2, e.left_inv hx.1⟩
  have hVU : V ⊆ U := hVV₁.trans hV₁U
  have hCV : e.symm '' closedBox l r ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨e.map_target (hsub hz), ?_⟩
    rw [mem_preimage, e.right_inv (hsub hz)]
    exact hCO hz
  set x₀ := e.symm z₀
  have hx₀ : x₀ ∈ V := hCV (mem_image_of_mem _ hz₀)
  obtain ⟨θ₀, hθ₀, hθ₀i⟩ := exists_compactCocycle_integral_ne_zero_closed (o := o) hV hx₀
  have hdim : p + q = n := hpq.trans finrank_euclideanSpace_fin
  refine ⟨V, hV, hCV, hVU, fun η hη h0 => ?_, fun lam hlam => ?_⟩
  · -- injectivity
    have hex := pullback_sub_mem_exactForms hη hG hGU
    have h0' : ∀ x ∈ V, pullback (𝓡 n) (𝓡 n) (fun y => G (y, 0)) η x = η x := fun x hx =>
      pullback_apply_of_eventuallyEq_id
        (eventually_of_mem (hV₁.mem_nhds (hVV₁ hx)) fun y hy => hG0 y hy) η
    simp only [hG1] at hex
    cases p with
    | succ p' =>
      rw [pullback_const_eq_zero, sub_zero] at hex
      obtain ⟨α, hα, hαd⟩ := mem_coboundariesOn_of_mem_exactForms hex V
      exact ⟨α, hα, fun x hx => (hαd x hx).trans (h0' x hx)⟩
    | zero =>
      obtain rfl : q = n := by omega
      have hconst : ∀ x ∈ V, η x ![] = η x₀ ![] := fun x hx => by
        have h1 := congrFun (sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 hex)) x
        rw [h0' x hx] at h1
        rw [h1, pullback_apply]
        exact congrArg (η x₀) (Subsingleton.elim _ _)
      obtain ⟨K, hK, hKV, hK0⟩ := hθ₀.1.2
      have h := h0 θ₀ (compactCocyclesIn_mono hVU _ hθ₀)
      rw [pairing_degree_zero (o := o) hpq (t := η x₀ ![]) fun x => by
        by_cases hx : x ∈ K
        · exact Or.inl (hconst x (hKV hx))
        · exact Or.inr (hK0 x hx)] at h
      intro x hx
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [show v = ![] from Subsingleton.elim _ _, hconst x hx,
        (mul_eq_zero.1 h).resolve_right hθ₀i]
      rfl
  · -- surjectivity
    by_cases hq : q = n
    swap
    · refine ⟨0, Submodule.zero_mem _, fun θ hθ => ?_⟩
      obtain ⟨⟨-, K, hK, hKV, hK0⟩, hθc⟩ := hθ
      obtain ⟨Ω, hΩ, hall⟩ := exists_smul_sub_mem_of_openBox hab hOt hK hKV q
      obtain ⟨t, ht⟩ := hall θ hθc hK0
      rw [hΩ hq, smul_zero, sub_zero] at ht
      rw [hlam θ (compactCoboundariesIn_mono hVU _ ht)]
      exact pairing_coboundary_eq_zero (isStokesPair_unrestricted o) hpq hV
        (Submodule.zero_mem (cocyclesOn unrestricted V p)) ht
    obtain rfl : q = n := hq
    obtain rfl : p = 0 := by omega
    set one : (x : M) → TangentSpace (𝓡 q) x [⋀^Fin 0]→L[ℝ] ℝ := fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 q) x) (Fin 0) 1
    have hread : ∀ x : M, formInChartB (𝓡 q) x one = fun _ =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin q)) (Fin 0) 1 :=
      fun x => funext fun z => ContinuousAlternatingMap.ext fun v => rfl
    have hone : one ∈ cocyclesOn (unrestricted (I := 𝓡 q) (M := M)) V 0 := by
      refine ⟨fun x _ => ⟨by rw [hread x]; exact contDiffWithinAt_const, trivial⟩, fun x _ => ?_⟩
      show extDerivWithin (formInChartB (𝓡 q) x one) _ _ = 0
      rw [hread x, extDerivWithin, fderivWithin_fun_const]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ)
    have hval : ∀ θ : (x : M) → TangentSpace (𝓡 q) x [⋀^Fin q]→L[ℝ] ℝ,
        ∀ t : ℝ, pairing o (t • one) θ = t * integral (𝓡 q) o θ := fun θ t =>
      pairing_degree_zero hpq fun x => Or.inl (by show t * 1 = t; rw [mul_one])
    set s := lam θ₀ / integral (𝓡 q) o θ₀ with hs
    refine ⟨s • one, Submodule.smul_mem _ _ hone, fun θ hθ => ?_⟩
    obtain ⟨⟨-, K, hK, hKV, hK0⟩, hθc⟩ := hθ
    obtain ⟨⟨-, L, hL, hLV, hL0⟩, hθ₀c⟩ := hθ₀
    obtain ⟨Ω, -, hall⟩ :=
      exists_smul_sub_mem_of_openBox hab hOt (hK.union hL) (union_subset hKV hLV) q
    obtain ⟨t, ht⟩ := hall θ hθc fun x hx => hK0 x fun h => hx (Or.inl h)
    obtain ⟨t₀, ht₀⟩ := hall θ₀ hθ₀c fun x hx => hL0 x fun h => hx (Or.inr h)
    have hzero : ∀ ρ ∈ compactCoboundariesIn (unrestricted (I := 𝓡 q) (M := M)) V q,
        integral (𝓡 q) o ρ = 0 ∧ lam ρ = 0 := fun ρ hρ => by
      refine ⟨?_, hlam ρ (compactCoboundariesIn_mono hVU _ hρ)⟩
      have h := pairing_coboundary_eq_zero (isStokesPair_unrestricted o) hpq hV hone hρ
      rwa [← one_smul ℝ one, hval, one_mul] at h
    have ht₀' : t₀ ≠ 0 := fun h => by
      rw [h, zero_smul, sub_zero] at ht₀
      exact hθ₀i (hzero θ₀ ht₀).1
    have hρ : θ - (t / t₀) • θ₀ ∈
        compactCoboundariesIn (unrestricted (I := 𝓡 q) (M := M)) V q := by
      have h := Submodule.sub_mem _ ht (Submodule.smul_mem _ (t / t₀) ht₀)
      rwa [smul_sub, smul_smul, div_mul_cancel₀ t ht₀', sub_sub_sub_cancel_right] at h
    have hθint : integral (𝓡 q) o θ = t / t₀ * integral (𝓡 q) o θ₀ := by
      have h := (hzero _ hρ).1
      rw [← one_mul (integral (𝓡 q) o (θ - _)), ← hval, sub_eq_add_neg, ← neg_smul,
        pairing_add_right o hpq hV (Submodule.smul_mem _ _ hone.1)
          ⟨hθc.1, K, hK, hKV, hK0⟩
          (Submodule.smul_mem _ _ (⟨hθ₀c.1, L, hL, hLV, hL0⟩ :
            θ₀ ∈ compactFormsIn (unrestricted (I := 𝓡 q) (M := M)) V q)),
        pairing_smul_right o hpq, hval, hval, one_mul, one_mul, smul_eq_mul] at h
      linarith
    have hθlam : lam θ = t / t₀ * lam θ₀ := by
      have h := (hzero _ hρ).2
      rw [map_sub, map_smul, smul_eq_mul] at h
      linarith
    rw [hval, hθint, hθlam, hs]
    field_simp

/-- **Poincaré duality near compact sets.**  Every compact subset of a compact oriented manifold
without boundary is duality determined. -/
theorem isDualityDetermined_of_isCompact {K : Set M} (hK : IsCompact K) :
    IsDualityDetermined o unrestricted unrestricted K :=
  compact_induction isDualityDetermined_empty
    (fun _ _ h₁ h₂ a b c => IsDualityDetermined.union (isStokesPair_unrestricted o)
      isStableUnderExtDeriv_unrestricted isStableUnderExtDeriv_unrestricted h₁ h₂ a b c)
    (fun _ h => isDualityDetermined_of_forall_exists_between h)
    (fun _ _ _ h => isDualityDetermined_closedBox h) hK

end Manifold.LocalCohomology
