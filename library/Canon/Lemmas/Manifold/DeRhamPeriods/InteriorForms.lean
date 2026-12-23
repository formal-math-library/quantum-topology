/-
Classes relative to the boundary and closed forms which vanish near the boundary.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Comparison
import Canon.Lemmas.Manifold.LocalCohomology.NormalRepresentative

/-!
# Closed forms which vanish near the boundary

On a compact manifold `M` with boundary every class of `H^q(M, ∂M; ℝ)` has the periods of a closed
form which vanishes near the boundary, and such a form has the class zero exactly when it is the
differential of a form which vanishes near the boundary.

## Main definitions

* `Manifold.DeRhamPeriods.interiorCocycles n M q`: the closed forms which vanish near the boundary.
* `Manifold.DeRhamPeriods.interiorClass n M q`: their classes.

## Main results

* `Manifold.DeRhamPeriods.surjective_interiorClass`: every class is one of them.
* `Manifold.DeRhamPeriods.interiorClass_eq_zero_iff`: the forms with the class zero.
* `Manifold.DeRhamPeriods.sub_extDeriv_mem_interiorCocycles`: a closed form which is exact near the
  boundary.
-/

open Set Filter AlgebraicTopology
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

variable (n : ℕ) [NeZero n] (M : Type u) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] (q : ℕ)

/-- The smooth closed forms which vanish near the boundary. -/
def interiorCocycles : Submodule ℝ ((x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {η | (IsSmoothForm (𝓡∂ n) η ∧ Manifold.extDeriv (𝓡∂ n) η = 0) ∧
    ∀ᶠ x in 𝓝ˢ ((𝓡∂ n).boundary M), η x = 0}
  zero_mem' := ⟨⟨isSmoothForm_zero, funext fun x => extDeriv_zero_apply x⟩,
    Eventually.of_forall fun _ => rfl⟩
  add_mem' {a b} ha hb := by
    refine ⟨⟨ha.1.1.add hb.1.1, ?_⟩, ?_⟩
    · rw [extDeriv_add ha.1.1 hb.1.1, ha.1.2, hb.1.2, add_zero]
    · filter_upwards [ha.2, hb.2] with x h h'
      exact (congrArg₂ (· + ·) h h').trans (add_zero _)
  smul_mem' c a ha := by
    refine ⟨⟨ha.1.1.const_smul c, ?_⟩, ?_⟩
    · rw [extDeriv_smul, ha.1.2, smul_zero]
    · filter_upwards [ha.2] with x h
      exact (congrArg (c • ·) h).trans (smul_zero _)

/-- A form which vanishes near the boundary vanishes on the vectors tangent to it. -/
theorem interiorCocycles_le :
    interiorCocycles n M q ≤ cocyclesOn (tangentialZero ((𝓡∂ n).boundary M)) univ q :=
  fun _ h => ⟨fun x _ => ⟨h.1.1.contDiffWithinAt x, fun hx v _ => by
    rw [(eventually_nhdsSet_iff_forall.1 h.2 x hx).self_of_nhds]
    rfl⟩, fun x _ => congrFun h.1.2 x⟩

variable [T2Space M] [CompactSpace M]

/-- The manifold is determined by periods relative to its boundary. -/
theorem isPeriodDetermined_boundary : IsPeriodDetermined (I := 𝓡∂ n)
    (tangentialZero ((𝓡∂ n).boundary M)) ((𝓡∂ n).boundary M) (univ : Set M) :=
  isPeriodDetermined_univ (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)) subset_rfl
    fun _ _ => Eventually.of_forall fun _ h => h

/-- The class, relative to the boundary, of a closed form which vanishes near the boundary. -/
def interiorClass :
    interiorCocycles n M q →ₗ[ℝ] relativeCohomology ℝ M ℝ ((𝓡∂ n).boundary M) q :=
  (isPeriodDetermined_boundary n M).periodClass (integralVanishesOn_tangentialZero subset_rfl) q ∘ₗ
    Submodule.inclusion (interiorCocycles_le n M q)

variable {n M q}

/-- The class has the periods of the form. -/
theorem hasPeriods_interiorClass (η : interiorCocycles n M q) :
    HasPeriods ((𝓡∂ n).boundary M) (η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ)
      (interiorClass n M q η) :=
  (isPeriodDetermined_boundary n M).hasPeriods_periodClass
    (integralVanishesOn_tangentialZero subset_rfl) _

/-- The closed forms without class are those which are exact relative to the boundary. -/
theorem interiorClass_eq_zero_iff_mem {η : interiorCocycles n M q} : interiorClass n M q η = 0 ↔
    (η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ) ∈
      coboundariesOn (tangentialZero ((𝓡∂ n).boundary M)) univ q :=
  SetLike.ext_iff.1 ((isPeriodDetermined_boundary n M).ker_periodClass
    (integralVanishesOn_tangentialZero subset_rfl)) _

omit [T2Space M] [CompactSpace M] in
/-- A closed form which agrees near the boundary with the differential of a form, minus this
differential. -/
theorem sub_extDeriv_mem_interiorCocycles
    {θ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin (q + 1)]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡∂ n) θ)
    (hd : Manifold.extDeriv (𝓡∂ n) θ = 0)
    {β : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡∂ n) β)
    (h : ∀ᶠ x in 𝓝ˢ ((𝓡∂ n).boundary M), θ x = Manifold.extDeriv (𝓡∂ n) β x) :
    θ - Manifold.extDeriv (𝓡∂ n) β ∈ interiorCocycles n M (q + 1) := by
  refine ⟨⟨hθ.sub hβ.extDeriv, ?_⟩, h.mono fun x hx => sub_eq_zero.2 hx⟩
  have e := extDeriv_add (hθ.sub hβ.extDeriv) hβ.extDeriv
  rwa [sub_add_cancel, hd, extDeriv_extDeriv hβ, add_zero, eq_comm] at e

/-- A closed form which vanishes on the vectors tangent to the boundary differs from one which
vanishes near the boundary by the differential of such a form. -/
theorem exists_sub_mem_coboundariesOn {θ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : θ ∈ cocyclesOn (I := 𝓡∂ n) (tangentialZero ((𝓡∂ n).boundary M)) univ q) :
    ∃ b ∈ interiorCocycles n M q,
      θ - b ∈ coboundariesOn (I := 𝓡∂ n) (tangentialZero ((𝓡∂ n).boundary M)) univ q := by
  have hc : IsClosed ((𝓡∂ n).boundary M) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  have ho : ∀ x ∈ (𝓡∂ n).boundary M, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M →
    y ∈ (𝓡∂ n).boundary M := fun _ _ => Eventually.of_forall fun _ h => h
  have hs : IsSmoothForm (𝓡∂ n) θ :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ.1 x trivial).1
  have hd : Manifold.extDeriv (𝓡∂ n) θ = 0 := funext fun x => hθ.2 x trivial
  cases q with
  | zero =>
    refine ⟨θ, ⟨⟨hs, hd⟩, eventually_nhdsSet_iff_forall.2
      (eventually_eq_zero_of_closed_zero hc subset_rfl ho hθ)⟩, ?_⟩
    rw [sub_self]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨ν, hν, hν0, hνθ⟩ := exists_extDeriv_eventually_eq hc subset_rfl ho hθ
    exact ⟨_, sub_extDeriv_mem_interiorCocycles hs hd hν (eventually_nhdsSet_iff_forall.2
      fun x hx => (hνθ x hx).mono fun _ h => h.symm), ν, fun x _ => ⟨hν.contDiffWithinAt x, hν0 x⟩,
        fun x _ => (sub_sub_cancel (θ x) (Manifold.extDeriv (𝓡∂ n) ν x)).symm⟩

/-- **Every class relative to the boundary** is that of a closed form which vanishes near the
boundary. -/
theorem surjective_interiorClass : Function.Surjective (interiorClass n M q) := fun ξ => by
  obtain ⟨θ, rfl⟩ := (isPeriodDetermined_boundary n M).surjective_periodClass
    (integralVanishesOn_tangentialZero subset_rfl) ξ
  obtain ⟨b, hb, h⟩ := exists_sub_mem_coboundariesOn θ.2
  exact ⟨⟨b, hb⟩, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (LinearMap.mem_ker.1
    ((SetLike.ext_iff.1 ((isPeriodDetermined_boundary n M).ker_periodClass _) _).2 h)))).symm⟩

/-- **A closed form which vanishes near the boundary has the class zero** exactly when it is the
differential of a form which vanishes near the boundary. -/
theorem interiorClass_eq_zero_iff {η : interiorCocycles n M (q + 1)} :
    interiorClass n M (q + 1) η = 0 ↔
      ∃ γ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm (𝓡∂ n) γ ∧
        (∀ᶠ x in 𝓝ˢ ((𝓡∂ n).boundary M), γ x = 0) ∧ Manifold.extDeriv (𝓡∂ n) γ = η := by
  rw [interiorClass_eq_zero_iff_mem]
  constructor
  · rintro ⟨α, hα, hαη⟩
    have hc : IsClosed ((𝓡∂ n).boundary M) :=
      ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
    have hs : IsSmoothForm (𝓡∂ n) α :=
      isSmoothForm_of_forall_contDiffWithinAt fun x => (hα x trivial).1
    obtain ⟨V, hV, hBV, hVU, hle⟩ := isAcyclicNear_tangentialZero hc subset_rfl
      (fun _ _ => Eventually.of_forall fun _ h => h) q _
        (isOpen_setOfPred_eventually_nhds (p := fun x => (η : (x : M) →
          TangentSpace (𝓡∂ n) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) x = 0))
        (eventually_nhdsSet_iff_forall.1 η.2.2)
    have h := hle (x := α) ⟨smoothFormsOn_anti (subset_univ _) q hα, fun x hx =>
      (hαη x trivial).trans hx.self_of_nhds⟩
    cases q with
    | zero => exact ⟨α, hs, eventually_nhdsSet_iff_forall.2 fun x hx =>
        eventually_of_mem (hV.mem_nhds (hBV hx)) h, funext fun x => hαη x trivial⟩
    | succ q =>
      obtain ⟨ν, hν, -, hνα⟩ := exists_extDeriv_eventually_eq_of_mem hc hV hBV h
      refine ⟨α - Manifold.extDeriv (𝓡∂ n) ν, hs.sub hν.extDeriv, eventually_nhdsSet_iff_forall.2
        fun x hx => (hνα x hx).mono fun _ h => sub_eq_zero.2 h.symm, ?_⟩
      have e := extDeriv_add (hs.sub hν.extDeriv) hν.extDeriv
      rw [sub_add_cancel, extDeriv_extDeriv hν, add_zero] at e
      exact e.symm.trans (funext fun x => hαη x trivial)
  · rintro ⟨γ, hγ, h0, hγη⟩
    refine ⟨γ, fun x _ => ⟨hγ.contDiffWithinAt x, fun hx v _ => ?_⟩, fun x _ => congrFun hγη x⟩
    rw [(eventually_nhdsSet_iff_forall.1 h0 x hx).self_of_nhds]
    rfl

end Manifold.DeRhamPeriods
