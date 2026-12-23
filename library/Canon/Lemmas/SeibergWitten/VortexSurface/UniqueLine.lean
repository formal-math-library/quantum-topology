/-
Flow lines along a rigid current are unique.
-/
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.SeibergWitten.VortexEnd.UniqueStart
import Canon.Lemmas.SeibergWitten.VortexSurface.LineSpeed
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingPoint

/-!
# Flow lines along rigid currents

For large perturbations two flow lines of index one near the same approximate trajectory along a
rigid current differ by a gauge transformation and a shift of the time.

## Main result

* `SeibergWitten.VortexSurface.IsFlatPath.exists_isSameLine_of_norm_sub_le`
-/

open EmbeddedContact FarFloer.Taubes Filter MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type} [Finite ι]
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {deg : GeneratorBelow α Γ L → ℤ}
  {p m : GeneratorBelow α Γ L} {d : FarFloer.Taubes.OrientationData α J}
  {E : TangentBundle (𝓡 3) Y → Y} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l₀ : List ℝ}
  {ν : ι → ℝ} {a : (i : ι) → Fin (m.1.1 (T i).orbit) → ℂ → ℂ}
  {a' : (i : ι) → Fin (p.1.1 (T i).orbit) → ℂ → ℂ} {s s' : Y → ℍ[ℝ]} {σ₀ : ℝ → Y → ℍ[ℝ]}

/-- **Flow lines along a rigid current** near the same approximate trajectory are the same. -/
theorem IsFlatPath.exists_isSameLine_of_norm_sub_le [MeasurableSpace Y] [BorelSpace Y]
    (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
    (hP : IsFlatPath P o α α' v L₁ T) (hx : IsVortexFamily P α' v c T g x deg)
    (C : RigidCurrent d α' (leftMul (P.isLocalFrameOn 0) v) E T B η l₀ p.1.1 m.1.1)
    (hC : ∃ z ∈ C.graphCurve.interior, ∀ a, curveDeriv C.graphCurve z a ≠ (1, 0))
    (hσ : IsCurrentSection (P.isLocalFrameOn 0) (P.datum 0).field v T
      (fun i => C.rest (T i).orbit) (fun i => m.1.1 (T i).orbit) (fun i => p.1.1 (T i).orbit) ν
      C.graphCurve.image a a' s s' σ₀) {N : ℝ} (hN : 1 ≤ N) (K : ℝ) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) : ∃ S₁ l₁ ε₁ τ₁ r₁ : ℝ, 0 < ε₁ ∧ 0 < τ₁ ∧ 0 < r₁ ∧
      ∀ {S l r δ ε : ℝ} {σ P' B' : ℝ → Y → ℍ[ℝ]} {w w' : Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
        {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, S₁ ≤ S → l₁ ≤ l → r ≤ r₁ → ε ≤ ε₁ →
      let he := P.isLocalFrameOn 0
      let u := (P.datum 0).field
      let k (i : ι) := C.rest (T i).orbit
      let q (i : ι) := m.1.1 (T i).orbit
      let q' (i : ι) := p.1.1 (T i).orbit
      IsNormalTube he u v T k q q' ν a a' S l r δ σ P' B' foot R →
      IsPositiveMultiple (simpleRegion T k q q' (S + 2 * l) r (1 / 2)) ε σ₀ σ →
      HasEnd (P.frame 0) w (fun s => σ (-s)) → HasEnd (P.frame 0) w' σ →
      IsSolvable he u (fun _ => v) σ P' B' δ foot
        (curveRegion σ δ foot (simpleRegion T k q q' (S + l) r (1 / 2)))
        (curveRegion σ δ foot (simpleRegion T k q q' (S + 2 * l - 1) r (1 / 2))) K (1 / 4) →
      ∀ (M τ : ℝ) (A φ : ℝ → ℝ → Y → ℍ[ℝ]) (n : ℝ → ℝ → Y → Fin 3 → ℝ)
        (z : ℝ → ℝ → MonopoleFloer.Field Y), 0 < τ → τ ≤ τ₁ →
      (∀ᶠ ρ in atTop, IsStart he u v T k q q' ν (1 / 2) ρ S (2 * l) r (ρ ^ (τ - 1)) ε M f σ P' B'
          a a' (A ρ) (φ ρ) ∧ IsApproximateLine he u (fun _ => v) (n ρ) τ ρ (fun _ y => ρ ^ 2 • v y)
        (A ρ) (φ ρ)) →
      (∀ᶠ r in atTop, IsLineBetween P r (x r m) (x r p) 1 (z r)) →
      (∀ᶠ ρ in atTop, ∃ V, IsNearbyLine he u (fun _ => v) (n ρ) (N * τ) ρ (fun _ _ => 1)
        (fun _ y => ρ ^ 2 • v y) (A ρ) (φ ρ) V (z (ρ ^ 2))) →
      ∃ ε' > 0, ∀ᶠ r in atTop, ∀ y : ℝ → MonopoleFloer.Field Y,
        IsLineBetween P r (x r m) (x r p) 1 y → (∃ (s : ℝ) (γ : ℝ × Y → ℂ),
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ ∧ ∀ t q, ‖γ (t, q)‖ = 1 ∧
            ‖deriv (fun s => γ (s, q)) t‖ ≤ ε' * √r ∧
            let x := gaugeField he u (fun q => γ (t, q)) (y (t + s))
            ‖x.1 q - (z r t).1 q‖ ≤ ε' * √r ∧ ‖x.2 q - (z r t).2 q‖ ≤ ε' * √r) →
          IsSameLine P r y (z r) := by
  borelize Y
  obtain ⟨z₀, hz₀, hz₁⟩ := hC
  obtain ⟨M₁, -, hb⟩ := hP.exists_norm_deriv_le hα hn hx
  obtain ⟨M₂, hd⟩ := hP.exists_functional_lt hα hn hx
  obtain ⟨e, he, n₀, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.toIsReebPath.exists_eq
  let P : DataPath Y := ⟨fun _ => e, fun _ => he, h₁, n₀, h₂, h₃, fun t y => t • v y, h₄, h₅⟩
  let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, n₀ y k • e k y
  have hR : IsReebFrame o he α' v := hP.isReebFrame
  have hper (r : ℝ) : perturbation v 0 r = (P.datum r).perturbation := by
    funext x
    exact Prod.ext (funext fun y => funext fun k => sub_zero _) rfl
  have h0 := deriv_ne_zero_of_isSectionAt hR.dotProduct_self hσ.isSectionAt hz₀
    C.isTamedCurve.2.2.2.2.1 (C.injective_curveDeriv z₀ hz₀) hz₁
  obtain ⟨S₁, l₁, ε₁, τ₁, r₁, hε₁, hτ₁, hr₁, h1⟩ := hσ.exists_forall_eq_gaugeField (D := P.datum 0)
    hR.contMDiff hR.dotProduct_self hP.isAdapted hP.isFlatBelow.disjoint hf ⟨z₀, hz₀, rfl⟩ h0 hN K
  refine ⟨S₁, l₁, ε₁, τ₁, r₁, hε₁, hτ₁, hr₁, ?_⟩
  intro S l r δ ε σ P' B' w w' foot R hS hl hr hε _ _ _ _ _ hNT hσ' hw hw' hsol M τ A φ n z hτ hτ'
    hA hz hV
  obtain ⟨ε', hε', h1⟩ := h1 hS hl hr hε hNT hσ' hw hw' hsol M (max M₁ M₂)
  obtain ⟨ρ₀, h1⟩ := h1 τ hτ hτ'
  refine ⟨ε', hε', ?_⟩
  have hs := Real.tendsto_sqrt_atTop
  filter_upwards [hs.eventually hA, hs.eventually hV, hz, hb, hd, hs.eventually_ge_atTop ρ₀,
    eventually_gt_atTop 0, hx.eventually_isMonopole m, hx.eventually_isMonopole p]
    with r hA hV hz hb hd hρ hr0 hm hp y hy hγ
  have h2 := h1 √r
  simp only [Real.sq_sqrt hr0.le] at hA hV h2
  obtain ⟨V, hV⟩ := hV
  obtain ⟨t₀, γ, hγ, hγ1⟩ := hγ
  have hyb := hb m p 1 zero_le_one y hy
  have hzb := hb m p 1 zero_le_one (z r) hz
  obtain ⟨g₀, hg₀, hz, hflow⟩ := hz
  obtain ⟨g₁, hg₁, hy, -⟩ := hy
  have h3 := hd m p g₀ hg₀ (hflow ▸ zero_le_one)
  have h4 := SliceDatum.IsNondegenerate.gaugeField (D := P.datum r) ⟨hp.1, hp.2.1⟩ hg₀
  have h5 := h2 (n √r) (A √r) (φ √r) V (x r m) _ (z r) (fun t => y (t + t₀)) γ _ (h₅ r) hρ
    (hper r).symm hA.1 hA.2 hV (by
      rintro c (rfl | rfl)
      exacts [⟨hm.1, hm.2.1⟩, h4]) hz hflow (h3.le.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) hr0.le) _))
    (IsFlowOn.shift (I := univ) ⟨hy.smooth, fun t _ => hy.flow t⟩ t₀) (by
      have h6 {w : ℝ → MonopoleFloer.Field Y} (hw : ∀ t q, ‖(w t).2 q‖ ≤ M₁ * √r ∧
          ‖deriv (fun s => (w s).1 q) t‖ ≤ M₁ * r ∧ ‖deriv (fun s => (w s).2 q) t‖ ≤ M₁ * r)
          (t : ℝ) (q : Y) : ‖(w t).2 q‖ ≤ max M₁ M₂ * √r ∧
            ‖deriv (fun s => (w s).1 q) t‖ ≤ max M₁ M₂ * r ∧
            ‖deriv (fun s => (w s).2 q) t‖ ≤ max M₁ M₂ * r := by
        have h7 := le_max_left M₁ M₂
        exact ⟨(hw t q).1.trans (by gcongr), (hw t q).2.1.trans (by gcongr),
          (hw t q).2.2.trans (by gcongr)⟩
      rintro c (rfl | rfl)
      · exact h6 hzb
      · refine h6 fun t q => ⟨(hyb (t + t₀) q).1, ?_, ?_⟩
        · exact (congrArg norm (deriv_comp_add_const (f := fun s => (y s).1 q) t₀ t)).trans_le
            (hyb (t + t₀) q).2.1
        · exact (congrArg norm (deriv_comp_add_const (f := fun s => (y s).2 q) t₀ t)).trans_le
            (hyb (t + t₀) q).2.2) hγ hγ1
  obtain ⟨g, hg, s, h5⟩ := h5
  exact ⟨g, hg, s - t₀, fun t => (congrArg y (sub_add_cancel t t₀).symm).trans ((h5 (t - t₀)).trans
    (congrArg (fun t => gaugeField he u g (z r t)) (by ring)))⟩

end SeibergWitten.VortexSurface
