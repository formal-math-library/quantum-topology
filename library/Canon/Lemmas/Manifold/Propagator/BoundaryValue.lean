/-
Boundary values of a solid angle plus a form vanishing on the faces.
-/
import Canon.Lemmas.Manifold.Propagator.DirectionForm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Canon.Lemmas.Manifold3.KKT.Transport.Extension
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator

/-!
# Boundary values from factorisations of the direction

Let a polar map `Q` factor a direction map `G`, near each point of a face, as a positive multiple
of a smooth nowhere zero map `D`.  Then the solid angle of `G`, plus a smooth form whose pull-back
by `Q` vanishes on the faces, has on the faces the solid angle of `D` as boundary value.

## Main results

* `Manifold.hasBoundaryValue_add`: the criterion.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Two functions that agree near a point on the kernel of a linear form through it have the same
derivative on the kernel. -/
theorem fderiv_apply_eq_of_eventually_eq_on_ker {P F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : P → F} {q : P}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) {l : P →L[ℝ] ℝ} (hq : l q = 0)
    (h : ∀ᶠ x in 𝓝 q, l x = 0 → f x = g x) {a : P} (ha : l a = 0) :
    fderiv ℝ f q a = fderiv ℝ g q a := by
  have hc : Tendsto (fun s : ℝ => q + s • a) (𝓝 0) (𝓝 q) := by
    have : Continuous fun s : ℝ => q + s • a := by fun_prop
    simpa using this.tendsto 0
  exact (hf.hasFDerivAt.hasLineDerivAt a).unique
    (HasDerivAt.congr_of_eventuallyEq (hg.hasFDerivAt.hasLineDerivAt a)
      ((hc.eventually h).mono fun s hs => hs (by simp [hq, ha])))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}

/-- **Boundary values from factorisations.** Let `η` be `directionAngle G + β` on the open set
`N`, the form `β` being smooth, and let `Q` send the faces into `N`.  If near each point of a face
`G ∘ Q` is at the interior points a positive multiple of a smooth map `D` without zeros that is
`G₀` on the face, and the pull-back of `β` vanishes on the faces, then `η` has boundary value
`G₀`. -/
theorem hasBoundaryValue_add
    {η β : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : M × M → E₃} {G₀ : P → E₃}
    {N : Set (M × M)}
    (hdense : dom ⊆ closure {q | q ∈ dom ∧ ∀ i, 0 < depth i q})
    (hnonneg : ∀ q ∈ dom, ∀ i, 0 ≤ depth i q)
    (hQ : ∀ q ∈ dom, ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) ∞ Q x)
    (hη : ∀ q ∈ dom, (∀ i, 0 < depth i q) → IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) {Q q} η)
    (hG : ∀ q ∈ dom, (∀ i, 0 < depth i q) →
      MDifferentiableAt ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) G (Q q))
    (hβ : IsSmoothForm ((𝓡 3).prod (𝓡 3)) β)
    (hN : IsOpen N) (hηN : ∀ q ∈ dom, (∀ i, 0 < depth i q) → Q q ∈ N →
      η (Q q) = directionAngle ((𝓡 3).prod (𝓡 3)) G (Q q) + β (Q q))
    (hQN : ∀ q ∈ dom, ∀ i, depth i q = 0 → Q q ∈ N)
    (hface : ∀ q ∈ dom, ∀ i, depth i q = 0 → ∃ (U : Set P) (D : P → E₃) (c : P → ℝ),
      IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ∞ D U ∧ D q ≠ 0 ∧
      (∀ x ∈ U, x ∈ dom → (∀ j, 0 < depth j x) →
        0 < c x ∧ DifferentiableAt ℝ c x ∧ (fun y => G (Q y)) =ᶠ[𝓝 x] fun y => c y • D y) ∧
      DifferentiableAt ℝ G₀ q ∧
      ∀ j, depth j q = 0 → D q = G₀ q ∧ ∀ᶠ x in 𝓝 q, depth j x = 0 → D x = G₀ x)
    (hβface : ∀ q ∈ dom, ∀ i, depth i q = 0 → ∀ a b, depth i a = 0 → depth i b = 0 →
      β (Q q) ![mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q a,
        mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q b] = 0) :
    HasBoundaryValue η Q dom depth G₀ := by
  classical
  set f : P → P [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    (η (Q q)).compContinuousLinearMap (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q)
  set B : P → P [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    (β (Q q)).compContinuousLinearMap (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q)
  have hB : ∀ q ∈ dom, ∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ B x := fun q hq =>
    (hQ q hq).eventually_nhds.mono fun x hx => contDiffAt_comp_mfderiv hx (hβ.contDiffWithinAt _)
  set T : Set P := {q | q ∈ dom ∧ ∀ i, 0 < depth i q}
  have hloc : ∀ q ∈ dom, ∃ U, IsOpen U ∧ q ∈ U ∧ ∃ Φ : P → P [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ Φ (dom ∩ U) ∧ (∀ x ∈ T ∩ U, Φ x = f x) ∧
      ∀ i, depth i q = 0 → ∀ a b, depth i a = 0 → depth i b = 0 →
        Φ q ![a, b] = solidAngleForm (G₀ q) ![fderiv ℝ G₀ q a, fderiv ℝ G₀ q b] := by
    intro q hq
    by_cases hq0 : ∃ i, depth i q = 0
    · obtain ⟨i₀, hi₀⟩ := hq0
      obtain ⟨U, D, c, hUo, hqU, hD, hD0, hc, hG₀, hDG⟩ := hface q hq i₀ hi₀
      have hDq : ContinuousAt D q := hD.continuousOn.continuousAt (hUo.mem_nhds hqU)
      obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 (((hB q hq).and (hQ q hq)).and
        (((((hQ q hq).self_of_nhds.continuousAt.eventually
          (hN.eventually_mem (hQN q hq i₀ hi₀))) : ∀ᶠ x in 𝓝 q, Q x ∈ N).and
            (hDq.eventually_ne hD0)).and (hUo.eventually_mem hqU)))
      set A : P → P [⋀^Fin 2]→L[ℝ] ℝ := fun x =>
        (solidAngleForm (D x)).compContinuousLinearMap (fderiv ℝ D x)
      refine ⟨V, hVo, hqV, fun x => A x + B x, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨⟨hBx, -⟩, ⟨-, hDx⟩, hxU⟩ := hV x hx.2
        have hDs : ContDiffAt ℝ ∞ D x := hD.contDiffAt (hUo.mem_nhds hxU)
        exact (((contDiff_alternating_compContinuousLinearMap.contDiffAt).comp x
          (((contDiffAt_solidAngleForm hDx).comp x hDs).prodMk
            (hDs.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)))).add hBx).contDiffWithinAt
      · rintro x ⟨hxT, hxV⟩
        obtain ⟨⟨-, hQx⟩, ⟨hxN, -⟩, hxU⟩ := hV x hxV
        obtain ⟨hcpos, hcd, hGD⟩ := hc x hxU hxT.1 hxT.2
        have hDd : DifferentiableAt ℝ D x :=
          (hD.contDiffAt (hUo.mem_nhds hxU)).differentiableAt (by simp)
        have h1 : pullback 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q
            (directionAngle ((𝓡 3).prod (𝓡 3)) G) x = A x := by
          rw [pullback_directionAngle_apply (hG x hxT.1 hxT.2)
            (hQx.mdifferentiableAt (by simp))]
          exact (directionAngle_congr hGD).trans
            ((directionAngle_smul hDd hcd hcpos).trans (directionAngle_self D x))
        show A x + B x = f x
        rw [← h1]
        ext v
        show _ + _ = η (Q x) _
        rw [hηN x hxT.1 hxT.2 hxN]
        rfl
      · intro i hi a b ha hb
        obtain ⟨hval, hev⟩ := hDG i hi
        have hDd : DifferentiableAt ℝ D q :=
          (hD.contDiffAt (hUo.mem_nhds hqU)).differentiableAt (by simp)
        have e : ∀ L : P →L[ℝ] E₃, (⇑L ∘ ![a, b] : Fin 2 → E₃) = ![L a, L b] := fun L => by
          ext j : 1
          fin_cases j <;> rfl
        have eB : B q ![a, b] = β (Q q) ![mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q a,
            mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q b] :=
          congrArg (β (Q q)) (funext fun j => by fin_cases j <;> rfl)
        show A q ![a, b] + B q ![a, b] = _
        rw [eB, hβface q hq i hi a b ha hb, add_zero]
        show solidAngleForm (D q) (⇑(fderiv ℝ D q) ∘ ![a, b]) = _
        rw [e, hval, fderiv_apply_eq_of_eventually_eq_on_ker hDd hG₀ hi hev ha,
          fderiv_apply_eq_of_eventually_eq_on_ker hDd hG₀ hi hev hb]
    · push Not at hq0
      have hpos : ∀ i, 0 < depth i q := fun i => (hnonneg q hq i).lt_of_ne' (hq0 i)
      obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 ((hQ q hq).eventually_nhds.and
        (eventually_all.2 fun i => (depth i).continuous.continuousAt.eventually
          (lt_mem_nhds (hpos i))))
      refine ⟨V, hVo, hqV, f, fun x hx => ?_, fun x _ => rfl, fun i hi => absurd hi (hq0 i)⟩
      obtain ⟨hQx, hx0⟩ := hV x hx.2
      exact (contDiffAt_comp_mfderiv hQx (hη x hx.1 hx0 (Q x) rfl)).contDiffWithinAt
  choose! U hUo hqU Φ hΦ hΦf hΦface using hloc
  obtain ⟨F, hF, hFT, hFG⟩ := exists_extension_of_local (S := dom) (T := T) hdense
    (fun q hq => hq.1) f (G := Φ)
    (fun q hq => by
      filter_upwards [inter_mem_nhdsWithin dom ((hUo q hq).mem_nhds (hqU q hq))] with x hx hxT
        using hΦf q hq x ⟨hxT, hx.2⟩)
    (fun q hq => ⟨U q, hUo q hq, hqU q hq, hΦ q hq⟩)
  refine ⟨F, hF, fun q hq hpos => hFT q ⟨hq, hpos⟩, fun i q hq h0 a b ha hb => ?_⟩
  rw [hFG q hq]
  exact hΦface q hq i h0 a b ha hb

end Manifold

end
