/-
Injectivity of the differential is stable in families.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Stability of immersions

In a continuously differentiable family of maps the pairs of a parameter and a point at which
the differential is injective form a neighbourhood of each of them, boundary points included; so a
map which is an
immersion on a compact set stays one under small changes of the parameter.

## Main results

* `TopologicalFour.eventually_injective_mfderiv`: stability at a point.
* `TopologicalFour.eventually_forall_injective_mfderiv`: stability on a compact set.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {F : L × A → M}

/-- Where one member of a `C¹` family has injective differential, so do the nearby members at
the nearby points. -/
theorem eventually_injective_mfderiv {p : L × A}
    (hF : ContMDiffAt (𝓘(ℝ, L).prod IA) IM 1 F p)
    (hp : Injective (mfderiv IA IM (fun y => F (p.1, y)) p.2)) :
    ∀ᶠ q in 𝓝 p, Injective (mfderiv IA IM (fun y => F (q.1, y)) q.2) := by
  have hcont := ((hF.comp (p, p.2) ((contMDiffAt_fst.comp (p, p.2) contMDiffAt_fst).prodMk
      contMDiffAt_snd : ContMDiffAt ((𝓘(ℝ, L).prod IA).prod IA) (𝓘(ℝ, L).prod IA) 1
        (fun z : (L × A) × A => (z.1.1, z.2)) (p, p.2))).mfderiv
    (fun (q : L × A) y => F (q.1, y)) Prod.snd contMDiffAt_snd
      (m := 0) (by simp)).continuousAt
  have hs : ∀ᶠ q in 𝓝 p, q.2 ∈ (chartAt HA p.2).source ∧ F q ∈ (chartAt HM (F p)).source :=
    (continuousAt_snd.eventually_mem
      ((chartAt HA p.2).open_source.mem_nhds (mem_chart_source HA p.2))).and
      (hF.continuousAt.eventually_mem
        ((chartAt HM (F p)).open_source.mem_nhds (mem_chart_source HM (F p))))
  -- in the coordinates at `p` the differentials are injective where the differentials are
  have key : ∀ q : L × A, q.2 ∈ (chartAt HA p.2).source → F q ∈ (chartAt HM (F p)).source →
      (Injective (inTangentCoordinates IA IM Prod.snd (fun q : L × A => F (q.1, q.2))
          (fun q => mfderiv IA IM (fun y => F (q.1, y)) q.2) p q) ↔
        Injective (mfderiv IA IM (fun y => F (q.1, y)) q.2)) := by
    intro q h1 h2
    rw [inTangentCoordinates_eq_mfderiv_comp (N := L × A) (f := Prod.snd)
      (g := fun q : L × A => F (q.1, q.2)) h1 h2]
    obtain ⟨e₁, he₁⟩ := isInvertible_mfderiv_extChartAt (I := IM) (x := F p) (y := F (q.1, q.2))
      (by rwa [extChartAt_source])
    obtain ⟨e₂, he₂⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := IA) (x := p.2)
      ((extChartAt IA p.2).map_source (by rwa [extChartAt_source] : q.2 ∈ _))
    refine ⟨fun hi a b hab => ?_, fun hi a b hab => ?_⟩
    · obtain ⟨a', rfl⟩ := e₂.surjective a
      obtain ⟨b', rfl⟩ := e₂.surjective b
      refine congrArg e₂ (hi ?_)
      simp only [← he₁, ← he₂]
      exact congrArg e₁ hab
    · simp only [← he₁, ← he₂] at hab
      exact e₂.injective (hi (e₁.injective hab))
  have h0 := (key p (mem_chart_source HA p.2) (mem_chart_source HM (F p))).2 hp
  filter_upwards [hcont.eventually_mem
    (ContinuousLinearMap.isOpen_injective.mem_nhds h0), hs] with q hq hsq
  exact (key q hsq.1 hsq.2).1 hq

/-- An immersion on a compact set stays one for the nearby parameters. -/
theorem eventually_forall_injective_mfderiv (hF : ContMDiff (𝓘(ℝ, L).prod IA) IM 1 F) {K : Set A}
    (hK : IsCompact K) {l : L}
    (hl : ∀ x ∈ K, Injective (mfderiv IA IM (fun y => F (l, y)) x)) :
    ∀ᶠ l' in 𝓝 l, ∀ x ∈ K, Injective (mfderiv IA IM (fun y => F (l', y)) x) :=
  hK.eventually_forall_of_forall_eventually fun x hx =>
    eventually_injective_mfderiv (hF (l, x)) (hl x hx)

end TopologicalFour
