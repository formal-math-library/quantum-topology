/-
Families of nearly symmetric structures over the strip: their ends and larger sets of structures.
-/
import Canon.FloerAnalysis.Naturality.Continuation

/-!
# Families over the strip

A family over the strip with values in a set `U` of structures is one with no condition on its
values.  The path at which it begins is a path of almost complex structures.

## Main results

* `Supplements.isStripFamily_univ`: no condition on the values.
* `Supplements.isAlmostComplexPath_of_isStripFamily`: the path at the beginning.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

namespace Supplements

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
  {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- A family with values in a set of structures is one without a condition on its values. -/
theorem isStripFamily_univ (h : IsStripFamily a b B V g U J J' T K) :
    IsStripFamily a b B V g univ J J' T K :=
  ⟨h.1, fun s hs t => ⟨⟨(h.2 s hs t).1.1, mem_univ _⟩, (h.2 s hs t).2⟩⟩

/-- The path at which a family over the strip begins is one of almost complex structures. -/
theorem isAlmostComplexPath_of_isStripFamily (h : IsStripFamily a b B V g U J J' T K) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J := by
  have e : ∀ s ∈ Icc (0 : ℝ) 1, K s (-T - 1) = J s := fun s hs =>
    (h.2 s hs (-T - 1)).2.1 (by linarith)
  refine ⟨fun s hs => e s hs ▸ h.1.1 s hs (-T - 1), ?_⟩
  refine (h.1.2.comp (((contMDiff_fst.prodMk_space contMDiff_const).prodMk
    contMDiff_snd).contMDiffOn (f := fun c : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace S d) => ((c.1, -T - 1), c.2)))
        fun c hc => ⟨⟨hc.1, mem_univ _⟩, mem_univ _⟩).congr fun c hc => ?_
  simp only [Function.comp_apply, e c.1 hc.1]

end Supplements
