/-
The twist function of a band germ at a parameter depends only on the germ of the band at the
core point.
-/
import Canon.Lemmas.Skein.Fibred.Shadow

/-!
# Locality of the twist function of a band germ

Let `p : M → F` be a map from an oriented three-manifold to a surface and `g` a family of maps of
the strip to `M`.  The twist function `Skein.Fibred.twistDet` at a parameter `s` of a core is
defined by derivatives at the point `(s, 0)` of the strip, so that it depends only on the germ of
the map at that point.  No regularity of the maps is used.

## Main results

* `Skein.Fibred.twistDet_eq_of_eventuallyEq`: locality of the twist function.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

variable {p : M → F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {n n' : ℕ} {g : Fin n → ℝ × ℝ → M}
  {g' : Fin n' → ℝ × ℝ → M} {i : Fin n} {j : Fin n'}

omit [TopologicalSpace M] in
/-- The twist function at a parameter depends only on the germ of the band at the point of the
core. -/
theorem twistDet_eq_of_eventuallyEq {s : ℝ} (h : g' j =ᶠ[𝓝 (s, 0)] g i) :
    twistDet p e g' j s = twistDet p e g i s := by
  have hc1 : ContinuousAt (fun s' : ℝ => ((s', 0) : ℝ × ℝ)) s := by fun_prop
  have hc2 : ContinuousAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) 0 := by fun_prop
  have h1 : (fun s' => e (p (g' j (s', 0)))) =ᶠ[𝓝 s] fun s' => e (p (g i (s', 0))) := by
    filter_upwards [hc1.eventually h] with s' hs'
    rw [hs']
  have h2 : (fun t => e (p (g' j (s, t)))) =ᶠ[𝓝 0] fun t => e (p (g i (s, t))) := by
    filter_upwards [hc2.eventually h] with t ht
    rw [ht]
  rw [twistDet, twistDet, h1.deriv_eq, h2.deriv_eq]

end Skein.Fibred
