/-
The fundamental group of a surface of genus zero without boundary.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Surface.StandardGroup

/-!
# The fundamental group of a sphere is trivial

* `Surface.IsOfType.subsingleton_fundamentalGroup_zero`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S]

/-- The fundamental group of a sphere is trivial. -/
theorem IsOfType.subsingleton_fundamentalGroup_zero (hS : IsOfType S 0 0 0) (x : S) :
    Subsingleton (FundamentalGroup S x) := by
  obtain ⟨D', P, -, -, -, hP, ⟨e'⟩⟩ := hS
  have hP' : P = ∅ := Finset.card_eq_zero.1 hP
  subst hP'
  have hset : ((⋃ j : Fin 0, D' j '' ball 0 1) ∪
      ((∅ : Finset (standard 0)) : Set (standard 0)))ᶜ = univ := by
    simp
  let e : S ≃ₜ standard 0 :=
    e'.trans ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ (standard 0)))
  obtain ⟨f⟩ := nonempty_fundamentalGroup_standard_zero_mulEquiv (e x)
  have : Subsingleton (PresentedGroup {surfaceRelator 0}) :=
    (PresentedGroup.mk_surjective _).subsingleton
  exact (f.injective.comp (FundamentalGroup.map_homeomorph_bijective e x).1).subsingleton

end Surface
