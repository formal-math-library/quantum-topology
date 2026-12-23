/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Functoriality

/-!
# The union with a fixed framed link on skein modules

## Main results

* `Skein.SkeinModule.eq_unionRight_iff`: the map of skein modules `[L] ↦ [j(L) ∪ L']` is determined
  by its values on the classes of framed links.
-/

open Function Set
open scoped Manifold ContDiff

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I ∞ M] [IsManifold I' ∞ M'] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'} {R : Type*} [CommRing R] {A : Rˣ}

/-- **`Skein.SkeinModule.unionRight` is the only linear map with its values**: for an embedding `j`
and a framed link `L'` off its range it is the one linear map of skein modules that sends the class
of every framed link `L` to the class of `j(L) ∪ L'`. -/
theorem eq_unionRight_iff [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {L' : FramedLink I' M'} (hdisj : Disjoint (range j) (L' : Set M'))
    {f : SkeinModule o R A →ₗ[R] SkeinModule o' R A} :
    f = unionRight o o' R A j L' ↔
      ∀ L : FramedLink I M, f (mk o R A L) = mk o' R A ((L.map j).union L') :=
  ⟨fun h L => h ▸ unionRight_mk hj hinj ho hdisj L,
    fun h => hom_ext o R A fun L => (h L).trans (unionRight_mk hj hinj ho hdisj L).symm⟩

end Skein.SkeinModule
