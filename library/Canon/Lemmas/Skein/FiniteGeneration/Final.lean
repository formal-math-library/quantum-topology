/-
Finite generation of the skein algebra of a surface of finite type: the assembly.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CutFiniteType
import Canon.Lemmas.Skein.FiniteGeneration.EndsFiniteType
import Canon.Lemmas.Skein.FiniteGeneration.Engulf
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.FiniteGeneration.SurfaceCut
import Canon.Lemmas.Surface.TypeCompact

/-!
# Finite generation of the skein algebra of a surface of finite type

The Kauffman bracket skein algebra of an oriented surface of type `(g, 0, p)`, a closed orientable
surface of genus `g` with `p` points removed, is a finitely generated algebra over every
commutative ring.  This file assembles the proof from its parts.

* The surface may be taken charted over the half-plane, on a type of the lowest universe
  (`Skein.SkeinAlgebra.finiteType_of_forall_halfSpace`).
* A surface with a cut system, a finite family of plane charts cutting it into cells, has a
  finitely generated skein algebra (`Skein.SkeinAlgebra.finiteType_of_cutSystem`).
* A closed surface has a cut system (`Skein.exists_cutSystem_of_compactSpace`).
* A surface with punctures has an open part with a cut system into which every compact set can
  be moved by a family of injective orientation-preserving maps of the surface
  (`Surface.IsOfType.exists_opens_forall_family`); the skein algebra of the surface is then a
  quotient of that of the open part (`Skein.SkeinAlgebra.finiteType_of_forall_family`).

## Main results

* `Skein.SkeinAlgebra.finiteType_of_isOfType`: the skein algebra of an oriented surface of type
  `(g, 0, p)` is finitely generated.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Skein

namespace SkeinAlgebra

/-- **Bullock's theorem for a closed surface with punctures.**  Let `F` be an oriented surface
of type `(g, 0, p)`: a closed orientable surface of genus `g` with `p` points removed, smooth
over any model.  Then for every commutative ring `R` and every unit `A` of `R` the Kauffman
bracket skein algebra of `F` over `R` at `A` is finitely generated as an `R`-algebra. -/
theorem finiteType_of_isOfType {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) {g p : ℕ} (hF : Surface.IsOfType F g 0 p)
    (R : Type*) [CommRing R] (A : Rˣ) : Algebra.FiniteType R (SkeinAlgebra o R A) := by
  refine finiteType_of_forall_halfSpace A (fun F₀ _ _ _ _ _ _ _ _ o₀ hF₀ => ?_) o hF
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rcases Nat.eq_zero_or_pos p with rfl | -
  · -- a closed surface has a cut system
    have := hF₀.compactSpace
    obtain ⟨cs⟩ := exists_cutSystem_of_compactSpace F₀ o₀
    exact finiteType_of_cutSystem hE cs o₀ R A
  · -- a punctured surface: every compact set is moved into an open part with a cut system
    obtain ⟨U, ⟨cs⟩, hU⟩ := hF₀.exists_opens_forall_family o₀
    exact finiteType_of_forall_family o₀ R A (fun K hK _ => hU K hK)
      (finiteType_of_cutSystem hE cs (o₀.restrictOpens U) R A)

end SkeinAlgebra

end Skein
