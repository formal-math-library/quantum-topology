import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootedPoint
import Mathlib.RingTheory.LocalRing.Module

/-!
# Square roots over local rings

Square roots of a line have generators over local rings. So square roots over a local ring extend to
thickenings of square zero of the points underneath.

## Main results

* `LanglandsStatement.SquareRootPoint.exists_span_root_eq_top`: generators.
* `LanglandsStatement.SquareRootPoint.exists_hom_of_isLocalRing`: extensions of the root.
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor.Presentation

universe u

namespace LanglandsStatement.SquareRootPoint

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {L : StackLine X}

/-- Over a local ring a square root has a generator. -/
theorem exists_span_root_eq_top (P : SquareRootPoint L) [IsLocalRing (X.p.obj P.point)] :
    ∃ δ : P.root, Submodule.span (X.p.obj P.point) {δ} = ⊤ := by
  have : Module.Free (X.p.obj P.point) P.root := Module.free_of_flat_of_isLocalRing
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1 this
  refine ⟨e.symm 1, Submodule.eq_top_iff'.2 fun x ↦ Submodule.mem_span_singleton.2 ⟨e x, ?_⟩⟩
  rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]

/-- **Square roots over local rings extend** to thickenings of square zero of the point
underneath. -/
theorem exists_hom_of_isLocalRing (P : SquareRootPoint L) [IsLocalRing (X.p.obj P.point)]
    {a : X.obj} (p : a ⟶ P.point) (hs : Function.Surjective (X.p.map p).hom)
    (hz : ∀ x y, (X.p.map p).hom x = 0 → (X.p.map p).hom y = 0 → x * y = 0) :
    ∃ (e : L.module a) (he : Submodule.span (X.p.obj a) {e} = ⊤) (m : ofGenerator a e he ⟶ P),
      m.point = p := by
  obtain ⟨δ, hδ⟩ := P.exists_span_root_eq_top
  let _ : Algebra (X.p.obj a) (X.p.obj P.point) := (X.p.map p).hom.toRingHom.toAlgebra
  have := L.invertible a
  have := L.invertible P.point
  obtain ⟨e, he, hpe⟩ := exists_generator_lift (L.map_smul p) (L.span_range_map p) hs hz
    (span_square_self P hδ)
  obtain ⟨m, hm, -⟩ := exists_hom_ofGenerator (he := he) P p δ hδ hpe.symm
  exact ⟨e, he, m, hm⟩

end LanglandsStatement.SquareRootPoint
