import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootedPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.LinesOnAtlas
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Square roots of lines over the ground field

Over an algebraically closed field all square roots of a line are isomorphic.  So a point of a
prestack on which a line has a generator gives a point of the gerbe of square roots, and its maps to
points with values in the ground field are maps of the gerbe.

## Main results

* `MainEquivalence.exists_hom_ofGenerator_of_iso`: maps to square roots over polynomial algebras.
* `MainEquivalence.exists_hom_ofGenerator_eq`: maps to square roots over the ground field.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Maps to square roots over a polynomial algebra** lie over all maps of points. -/
theorem exists_hom_ofGenerator_of_iso (Q : SquareRootPoint L) {n : ℕ}
    (σ : X.p.obj Q.point ≅ CommAlgCat.of k (MvPolynomial (Fin n) k)) {a : X.obj} {e : L.module a}
    (he : Submodule.span (X.p.obj a) {e} = ⊤) (χ : a ⟶ Q.point) :
    ∃ μ : SquareRootPoint.ofGenerator a e he ⟶ Q, μ.point = χ := by
  obtain ⟨δ, hδ⟩ := exists_span_singleton_of_iso σ Q.root
  have hω := span_square_self Q hδ
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hω ▸ Submodule.mem_top (x := L.map χ e))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1
    (span_singleton_map_eq_top L he χ ▸ Submodule.mem_top (x := Q.square δ δ))
  have := L.invertible Q.point
  have hsr : s * r = 1 := smul_left_injective_of_span_eq_top hω (by
    rw [mul_smul, hr, hs, one_smul])
  obtain ⟨t, rfl⟩ := exists_eq_algebraMap_of_isUnit σ (IsUnit.of_mul_eq_one_right s hsr)
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t two_pos
  have hz : IsUnit (algebraMap k (X.p.obj Q.point) z) :=
    isUnit_of_mul_isUnit_left (y := algebraMap k (X.p.obj Q.point) z) (by
      rw [← map_mul, ← pow_two]
      exact IsUnit.of_mul_eq_one_right s hsr)
  obtain ⟨μ, hμ, -⟩ := SquareRootPoint.exists_hom_ofGenerator (he := he) Q χ
    (algebraMap k (X.p.obj Q.point) z • δ) (by rw [Submodule.span_singleton_smul_eq hz, hδ])
    (by rw [LinearMap.map_smul₂, map_smul, smul_smul, ← map_mul, ← pow_two, hr])
  exact ⟨μ, hμ⟩

/-- **Maps to square roots over the ground field** lie over all maps of points. -/
theorem exists_hom_ofGenerator_eq (Q : SquareRootPoint L)
    (hQ : Function.Bijective (algebraMap k (X.p.obj Q.point))) {a : X.obj} {e : L.module a}
    (he : Submodule.span (X.p.obj a) {e} = ⊤) (χ : a ⟶ Q.point) :
    ∃ μ : SquareRootPoint.ofGenerator a e he ⟶ Q, μ.point = χ :=
  exists_hom_ofGenerator_of_iso Q (CommAlgCat.isoMk ((AlgEquiv.ofBijective (Algebra.ofId k _)
    hQ).symm.trans (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm)) he χ

end MainEquivalence
