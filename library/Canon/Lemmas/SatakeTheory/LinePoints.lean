import Canon.LanglandsStatement.LocalSystemPoints
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve

/-!
# Points of the projective line over an algebra

An element of an algebra is the coordinate of a point of the projective line on the first chart.
The graphs of two such points are disjoint exactly when the difference of the coordinates is
invertible.

## Main results

* `SatakeTheory.LinePoints.point`: the point with a given coordinate.
* `SatakeTheory.LinePoints.liesOffGraphs_iff`: when the graphs of two points are disjoint.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakeTheory.LinePoints

variable {k : Type u} [Field k] {R : CommAlgCat.{u} k}

/-- The coordinate, as a map from the ring of polynomials. -/
def coordinate (c : R) : CommRingCat.of (MvPolynomial (Fin 1) k) ⟶ CommRingCat.of R :=
  CommRingCat.ofHom (MvPolynomial.aeval fun _ => c).toRingHom

/-- The point of the projective line with a given coordinate on the first chart. -/
def point (c : R) : testScheme R ⟶ projectiveLine k :=
  Over.homMk (Spec.map (coordinate c) ≫ projectiveLine.chart k 0) <| by
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (projectiveLine.chart_hom k 0)).trans ((Spec.map_comp _ _).symm.trans ?_))
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r =>
      MvPolynomial.aeval_C (fun _ : Fin 1 => c) r))

/-- The graphs of two points are disjoint exactly when their coordinates differ by a unit. -/
theorem liesOffGraphs_iff (c c' : R) :
    LiesOffGraphs (fun _ : PUnit.{1} => (point c).left) (𝟙 _) (point c').left ↔
      IsUnit (c' - c) := by
  have key (t : Spec (CommRingCat.of R)) :
      (Spec (CommRingCat.of R)).fromSpecResidueField t ≫ Spec.map (coordinate c') ≫
          projectiveLine.chart k 0 =
        (Spec (CommRingCat.of R)).fromSpecResidueField t ≫ Spec.map (coordinate c) ≫
          projectiveLine.chart k 0 ↔ c' - c ∈ t.asIdeal := by
    have := t.isPrime
    let α : CommRingCat.of R ⟶ CommRingCat.of t.asIdeal.ResidueField :=
      CommRingCat.ofHom (algebraMap R _)
    have h (a : R) : (coordinate a ≫ α).hom (MvPolynomial.X 0) = algebraMap R _ a :=
      congrArg (algebraMap R t.asIdeal.ResidueField) (MvPolynomial.aeval_X (fun _ => a) 0)
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of R) t,
      Category.assoc, Category.assoc, cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono,
      ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj, ← Ideal.algebraMap_residueField_eq_zero,
      map_sub, sub_eq_zero]
    refine ⟨fun e => (h c').symm.trans
      ((congrArg (fun φ => φ.hom (MvPolynomial.X 0)) e).trans (h c)), fun e => ?_⟩
    refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
    · simp [coordinate]
    · rw [Subsingleton.elim i 0]
      exact (h c').trans (e.trans (h c).symm)
  refine ⟨fun h => ?_, fun h t _ e => t.2.ne_top (Ideal.eq_top_of_isUnit_mem _ ((key t).1 ?_) h)⟩
  · by_contra hu
    obtain ⟨m, hm, hc⟩ := exists_max_ideal_of_mem_nonunits hu
    exact h ⟨m, hm.isPrime⟩ PUnit.unit (((key ⟨m, hm.isPrime⟩).2 hc).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm))
  · exact e.trans (congrArg (_ ≫ ·) (Category.id_comp _))

end SatakeTheory.LinePoints

end
