/-
The families of a multi-diagram are crossing families.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CrossingFamilies

/-!
# The families of a multi-diagram

The families of circles of a multi-diagram cross, and no three of their tori have a common point.

## Main results

* `RefinedNotions.SignedNaturality.areCrossing_curve`: they are crossing families.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace RefinedNotions.SignedNaturality

/-- Different families of a multi-diagram cross, in any order. -/
theorem areCrossing_comp_curve {m n : ℕ} {D : MultiDiagram n} {e : Fin m → Fin n}
    (he : Injective e) : AreCrossing fun i => D.curve (e i) where
  isSmoothFamily i := ⟨D.isCurveFamily_curve (e i), fun k =>
    ((D.curve_isSmoothEmbedding (e i) k).comp_circleExp (by simp)).1⟩
  crosses i j hij := D.transverse (e i) (e j) (he.ne hij.ne)
  disjoint i j l hij hjl := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨⟨P, hP, rfl⟩, P', hP', h'⟩, P'', hP'', h''⟩
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P' P).1 h'
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P'' P).1 h''
    have hk := hP ⟨0, D.d_pos⟩
    exact (D.no_triple_point (e i) (e j) (e l) (he.ne hij.ne) (he.ne hjl.ne)
      (he.ne (hij.trans hjl).ne) ⟨0, D.d_pos⟩ (σ ⟨0, D.d_pos⟩) (τ ⟨0, D.d_pos⟩)).le
        ⟨⟨hk, congrFun hσ ⟨0, D.d_pos⟩ ▸ hP' _⟩, congrFun hτ ⟨0, D.d_pos⟩ ▸ hP'' _⟩

/-- **The families of a multi-diagram** are crossing families. -/
theorem areCrossing_curve {n : ℕ} (D : MultiDiagram n) : AreCrossing D.curve :=
  areCrossing_comp_curve injective_id

/-- The families of a multi-diagram are smooth. -/
theorem isSmoothFamily_curve {n : ℕ} (D : MultiDiagram n) (i : Fin n) :
    IsSmoothFamily (D.curve i) :=
  (areCrossing_curve D).isSmoothFamily i

/-- Three families of a multi-diagram cross, in any order. -/
theorem areCrossing_curve_triple {n : ℕ} {D : MultiDiagram n} {i j l : Fin n} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) : AreCrossing ![D.curve i, D.curve j, D.curve l] :=
  (areCrossing_comp_curve (D := D) (e := ![i, j, l]) fun a b => by
    fin_cases a <;> fin_cases b <;> simp [hij, hij.symm, hjl, hjl.symm, hil, hil.symm]).three
      (i := 0) (j := 1) (l := 2) (by decide) (by decide)

end RefinedNotions.SignedNaturality
