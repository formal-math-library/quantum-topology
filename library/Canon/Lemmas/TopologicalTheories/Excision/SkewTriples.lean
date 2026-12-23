/-
Skew endomorphisms of three-space as triples of numbers.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TorusKernel

/-!
# Skew endomorphisms as triples

A skew endomorphism of three-space is given by three numbers, linearly, and the inner product is
that of the triples.  A self-dual form in flat coordinates is given by its components with the
index `0`.

## Main definitions

* `FarTopology.Excision.FourTorus.ofTriple`, `FarTopology.Excision.FourTorus.toTriple`: skew
  endomorphisms and triples.
* `FarTopology.Excision.FourTorus.sdMatrix`: the matrix of a self-dual form.
-/

noncomputable section

namespace FarTopology.Excision.FourTorus

open InstantonWeb
open InstantonFloer.Admissible.TorusModel (so3 star_so3 innerEnd_so3 so3_eq_sum entry entry_so3
  eq_so3_of_star)

/-- The skew endomorphism of a triple. -/
def ofTriple : (Fin 3 → ℝ) →L[ℝ] End3 :=
  (ContinuousLinearMap.proj 0).smulRight (so3 1 0 0) +
    (ContinuousLinearMap.proj 1).smulRight (so3 0 1 0) +
    (ContinuousLinearMap.proj 2).smulRight (so3 0 0 1)

/-- The triple of an endomorphism. -/
def toTriple : End3 →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![entry 2 1, entry 0 2, entry 1 0]

/-- It is the element of `so(3)` of the triple. -/
theorem ofTriple_apply (a : Fin 3 → ℝ) : ofTriple a = so3 (a 0) (a 1) (a 2) := by
  simp [ofTriple, so3_eq_sum (a 0)]

/-- The triple is recovered. -/
theorem toTriple_ofTriple (a : Fin 3 → ℝ) : toTriple (ofTriple a) = a := by
  obtain ⟨h0, h1, h2⟩ := entry_so3 (a 0) (a 1) (a 2)
  funext k
  fin_cases k <;> simp [toTriple, ofTriple_apply, h0, h1, h2]

/-- A skew endomorphism is that of its triple. -/
theorem ofTriple_toTriple {A : End3} (h : star A = -A) : ofTriple (toTriple A) = A :=
  (ofTriple_apply _).trans (eq_so3_of_star h).symm

/-- Endomorphisms of triples are skew. -/
theorem star_ofTriple (a : Fin 3 → ℝ) : star (ofTriple a) = -ofTriple a := by
  rw [ofTriple_apply, star_so3]

/-- The inner product is that of the triples. -/
theorem innerEnd_ofTriple (a b : Fin 3 → ℝ) :
    innerEnd (ofTriple a) (ofTriple b) = ∑ l, a l * b l := by
  rw [ofTriple_apply, ofTriple_apply, innerEnd_so3, Fin.sum_univ_three]

/-- The self-dual matrix with the first row `(0, a, b, c)`. -/
def sdMatrix {V : Type*} [AddCommGroup V] (a b c : V) : Fin 4 → Fin 4 → V :=
  ![![0, a, b, c], ![-a, 0, c, -b], ![-b, -c, 0, a], ![-c, b, -a, 0]]

/-- The matrix is antisymmetric. -/
theorem sdMatrix_swap {V : Type*} [AddCommGroup V] (a b c : V) (μ ν : Fin 4) :
    sdMatrix a b c ν μ = -sdMatrix a b c μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [sdMatrix]

/-- The map from triples commutes with the matrix. -/
theorem ofTriple_sdMatrix (a b c : Fin 3 → ℝ) (μ ν : Fin 4) :
    ofTriple (sdMatrix a b c μ ν) = sdMatrix (ofTriple a) (ofTriple b) (ofTriple c) μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [sdMatrix]

end FarTopology.Excision.FourTorus

end
