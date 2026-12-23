import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finsupp.Basic
import Mathlib.Order.Fin.Basic

/-!
# Chains on the cocycles of simplices

The integer cocycles of one degree on the standard simplices restrict along faces; the formal
combinations of cocycles with the alternating sum of these restrictions form the chain complex of
an Eilenberg–MacLane space.

## Main definitions

* `Canon.simplexCocycles`: the cocycles of a degree on a simplex.
* `Canon.cocycleBoundary`: the boundary of formal combinations of them.
-/

namespace Canon

/-- The `m`-dimensional faces of the `q`-simplex. -/
abbrev SimplexFace (m q : ℕ) : Type := Fin (m + 1) ↪o Fin (q + 1)

/-- The coboundary of cochains on the faces of a simplex. -/
def simplexCoboundary (m q : ℕ) : (SimplexFace m q → ℤ) →+ (SimplexFace (m + 1) q → ℤ) where
  toFun c v := ∑ i : Fin (m + 2), (-1) ^ (i : ℕ) * c ((Fin.succAboveOrderEmb i).trans v)
  map_zero' := by ext; simp
  map_add' c c' := by ext; simp [mul_add, Finset.sum_add_distrib]

/-- The cocycles of degree `m` on the `q`-simplex. -/
def simplexCocycles (m q : ℕ) : AddSubgroup (SimplexFace m q → ℤ) := (simplexCoboundary m q).ker

/-- The restriction of cocycles to the face opposite to a vertex. -/
def simplexCocycles.face {m q : ℕ} (i : Fin (q + 2)) :
    simplexCocycles m (q + 1) →+ simplexCocycles m q where
  toFun c := ⟨fun v ↦ c.1 (v.trans (Fin.succAboveOrderEmb i)), funext fun v ↦
    congrFun (AddMonoidHom.mem_ker.1 c.2) (v.trans (Fin.succAboveOrderEmb i))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The alternating sum of the restrictions to faces on formal combinations of cocycles. -/
noncomputable def cocycleBoundary (m q : ℕ) :
    (simplexCocycles m (q + 1) →₀ ℤ) →+ (simplexCocycles m q →₀ ℤ) :=
  ∑ i : Fin (q + 2), ((-1) ^ (i : ℕ) : ℤ) •
    Finsupp.mapDomain.addMonoidHom (M := ℤ) (simplexCocycles.face i)

theorem cocycleBoundary_single {m q : ℕ} (c : simplexCocycles m (q + 1)) (k : ℤ) :
    cocycleBoundary m q (Finsupp.single c k) =
      ∑ i : Fin (q + 2), ((-1) ^ (i : ℕ) : ℤ) • Finsupp.single (simplexCocycles.face i c) k := by
  simp [cocycleBoundary]

end Canon
