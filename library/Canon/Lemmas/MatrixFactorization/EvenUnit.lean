import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.Algebra.Module.PUnit
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# The factorization of zero concentrated in even degree

For two sets of variables `x`, `y`, the ring `K[[x, y]]` placed in even degree, with the zero
module in odd degree and zero maps, is a matrix factorization of `0 = 0(x) - 0(y)` over
`K[[x, y]]`.  Its two components are not isomorphic, so it tells the even part of a construction
from the odd part.
-/

universe u

namespace MatrixFactorization

/-- The factorization of `0 = 0(x) - 0(y)` over `K[[x, y]]` concentrated in even degree: its even
module is `K[[x, y]]`, its odd module is zero, and both maps are zero. -/
noncomputable def evenUnit (K : Type u) [CommRing K] (X Y : Type u) :
    MatrixFactorization.{u} (MvPowerSeries (X ⊕ Y) K)
      (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) (0 : MvPowerSeries X K) -
        MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) (0 : MvPowerSeries Y K)) :=
  ⟨{  X₀ := ModuleCat.of _ (MvPowerSeries (X ⊕ Y) K)
      X₁ := ModuleCat.of _ PUnit
      d₀ := 0
      d₁ := 0
      d₁_comp_d₀ := by rw [LinearMap.comp_zero, map_zero, map_zero, sub_zero, zero_smul]
      d₀_comp_d₁ := by rw [LinearMap.comp_zero, map_zero, map_zero, sub_zero, zero_smul] },
    Module.Free.self _, Module.Free.of_subsingleton _ _⟩

/-- The odd module of `evenUnit` is zero. -/
theorem evenUnit_subsingleton_X₁ (K : Type u) [CommRing K] (X Y : Type u) :
    Subsingleton (evenUnit K X Y).obj.X₁ :=
  inferInstanceAs (Subsingleton PUnit)

end MatrixFactorization
