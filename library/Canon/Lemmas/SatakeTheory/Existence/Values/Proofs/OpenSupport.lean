import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.ZeroValues
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusBounds
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenPart

/-!
# Supports of crystals on smooth schemes

A crystal on a smooth separated scheme of finite type has zero values over an open part exactly when
it has no homology at the smooth open charts of that part.

## Main results

* `SatakeTheory.mem_zeroCrystals_iff_vanishesOn`: supports.
-/

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry DerivedGeometry.Prestack
  LanglandsTheory LanglandsTheory.CrystalPoint
open LanglandsTheory.Kashiwara (zeroCrystals)

namespace SatakeTheory

/-- **Supports of crystals are seen at the smooth open charts.** -/
theorem mem_zeroCrystals_iff_vanishesOn {k : Type u} [Field k] [CharZero k]
    {W : (smoothSeparatedFiniteType k).FullSubcategory} (U : W.obj.left.Opens)
    {F : (QCoh (schemePrestack W.obj).deRham : SSet.{u + 1}) _⦋0⦌} :
    F ∈ zeroCrystals (schemePrestack W.obj) {a | Set.range a.2.left ⊆ U} ↔ VanishesOn U F := by
  refine ⟨fun hF c _ _ hcU n => homologyVanishes_of_mem_zeroCrystals hF ?_ n, fun hF =>
    Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes F fun y hy => hF.homologyVanishes hy⟩
  rw [classicalPointAt_dgPoint, Set.mem_ofPred_eq, range_ofReductionPoint]
  exact hcU

end SatakeTheory
