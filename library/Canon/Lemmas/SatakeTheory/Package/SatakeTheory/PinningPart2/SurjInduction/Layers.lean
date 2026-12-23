import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.Classes

/-!
# Reaching along layers, and descending along a line of classes

The parts of a closed set over the strata of another space are strata. So a class reaches the
classes with supports in the closed set when it does so on each part and parity holds there. If a
class `w` of a module reaches them and spans the classes of its degree with a non-zero `v ; f`,
so does `v`.

## Main results

* `SatakeTheory.reaches_of_layers`
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe s u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

open LanglandsStatement LanglandsStatement.Strata LanglandsSatake

namespace SatakePackage.SatakeTheory

attribute [local instance] SheafOfModules.hasExt

section Layers

variable {X X' : Scheme.{u}} {Λ : Type s} [PartialOrder Λ]
  (S : Strata X.toPresheafedSpace.carrier Λ) (g : C(X', X))
  {K : Set X'} (hK : IsClosed K)

/-- The parts of a closed set over strata, as strata. -/
def layerStrata : Strata X'.toPresheafedSpace.carrier Λ where
  stratum a := g ⁻¹' S.stratum a ∩ K
  isLocallyClosed a := ((S.isLocallyClosed a).preimage g.continuous).inter hK.isLocallyClosed
  disjoint _ _ h := ((S.disjoint h).preimage g).mono Set.inter_subset_left Set.inter_subset_left
  isClosed C := by
    have h : ⋃ a ∈ C, (g ⁻¹' S.stratum a ∩ K) = g ⁻¹' S.closedUnion C ∩ K := by
      simp [Strata.closedUnion, Set.iUnion_inter]
    rw [h]
    exact ((S.isClosed_closedUnion C).preimage g.continuous).inter hK

/-- The closed unions of the parts. -/
theorem closedUnion_layerStrata (C : LowerSet Λ) :
    (layerStrata S g hK).closedUnion C = g ⁻¹' S.closedUnion C ∩ K := by
  simp [Strata.closedUnion, layerStrata, Set.iUnion_inter]

variable [Finite Λ] {R : Sheaf (Opens.grothendieckTopology X') RingCat.{u}}

/-- **The layers of a closed set over strata: parity and surjectivity on each suffice.** -/
theorem reaches_of_layers {B M Y : SheafOfModules.{u} R} {p : ℕ} (v : Ext B M p) (e : ℕ)
    (C : LowerSet Λ) (hC : K ⊆ g ⁻¹' S.closedUnion C)
    (hpar : ∀ a ∈ C, ∀ q, Odd (q + e) → Subsingleton (Ext ((zeroExtension
      (((S.isLocallyClosed a).preimage g.continuous).inter hK.isLocallyClosed)).obj M) Y q))
    (hlayer : ∀ a ∈ C,
      Reaches (((S.isLocallyClosed a).preimage g.continuous).inter hK.isLocallyClosed) v Y) :
    Reaches hK.isLocallyClosed v Y := by
  have h := reaches_closedUnion (layerStrata S g hK) v e C hpar hlayer
  have key : ∀ {Z : Set X'} (hZ : IsLocallyClosed Z), Z = K → Reaches hZ v Y →
      Reaches hK.isLocallyClosed v Y := by
    intro Z hZ hZK hr
    subst hZK
    exact hr
  exact key _ (by rw [closedUnion_layerStrata, Set.inter_eq_right.2 hC]) h

end Layers

end SatakePackage.SatakeTheory

end
