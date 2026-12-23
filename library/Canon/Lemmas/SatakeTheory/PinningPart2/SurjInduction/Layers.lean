import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.Classes
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Reaching along layers, and descending along a line of classes

The parts of a closed set over the strata of another space are strata. So a class reaches the
classes with supports in the closed set when it does so on each part and parity holds there. If a
class `w` of a module reaches them and spans the classes of its degree with a non-zero `v ; f`,
so does `v`.

## Main results

* `SatakeTheory.reaches_of_layers`
* `SatakeTheory.Reaches.of_line`
-/

noncomputable section

universe s t u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace
open LanglandsStatement LanglandsStatement.Strata LanglandsSatake

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

section Layers

variable {X X' : TopCat.{u}} {Λ : Type s} [PartialOrder Λ] (S : Strata X Λ) (g : C(X', X))
  {K : Set X'} (hK : IsClosed K)

/-- The parts of a closed set over strata, as strata. -/
def layerStrata : Strata X' Λ where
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
    (hpar : ∀ a ∈ C, ∀ q, Odd (q + e) → Subsingleton (Ext ((extendByZero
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

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {k : Type t} [Field k] [Linear k (SheafOfModules.{u} R)] {Z : Set X} {hZ : IsLocallyClosed Z}
  {B M N Y : SheafOfModules.{u} R} {p : ℕ}

/-- **A class reaches as soon as its image and a reaching class lie on one line.** -/
theorem Reaches.of_line {w : Ext B N p} (h : Reaches hZ w Y) {v : Ext B M p} {f : M ⟶ N}
    (hne : v.comp (Ext.mk₀ f) (add_zero p) ≠ 0) (hline : Module.finrank k (Ext B N p) = 1) :
    Reaches hZ v Y := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hline w
  refine Reaches.of_comp (f := c • f) ?_
  rw [Ext.mk₀_smul, Ext.comp_smul, hc]
  exact h

end SatakeTheory

end
