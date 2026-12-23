import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartBicone

/-!
# Sums of parts

That an object is the sum of given parts is a property of the projections onto the parts and of
their inclusions. The extensions of a module from the disjoint closed and open parts of a cover have
it.

## Main results

* `LanglandsSatake.IsPartSum`
* `LanglandsSatake.isPartSum_extendFromOpen`
-/

noncomputable section

universe v w u

open CategoryTheory Limits TopologicalSpace ClassicalLanglands

namespace SatakePackage.LanglandsSatake

/-- `N` is the sum of the `Np i` with the projections `p` and the inclusions `s`. -/
def IsPartSum {C : Type w} [Category.{v} C] [Preadditive C] {ι : Type} (N : C) (Np : ι → C)
    (p : ∀ i, N ⟶ Np i) (s : ∀ i, Np i ⟶ N) : Prop :=
  ∃ b : Bicone Np, Nonempty b.IsBilimit ∧ b.pt = N ∧ b.π ≍ p ∧ b.ι ≍ s

/-- A module is the sum of its extensions from the parts of a cover. -/
theorem isPartSum_extendFromOpen {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {ι : Type} [Fintype ι] {W : ι → Opens T}
    (hW : ∀ i, IsClosed (W i : Set T)) (hd : Pairwise fun i j => W i ⊓ W j = ⊥)
    (hc : ⨆ i, W i = ⊤) (M : SheafOfModules.{u} R) :
    IsPartSum M (fun i => (extendFromOpen (W i) R).obj M)
      (fun i => (extendFromOpenUnit (W i) R).app M)
      (fun i => extendFromClopenSection R (hW i) M) :=
  ⟨partBicone hW hd M, ⟨isBilimitPartBicone hW hd hc M⟩, rfl, HEq.rfl, HEq.rfl⟩

end SatakePackage.LanglandsSatake

end
