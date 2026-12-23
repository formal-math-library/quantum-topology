import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartBicone

/-!
# Universal families and refined parts

When every part is the union of finer parts of its degree, the families with the degrees of the
parts are those with the degrees of the finer parts. So a family universal for the ones is
universal for the others, and by `isIso_homology_of_bijOn` has an adjunct invertible on cohomology
in degree zero for both.

## Main results

* `LanglandsSatake.mem_partsClasses_partBicone_refine`
-/

noncomputable section

open CategoryTheory Limits

universe w u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Refine

open TopologicalSpace Opposite

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  [HasExt.{w} (SheafOfModules.{u} R)] {ι κ : Type} [Fintype ι] [Fintype κ]
  {W : ι → Opens T} (hW : ∀ i, IsClosed (W i : Set T))
  (hd : Pairwise fun i j => W i ⊓ W j = ⊥) (hc : ⨆ i, W i = ⊤)
  {W' : κ → Opens T} (hW' : ∀ i, IsClosed (W' i : Set T))
  (hd' : Pairwise fun i j => W' i ⊓ W' j = ⊥) (hc' : ⨆ i, W' i = ⊤)

include hc hc' in
/-- **Finer parts have the same families**: the unions of the parts of each degree agree as soon
as every part is the union of the finer ones over it and these have its degree. -/
theorem mem_partsClasses_partBicone_refine (under : κ → ι)
    (hsup : ∀ i, W i = ⨆ (q : κ) (_ : under q = i), W' q) {d : ι → ℤ} {d' : κ → ℤ}
    (hdeg : ∀ q, d' q = d (under q)) {M P : SheafOfModules.{u} R}
    {x : ∀ n, Abelian.Ext P M n} :
    x ∈ partsClasses (partBicone hW hd M) d P ↔ x ∈ partsClasses (partBicone hW' hd' M) d' P := by
  rw [mem_partsClasses_partBicone_iff hW hd hc, mem_partsClasses_partBicone_iff hW' hd' hc']
  refine forall_congr' fun n => ?_
  have e : (Finset.univ.filter fun i => d i = n).sup W =
      (Finset.univ.filter fun q => d' q = n).sup W' := by
    simp only [Finset.sup_eq_iSup, Finset.mem_filter, Finset.mem_univ, true_and, hsup, hdeg]
    refine le_antisymm (iSup₂_le fun i hi => iSup₂_le fun q hq => ?_) (iSup₂_le fun q hq => ?_)
    · exact le_iSup₂_of_le q (by rw [hq, hi]) le_rfl
    · exact le_iSup₂_of_le (under q) hq (le_iSup₂_of_le q rfl le_rfl)
  rw [clopenProjection_congr e (isClosed_finset_sup_opens hW _)
    (isClosed_finset_sup_opens hW' _)]

end Refine

end SatakePackage.LanglandsSatake

end
