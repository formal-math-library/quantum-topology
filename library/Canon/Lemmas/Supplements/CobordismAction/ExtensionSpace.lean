import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.TotalFibre
import Canon.Lemmas.Supplements.CobordismAction.LiftSpace

/-!
# Spaces of extensions

Let `S ⟶ A ⟶ B` be maps of diagrams of spaces and `w` a homotopy coherent transformation from `B` to
`G`.  The space of extensions consists of all transformations from `A` to `G` that agree with `w` on
`S`, up to a given homotopy.  For a map `p : E ⟶ D` the space of lifts is the homotopy fibre of the
map from the space of extensions to `E` to that of extensions to `D`.

## Main definitions

* `Supplements.extensionSpace i r w`: the space of extensions.

## Main results

* `Supplements.isWeakEquivalence_liftSpace_restrict_of_extensionSpace`: if the extensions to `E`
  and those to `D` restrict by weak equivalences, then so do the lifts.
-/

universe u

open CategoryTheory Simplicial HigherCat

noncomputable section

namespace Supplements

variable {K : Type} [SmallCategory K] {E D G S A B S' A' B' : K ⥤ SSet.{u}} {i : S ⟶ A}
  {i' : S' ⟶ A'} {r : A ⟶ B} {r' : A' ⟶ B'} (s : S' ⟶ S) (a : A' ⟶ A) (b : B' ⟶ B)

/-- The space of extensions: the transformations from `A` to `G` that agree with `w` on `S`. -/
def extensionSpace (i : S ⟶ A) (r : A ⟶ B) (w : (coherentNat B G) _⦋0⦌) : SSet.{u} :=
  hoFiber (coherentNat.precomp i G) ((coherentNat.precomp (i ≫ r) G).app _ w)

/-- Extensions restrict along maps from `S' ⟶ A' ⟶ B'` to `S ⟶ A ⟶ B`. -/
def extensionSpace.restrict (h : i' ≫ a = s ≫ i) (h' : r' ≫ b = a ≫ r)
    {w : (coherentNat B G) _⦋0⦌} {w' : (coherentNat B' G) _⦋0⦌}
    (hw : (coherentNat.precomp b G).app _ w = w') :
    extensionSpace i r w ⟶ extensionSpace i' r' w' :=
  hoPullback.map (coherentNat.precomp a G) (𝟙 _) (coherentNat.precomp s G)
    (by rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, h]) (by
      rw [SSet.const_comp, Category.id_comp, ← hw, ← NatTrans.comp_app_apply,
        ← NatTrans.comp_app_apply, ← coherentNat.precomp_comp, ← coherentNat.precomp_comp,
        Category.assoc, h', ← Category.assoc, ← Category.assoc, h])

variable (p : E ⟶ D)

/-- Let the extensions to `E` of a transformation `z`, and those to `D` of its composite with `p`,
restrict by weak equivalences.  Then so do the lifts of `z` along `p`. -/
theorem isWeakEquivalence_liftSpace_restrict_of_extensionSpace
    (hE : ∀ k, SSet.KanComplex (E.obj k)) (hD : ∀ k, SSet.KanComplex (D.obj k))
    (h : i' ≫ a = s ≫ i) (h' : r' ≫ b = a ≫ r) {z : (coherentNat B E) _⦋0⦌}
    {z' : (coherentNat B' E) _⦋0⦌} (hz : (coherentNat.precomp b E).app _ z = z')
    {y : (coherentNat B D) _⦋0⦌} (hy : (coherentNat.postcomp B p).app _ z = y)
    {y' : (coherentNat B' D) _⦋0⦌} (hy' : (coherentNat.precomp b D).app _ y = y')
    (h₁ : IsWeakEquivalence (extensionSpace.restrict s a b h h' hz))
    (h₂ : IsWeakEquivalence (extensionSpace.restrict s a b h h' hy')) :
    IsWeakEquivalence (liftSpace.restrict p s a b h h' hz) := by
  have k₁ (F : K ⥤ SSet.{u}) : SSet.KanComplex (coherentNat F E) :=
    coherentNat.kanComplex_of_kanComplex hE
  have k₂ (F : K ⥤ SSet.{u}) : SSet.KanComplex (coherentNat F D) :=
    coherentNat.kanComplex_of_kanComplex hD
  have hx {S A B : K ⥤ SSet.{u}} (i : S ⟶ A) (r : A ⟶ B) (z : (coherentNat B E) _⦋0⦌) :
      (SSet.const ((coherentNat.precomp r E).app _ z) : Δ[0] ⟶ _) ≫ coherentNat.precomp i E =
        SSet.const ((coherentNat.precomp (i ≫ r) E).app _ z) := by
    rw [SSet.const_comp, ← NatTrans.comp_app_apply, ← coherentNat.precomp_comp]
  have hv {S A B : K ⥤ SSet.{u}} (i : S ⟶ A) (r : A ⟶ B) (z : (coherentNat B E) _⦋0⦌) :
      (SSet.const ((coherentNat.precomp r E).app _ z) : Δ[0] ⟶ _) ≫
          coherentNat.postcomp A p ≫ coherentNat.precomp i D =
        SSet.const ((coherentNat.precomp (i ≫ r) D).app _
          ((coherentNat.postcomp B p).app _ z)) := by
    rw [coherentNat.precomp_postcomp, ← Category.assoc, hx, SSet.const_comp,
      ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, coherentNat.precomp_postcomp]
  refine isWeakEquivalence_totalFibre (coherentNat.precomp_postcomp i p).symm
    (coherentNat.precomp_postcomp i' p).symm _ (coherentNat.precomp_postcomp a p) _ _
    (c := SSet.const ((coherentNat.precomp r E).app _ z))
    (c' := SSet.const ((coherentNat.precomp r' E).app _ z')) ?_ (SSet.const_comp _ _)
    (SSet.const_comp _ _) (hx i r z) (hx i' r' z') (hy ▸ hv i r z) ?_ h₁ h₂ _ _
  · rw [hx, ← h', ← hz, coherentNat.precomp_comp, NatTrans.comp_app_apply]
  · rw [hv, ← hy', ← hy, ← hz, ← NatTrans.comp_app_apply (coherentNat.precomp b E),
      ← coherentNat.precomp_postcomp, NatTrans.comp_app_apply]

end Supplements

end
