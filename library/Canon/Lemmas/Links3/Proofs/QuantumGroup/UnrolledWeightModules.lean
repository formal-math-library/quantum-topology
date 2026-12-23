import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.WeightModuleTensor

/-!
# Weight modules of the unrolled quantum group: twist operator, braiding and Kirby colours

The official weight modules `QuantumGroup.UnrolledSl2.WeightModuleB r` are representations of the
unrolled quantum group of `sl₂` on which `E ^ r` and `F ^ r` vanish;
`Canon.UnrolledWeightModule r` consists of modules over the quotient by these two powers.  The
functor `CGP.Bridge.toOtherModule r` restricts the action to the quotient: it keeps the spaces and
the linear maps and is an isomorphism of categories.  Along it the structures of the two categories
agree.

## Main results

* `Published3.Links.twistOperator_agreement`: the operators `θ` are equal.
* `Published3.Links.rMatrixBraidedCategory_agreement`: the braidings by the R-matrix agree.
* `Published3.Links.kirbyColour_agreement`: the Kirby colours correspond.
* `Published3.Links.deltaPlus_agreement`: the constants `Δ₊` are equal.
-/

noncomputable section

open CategoryTheory MonoidalCategory CGP.Bridge
open QuantumGroup.UnrolledSl2 (WeightModuleB)

namespace Published3.Links

variable {r : ℕ} [r.AtLeastTwo]

/-- **The twist operator.**  On every weight module, given as a module over the quotient algebra,
Ohtsuki's operator is the official ribbon operator.  Each weight module over the quotient algebra is
`moduleEquiv r X` for one `X`, and the official operator is defined for weight modules alone. -/
theorem twistOperator_agreement (X : WeightModuleB r) :
    Canon.UnrolledQuantumGroup.twistOperator (moduleEquiv r X).obj =
      WeightModuleB.ribbonOperator X :=
  twistOperator_eq X

/-- **The braiding.**  The isomorphism of the two categories of weight modules, whose comparison
maps of tensor products are identities of the spaces, carries the official braiding to the braiding
`Canon.UnrolledWeightModule.rMatrixBraidedCategory`. -/
theorem rMatrixBraidedCategory_agreement (X Y : WeightModuleB r) :
    (toOtherModule r).map (WeightModuleB.instBraidedCategory.braiding X Y).hom =
      (tensorComparison X Y).inv ≫
        (Canon.UnrolledWeightModule.rMatrixBraidedCategory.braiding
          ((toOtherModule r).obj X) ((toOtherModule r).obj Y)).hom ≫ (tensorComparison Y X).hom :=
  Functor.map_braiding (toOtherModule r) X Y

/-- **Kirby colours.**  The Kirby colour `Ω_α` over the quotient algebra is the official one, with
each weight module replaced by the corresponding module over the quotient algebra. -/
theorem kirbyColour_agreement (α : ℂ) : Canon.UnrolledWeightModule.kirbyColour r α =
    (CGP.kirbyColor r α).mapDomain (moduleEquiv r) :=
  (mapDomain_kirbyColor α).symm

variable (r) in
/-- **The constant `Δ₊`.**  The scalar by which a strand encircled by a `+1`-framed Kirby colour is
untwisted is the official closed formula, for all `r ≥ 2`. -/
theorem deltaPlus_agreement : Canon.UnrolledWeightModule.deltaPlus r = CGP.deltaPlus r :=
  deltaPlus_eq

end Published3.Links
