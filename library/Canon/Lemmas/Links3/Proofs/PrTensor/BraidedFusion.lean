/-
Braided fusion categories of the Morita 4-category.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.Published3.BraidedMorita.BraidedFusion

/-!
# Braided fusion categories among braided tensor categories

The proofs describe the braided fusion categories among the braided tensor categories as the
ind-completions of fusion categories, by their compact objects.  They are the official braided
fusion categories of the presentable setting.

## Main results

* `Published3.Links.BraidedFusion.isBraidedFusion_iff`: the two notions agree.
-/

open Canon.Bridge.PrTensorCells BraidedDualizability

universe u

namespace Published3.Links.BraidedFusion

variable {k : Type u} [Field k]

/-- A braided tensor category is a braided fusion category exactly when it is one in the presentable
setting. -/
theorem isBraidedFusion_iff (A : Canon.BraidedTensorCat.{u, u, u + 1} k) :
    A.IsBraidedFusion ↔ Published3.IsBraidedFusion (brBack A) :=
  (Closure.isObj_iff (brBack A)).symm

end Published3.Links.BraidedFusion
