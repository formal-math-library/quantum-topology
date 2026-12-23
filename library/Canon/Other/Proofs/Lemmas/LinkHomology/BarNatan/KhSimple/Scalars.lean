import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Homogeneous

/-!
# Multiples of cobordisms made of discs

Only zero kills a cobordism made of discs, by Khovanov's TQFT on its boundary curves.
-/

namespace Canon.BarNatan

open CategoryTheory

variable {n : ℕ}

namespace UndottedCob

variable {k : Type*} [CommRing k]

/-- Only zero kills discs. -/
theorem eq_zero_of_smul_ofCobordism {X Y : UndottedCob k n}
    {f : Cobordism X.smoothing Y.smoothing} (hf : f.IsDiscs) {c : k}
    (h : c • (ofCobordism f hf.isUndotted : X ⟶ Y) = 0) : c = 0 :=
  hf.eq_zero_of_smul (congrArg Subtype.val h)

end UndottedCob

end Canon.BarNatan
