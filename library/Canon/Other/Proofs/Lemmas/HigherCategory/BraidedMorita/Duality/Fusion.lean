import Canon.Other.Proofs.HigherCategory.BraidedMorita.FullyDualizable
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Basic

/-!
# Duals of braided fusion categories

For a braided fusion category the duality with its braiding reverse consists of cells of the
Morita 4-category of braided fusion categories, once the two products are braided fusion.
-/

namespace Canon

universe w v u

variable {k : Type w} [Field k]

/-- The identity algebra of a braided fusion category is multifusion. -/
theorem BraidedTensorCat.IsBraidedFusion.id_isMultifusion {A : BraidedTensorCat.{w, v, u} k}
    (hA : A.IsBraidedFusion) : (CentralAlgebra.id A).IsMultifusion :=
  let ⟨h, hf⟩ := hA
  ⟨h, hf.toIsIndMultifusionCategory⟩

/-- The braiding reverse of a braided fusion category is braided fusion. -/
theorem BraidedTensorCat.IsBraidedFusion.rev {A : BraidedTensorCat.{w, v, u} k}
    (hA : A.IsBraidedFusion) : A.rev.IsBraidedFusion :=
  hA

/-- Being multifusion depends on the underlying tensor category alone. -/
theorem CentralAlgebra.IsMultifusion.of_toTensorCat_eq {A B A' B' : BraidedTensorCat.{w, v, u} k}
    {C : CentralAlgebra A B} {D : CentralAlgebra A' B'} (hC : C.IsMultifusion)
    (h : D.toTensorCat = C.toTensorCat) : D.IsMultifusion := by
  obtain ⟨T, c⟩ := D
  subst h
  exact hC

/-- The identity bimodule of a multifusion algebra is finite semisimple. -/
theorem CentralAlgebra.IsMultifusion.identityBimodule {A B : BraidedTensorCat.{w, v, u} k}
    {C : CentralAlgebra A B} (hC : C.IsMultifusion) : C.identityBimodule.IsFiniteSemisimple :=
  let ⟨h, hf⟩ := hC
  ⟨h, hf.toIsIndFiniteSemisimple⟩

/-- A braided fusion category with braided fusion products with its braiding reverse has a dual by
cells of the Morita 4-category of braided fusion categories. -/
theorem BraidedTensorCat.exists_fusionDuality {A P Q : BraidedTensorCat.{w, w, w + 1} k}
    (hA : A.IsBraidedFusion) (π : BraidedTensorCatProduct A A.rev P) (hP : P.IsBraidedFusion)
    (ρ : BraidedTensorCatProduct A.rev A Q) (hQ : Q.IsBraidedFusion) :
    ∃ D : BraidedDuality A,
      (BraidedMoritaCells.braidedFusion k).ContainsDuality D := by
  let I : CentralAlgebra A A.rev.rev := CentralAlgebra.id A
  let J : CentralAlgebra A.rev.rev A := CentralAlgebra.id A
  obtain ⟨ev, hev, hev'⟩ := π.exists_evaluation I
  obtain ⟨coev, hcoev, hcoev'⟩ := ρ.exists_coevaluation J
  have hid := hA.id_isMultifusion
  exact ⟨.ofRev π ρ ev hev coev hcoev, hA.rev, hP, hQ, hid.of_toTensorCat_eq hev',
    hid.of_toTensorCat_eq hcoev', hid, hid.identityBimodule, hid.identityBimodule, hid,
    hid.identityBimodule, hid.identityBimodule⟩

end Canon
