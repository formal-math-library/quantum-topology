import Canon.Lemmas.Supplements.Mellit.AlternatingMaps
import Canon.Lemmas.Supplements.Mellit.LiteralExt

/-!
# Triply graded homology with the `Ext` over the symmetric polynomials

Let `R = k[x_1, …, x_n]` and let `R^S` be the symmetric polynomials. The first page of Mellit's
paper names as the Hochschild cohomology of a bimodule the groups `Ext` of `R` by it over
`R ⊗_{R^S} R`. The second page, and everything that follows in the paper, computes it with a complex
that is no resolution of `R` over this ring. This file defines the triply graded homology that the
first page names.

## Main definitions

* `Supplements.Mellit.literalComplex M`: the terms of a complex `M` of bimodules as a complex of
  modules over `R ⊗_{R^S} R`.
* `Supplements.Mellit.literalHHH M j b`: the homology of the complex of the groups `Ext` of `R` by
  these terms.
-/

open CategoryTheory Abelian Soergel Soergel.BimoduleComplex

noncomputable section

namespace Supplements.Mellit

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

attribute [local instance] bimoduleRingModule balancedModule isScalarTower_bimoduleRing
  isScalarTower_balancedPart isScalarTower_mellitRing

/-- The term of `M` in homological degree `b`, or rather the elements on which the symmetric
polynomials act alike from both sides, as a module over `R ⊗_{R^S} R`. -/
def literalTerm (b : ℤ) : Submodule (BimoduleRing k n) M.balancedPart where
  carrier := {m | (m : M.carrier) ∈ M.balancedTerm b}
  add_mem' hm hm' := (M.balancedTerm b).add_mem hm hm'
  zero_mem' := (M.balancedTerm b).zero_mem
  smul_mem' s m hm := by
    obtain ⟨a, rfl⟩ := toBimoduleRing_surjective k n s
    induction a using MellitRing.induction_on with
    | tmul f g => exact M.lact_mem_balancedTerm b f (M.ract_mem_balancedTerm b g hm)
    | add a a' h h' =>
      rw [map_add, add_smul]
      exact (M.balancedTerm b).add_mem h h'

/-- The terms of `M` as a complex of modules over `R ⊗_{R^S} R`. -/
def literalComplex : CochainComplex (ModuleCat.{0} (BimoduleRing k n)) ℤ :=
  CochainComplex.of (fun b => ModuleCat.of (BimoduleRing k n) (literalTerm M b))
    (fun b => ModuleCat.ofHom
      { toFun m := ⟨M.balancedD m.1, M.d_mem_balancedTerm (m := m.1.1) rfl m.2⟩
        map_add' m m' := Subtype.ext (map_add M.balancedD m.1 m'.1)
        map_smul' s m := by
          obtain ⟨a, rfl⟩ := toBimoduleRing_surjective k n s
          exact Subtype.ext (balancedD_smul M a m.1) })
    fun b => ModuleCat.hom_ext (LinearMap.ext fun m =>
      Subtype.ext (Subtype.ext (M.d_d_apply m.1.1)))

/-- The triply graded homology of `M` with the `Ext` of the first page of Mellit's paper: the
homology, in homological degree `b`, of the complex of the groups `Ext` of degree `j` of `R` by the
terms of `M`, over the tensor product `R ⊗_{R^S} R` over the symmetric polynomials. -/
def literalHHH (j : ℕ) (b : ℤ) : AddCommGrpCat.{0} :=
  (((extFunctorObj (unitModule k n) j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (literalComplex M)).homology b

end Supplements.Mellit

end
