import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.InducedTopology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SheafOfModules
import Mathlib.AlgebraicGeometry.Sites.Proetale

/-!
# The structure sheaf on the lisse-étale site

## Main definitions

* `WebsterWilliamson.QuotientStack.LisseEtale.functionSheaf S F`: the sheaf of the functions on the
  schemes over a quotient stack.

## Main results

* `WebsterWilliamson.QuotientStack.LisseEtale.isSheaf_yoneda`: the maps to a scheme form a sheaf.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace WebsterWilliamson

/-- The functions on an affine scheme are the maps to the affine line. -/
def affineLineEquiv (A : CommRingCat.{0}) : (Spec A ⟶ Spec (.of (Polynomial ℤ))) ≃ A :=
  Spec.homEquiv.trans
    { toFun φ := φ.hom Polynomial.X
      invFun a := CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom A) a)
      left_inv φ := CommRingCat.hom_ext (Polynomial.ringHom_ext (by simp) (by simp))
      right_inv a := by simp }

theorem affineLineEquiv_map {A B : CommRingCat.{0}} (f : A ⟶ B)
    (g : Spec A ⟶ Spec (.of (Polynomial ℤ))) :
    affineLineEquiv B (Spec.map f ≫ g) = f.hom (affineLineEquiv A g) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  rw [← Spec.map_comp]
  simp [affineLineEquiv, Spec.homEquiv]

end WebsterWilliamson

namespace WebsterWilliamson.QuotientStack.LisseEtale

variable {k : Type} [Field k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- The maps to a scheme form a sheaf. -/
theorem isSheaf_yoneda (X : Scheme.{0}) :
    Presheaf.IsSheaf (lisseEtaleTopology S F) ((scheme S F).op ⋙ yoneda.obj X) :=
  (scheme S F).op_comp_isSheaf_of_isSheaf (lisseEtaleTopology S F) Scheme.etaleTopology _
    ((isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _
      (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)))

/-- The functions on the schemes over a quotient stack, as a presheaf of vector spaces. -/
def functionPresheaf : (LisseEtale S F)ᵒᵖ ⥤ ModuleCat.{0} k where
  obj p := .of k p.unop.ring
  map f := ModuleCat.ofHom f.unop.algHom.toLinearMap

/-- The functions on the schemes over a quotient stack, as a sheaf of vector spaces. -/
def functionSheaf : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} k) :=
  ⟨functionPresheaf S F, by
    let e (p : (LisseEtale S F)ᵒᵖ) :
        ((scheme S F).op ⋙ yoneda.obj (Spec (.of (Polynomial ℤ)))).obj p ≅
          (functionPresheaf S F ⋙ forget (ModuleCat k)).obj p :=
      (affineLineEquiv (.of p.unop.ring)).toIso
    refine isSheaf_of_isSheaf_forget (Presieve.isSheaf_iso _ (NatIso.ofComponents e fun f ↦ ?_)
      ((isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_yoneda S F (Spec (.of (Polynomial ℤ))))))
    ext g
    exact affineLineEquiv_map ((functions S F).map f) g⟩

end WebsterWilliamson.QuotientStack.LisseEtale
