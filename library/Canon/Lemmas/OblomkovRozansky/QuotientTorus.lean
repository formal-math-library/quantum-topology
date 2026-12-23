import Canon.Lemmas.AlgebraicGeometry.GluedSpectraAction
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.MultiplicativeGroup
import Canon.Lemmas.OblomkovRozansky.QuotientScheme
import Canon.Lemmas.OblomkovRozansky.TorusCoaction

/-!
# The action of the torus on the free flag Hilbert scheme

The torus `T_sc` acts on the stable triples and commutes with `B` there, so it acts on the free flag
Hilbert scheme.  On the affine charts the action is the coaction of the functions on the torus on
the functions that `B` fixes.

## Main definitions and results

* `OblomkovRozansky.scalingTorus`: the torus as a group scheme.
* `OblomkovRozansky.freeHilbertOver n`: the free flag Hilbert scheme over the complex numbers, with
  the instance of `ModObj` that is the action of the torus.
* `OblomkovRozansky.chartIncl`: the inclusions of the charts, which are equivariant.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MatrixFactorization

open scoped MonObj TensorProduct

namespace OblomkovRozansky

open FreeTriple GluedSpectra SpecAction ComplementaryLemmas.CameralPresentation

open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

attribute [local instance] monObjSpecOver

variable {n : ℕ} {J K : Finset (ChartIndex n)}

/-! ### The coaction on the functions on the charts -/

variable (J) in
/-- The action of `T_sc` on the functions on an intersection of charts of the quotient. -/
def quotientRep : Representation ℂ (EquivGroup Unit n 0) (quotientFunctions J) where
  toFun t := (quotientTranslate J t).toLinearMap
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun p => congrArg f.1 (by
    rw [inv_one, map_one, one_smul]))
  map_mul' s t := LinearMap.ext fun f => Subtype.ext (funext fun p => congrArg f.1 (by
    rw [mul_inv_rev, map_mul, SemigroupAction.mul_smul]))

theorem isRationalRep_quotientRep : IsRationalRep unitFunctions (quotientRep J) := fun a =>
  codRestrict_mem_regularMaps (U := Subalgebra.toSubmodule (quotientFunctions J))
    (linearMap_comp_mem_regularMaps (locusFunctions J).val.toLinearMap
      (comp_mem_regularMaps scaling (fun _ hf => mem_equivGroupRing_comp_extendHom 0 hf)
        (isRationalRep_locusRep ⟨a.1, a.2.1⟩))) fun t => (quotientTranslate J t a).2

variable (J) in
/-- The pullback of functions along the action of `T_sc`: `(ρ a)(t, p) = a (t p)`. -/
def quotientCoaction : quotientFunctions J →ₐ[ℂ] TorusRing ⊗[ℂ] quotientFunctions J :=
  torusCoactionHom (ρ := quotientRep J) isRationalRep_quotientRep
    (fun t => map_one (quotientTranslate J t)) fun t => map_mul (quotientTranslate J t)

theorem torusValue_quotientCoaction (t : EquivGroup Unit n 0) (a : quotientFunctions J) :
    torusValue t (quotientCoaction J a) = quotientTranslate J t⁻¹ a :=
  torusValue_torusCoaction isRationalRep_quotientRep t a

theorem quotientCoaction_restrict (h : J ⊆ K) (a : quotientFunctions J) :
    quotientCoaction K (quotientRestrict h a) =
      (quotientRestrict h).toLinearMap.lTensor TorusRing (quotientCoaction J a) :=
  torusValue_ext fun t : EquivGroup Unit n 0 => by
    rw [torusValue_lTensor, torusValue_quotientCoaction, torusValue_quotientCoaction]
    rfl

/-! ### The action -/

instance (J : ChartSet n) : Algebra ℂ ((quotientRings n).obj J) :=
  inferInstanceAs (Algebra ℂ (quotientFunctions J.1))

instance : IsAlgebraDiagram (quotientRings n) ℂ where
  map_algebraMap _ _ := rfl

/-- The torus `T_sc = ℂˣ × ℂˣ`. -/
def scalingTorus : Over (Spec (.of ℂ)) :=
  multiplicativeGroup ℂ ⊗ multiplicativeGroup ℂ

instance : GrpObj scalingTorus :=
  inferInstanceAs (GrpObj (multiplicativeGroup ℂ ⊗ multiplicativeGroup ℂ))

/-- The torus is the spectrum of its ring of functions. -/
def torusIso : scalingTorus ≅ specOver ℂ TorusRing :=
  productIso ℂ (LaurentPolynomial ℂ) (LaurentPolynomial ℂ)

instance : IsMonHom torusIso.hom :=
  inferInstanceAs (IsMonHom (productIso ℂ (LaurentPolynomial ℂ) (LaurentPolynomial ℂ)).hom)

/-- The action of the torus on the charts. -/
@[instance_reducible]
def chartTorusAction (J : ChartSet n) :
    ModObj scalingTorus (specOver ℂ ((quotientRings n).obj J)) :=
  letI : ModObj (specOver ℂ TorusRing) (specOver ℂ ((quotientRings n).obj J)) :=
    modObjOfCoaction (quotientCoaction J.1) (counit_torusCoaction isRationalRep_quotientRep)
      (coassoc_torusCoaction isRationalRep_quotientRep)
  Mod.scalarRestriction torusIso.hom _

attribute [local instance] chartTorusAction

theorem isModHom_restrictHom {J K : ChartSet n} (h : J ≤ K) :
    IsModHom scalingTorus (specMap (k := ℂ) (restrictHom (quotientRings n) h)) := by
  let (J : ChartSet n) : ModObj (specOver ℂ TorusRing) (specOver ℂ ((quotientRings n).obj J)) :=
    modObjOfCoaction (quotientCoaction J.1) (counit_torusCoaction isRationalRep_quotientRep)
      (coassoc_torusCoaction isRationalRep_quotientRep)
  have : IsModHom (specOver ℂ TorusRing) (specMap (k := ℂ) (restrictHom (quotientRings n) h)) :=
    ⟨coactionHom_naturality _ (quotientCoaction_restrict h)⟩
  exact Mod.scalarRestriction_hom torusIso.hom _ _ _

variable (n) in
/-- The free flag Hilbert scheme over the complex numbers. -/
def freeHilbertOver : Over (Spec (.of ℂ)) :=
  overGlued (quotientRings n) ℂ

/-- The inclusion of an intersection of charts. -/
def chartIncl (J : ChartSet n) : specOver ℂ ((quotientRings n).obj J) ⟶ freeHilbertOver n :=
  inclOver (quotientRings n) ℂ J

instance (J : ChartSet n) : IsOpenImmersion (chartIncl J).left :=
  (isOverCover_inclOver (quotientRings n) ℂ).isOpenImmersion J

theorem exists_torusAction : ∃ _ : ModObj scalingTorus (freeHilbertOver n),
    ∀ J, IsModHom scalingTorus (chartIncl (n := n) J) :=
  exists_modObj_overGlued (quotientRings n) ℂ isModHom_restrictHom

/-- **The action of `T_sc` on the free flag Hilbert scheme.** -/
instance : ModObj scalingTorus (freeHilbertOver n) :=
  exists_torusAction.choose

instance (J : ChartSet n) : IsModHom scalingTorus (chartIncl (n := n) J) :=
  exists_torusAction.choose_spec J

end OblomkovRozansky
