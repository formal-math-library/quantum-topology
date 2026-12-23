import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LevelSystem
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf

/-!
# Constant Weil sheaves on charts

The constant sheaf on the charts gives the constant projective system.

## Main definitions

* `WebsterWilliamson.toSystemConstantIso`
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

variable {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M)

theorem valueMap_chartMap {p q : LisseEtale S F} {m n : ℕ} (f : p ⟶ q) (h : m ≤ n) :
    valueMap M θ (chartMap f h) = M.map (homOfLE h).op := by
  have : valueMap M θ (chartMap f h) = M.map (homOfLE h).op ≫ (θ ^ (0 : ℤ)).hom.app _ := rfl
  rw [this, zpow_zero]
  exact Category.comp_id _

theorem valueMap_chartConj (p : LisseEtale S F) (m : ℕ) :
    valueMap M θ (p.chartConj m) = θ.hom.app (op m) := by
  have : valueMap M θ (p.chartConj m) = M.map (homOfLE le_rfl).op ≫ (θ ^ (1 : ℤ)).hom.app (op m) :=
    rfl
  rw [this, zpow_one]
  exact (congrArg (· ≫ _) (M.map_id (op m))).trans (Category.id_comp _)

/-- Without equations the closed subset of a chart is the whole spectrum. -/
def locusEmpty (p : Chart S F) : p.locus ∅ ≃ₜ PrimeSpectrum p.ring where
  toFun P := P.1
  invFun P := ⟨P, fun _ h ↦ h.elim⟩

/-- The projective system of a constant sheaf on charts. -/
def levelSystemConstantIso :
    levelSystem (locallyConstantSheaf (S := S) F M θ ∅) ≅ M ⋙ Weil.constantSheaf S F R :=
  NatIso.ofComponents (fun i ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun p ↦ (LocallyConstant.congrLeftₗ (Z := M.obj i) R
      (locusEmpty (p.unop.toChart i.unop))).toModuleIso) fun {p q} f ↦ ModuleCat.hom_ext <|
        LinearMap.ext fun (s : LocallyConstant ((p.unop.toChart i.unop).locus ∅) (M.obj i)) ↦
          LocallyConstant.ext fun P ↦ by
            refine (ConcreteCategory.congr_hom (valueMap_chartMap θ f.unop le_rfl) _).trans ?_
            exact ConcreteCategory.congr_hom (M.map_id i) _)) fun {i j} h ↦
    ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun p ↦ ModuleCat.hom_ext <|
      LinearMap.ext fun (_ : LocallyConstant ((p.unop.toChart i.unop).locus ∅) (M.obj i)) ↦
        LocallyConstant.ext fun _ ↦
          ConcreteCategory.congr_hom (valueMap_chartMap θ (𝟙 p.unop) h.unop.le) _

/-- Constant Weil sheaves, on charts and as projective systems. -/
def toSystemConstantIso : (toSystem S F R).obj (locallyConstantSheaf F M θ ∅) ≅
    Weil.constantSystem S F θ :=
  ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (levelSystemConstantIso θ) (NatTrans.ext
    (funext fun i ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext <|
      LinearMap.ext fun (_ : LocallyConstant ((p.unop.toChart i.unop).locus ∅) (M.obj i)) ↦
        LocallyConstant.ext fun _ ↦
          (ConcreteCategory.congr_hom (valueMap_chartConj θ p.unop i.unop) _).symm)))))

end WebsterWilliamson
