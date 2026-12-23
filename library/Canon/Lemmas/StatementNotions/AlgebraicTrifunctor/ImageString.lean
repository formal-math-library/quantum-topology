/-
The image of a string of arrows under a trifunctor.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.ImageAxioms
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.ImageCells
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Maps
import Canon.Lemmas.StatementNotions.SegalNerve.Maps

/-!
# The image of a string of arrows under a trifunctor

A trifunctor takes strings of arrows to strings of arrows, and maps of strings to maps of strings.
If the pentagonator and the middle unit cells of the source lie over a string, then those of the
target lie over its image.

* `StatementNotions.AlgebraicTrifunctor.imageString`: the image of a string.
* `StatementNotions.AlgebraicTrifunctor.imageOver`: the image of a map of strings.
-/

universe w v u x w' v' u' x'

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.AlgebraicTrifunctor

open SegalTricategory

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} (G : AlgebraicTrifunctor S T obj)

/-- The comparisons of composites. -/
abbrev comp : CompComparison G.hom :=
  fun a b c => (G.χ a b c).hom

/-- The comparisons of identities. -/
abbrev unit : UnitComparison G.hom :=
  fun a => (G.ι a).hom

section Cells

variable {a b c d : S.Obj} {f₀₁ : S.Hom a b} {f₁₂ : S.Hom b c} {f₂₃ : S.Hom c d} {f₀₂ : S.Hom a c}
  {f₁₃ : S.Hom b d} {f₀₃ : S.Hom a d}

/-- The image of a comparison with the associator. -/
def imageAssoc {m₀₁₂ : compObj S.comp f₀₁ f₁₂ ⟶ f₀₂} {m₀₂₃ : compObj S.comp f₀₂ f₂₃ ⟶ f₀₃}
    {m₁₂₃ : compObj S.comp f₁₂ f₂₃ ⟶ f₁₃} {m₀₁₃ : compObj S.comp f₀₁ f₁₃ ⟶ f₀₃}
    (ω₀ : Trifunctor.AssocCell m₀₁₂ m₀₂₃ m₁₂₃ m₀₁₃) :
    Trifunctor.AssocCell (imageComp G.comp m₀₁₂) (imageComp G.comp m₀₂₃) (imageComp G.comp m₁₂₃)
      (imageComp G.comp m₀₁₃) :=
  (exists_assocCell G.comp (G.ω f₀₁ f₁₂ f₂₃) ω₀).choose

/-- The image of a comparison with the left unitor. -/
def imageLeft {e : S.Hom a a} {i : idObj S.id a ⟶ e} {m : compObj S.comp e f₀₁ ⟶ f₀₁}
    (γ₀ : Trifunctor.LeftCell i m) :
    Trifunctor.LeftCell (imageUnit G.unit i) (imageComp G.comp m) :=
  (exists_leftCell G.comp G.unit (G.γ f₀₁) γ₀).choose

/-- The image of a comparison with the right unitor. -/
def imageRight {e : S.Hom b b} {i : idObj S.id b ⟶ e} {m : compObj S.comp f₀₁ e ⟶ f₀₁}
    (δ₀ : Trifunctor.RightCell i m) :
    Trifunctor.RightCell (imageUnit G.unit i) (imageComp G.comp m) :=
  (exists_rightCell G.comp G.unit (G.δ f₀₁) δ₀).choose

/-- The image of a comparison of composites is an equivalence. -/
theorem isEquivalence_imageComp {m : compObj S.comp f₀₁ f₁₂ ⟶ f₀₂}
    (hm : Bicategory.IsEquivalence m) : Bicategory.IsEquivalence (imageComp G.comp m) :=
  (isEquivalence_hom_app (G.χ a b c) (f₀₁, f₁₂)).comp
    (SymBicatGeneral.isEquivalence_pseudofunctor_map (G.hom a c) hm)

/-- The image of a comparison of identities is an equivalence. -/
theorem isEquivalence_imageUnit {e : S.Hom a a} {m : idObj S.id a ⟶ e}
    (hm : Bicategory.IsEquivalence m) : Bicategory.IsEquivalence (imageUnit G.unit m) :=
  (isEquivalence_hom_app (G.ι a) pt).comp
    (SymBicatGeneral.isEquivalence_pseudofunctor_map (G.hom a a) hm)

end Cells

variable {n : ℕ} {v : Fin (n + 1) → S.Obj}

/-- The image of a string of arrows. -/
def imageString (σ : ArrowString S.associator S.leftUnitor S.rightUnitor v) :
    ArrowString T.associator T.leftUnitor T.rightUnitor fun i => obj (v i) where
  arr i j ij := (G.hom (v i) (v j)).obj (σ.arr i j ij)
  χ ij jk := imageComp G.comp (σ.χ ij jk)
  isEquivalence_χ ij jk := G.isEquivalence_imageComp (σ.isEquivalence_χ ij jk)
  ι i := imageUnit G.unit (σ.ι i)
  isEquivalence_ι i := G.isEquivalence_imageUnit (σ.isEquivalence_ι i)
  ω ij jk kl := G.imageAssoc (σ.ω ij jk kl)
  γ ij := G.imageLeft (σ.γ ij)
  δ ij := G.imageRight (σ.δ ij)

variable (σ : ArrowString S.associator S.leftUnitor S.rightUnitor v)

/-- The comparisons of a trifunctor over the image of a string. -/
def imageComparison : Comparison G.comp G.unit σ (G.imageString σ) where
  app _ := 𝟙 _
  χ ij jk := imageCompTri G.comp (σ.χ ij jk)
  ι i := imageUnitTri G.unit (σ.ι i)

theorem assocOver : (G.imageComparison σ).AssocOver @G.ω :=
  fun ij jk kl _ _ _ x y z => (G.imageComparison σ).assoc_of_ends G.ω_naturality (ρ_ x) (ρ_ y)
    (ρ_ z) (exists_assocCell G.comp (G.ω _ _ _) (σ.ω ij jk kl)).choose_spec

theorem leftOver : (G.imageComparison σ).LeftOver @G.γ :=
  fun ij _ x => (G.imageComparison σ).left_of_ends G.γ_naturality (ρ_ x)
    (exists_leftCell G.comp G.unit (G.γ _) (σ.γ ij)).choose_spec

theorem rightOver : (G.imageComparison σ).RightOver @G.δ :=
  fun ij _ x => (G.imageComparison σ).right_of_ends G.δ_naturality (ρ_ x)
    (exists_rightCell G.comp G.unit (G.δ _) (σ.δ ij)).choose_spec

variable {σ}

/-- The pentagonator of the target lies over the image of a string. -/
theorem pentagonatorOver_imageString (hσ : σ.PentagonatorOver S.pentagonator) :
    (G.imageString σ).PentagonatorOver T.pentagonator :=
  (G.imageComparison σ).pentagonatorOver (G.assocOver σ) (fun _ => .id _) hσ G.hta1

/-- The middle unit cells of the target lie over the image of a string. -/
theorem middleUnitOver_imageString (hσ : σ.MiddleUnitOver S.middleUnit) :
    (G.imageString σ).MiddleUnitOver T.middleUnit :=
  (G.imageComparison σ).middleUnitOver (G.assocOver σ) (fun _ => .id _) (G.leftOver σ)
    (G.rightOver σ) hσ G.hta2

end StatementNotions.AlgebraicTrifunctor
