import Canon.Lemmas.MainEquivalence.DegreeParts.UniversalInvariants
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons

/-!
# Comparisons of modules as maps of sheaves

Objects of two families are compared in their readings.  Those over the modules are also sheaves on
spaces with points of a curve.  Comparisons of them may be maps of these sheaves, along maps of the
spaces, which commute with all maps over maps of labels.

## Main definitions

* `SatakeTheory.MainEquivalence.BundleRead.IsoModule`: an object is that of a module.
* `SatakeTheory.MainEquivalence.ComparisonMaps`: comparisons of modules as maps of sheaves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSpectral InfinityCat
open LanglandsStatement.HeckeActionOperad (moduleObject)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ 𝒵₁ 𝒵₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] [Category* 𝒵₁] [Category* 𝒵₂]
  {P₁ : 𝒴₁ ⥤ PlainOperator.{u + 1}} {P₂ : 𝒴₂ ⥤ PlainOperator.{u + 1}}
  {Q₁ : 𝒵₁ ⥤ HeckeActionOperad.{u + 1}} {Q₂ : 𝒵₂ ⥤ HeckeActionOperad.{u + 1}}
  {S₁ S₂ : PointedSpaces X} {ℰ₁ ℳ₁ ℰ₂ ℳ₂ : ℕ → Type*} [∀ n, Category* (ℰ₁ n)]
  [∀ n, Category* (ℰ₂ n)] {Z₁ : ∀ n, ℰ₁ n ⥤ FinPtd.{u + 1}} {Z₂ : ∀ n, ℰ₂ n ⥤ FinPtd.{u + 1}}
  [∀ n, Category* (ℳ₁ n)] [∀ n, Category* (ℳ₂ n)] {I₁ : ∀ n, ℳ₁ n ⥤ sheafColours (S₁.space n)}
  {I₂ : ∀ n, ℳ₂ n ⥤ sheafColours (S₂.space n)}

section

variable {𝒴 𝒵 : Type*} [Category* 𝒴] [Category* 𝒵] {P : 𝒵 ⥤ HeckeActionOperad.{u + 1}}
  {S : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (S.space n)}

/-- An object is that of a module. -/
structure BundleRead.IsoModule (T : BundleRead S P Z I) (f : 𝒴 ⥤ 𝒵) {n : ℕ} (M : ℳ n) (x : 𝒴) where
  /-- The isomorphism. -/
  iso : f.obj x ≅ (T.module n).obj M
  isHomLift_iso : P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) iso.hom

end

/-- **Comparisons of modules as maps of sheaves** on spaces with points, along maps `F` of these
spaces. -/
structure ComparisonMaps (R₁ : ImagedReadings hlift hfac (P₁ ⋙ PlainOperator.toHecke))
    (R₂ : ImagedReadings hlift hfac (P₂ ⋙ PlainOperator.toHecke)) (f₁ : 𝒴₁ ⥤ 𝒵₁) (f₂ : 𝒴₂ ⥤ 𝒵₂)
    (T₁ : BundleRead S₁ Q₁ Z₁ I₁) (T₂ : BundleRead S₂ Q₂ Z₂ I₂)
    (F : ∀ n, S₁.space n ⟶ S₂.space n) where
  /-- The map of sheaves. -/
  hom {n : ℕ} {x₁ : 𝒴₁} {x₂ : 𝒴₂} (δ : Comparison R₁ R₂ moduleOutputs x₁ x₂) {B : ℳ₁ n} {A : ℳ₂ n}
    (_ : T₁.IsoModule f₁ B x₁) (_ : T₂.IsoModule f₂ A x₂) :
    (I₁ n).obj B ⟶ (colourPullback (F n)).obj ((I₂ n).obj A)
  /-- It commutes with maps over maps of labels. -/
  comp_hom {m n : ℕ} {r : Fin m → Fin n} (hr : colourPullback (F m) ⋙ S₁.pullSheaves r =
      S₂.pullSheaves r ⋙ colourPullback (F n)) {x₁ y₁ : 𝒴₁} {x₂ y₂ : 𝒴₂}
    {δ : Comparison R₁ R₂ moduleOutputs x₁ x₂} {δ' : Comparison R₁ R₂ moduleOutputs y₁ y₂}
    {b₁ : x₁ ⟶ y₁} {b₂ : x₂ ⟶ y₂} (_ : δ.Commutes δ' b₁ b₂) {B : ℳ₁ m} {A : ℳ₂ m} {B' : ℳ₁ n}
    {A' : ℳ₂ n} (e₁ : T₁.IsoModule f₁ B x₁) (e₂ : T₂.IsoModule f₂ A x₂)
    (e₁' : T₁.IsoModule f₁ B' y₁) (e₂' : T₂.IsoModule f₂ A' y₂)
    {g₁ : (T₁.module m).obj B ⟶ (T₁.module n).obj B'}
    {g₂ : (T₂.module m).obj A ⟶ (T₂.module n).obj A'}
    (hg₁ : Q₁.IsHomLift (CommonSlots.changeLabels r).1 g₁)
    (hg₂ : Q₂.IsHomLift (CommonSlots.changeLabels r).1 g₂)
    (_ : e₁.iso.hom ≫ g₁ = f₁.map b₁ ≫ e₁'.iso.hom)
    (_ : e₂.iso.hom ≫ g₂ = f₂.map b₂ ≫ e₂'.iso.hom) :
    BundleRead.sheafHom hg₁ ≫ hom δ' e₁' e₂' =
      squareArrow hr (hom δ e₁ e₂) ≫ (colourPullback (F n)).map (BundleRead.sheafHom hg₂)

end SatakeTheory.MainEquivalence
