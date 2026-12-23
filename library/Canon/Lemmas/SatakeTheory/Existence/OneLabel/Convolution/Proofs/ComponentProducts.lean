/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SmoothCrystalProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LoopModules
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LoopPairing

/-!
# Products of crystals on the components of the graphs of loops

If the lifts of Satake modules to the components of the graphs of loops have dual product classes,
then their crystals have products over the compositions of graphs, linear, injective at wide levels
and associative up to constants that depend on the levels alone.

## Main definitions and results

* `SatakeTheory.satakeValue`: the crystal of a Satake object on the graphs of wide windows.

* `SatakeTheory.IsSelfDual.nonempty_loopSchemeProducts`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsSatake LanglandsSpectral
  LanglandsStatement MonoidalCategory SSet
open DerivedGeometry.Prestack (schemeDeRham QCoh underlyingPullback)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory

/-- Linear functors on full subcategories keep multiples of identities. -/
theorem lift_map_smul_id {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {Q : ObjectProperty C}
    {R : ObjectProperty D} (F : C ⥤ D) [F.Additive] [F.Linear k]
    (hF : ∀ M : Q.FullSubcategory, R (F.obj M.obj)) (M : Q.FullSubcategory) (c : k) :
    (R.lift (Q.ι ⋙ F) hF).map (c • 𝟙 M) = c • 𝟙 ((R.lift (Q.ι ⋙ F) hF).obj M) :=
  R.hom_ext ((F.map_smul c (𝟙 M.obj)).trans (congrArg (c • ·) (F.map_id M.obj)))

attribute [local instance] additiveColours isIso_compMap_app isIso_idMap_app isIso_theta
  isIso_assocM SheafOfModules.hasExt smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  MatrixRealisation.smooth_latticeAmbient

variable {k H X : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  (P : HopfAlgebra.BorelTorus k H X)
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}

variable {P} in
/-- The member of a Satake object at a level. -/
def levelMember (A : ρ.SatakeCategory P) {a b : ℕ} (h : a + satakeLevel ρ P A ≤ b) :
    (ρ.IsSatakeModule P b).FullSubcategory :=
  ⟨StableSystem.obj A.obj b, ((hasSatakeLevel_satakeLevel ρ P A).2 b (by omega)).1⟩

variable (E) in
/-- The crystal of a Satake object on the graphs of wide windows. -/
def satakeValue (A : ρ.SatakeCategory P) {a b : ℕ} (h : a + satakeLevel ρ P A ≤ b) :
    sheafColours ((schemeDeRham k).obj (graphAmbient ρ a b)) :=
  (toSheafColours _).obj ((graphCrystal ρ P E a b).obj (levelMember A h))

variable (E) in
/-- Multiplication of the crystal by constants. -/
def satakeScalar (A : ρ.SatakeCategory P) {a b : ℕ} (h : a + satakeLevel ρ P A ≤ b) (c : k) :
    satakeValue P E A h ⟶ satakeValue P E A h :=
  (toSheafColours _).map ((graphCrystal ρ P E a b).map (c • 𝟙 (levelMember A h)))

variable [MonoidalCategory (ρ.SatakeCategory P)] (hE : ∀ X, (E X).IsEquivalence)
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hp : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hext : KeepsExternalProducts E) {I : Type*} {s : I → ρ.SatakeCategory P}

include hE hloc hp hext in
/-- **Products of the crystals of Satake objects** on the components of the graphs of loops. -/
theorem IsSelfDual.nonempty_loopSchemeProducts (hρ : IsSelfDual ρ)
    (Ψ : DualProductClasses k (smoothAssociatorSystem k) (loopMult_assoc hρ) (loopDegree ρ) s
      fun i a b => (loopLift ρ a b).obj (StableSystem.obj (s i).obj b)) :
    Nonempty (SchemeProducts (PullbackComp.sheaves k) (Y := fun a b => (loopSpace ρ a b).toOver)
      (fun hab hbc => (loopMult hρ hab hbc).map) s (n := fun i => satakeLevel ρ P (s i))
      (K := fun i {a b} h => (colourPullback ((schemeDeRham k).map (loopι ρ a b).map)).obj
        (satakeValue P E (s i) h))
      fun i {a b} h c => (colourPullback ((schemeDeRham k).map (loopι ρ a b).map)).map
        (satakeScalar P E (s i) h c)) := by
  have hD {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
      graphDegree ρ b c + graphDegree ρ a b = graphDegree ρ a c + loopDegree ρ a b c := by
    have := jetsDimension_add_loopDegree (ρ := ρ) (c := c) hab
    simp only [graphDegree]
    linear_combination - this
  have hL (a b : ℕ) (M : (ρ.IsSatakeModule P b).FullSubcategory) (c : k) :
      (satakeLift ρ P a b).map (c • 𝟙 M) = c • 𝟙 ((satakeLift ρ P a b).obj M) := by
    have := smooth_graphLattice ρ a b
    have := linear_graphLift ρ a b
    exact lift_map_smul_id (graphLift ρ a b) _ M c
  exact nonempty_smoothProducts hE hloc hp hext (n := fun i => satakeLevel ρ P (s i))
    (W := graphSpace ρ) (fun a b => loopι ρ a b)
    (B := fun i a b => (graphLift ρ a b).obj (StableSystem.obj (s i).obj b)) Ψ
    (fun {a b} _ => smoothSeparated_loopSpace ρ a b) (fun h => hρ.irreducibleSpace_loopSpace h)
    (fun {a b} _ => smoothSeparated_graphAmbient ρ a b)
    (fun i {a b} h => isQuasicoherentDModule_graphLift ρ P (levelMember (s i) h).property)
    (graphDegree ρ) hD (fun i {a b} h =>
      (smoothDerivedSystem hE hloc hp hext).isValue_of_eq (P := graphSpace ρ a b)
        (smoothSeparated_graphAmbient ρ a b) (graphDegree ρ a b) (L := satakeLift ρ P a b)
        (T := DerivedCategory.singleFunctor (DModule (graphSmooth ρ a b).obj) (graphDegree ρ a b))
        (F := E (graphSmooth ρ a b)) (U := toSheafColours _) (G := graphCrystal ρ P E a b) rfl rfl
        (levelMember (s i) h) (hL a b _))

end SatakeTheory

end
