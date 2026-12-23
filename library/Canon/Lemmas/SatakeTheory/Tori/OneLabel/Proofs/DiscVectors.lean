import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutVectors
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LocalColour
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RootedArrow
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.UnitVectors

/-!
# The roots of the colour of a chain on the curve

For a commutative group let a chain on the curve have the trivial roots at its cuts.  Then the roots
on the disc of its colour have natural vectors of square one.  So a class on chains on discs pulls
back to the same class as the one at the unit roots.

## Main definitions and results

* `SatakeTheory.Tori.toColourDisc`: the restriction of a chain to the disc of its colour.
* `SatakeTheory.Tori.curveDisc`: the colour of a chain on the curve, without its roots.
* `SatakeTheory.Tori.pullbackClass_comp_discChain`: the comparison of classes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral SSet
open LanglandsStatement.HeckeActionOperad SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open scoped TensorProduct

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}

/-- The disc of the colour of a chain. -/
abbrev colourDisc (a : (actionFibre L e).obj) : RootedColourChain.{u, u + 1} k H X :=
  (discPoint hG s).obj ((chainColour hG e).obj a)

/-- **The restriction of a chain to the disc of its colour.** -/
def toColourDisc (a : (actionFibre L e).obj) :
    ((chainInclusion hG (mapOperation (colourAction.{u + 1} 0 e))).obj a).1 ⟶
      (colourChainInclusion χ hχ).obj (colourDisc hG a) :=
  transportHom (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG) (toActing.{u} e)
      ((chainInclusion hG _).obj a) ≫
    eqToHom (colourChainInclusion_obj_discPoint hG s ((chainColour hG e).obj a)).symm

/-- It is natural. -/
theorem toColourDisc_naturality {a b : (actionFibre L e).obj} (φ : a ⟶ b) :
    ((chainInclusion hG (mapOperation (colourAction.{u + 1} 0 e))).map φ).1 ≫ toColourDisc hG b =
      toColourDisc hG a ≫ (colourChainInclusion χ hχ).map
        ((discPoint hG s).map ((chainColour hG e).map φ)) := by
  have key : ∀ {C : Type (u + 1)} [Category.{u} C] {a b c d c' d' : C} (p : a ⟶ b) (q : b ⟶ d)
      (r : a ⟶ c) (m : c ⟶ d) (hc : c' = c) (hd : d' = d), p ≫ q = r ≫ m →
        p ≫ q ≫ eqToHom hd.symm = (r ≫ eqToHom hc.symm) ≫ eqToHom hc ≫ m ≫ eqToHom hd.symm := by
    rintro C _ a b _ _ c d p q r m rfl rfl h
    simpa using h
  rw [colourChainInclusion_map_discPoint]
  exact key _ _ _ _ (colourChainInclusion_obj_discPoint hG s ((chainColour hG e).obj a))
    (colourChainInclusion_obj_discPoint hG s ((chainColour hG e).obj b))
    ((transportTransformation (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (toActing.{u} e)).naturality
        ((chainInclusion hG _).map φ))

/-- As a map of chains with roots. -/
abbrev crossDisc (a : (actionFibre L e).obj) : RootedCrossChain χ a.1 (colourDisc hG a) :=
  toColourDisc hG a

theorem crossDisc_naturality {a b : (actionFibre L e).obj} (φ : a ⟶ b) :
    (crossDisc hG b).precomp φ.1 hχ =
      (crossDisc hG a).postcomp hχ ((discPoint hG s).map ((chainColour hG e).map φ)) :=
  toColourDisc_naturality hG φ

section Vectors

variable (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)

omit [Algebra.FiniteType k H] in
theorem isTrivialVector_cutVector {ρ : ModuleOperation.{u + 1}}
    (a : (curveFibre X (hopfGroup k H) ρ).obj) :
    IsTrivialVector t (A := ((trivialRoots t ρ).obj a).1) (cutVector t a) :=
  fun c => square_unitAt t (rootPoint_eq_sqrtSectionPoint t a c)

variable (e) in
/-- The vectors of the roots on the disc of the colour. -/
def discVector (a : (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))).obj)
    (D : RootSet (colourDisc hG ((trivialRoots t _).obj a)).colourChain.chain.operation) :
    (colourDisc hG ((trivialRoots t _).obj a)).rootModule D :=
  runVector (isTrivialVector_cutVector t a) (crossDisc hG ((trivialRoots t _).obj a)) D

/-- They are natural. -/
theorem root_discVector {a b : (curveFibre X (hopfGroup k H)
      (mapOperation (colourAction.{u + 1} 0 e))).obj} (φ : a ⟶ b)
    {D : RootSet (colourDisc hG ((trivialRoots t _).obj a)).colourChain.chain.operation}
    {E : RootSet (colourDisc hG ((trivialRoots t _).obj b)).colourChain.chain.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.operation (RootedChainPoint.Hom.chain
      ((discPoint hG s).map ((chainColour hG e).map ((trivialRoots t _).map φ))).point)) D E) :
    RootedChainPoint.Hom.root ((discPoint hG s).map
      ((chainColour hG e).map ((trivialRoots t _).map φ))).point h (discVector hG e t a D) =
        discVector hG e t b E := by
  have key : ∀ {A : RootedGlobalChain.{u, u + 1} L} {B : RootedColourChain.{u, u + 1} k H X}
      {o : ∀ c, A.rootModule c} (ho : IsTrivialVector t o) {x y : RootedCrossChain χ A B}
      (_ : x = y) D, runVector ho x D = runVector ho y D := by
    rintro A B o ho x _ rfl D
    rfl
  refine (runVector_postcomp (isTrivialVector_cutVector t a)
    (crossDisc hG ((trivialRoots t _).obj a)) hχ _ h).symm.trans ?_
  refine (key _ (crossDisc_naturality hG ((trivialRoots t _).map φ)).symm E).trans ?_
  exact runVector_precomp (isTrivialVector_cutVector t b) _ (isTrivialVector_cutVector t a) hχ _
    (fun e => rootMap_cutVector t φ e) E

end Vectors

section Classes

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Coalgebra.IsCocomm k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The vector of the root of a run has scalar one. -/
theorem isUnitVector_runVector {A : RootedGlobalChain.{u, u + 1} L} {o : ∀ c, A.rootModule c}
    (ho : IsTrivialVector t o) {B : RootedColourChain.{u, u + 1} k H X}
    (x : RootedCrossChain χ A B)
    (hχt : ∀ {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
      {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (f : CrossChain A B)
      (D : RootSet B.chain.operation) (a : f.LineRatio L D.before D.after rfl rfl),
        runScalar B.chain D (χ f D a) = f.map.hom (lineScalar t f a))
    (D : RootSet B.colourChain.chain.operation) :
    IsUnitVector (A := B.point) (runVector ho x D) := by
  have h := runScalar_square_runVector ho x hχt D
  unfold IsUnitVector
  with_reducible exact h

/-- The operation of the disc of a colour with one label. -/
abbrev discOperation : FactorisationOperation.{u + 1} :=
  LocalHecke.colourIdentity (FactorisationOperad.single.{u + 1} (heckeColour 0)) (0 : Fin 1)

variable (e) in
/-- The colour of a chain on the curve, as a chain on discs without roots. -/
abbrev curveDisc : (curveFibre X (hopfGroup k H)
    (mapOperation (colourAction.{u + 1} 0 e))).toBasedCategory ⥤ᵇ
      (OneLabel.chainsOver k H X discOperation).toBasedCategory :=
  ((trivialRoots t _).comp ((chainColour hG e).comp (discChain hL hG s))).comp
    (forgetLocalRoots hL discOperation)

include hH in
/-- **The colour of a chain on the curve has the unit roots.** -/
theorem pullbackClass_comp_discChain
    (hχt : ∀ {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
      {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (f : CrossChain A B)
      (D : RootSet B.chain.operation) (a : f.LineRatio L D.before D.after rfl rfl),
        runScalar B.chain D (χ f D a) = f.map.hom (lineScalar t f a))
    {V : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ (curveFibre X (hopfGroup k H)
      (mapOperation (colourAction.{u + 1} 0 e))).toBasedCategory)
    (c : Prestack.SheafClasses (discFibre hL).deRham) :
    Prestack.pullbackClass (ClassicalPrestack.deRhamMap (F.comp ((trivialRoots t _).comp
      ((chainColour hG e).comp (discChain hL hG s))))) c =
        Prestack.pullbackClass (ClassicalPrestack.deRhamMap (F.comp (curveDisc hL hG e t)))
          (Prestack.pullbackClass (ClassicalPrestack.deRhamMap
            (unitRoots hH discOperation hL)) c) := by
  refine pullbackClass_eq_unitRoots hH ?_ ?_ ?_ ?_ c
  · exact fun {D₁ D₂ D₃} => Grassmannian.not_isSplit_identity rfl
  · exact fun v D => discVector hG e t (F.obj v) D
  · exact fun v D => isUnitVector_runVector t (isTrivialVector_cutVector t (F.obj v)) _ hχt D
  · intro v v' φ D E h
    exact root_discVector hG t (F.map φ) h

end Classes

end SatakeTheory.Tori
