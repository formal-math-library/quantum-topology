import Canon.Lemmas.SimplicialPresheaf.SmoothGammaDay
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The globular product and functor object in one direction

An equivalence `E` of categories of shapes carries the Day convolution on `A × Γ × Q` to the one on
`A × Γ × Q'`, and the internal hom too. For `d = 1` the functor `g : Δ → Θ₁` is an equivalence, so
the globular product and the globular functor object are then the Day convolution and the internal
hom of the fibrant replacements.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory

/-- `Θ₀` has one object. -/
instance Theta.subsingleton_thetaOp_zero : Subsingleton (thetaOp 0) :=
  inferInstanceAs (Subsingleton (Discrete PUnit))

/-- `Θ₀` has no maps but the identity. -/
instance Theta.subsingleton_hom_thetaOp_zero (x y : thetaOp 0) : Subsingleton (x ⟶ y) :=
  have h (x y : Discrete PUnit.{1}) : Subsingleton (x ⟶ y) := inferInstance
  h x y

/-- For `d = 1` the functor `g` is an equivalence of `Δ` with `Θ₁`. -/
instance Theta.isEquivalence_fromMultisimplex_one : (Theta.fromMultisimplex 1).IsEquivalence where
  faithful := ⟨fun {m m'} f g h => funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Quiver.Hom.op_inj (congrArg (fun φ => φ.unop.base) h)⟩
  full := ⟨fun {m m'} φ => ⟨fun i => Fin.cases (motive := fun i => m i ⟶ m' i)
    φ.unop.base.unop (fun j => j.elim0) i,
    Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl fun _ _ _ _ =>
      (Theta.subsingleton_hom_thetaOp_zero _ _).elim _ _)⟩⟩
  essSurj := ⟨fun T => ⟨fun _ => T.unop.base.unop, ⟨eqToIso (congrArg op (by
    obtain ⟨⟨b, f⟩⟩ := T
    exact congrArg (Wreath.mk b) (funext fun _ => Subsingleton.elim _ _)))⟩⟩⟩

namespace SmoothGammaPresheaf

variable {A : Type} [SmallCategory A] {Q Q' : Type} [SmallCategory Q] [SmallCategory Q']

/-- Restriction of simplicial presheaves along a functor. -/
abbrev res {J J' : Type} [SmallCategory J] [SmallCategory J'] (F : J ⥤ J') :
    (J' ⥤ SSet.{0}) ⥤ (J ⥤ SSet.{0}) :=
  (Functor.whiskeringLeft _ _ _).obj F

variable (E : Q ⥤ Q')

/-- `(c, i, q) ↦ (c, i, E q)`. -/
abbrev reshape : (A × FinPointed) × Q ⥤ (A × FinPointed) × Q' := (𝟭 _).prod E

/-- `(c, (i, j), q) ↦ (c, (i, j), E q)`. -/
abbrev reshapePairs :
    (A × (FinPointed × FinPointed)) × Q ⥤ (A × (FinPointed × FinPointed)) × Q' :=
  (𝟭 _).prod E

variable [E.IsEquivalence]

instance : (reshape (A := A) E).IsEquivalence :=
  (Equivalence.prod (.refl (C := A × FinPointed)) E.asEquivalence).isEquivalence_functor

instance : (reshapePairs (A := A) E).IsEquivalence :=
  (Equivalence.prod (.refl (C := A × (FinPointed × FinPointed)))
    E.asEquivalence).isEquivalence_functor

/-- Right Kan extension along an equivalence of shapes commutes with restriction along the smash
product. -/
def ranResIso : (reshape E).ran ⋙ res (smashPairs Q') ≅
    res (smashPairs (A := A) Q) ⋙ (reshapePairs E).ran :=
  have := ((reshapePairs (A := A) E).ranAdjunction
    SSet.{0}).isEquivalence_right_of_isEquivalence_left
  have := ((reshape (A := A) E).ranAdjunction SSet.{0}).isEquivalence_right_of_isEquivalence_left
  Functor.isoWhiskerLeft ((reshape E).ran ⋙ res (smashPairs Q'))
      (asIso ((reshapePairs E).ranAdjunction SSet.{0}).unit) ≪≫
    Functor.isoWhiskerRight (asIso ((reshape E).ranAdjunction SSet.{0}).counit)
      (res (smashPairs Q) ⋙ (reshapePairs E).ran)

/-- Left Kan extension along the smash product commutes with restriction along an equivalence of
shapes. -/
def lanResIso : (smashPairs Q').lan ⋙ res (reshape (A := A) E) ≅
    res (reshapePairs E) ⋙ (smashPairs Q).lan :=
  Adjunction.leftAdjointUniq
    (((smashPairs Q').lanAdjunction SSet.{0}).comp ((reshape E).ranAdjunction SSet.{0}))
    ((((reshapePairs E).ranAdjunction SSet.{0}).comp
      ((smashPairs Q).lanAdjunction SSet.{0})).ofNatIsoRight (ranResIso E).symm)

/-- The Day convolution carried along an equivalence of shapes. -/
def dayRanIso (B : (A × FinPointed) × Q ⥤ SSet.{0}) :
    (reshape E).ran ⋙ (dayTensor Q').obj ((reshape E).ran.obj B) ⋙ res (reshape E) ≅
      (dayTensor Q).obj B :=
  have := ((reshape (A := A) E).ranAdjunction SSet.{0}).isEquivalence_right_of_isEquivalence_left
  let ε := asIso ((reshape (A := A) E).ranAdjunction SSet.{0}).counit
  let pairs := Functor.uncurry ⋙ res (diagonalPairs Q)
  Functor.isoWhiskerLeft ((reshape E).ran ⋙ (externalProductBifunctorCurried _ _ SSet.{0}).obj
      ((reshape E).ran.obj B) ⋙ Functor.uncurry ⋙ res (diagonalPairs Q')) (lanResIso E) ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight ε ((externalProductBifunctorCurried _ _ SSet.{0}).obj
          (reshape E ⋙ (reshape E).ran.obj B) ⋙ pairs) ≪≫
        Functor.isoWhiskerRight ((externalProductBifunctorCurried _ _ SSet.{0}).mapIso (ε.app B))
          pairs) (smashPairs Q).lan

/-- The internal hom carried along an equivalence of shapes. -/
def homRanIso (B : (A × FinPointed) × Q ⥤ SSet.{0}) :
    (reshape E).ran ⋙ (internalHom Q').obj (op ((reshape E).ran.obj B)) ⋙ res (reshape E) ≅
      (internalHom Q).obj (op B) :=
  let adj := (reshape (A := A) E).ranAdjunction SSet.{0}
  have := adj.isEquivalence_right_of_isEquivalence_left
  Adjunction.rightAdjointUniq
    (((adj.toEquivalence.symm.toAdjunction.comp (dayAdjunction ((reshape E).ran.obj B))).comp
      adj).ofNatIsoLeft (dayRanIso E B)) (dayAdjunction B)

end SmoothGammaPresheaf

namespace SmoothMultisimplicialPresheaf

variable {S : Type} [SmallCategory S] {K : Precoverage S}

/-- For `d = 1` the globular product is the Day convolution of the fibrant replacements. -/
def globularProductOneIso (R : GlobularFibrantReplacement K 1)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    globularProduct R Y Z ≅
      ((SmoothGammaPresheaf.dayTensor _).obj (R.obj.obj Y)).obj (R.obj.obj Z) :=
  (SmoothGammaPresheaf.dayRanIso (Theta.fromMultisimplex 1).op (R.obj.obj Y)).app (R.obj.obj Z)

/-- For `d = 1` the globular functor object is the internal hom of the fibrant replacements. -/
def globularFunctorObjectOneIso (R : GlobularFibrantReplacement K 1)
    (Y Z : (Sᵒᵖ × FinPointed) × (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    globularFunctorObject R Y Z ≅
      ((SmoothGammaPresheaf.internalHom _).obj (op (R.obj.obj Y))).obj (R.obj.obj Z) :=
  (SmoothGammaPresheaf.homRanIso (Theta.fromMultisimplex 1).op (R.obj.obj Y)).app (R.obj.obj Z)

end SmoothMultisimplicialPresheaf

end CategoryTheory
