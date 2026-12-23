import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CommutatorIntegrals
import Canon.Lemmas.MainEquivalence.Deformations.StrictSquares

/-!
# Operators at one point, seen at the first of several points

A sheaf on local systems has a map with coefficients over one point of the curve.  It gives such a
map over several points, at the first of them.  If an operator is the integral of the former over
the curve, then it is the integral of the latter over the first point.

## Main definitions and results

* `SatakeTheory.MainEquivalence.firstOperator`: the map over several points.
* `SatakeTheory.MainEquivalence.oneHomology`, `SatakeTheory.MainEquivalence.oneCoefficients`
* `SatakeTheory.MainEquivalence.isUniversalArrowTo_oneHomology`: **the homology of the curve.**
* `SatakeTheory.MainEquivalence.integratesTo_firstOperator`: the integral over the first point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack ClassicalLanglands
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- A map with coefficients over one point, at the first of several points. -/
def firstOperator (m : ℕ) {C : sheafColours (spreadPrestack X W (Labels.{u} 0))}
    {Y : sheafColours (localSystems X W)}
    (β : (colourPullback (forgetTuple X W PUnit)).obj Y ⟶
      (colourPullback (forgetTuple X W PUnit)).obj Y ⊗ (atOnePoint X W).obj C) :
    (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj Y ⟶
      (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj Y ⊗
        (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
          ((atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj C) :=
  eqToHom (colourPullback_obj_comp (tupleChange_forgetTuple X W _) Y).symm ≫
    withCoefficients (colourPullback (firstLabel X W m)) β
      (eqToHom (tupleChange_atOnePoint X W (⟨0⟩ : Labels.{u} (m + 1)) C)) ≫
        eqToHom (colourPullback_obj_comp (tupleChange_forgetTuple X W _) Y) ▷ _

variable (X W) in
/-- The point, for local systems with one point of the curve. -/
abbrev onePoint : localSystemsWithTuples X W PUnit ⟶ tuplesDeRham X (Labels.{u} 0) :=
  withTuplesTuple X W _ ≫ tuplesDiagonal X fun _ => PUnit.unit

variable {H ℓ : sheafColours (point k)}

variable (W) in
/-- The universal map to the homology of the curve, for one point. -/
def oneHomology (h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H) :
    𝟙_ _ ⟶ (colourPullback (forgetTuple X W PUnit)).obj ((constantColour _).obj H) :=
  ε _ ≫ (colourPullback (onePoint X W)).map h ≫ eqToHom
    ((colourPullback_constantColour _ H).trans (colourPullback_constantColour _ H).symm)

variable {N : sheafColours (spreadPrestack X W (Labels.{u} 0))}
  {T : sheafColours (localSystems X W)}
  (t : (atOnePoint X W).obj N ⟶ (colourPullback (forgetTuple X W PUnit)).obj T)

variable (ℓ) in
/-- The map of coefficients, for one point. -/
def oneCoefficients : (atOnePoint X W).obj (N ⊗ (constantColour _).obj ℓ) ⟶
    (colourPullback (forgetTuple X W PUnit)).obj (T ⊗ (constantColour _).obj ℓ) :=
  δ (atOnePoint X W) _ _ ≫ (t ⊗ₘ eqToHom ((colourPullback_constantColour _ ℓ).trans
    (colourPullback_constantColour _ ℓ).symm)) ≫ μ (colourPullback (forgetTuple X W PUnit)) _ _

omit [CharZero k] in
variable (X W) in
/-- The point is the first one. -/
theorem firstLabel_onePoint (m : ℕ) : firstLabel X W m ≫ onePoint X W = firstPoint X W m := by
  have h : firstLabel X W m ≫ withTuplesTuple X W PUnit =
      withTuplesTuple X W _ ≫ tuplesDiagonal X fun _ => ⟨0⟩ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_tupleChange X W _).w)
  rw [onePoint, ← Category.assoc, h, Category.assoc, ← tuplesDiagonal_comp]
  rfl

/-- **Integrals over the first point**: maps with coefficients over one point and over several
points have the same ones. -/
theorem integratesTo_firstOperator {m : ℕ}
    {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H} {c : ℓ ⟶ H}
    {Y : sheafColours (localSystems X W)} {β : (colourPullback (forgetTuple X W PUnit)).obj Y ⟶
      (colourPullback (forgetTuple X W PUnit)).obj Y ⊗
        (atOnePoint X W).obj (N ⊗ (constantColour _).obj ℓ)} {b : Y ⟶ Y ⊗ T}
    (hβ : IntegratesTo (colourPullback (forgetTuple X W PUnit)) (oneHomology W h)
      ((constantColour _).map c) (oneCoefficients ℓ t) β b)
    (i : (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj Y =
      (colourPullback (laterLabels X W m)).obj
        ((colourPullback (forgetTuple X W (Labels.{u} m))).obj Y)) :
    IntegratesTo (colourPullback (laterLabels X W m)) (firstHomology W m h)
      ((colourPullback (forgetTuple X W (Labels.{u} m))).map ((constantColour _).map c))
      (firstCoefficients m ℓ t) (eqToHom i.symm ≫ firstOperator m β ≫ eqToHom i ▷ _)
      ((colourPullback (forgetTuple X W (Labels.{u} m))).map b ≫ δ _ _ _) := by
  obtain ⟨v, _, hv⟩ := areIdentified_atOnePoint X W (⟨0⟩ : Labels.{u} (m + 1))
  obtain ⟨e, _, he⟩ := (areIdentified_colourPullback (tupleChange_forgetTuple X W
    (laterLabel (m := m)))).trans (areIdentified_colourPullback (tupleChange_forgetTuple X W
      fun _ : PUnit => (⟨0⟩ : Labels.{u} (m + 1)))).symm
  obtain ⟨w, _, hw⟩ := areIdentified_colourPullback (firstLabel_onePoint X W m)
  exact IntegratesTo.baseChange_of_eqToHom v e w hv he hw t
    ((colourPullback_constantColour _ ℓ).trans (colourPullback_constantColour _ ℓ).symm)
    (tupleChange_atOnePoint X W (⟨0⟩ : Labels.{u} (m + 1)) N).symm
    ((colourPullback_obj_comp (tupleChange_forgetTuple X W _) T).trans
      (colourPullback_obj_comp (tupleChange_forgetTuple X W _) T).symm)
    (restrict_constantColour X W m ℓ)
    ((colourPullback_constantColour _ H).trans (colourPullback_constantColour _ H).symm)
    ((colourPullback_constantColour _ H).trans
      ((congrArg _ (colourPullback_constantColour _ H)).trans
        (colourPullback_constantColour _ H)).symm) hβ _ i _

omit [CharZero k] in
variable (X W) in
/-- Local systems with one point are pairs. -/
theorem isPullback_onePoint : IsPullback (Hom.points (onePoint X W))
    (Hom.points (forgetTuple X W PUnit)) (Hom.points (toPoint (tuplesDeRham X (Labels.{u} 0))))
      (Hom.points (toPoint (localSystems X W))) := by
  have h₁ : tuplesDiagonal X (fun _ : Labels.{u} 0 => PUnit.unit.{u + 1}) ≫
      tuplesDiagonal X (fun _ => ⟨0⟩) = 𝟙 _ :=
    (tuplesDiagonal_comp X _ _).symm.trans (tuplesDiagonal_id X)
  have h₂ : tuplesDiagonal X (fun _ => ⟨0⟩) ≫
      tuplesDiagonal X (fun _ : Labels.{u} 0 => PUnit.unit.{u + 1}) = 𝟙 _ :=
    (tuplesDiagonal_comp X _ _).symm.trans ((congrArg (tuplesDiagonal X)
      (funext fun ⟨_⟩ => congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _))).trans
        (tuplesDiagonal_id X))
  have : IsIso (Hom.points (tuplesDiagonal X fun _ : Labels.{u} 0 => PUnit.unit.{u + 1})) :=
    ⟨_, congrArg Hom.points h₁, congrArg Hom.points h₂⟩
  have h₃ : IsPullback (Hom.points (tuplesDiagonal X fun _ : Labels.{u} 0 => PUnit.unit.{u + 1}))
      (Hom.points (toPoint _)) (Hom.points (toPoint _)) (𝟙 _) :=
    .of_horiz_isIso ⟨congrArg Hom.points (toPoint_ext (_ ≫ toPoint _) (toPoint _ ≫ 𝟙 _))⟩
  exact (isPullback_forgetTuple X W PUnit).flip.paste_horiz h₃

variable [IsProper X.hom] {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H}

/-- **The homology of the curve**, for one point. -/
theorem isUniversalArrowTo_oneHomology (hh : (constantColour _).IsUniversalArrowTo h)
    (M : sheafColours (localSystems X W)) :
    (colourPullback (forgetTuple X W PUnit)).IsUniversalArrowTo ((ρ_ _).inv ≫
      (colourPullback (forgetTuple X W PUnit)).obj M ◁ oneHomology W h ≫ μ _ M _) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_onePoint X W).w))
  have h₁ := isUniversalArrowTo_whiskerLeft_unit (ε (colourPullback (onePoint X W)))
    (isUniversalArrowTo_pullback_tensor (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
      isUniversallyLeftAdjointable_projectiveLine (Labels.{u} 0))
        (tuplesDeRham X (Labels.{u} 0)).property (isPullback_onePoint X W)
          (fun A => ⟨_, he A⟩) hh M)
  rw [he] at h₁
  exact h₁

end SatakeTheory.MainEquivalence
