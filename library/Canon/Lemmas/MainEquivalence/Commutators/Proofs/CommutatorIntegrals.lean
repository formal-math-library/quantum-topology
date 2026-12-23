import Canon.Lemmas.LanglandsStatement.Proofs.TuplesAdjointable
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.GysinIntegrals
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.PointOperators
import Canon.Lemmas.MainEquivalence.Deformations.IntegralFactors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelSquares
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers

/-!
# Integrals of commutators

Let `θ` be the Gysin maps over two labels of maps `w` of representations.  By the Leibniz rule they
give a map on each product, with a new label.  Its integral over the new point is the map that the
Leibniz rule gives for `w`.  So the operators that `w` gives on integrals of products factor through
the integrals of commutators over all points.

## Main results

* `SatakeTheory.MainEquivalence.exists_integratesTo_commutator`: the integral over the new point.
* `SatakeTheory.MainEquivalence.exists_comp_commutator`: integrals over all points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack ClassicalLanglands
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {m : ℕ} {H ℓ : sheafColours (point k)} {T' : sheafColours (tuplesDeRham X (Labels.{u} 1))}
  {τ : 𝟙_ _ ⟶ T'} {χ : T' ⟶ (constantColour _).obj ℓ}
  {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H} {c : ℓ ⟶ H}
  {A : Type*} [Category* A] {V : A ⥤ sheafColours W}
  {N : sheafColours (spreadPrestack X W (Labels.{u} 0))} {T : sheafColours (localSystems X W)}
  (t : (atOnePoint X W).obj N ⟶ (colourPullback (forgetTuple X W PUnit)).obj T)
  {ω : ∀ U : A, (labelValues X V).obj U ⟶ (labelValues X V).obj U ⊗ N}
  {θ : ∀ U : A, (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⟶
    (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⊗
      (atLabel (⟨0⟩ : Labels.{u} 1)).obj (N ⊗ (constantColour _).obj ℓ)}

/-- The integral over the new point, for a representation at a label. -/
theorem integratesTo_commutator_value (i : Labels.{u} m) {U : A}
    (hd : IsUniversallyLeftAdjointable (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels 0)))
    (hc : IsDiagonalClass τ χ h c)
    (hθ : IsGysinOperator τ χ (ω U) (θ U))
    {e : afterLabel X W m ⋙ colourPullback (restrictToTuple X W (Labels.{u} (m + 1))) ≅
      colourPullback (restrictToTuple X W (Labels.{u} m)) ⋙ colourPullback (laterLabels X W m)}
    (he : ∀ M, ∃ h, e.hom.app M = eqToHom h) :
    ∃ j : (colourPullback (restrictToTuple X W (Labels.{u} m))).obj
      ((atLabel i).obj ((labelValues X V).obj U)) ≅ (ColourProduct.value i U).colour V,
      IntegratesTo (colourPullback (laterLabels X W m)) (firstHomology W m h)
        ((colourPullback (forgetTuple X W (Labels.{u} m))).map ((constantColour _).map c))
          (firstCoefficients m ℓ t)
            (transportedOperator e (𝟙 _) ((ColourProduct.value i U).commutator θ))
              (j.hom ≫ (ColourProduct.value i U).operator (fun U => pointOperator (ω U) t) ≫
                j.inv ▷ _) := by
  obtain ⟨e₁, a, r, p, _, _, he₁, ha, hr, hp⟩ := exists_identifications X W i
  obtain ⟨α, _, hα⟩ := areIdentified_atFirstPoint X W i
  obtain ⟨β, _, hβ⟩ := areIdentified_firstPoint X W i
  obtain ⟨γ, _, hγ⟩ := areIdentified_newPair X W i
  obtain ⟨j, _, hj⟩ := areIdentified_constantColour X W i
  obtain ⟨v, _, hv⟩ := areIdentified_atOnePoint X W i
  obtain ⟨κ, -, -⟩ := areIdentified_colourPullback₃
    (restrictToTuple_spreadDiagonal_spreadProj (X := X) (W := W) (newPair i))
  have hΔ := hc.injective_map hd (isPullback_doubleLabel X W i) (κ.app T')
  have hf₀ : tupleChange X W (doubleLabel i) ≫ firstLabel X W m = tupleChange X W fun _ => i :=
    (tupleChange_comp X W _ _).symm
  obtain ⟨f, -, hf⟩ := areIdentified_colourPullback hf₀
  have h₁ := IsGysinOperator.integratesTo_value e₁ e a r p j α β γ v f he₁ he ha hr hp hj hα hβ hγ
    hv hf hc hθ (hΔ _) t (tupleChange_atOnePoint X W (⟨0⟩ : Labels.{u} (m + 1)) N).symm
      ((colourPullback_obj_comp (tupleChange_forgetTuple X W _) T).trans
        (colourPullback_obj_comp (tupleChange_forgetTuple X W _) T).symm)
      (colourPullback_obj_comp (tupleChange_forgetTuple X W _) T) (restrict_constantColour X W m ℓ)
      (by simp only [colourPullback_constantColour])
  obtain ⟨_, h₂⟩ := hγ (N ⊗ (constantColour _).obj ℓ)
  rw [h₂, ← commutator_value θ i (fun M => (he₁ M).choose_spec) U] at h₁
  obtain ⟨q, hq⟩ := exists_operator_value (B := (colourPullback (restrictToTuple X W _)).obj
    ((atLabel i).obj ((labelValues X V).obj U))) i ω t (v.app _)
  refine ⟨q, Eq.mpr (congrArg (IntegratesTo _ _ _ _ _) hq) ?_⟩
  unfold firstHomology firstCoefficients firstValue atFirstLabel
  exact h₁

/-- **The integral of the commutator over the new point** is the operator that the Leibniz rule
gives. -/
theorem exists_integratesTo_commutator
    (hd : IsUniversallyLeftAdjointable (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels 0)))
    (hc : IsDiagonalClass τ χ h c)
    (hθ : ∀ U, IsGysinOperator τ χ (ω U) (θ U))
    {e : afterLabel X W m ⋙ colourPullback (restrictToTuple X W (Labels.{u} (m + 1))) ≅
      colourPullback (restrictToTuple X W (Labels.{u} m)) ⋙ colourPullback (laterLabels X W m)}
    [NatTrans.IsMonoidal e.hom] (he : ∀ M, ∃ h, e.hom.app M = eqToHom h)
    (M : ColourProduct A X (Labels.{u} m)) :
    ∃ j : (colourPullback (restrictToTuple X W (Labels.{u} m))).obj
      (M.spreadColour (labelValues X V)) ≅ M.colour V,
      IntegratesTo (colourPullback (laterLabels X W m)) (firstHomology W m h)
        ((colourPullback (forgetTuple X W (Labels.{u} m))).map ((constantColour _).map c))
          (firstCoefficients m ℓ t) (transportedOperator e (𝟙 _) (M.commutator θ))
              (j.hom ≫ M.operator (fun U => pointOperator (ω U) t) ≫ j.inv ▷ _) := by
  have := monoidalPreadditive_colours (localSystemsWithTuples X W (Labels.{u} m))
  have := additive_colourPullback (laterLabels X W m)
  have := additive_colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))
  induction M with
  | crystal P =>
    refine ⟨eqToIso (colourPullback_obj_comp ?_ P), ?_⟩
    · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (restrictToTuple_spreadProj X W _))
    · have h₁ := integratesTo_zero (R := colourPullback (laterLabels X W m))
        (h := firstHomology W m h) (c := (colourPullback (forgetTuple X W (Labels.{u} m))).map
          ((constantColour _).map c)) (u := firstCoefficients m ℓ t)
        ((colourPullback (restrictToTuple X W (Labels.{u} m))).obj
          ((ColourProduct.crystal (A := A) P).spreadColour (labelValues X V)))
        ((colourPullback (restrictToTuple X W (Labels.{u} m))).obj
          ((ColourProduct.crystal (A := A) P).spreadColour (labelValues X V)))
      convert h₁ using 1
      · rw [ColourProduct.commutator, transportedOperator, Functor.map_zero, Limits.zero_comp,
          Limits.comp_zero]
      · rw [ColourProduct.operator, Limits.zero_comp, Limits.comp_zero]
  | value i U => exact integratesTo_commutator_value t i hd hc (hθ U) he
  | tensor M N hM hN => exact exists_integratesTo_leibniz hM hN

omit [CharZero k] in
variable (X W m) in
/-- Local systems with tuples are pairs of the first point and local systems with the others. -/
theorem isPullback_laterLabels : IsPullback (Hom.points (firstPoint X W m))
    (Hom.points (laterLabels X W m)) (Hom.points (toPoint (tuplesDeRham X (Labels.{u} 0))))
      (Hom.points (toPoint (localSystemsWithTuples X W (Labels.{u} m)))) := by
  have h := (isPullback_tupleChange X W (laterLabel (m := m))).flip.paste_horiz
    (CoarseFunctor.isPullback_tuplesDiagonal_of_bijective X
      (φ := fun _ : Labels.{u} 0 => (⟨0⟩ : Labels.{u} (m + 1))) (ψ := laterLabel) ?_)
  · exact h
  · refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun ⟨i⟩ => Fin.cases ⟨.inl ⟨0⟩, rfl⟩
      (fun j => ⟨.inr ⟨j⟩, rfl⟩) i, ?_⟩
    simp [add_comm]

variable [IsProper X.hom]

/-- **The homology of the curve**, for the first point. -/
theorem isUniversalArrowTo_firstHomology (hh : (constantColour _).IsUniversalArrowTo h)
    (M : sheafColours (localSystemsWithTuples X W (Labels.{u} m))) :
    (colourPullback (laterLabels X W m)).IsUniversalArrowTo ((ρ_ _).inv ≫
      (colourPullback (laterLabels X W m)).obj M ◁ firstHomology W m h ≫ μ _ M _) := by
  have w : firstPoint X W m ≫ toPoint _ = laterLabels X W m ≫ toPoint _ := toPoint_ext _ _
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  have h₁ := isUniversalArrowTo_pullback_tensor (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine (Labels.{u} 0))
      (tuplesDeRham X (Labels.{u} 0)).property (isPullback_laterLabels X W m)
        (fun A => ⟨_, he A⟩) hh M
  have hH : (constantColour (localSystemsWithTuples X W (Labels.{u} m))).obj H =
      (colourPullback (forgetTuple X W _)).obj ((constantColour _).obj H) :=
    (colourPullback_constantColour _ H).symm
  have h₂ : ((colourPullback (firstPoint X W m)).map h ≫ e.hom.app H ≫
      (colourPullback (laterLabels X W m)).map (eqToHom hH)) ▷
        (colourPullback (laterLabels X W m)).obj M ≫ μ (colourPullback (laterLabels X W m)) _ M =
      (((colourPullback (firstPoint X W m)).map h ≫ e.hom.app H) ▷
        (colourPullback (laterLabels X W m)).obj M ≫ μ (colourPullback (laterLabels X W m)) _ M) ≫
        (colourPullback (laterLabels X W m)).map (eqToHom hH ▷ M) := by
    rw [← Category.assoc, comp_whiskerRight, Category.assoc, Category.assoc, μ_natural_left]
  have h₃ := isUniversalArrowTo_whiskerLeft_unit (ε (colourPullback (firstPoint X W m)))
    (h₂ ▸ (Functor.IsUniversalArrowTo.postcomp_iff _ _).2 h₁)
  rw [he, eqToHom_map, eqToHom_trans] at h₃
  exact h₃

variable (X) in
/-- The diagonal of the curve is universally left adjointable. -/
theorem isUniversallyLeftAdjointable_diagonal : IsUniversallyLeftAdjointable
    (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels.{u} 0)) :=
  isUniversallyLeftAdjointable_tuplesDiagonal X (AsSmall.up.map
    (⟨fun _ => ⟨0⟩, fun ⟨_⟩ => ⟨⟨0⟩, congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _)⟩⟩ :
      (⟨Labels.{u} 1⟩ : FiniteSurjections.{u}) ⟶ ⟨Labels.{u} 0⟩))

variable (X W m) in
/-- Forgetting tuples of points is universally left adjointable. -/
theorem isUniversallyLeftAdjointable_forgetTuple :
    IsUniversallyLeftAdjointable (forgetTuple X W (Labels.{u} m)) :=
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X isUniversallyLeftAdjointable_projectiveLine
    (Labels.{u} m)).of_isPullback (a := withTuplesTuple X W _) (g := toPoint (localSystems X W))
      (tuplesDeRham X (Labels.{u} m)).property (isPullback_forgetTuple X W _).flip

/-- **Operators on integrals of products** factor through integrals of commutators. -/
theorem exists_comp_commutator (hc : IsDiagonalClass τ χ h c)
    (hθ : ∀ U, IsGysinOperator τ χ (ω U) (θ U))
    (M : ColourProduct A X (Labels.{u} m)) {I F Z : sheafColours (localSystems X W)}
    {η : M.colour V ⟶ (colourPullback (forgetTuple X W (Labels.{u} m))).obj I}
    (hη : (colourPullback (forgetTuple X W (Labels.{u} m))).IsUniversalArrowTo η) {g : I ⟶ I ⊗ T}
    (hg : η ≫ withCoefficients (colourPullback (forgetTuple X W (Labels.{u} m))) g (𝟙 _) =
      M.operator (fun U => pointOperator (ω U) t) ≫ η ▷ _)
    {ζ : (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
      ((afterLabel X W m).obj (M.spreadColour (labelValues X V))) ⟶
        (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj F}
    {ζ' : (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
      ((afterLabel X W m).obj (M.spreadColour (labelValues X V)) ⊗
        (atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj (N ⊗ (constantColour _).obj ℓ)) ⟶
        (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj Z}
    (hζ' : (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).IsUniversalArrowTo ζ')
    {φ : F ⟶ Z} (hφ : ζ ≫ (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).map φ =
      (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).map (M.commutator θ) ≫ ζ') :
    ∃ (p : I ⊗ (constantColour _).obj ℓ ⟶ F) (p' : Z ⟶ I ⊗ T ⊗ (constantColour _).obj ℓ),
      p ≫ φ ≫ p' = g ▷ _ ≫ (α_ _ _ _).hom := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  obtain ⟨e, _, he⟩ := exists_colourPullback_square
    (restrictToTuple_spreadDiagonal X W (laterLabel (m := m)))
  obtain ⟨f, -, -⟩ := areIdentified_colourPullback
    (tupleChange_forgetTuple X W (laterLabel (m := m)))
  have h₁ := exists_integratesTo_commutator t (isUniversallyLeftAdjointable_diagonal X) hc hθ
    (e := e) (fun M => ⟨_, he M⟩) M
  have h₂ := isUniversalArrowTo_whiskerRight_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
    (isUniversallyLeftAdjointable_forgetTuple X W m) hη ((constantColour _).obj ℓ)
  exact exists_comp_of_integratesTo f (isUniversalArrowTo_firstHomology hc.isUniversalArrowTo) h₁ h₂
    hg hζ' hφ

end SatakeTheory.MainEquivalence
