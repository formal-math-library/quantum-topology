import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LabelValues
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LabelledPoints
import Canon.Lemmas.MainEquivalence.Deformations.CoefficientSquares

/-!
# Maps with coefficients at a new point

A map with coefficients over one label gives such a map on the values of representations at a point
of a local system.  For a new point of a tuple there are maps from the coefficients and the
universal map to the homology of the curve.

## Main definitions

* `SatakeTheory.MainEquivalence.pointOperator`: maps with coefficients at a point.
* `SatakeTheory.MainEquivalence.firstHomology`, `SatakeTheory.MainEquivalence.firstCoefficients`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {m : ℕ} {H ℓ : sheafColours (point k)}

section Coefficients

variable (m)

variable (W) in
/-- The universal map to the homology of the curve, for the first point. -/
def firstHomology (h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H) :
    𝟙_ _ ⟶ (colourPullback (laterLabels X W m)).obj
      ((colourPullback (forgetTuple X W _)).obj ((constantColour _).obj H)) :=
  ε _ ≫ (colourPullback (firstPoint X W m)).map h ≫ eqToHom
    ((colourPullback_constantColour _ H).trans
      ((congrArg _ (colourPullback_constantColour _ H)).trans
        (colourPullback_constantColour _ H)).symm)

variable {N : sheafColours (spreadPrestack X W (Labels.{u} 0))}
  {T : sheafColours (localSystems X W)}
  (t : (atOnePoint X W).obj N ⟶ (colourPullback (forgetTuple X W PUnit)).obj T)

/-- A map from the values of a sheaf, at the first point. -/
def firstValue : (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
    ((atLabel ⟨0⟩).obj N) ⟶
    (colourPullback (laterLabels X W m)).obj ((colourPullback (forgetTuple X W _)).obj T) :=
  eqToHom (tupleChange_atOnePoint X W (⟨0⟩ : Labels.{u} (m + 1)) N).symm ≫ atFirstLabel m t

variable (X W) in
theorem restrict_constantColour (ℓ : sheafColours (point k)) :
    (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
      ((atLabel ⟨0⟩).obj ((constantColour _).obj ℓ)) = (colourPullback (laterLabels X W m)).obj
        ((colourPullback (forgetTuple X W _)).obj ((constantColour _).obj ℓ)) := by
  simp only [colourPullback_constantColour]

variable (ℓ) in
/-- The map of coefficients, for the first point. -/
def firstCoefficients : (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
    ((atLabel ⟨0⟩).obj (N ⊗ (constantColour _).obj ℓ)) ⟶
      (colourPullback (laterLabels X W m)).obj ((colourPullback (forgetTuple X W _)).obj T ⊗
        (colourPullback (forgetTuple X W _)).obj ((constantColour _).obj ℓ)) :=
  (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).map
      (δ (atLabel (⟨0⟩ : Labels.{u} (m + 1))) N ((constantColour _).obj ℓ)) ≫
    δ (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))) _ _ ≫
      (firstValue m t ⊗ₘ eqToHom (restrict_constantColour X W m ℓ)) ≫
        μ (colourPullback (laterLabels X W m)) _ _

end Coefficients

section Value

variable {A : Type*} [Category* A] {V : A ⥤ sheafColours (spreadPrestack X W (Labels.{u} 0))}
  {C : sheafColours (spreadPrestack X W (Labels.{u} 0))}
  (θ : ∀ U : A, (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⟶
    (atLabel (⟨1⟩ : Labels.{u} 1)).obj (V.obj U) ⊗ (atLabel (⟨0⟩ : Labels.{u} 1)).obj C)

/-- The map on a representation at a label. -/
theorem commutator_value (i : Labels.{u} m) {e : atLabel (X := X) (W := W) (⟨1⟩ : Labels.{u} 1) ⋙
      atPair i ≅ atLabel i ⋙ afterLabel X W m} (he : ∀ M, e.hom.app M = eqToHom
        (colourPullback_obj_eq (spreadDiagonal_square (newPair_comp_one i)) M)) (U : A) :
    (ColourProduct.value i U).commutator θ =
      transportedOperator e (eqToHom (atPair_atLabel_zero C i)) (θ U) := by
  have h := (afterLabel_atLabel (V.obj U) i).trans (atPair_atLabel_one (V.obj U) i).symm
  change eqToHom h ≫ withCoefficients (atPair i) (θ U) (eqToHom (atPair_atLabel_zero C i)) ≫
    eqToHom h.symm ▷ (atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj C = _
  rw [transportedOperator, he, inv_app_eq_eqToHom e (he _), withCoefficients, tensorHom_def']
  simp only [Category.assoc]

end Value

variable {A : Type*} [Category* A] {V : A ⥤ sheafColours W}
  {N : sheafColours (spreadPrestack X W (Labels.{u} 0))} {T : sheafColours (localSystems X W)}

theorem atOnePoint_labelValues (U : A) :
    (atOnePoint X W).obj ((labelValues X V).obj U) = (ColourProduct.pointValues X V).obj U :=
  colourPullback_obj_comp (by rw [Category.assoc, spreadDiagonal_entryValue]) (V.obj U)

/-- The map with coefficients on the values of a representation at a point. -/
def pointOperator {U : A} (ω : (labelValues X V).obj U ⟶ (labelValues X V).obj U ⊗ N)
    (t : (atOnePoint X W).obj N ⟶ (colourPullback (forgetTuple X W PUnit)).obj T) :
    (ColourProduct.pointValues X V).obj U ⟶ (ColourProduct.pointValues X V).obj U ⊗
      (colourPullback (forgetTuple X W PUnit)).obj T :=
  eqToHom (atOnePoint_labelValues U).symm ≫ withCoefficients (atOnePoint X W) ω t ≫
    eqToHom (atOnePoint_labelValues U) ▷ _

section Representations

/-- Maps with coefficients between the images of isomorphic functors. -/
theorem withCoefficients_of_iso {K C : Type*} [Category* K] [Category* C] [MonoidalCategory K]
    [MonoidalCategory C] {F G : K ⥤ C} [F.Monoidal] [G.Monoidal] (v : F ≅ G)
    [NatTrans.IsMonoidal v.hom] {M M' E : K} {L : C} (w : M ⟶ M' ⊗ E) (a : F.obj E ⟶ L) :
    v.inv.app M ≫ withCoefficients F w a ≫ v.hom.app M' ▷ L =
      withCoefficients G w (v.inv.app E ≫ a) := by
  have h₁ := v.inv.naturality_assoc w (δ F M' E)
  have h₂ : v.inv.app (M' ⊗ E) ≫ δ F M' E = δ G M' E ≫ (v.inv.app M' ⊗ₘ v.inv.app E) := by
    rw [← cancel_epi (μ G M' E), reassoc_of% (NatTrans.IsMonoidal.tensor (τ := v.inv) M' E)]
    simp
  have h₃ : (v.inv.app M' ⊗ₘ v.inv.app E) ≫ F.obj M' ◁ a ≫ v.hom.app M' ▷ L =
      G.obj M' ◁ (v.inv.app E ≫ a) := by
    rw [whisker_exchange, tensorHom_def_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc]
    simp
  simp only [withCoefficients, Category.assoc]
  rw [← reassoc_of% h₁, reassoc_of% h₂, h₃]

variable [MonoidalCategory A] [V.Monoidal] {U Q : A}

/-- Maps of representations give such maps. -/
theorem pointOperator_withCoefficients (w : U ⟶ U ⊗ Q) (n : (labelValues X V).obj Q ⟶ N)
    (t : (atOnePoint X W).obj N ⟶ (colourPullback (forgetTuple X W PUnit)).obj T) :
    pointOperator (withCoefficients (labelValues X V) w n) t =
      withCoefficients (ColourProduct.pointValues X V) w
        (eqToHom (atOnePoint_labelValues Q).symm ≫ (atOnePoint X W).map n ≫ t) := by
  have h₀ : (restrictToTuple X W PUnit ≫ spreadDiagonal X W fun _ => PUnit.unit) ≫
      entryValue X W (⟨0⟩ : Labels.{u} 0) = restrictToTuple X W PUnit ≫
        entryValue X W PUnit.unit := by
    rw [Category.assoc, spreadDiagonal_entryValue]
  obtain ⟨v, _, hv⟩ := (AreIdentified.assoc V _ _).trans
    ((areIdentified_colourPullback h₀).comp_left V)
  have h (M : A) : v.inv.app M = eqToHom (atOnePoint_labelValues M).symm :=
    inv_app_eq_eqToHom v (hv M).choose_spec
  have h' (M : A) : v.hom.app M = eqToHom (atOnePoint_labelValues M) := (hv M).choose_spec
  rw [pointOperator, withCoefficients_comp, ← h, ← h, ← h', withCoefficients_of_iso]

end Representations

/-- Isomorphic maps with coefficients have isomorphic images. -/
theorem withCoefficients_conj {K C : Type*} [Category* K] [Category* C] [MonoidalCategory K]
    [MonoidalCategory C] {P : K ⥤ C} [P.Monoidal] {M M' L : K} {T B : C} (b : M ⟶ M ⊗ L)
    (a : P.obj L ⟶ T) (q : M ≅ M') (x : B ≅ P.obj M) :
    (x ≪≫ P.mapIso q).hom ≫ withCoefficients P (q.inv ≫ b ≫ q.hom ▷ L) a ≫
      (x ≪≫ P.mapIso q).inv ▷ T = x.hom ≫ withCoefficients P b a ≫ x.inv ▷ T := by
  rw [← map_comp_withCoefficients, ← withCoefficients_comp_whiskerRight]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc,
    comp_whiskerRight]
  rw [← P.map_comp_assoc, Iso.hom_inv_id, P.map_id, Category.id_comp, ← comp_whiskerRight_assoc,
    ← P.map_comp, Iso.hom_inv_id, P.map_id, id_whiskerRight, Category.id_comp]

/-- The map with coefficients on the value of a representation at a label. -/
theorem exists_operator_value (i : Labels.{u} m) {U : A}
    (ω : ∀ U : A, (labelValues X V).obj U ⟶ (labelValues X V).obj U ⊗ N)
    (t : (atOnePoint X W).obj N ⟶ (colourPullback (forgetTuple X W PUnit)).obj T)
    {B : sheafColours (localSystemsWithTuples X W (Labels.{u} m))}
    (x : B ≅ (colourPullback (tupleChange X W fun _ => i)).obj
      ((atOnePoint X W).obj ((labelValues X V).obj U))) :
    ∃ j : B ≅ (ColourProduct.value i U).colour V,
      j.hom ≫ (ColourProduct.value i U).operator (fun U => pointOperator (ω U) t) ≫ j.inv ▷ _ =
        x.hom ≫ withCoefficients (colourPullback (tupleChange X W fun _ => i))
          (withCoefficients (atOnePoint X W) (ω U) t)
            (eqToHom (colourPullback_obj_comp (tupleChange_forgetTuple X W _) T)) ≫ x.inv ▷ _ :=
  ⟨_, withCoefficients_conj (withCoefficients (atOnePoint X W) (ω U) t)
    (eqToHom (colourPullback_obj_comp (tupleChange_forgetTuple X W _) T))
      (eqToIso (atOnePoint_labelValues U)) x⟩

end SatakeTheory.MainEquivalence
