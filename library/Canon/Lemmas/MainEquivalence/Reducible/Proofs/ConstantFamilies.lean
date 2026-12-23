import Canon.Lemmas.MainEquivalence.Kernels.Proofs.IntegralBaseChange
import Canon.Lemmas.MainEquivalence.Reducible.LabelTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PointIntegrals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.RepresentedMaps
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Labels with coefficients in a constant family

Let `σ` be a family of local systems over a prestack `T` that is trivially fibred over the point,
for example one local system over the ground field.  On the product of all local systems with `T`
the labels with coefficients in the values of `σ`, and the integral over the curve of a label with
such coefficients, are inverse images of products of labels.

## Main results

* `SatakeTheory.MainEquivalence.prop_map_pointLabels`: labels at a point.
* `SatakeTheory.MainEquivalence.prop_map_integral`: integrals.
* `SatakeTheory.MainEquivalence.prop_map_labelProducts`: products of a label and integrals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor _root_.MainEquivalence BraidRep

open SatakeTheory.Tori (universalMap)

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- The image of a monoidal property under a monoidal functor is monoidal. -/
theorem IsMonoidal.map (P : ObjectProperty C) [P.IsMonoidal] (F : C ⥤ D) [F.Monoidal] :
    (P.map F).IsMonoidal where
  prop_unit := ⟨_, P.prop_unit, ⟨(Functor.Monoidal.εIso F).symm⟩⟩
  prop_tensor := by
    rintro M M' ⟨N, hN, ⟨e⟩⟩ ⟨N', hN', ⟨e'⟩⟩
    exact ⟨_, prop_tensor hN hN', ⟨(Functor.Monoidal.μIso F N N').symm ≪≫ (e ⊗ᵢ e')⟩⟩

/-- Tensor powers of an object with a monoidal property. -/
theorem prop_tensorPow {P : ObjectProperty C} [P.IsMonoidal] {M : C} (h : P M) :
    ∀ n, P (tensorPow M n)
  | 0 => P.prop_unit
  | n + 1 => prop_tensor h (prop_tensorPow h n)

end CategoryTheory.ObjectProperty

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 : Type*} [Category* 𝒱]
  {V V' : 𝒱 ⥤ sheafColours B}

instance : (IsLabelProduct x V).IsClosedUnderIsomorphisms where
  of_iso e h := h.imp fun _ ⟨i⟩ => ⟨e.symm ≪≫ i⟩

instance : (IsLabelProduct x V).IsMonoidal where
  prop_unit := ⟨.unit, ⟨Iso.refl _⟩⟩
  prop_tensor := by
    rintro _ _ ⟨s, ⟨i⟩⟩ ⟨s', ⟨i'⟩⟩
    exact ⟨s.tensor s', ⟨i ⊗ᵢ i'⟩⟩

variable (x V) in
/-- Integrals of one label are products of labels. -/
theorem isLabelProduct_labelIntegrals (K : 𝒱 × sheafColours (schemeDeRham X)) :
    IsLabelProduct x V ((labelIntegrals V (𝟭 𝒱)).obj K) :=
  ⟨.of (.inr K), ⟨Iso.refl _⟩⟩

variable (hV : ∀ U, Nonempty (V.obj U ≅ V'.obj U)) {T : Prestack k}
  (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.proj) {σ : T ⟶ localSystems X B}

include hV hT

/-- **Labels at a point** with coefficients in a constant family. -/
theorem prop_map_pointLabels (K : _) : ((IsLabelProduct x V').map (colourPullback (prod.fst _ T)))
    ((pointLabels x V σ).obj K) := by
  obtain ⟨U, E, hE⟩ := K
  have := Tori.isEquivalence_colourPullback (f := toPoint T)
    (isPointwiseEquivalence_of_rlp (((Category.comp_id _).symm.trans
      (Hom.points_proj (toPoint T))) ▸ hT))
  obtain ⟨i⟩ := hV U
  obtain ⟨Q, ⟨j⟩⟩ := exists_labelIntegrals_iso_value x V' U
    ((colourPullback (toPoint T)).objPreimage E)
  have w : prod.fst (localSystems X B) T ≫ toPoint _ = prod.snd _ T ≫ toPoint T := toPoint_ext _ _
  let e := (colourPullback (toPoint T)).objObjPreimageIso E
  exact ⟨_, (IsLabelProduct x V').prop_of_iso j (isLabelProduct_labelIntegrals x V' (U, Q)),
    ⟨(Functor.Monoidal.μIso _ _ _).symm ≪≫ ((eqToIso (colourPullback_obj_of_comp rfl _).symm ≪≫
      (colourPullback _).mapIso i.symm) ⊗ᵢ (eqToIso (colourPullback_obj_eq w _) ≪≫
        (colourPullback (prod.snd _ T)).mapIso e))⟩⟩

/-- **Integrals** with coefficients in a constant family. -/
theorem prop_map_integral {W W' : 𝒱} {C : sheafColours (prod (localSystems X B) T)}
    {η : (colourPullback (familyValue (prod.fst _ _))).obj (V.obj W) ⊗
      (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (V.obj W') ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η) :
    ((IsLabelProduct x V').map (colourPullback (prod.fst _ T))) C := by
  have := Tori.isEquivalence_colourPullback (f := prod.snd T (schemeDeRham X))
    (isPointwiseEquivalence_of_rlp (MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback T.proj (schemeDeRham X).proj) hT))
  obtain ⟨i⟩ := hV W
  let A := (colourPullback (familyValue σ)).obj (V.obj W')
  let P := colourPullback (prod.snd T (schemeDeRham X))
  have w : prod.map (prod.snd (localSystems X B) T) (𝟙 (schemeDeRham X)) ≫ prod.snd T _ =
      prod.map (prod.fst (localSystems X B) T) (𝟙 (schemeDeRham X)) ≫ prod.snd _ _ := by
    rw [prod.map_snd, prod.map_snd]
  let τ₁ := (colourPullback (familyValue (prod.fst (localSystems X B) T))).mapIso i ≪≫
    eqToIso (colourPullback_obj_of_comp rfl (V'.obj W))
  let τ₂ := eqToIso (colourPullback_obj_of_comp (prodMap_familyValue _ σ) (V.obj W')) ≪≫
    (colourPullback (prod.map (prod.snd _ T) (𝟙 _))).mapIso (P.objObjPreimageIso A).symm ≪≫
      eqToIso (colourPullback_obj_eq w (P.objPreimage A))
  obtain ⟨θ⟩ := nonempty_iso_of_isUniversalArrowTo
    ((τ₁ ⊗ᵢ τ₂) ≪≫ Functor.Monoidal.μIso (colourPullback (prod.map _ _)) _ _) hη
      (isUniversalArrowTo_prodMap_fst (prod.fst (localSystems X B) T)
        ((integrateCurveAdjunction X _).isUniversalArrowTo_unit _))
  exact ⟨_, isLabelProduct_labelIntegrals x V' (W, P.objPreimage A), ⟨θ.symm⟩⟩

/-- **Products of a label and integrals** with coefficients in a constant family. -/
theorem prop_map_labelProducts {W W' : 𝒱} {C : sheafColours (prod (localSystems X B) T)}
    {η : (colourPullback (familyValue (prod.fst _ _))).obj (V.obj W) ⊗
      (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (V.obj W') ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η) (n : ℕ) (K : _) :
    ((IsLabelProduct x V').map (colourPullback (prod.fst _ T)))
      ((labelProducts (pointLabels x V σ) C n).obj K) :=
  have := ObjectProperty.IsMonoidal.map (IsLabelProduct x V') (colourPullback (prod.fst _ T))
  ObjectProperty.prop_tensor (prop_map_pointLabels (x := x) hV hT K)
    (ObjectProperty.prop_tensorPow (prop_map_integral (x := x) hV hT hη) n)

end SatakeTheory.MainEquivalence

end
