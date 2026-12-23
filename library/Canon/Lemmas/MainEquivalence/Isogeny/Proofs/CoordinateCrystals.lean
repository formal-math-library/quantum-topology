import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.PointsDescend
import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineFibres
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.FieldHomotopies
import Canon.Lemmas.MainEquivalence.Isogeny.CoordinateSpace
import Canon.Lemmas.SatakeTheory.CrystalMaps.FamilyPoints
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ToElements

/-!
# Crystals on chains of modifications with a point of affine space

Pullback of crystals from the chains over an operation to the chains with a point of affine space is
fully faithful.  Let a map from the latter be constant, up to isomorphism, on the affine space of
each chain over an algebraically closed field.  Then inverse images of crystals along it come from
the chains.

## Main results

* `MainEquivalence.full_and_faithful_elementForget`
* `MainEquivalence.nonempty_sheafPullback_iso_withZero`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement SatakeTheory
  SatakeTheory.MainEquivalence SSet SatakeTheory.LocalHecke LanglandsTheory LanglandsTheory.Hecke
  HopfAlgebra
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj deRhamMap)
open DerivedGeometry.Prestack (sheafPullback)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Points

variable [IsProper X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (n : ℕ)
  (ρ : FactorisationOperation.{u + 1})

/-- The chains over an operation with coordinates. -/
def toCoordinates : (elementsPrestack (localFibre hL ρ) (families ((localFibre hL ρ).p ⋙
      forget (CommAlgCat.{u} k)) (Fin n))).toBasedCategory ⥤ᵇ
    (elementFibre hL (chainCoordinates k H X n) ρ).toBasedCategory :=
  toElementFibre (elementsProj _ _) (fun z => ULift.up z.2) fun _ _ m => ULift.ext _ _ m.2

instance isEquivalence_toCoordinates : (toCoordinates hL n ρ).toFunctor.IsEquivalence where
  faithful := ⟨fun h => CategoryOfElements.ext _ _ _ (Functor.Fiber.hom_ext
    (congrArg (fun m => m.1.1) h))⟩
  full := ⟨fun f => ⟨⟨(elementForget hL _ ρ).map f, congrArg ULift.down f.1.2⟩, rfl⟩⟩
  essSurj := ⟨fun b => ⟨⟨(elementForget hL _ ρ).obj b, b.1.2.down⟩, ⟨Iso.refl _⟩⟩⟩

/-- The chains over an operation with the point zero. -/
def withZero : (localFibre hL ρ).toBasedCategory ⥤ᵇ
    (elementFibre hL (chainCoordinates k H X n) ρ).toBasedCategory :=
  toElementFibre (BasedFunctor.id _) (fun _ => ULift.up 0) fun _ _ _ =>
    ULift.ext _ _ (funext fun _ => map_zero _)

/-- Coordinates multiplied by a function. -/
def scaled {A : RootedChainPoint.{u, u + 1} k H X} (s : A.chain.algebra)
    (z : (chainCoordinates k H X n).obj A) : (chainCoordinates k H X n).obj A :=
  ULift.up fun i => s * z.down i

variable {n} in
theorem map_scaled {A B : RootedChainPoint.{u, u + 1} k H X} (f : A ⟶ B) (s : A.chain.algebra)
    (z : (chainCoordinates k H X n).obj A) : (chainCoordinates k H X n).map f (scaled n s z) =
      scaled n (f.chain.map.hom s) ((chainCoordinates k H X n).map f z) :=
  ULift.ext _ _ (funext fun i => map_mul f.chain.map.hom s (z.down i))

/-- The chains with coordinates that are multiplied by a function. -/
def scaleCoordinates : (elementsPrestack (elementFibre hL (chainCoordinates k H X n) ρ)
      ((elementFibre hL (chainCoordinates k H X n) ρ).p ⋙
        forget (CommAlgCat.{u} k))).toBasedCategory ⥤ᵇ
    (elementFibre hL (chainCoordinates k H X n) ρ).toBasedCategory :=
  toElementFibre ((elementsProj _ _).comp (elementForget hL _ ρ))
    (fun z => scaled n (A := z.1.1.1) z.2 z.1.1.2) fun y _ m =>
      (map_scaled (A := y.1.1.1) m.1.1.1 y.2 y.1.1.2).trans (congrArg₂ (scaled n) m.2 m.1.1.2)

variable {hL ρ} in
/-- Equal elements give equal maps to the chains with elements. -/
theorem toElementFibre_congr {F : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1)}
    {Z : ClassicalPrestack k} {K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory}
    {e e' : ∀ z, F.obj (K.obj z).1}
    {he : ∀ ⦃y z : Z.obj⦄ (m : y ⟶ z), F.map (K.map m).1 (e y) = e z}
    {he' : ∀ ⦃y z : Z.obj⦄ (m : y ⟶ z), F.map (K.map m).1 (e' y) = e' z} (h : ∀ z, e z = e' z) :
    toElementFibre K e he = toElementFibre K e' he' := by
  obtain rfl : e = e' := funext h
  rfl

end Points

variable [CharZero k]

/-- **Pullback of crystals to the chains with coordinates** is fully faithful. -/
theorem full_and_faithful_elementForget [IsProper X.hom]
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (n : ℕ)
    (ρ : FactorisationOperation.{u + 1}) :
    (pullbackCrystals (elementForget hL (chainCoordinates k H X n) ρ)).Full ∧
      (pullbackCrystals (elementForget hL (chainCoordinates k H X n) ρ)).Faithful := by
  have := isEquivalence_pullbackCrystals (toCoordinates hL n ρ)
  obtain ⟨_, _⟩ := full_and_faithful_pullbackCrystals_of_coordinates (P := localFibre hL ρ)
    (A := families ((localFibre hL ρ).p ⋙ forget (CommAlgCat.{u} k)) (Fin n))
    (fun _ z => z) (fun _ => Function.bijective_id) fun _ _ _ => rfl
  have e : pullbackCrystals (elementForget hL (chainCoordinates k H X n) ρ) ⋙
      pullbackCrystals (toCoordinates hL n ρ) = pullbackCrystals (elementsProj _ _) :=
    pullbackCrystals_comp rfl
  have h : (pullbackCrystals (elementForget hL (chainCoordinates k H X n) ρ) ⋙
      pullbackCrystals (toCoordinates hL n ρ)).Full ∧ (pullbackCrystals (elementForget hL
        (chainCoordinates k H X n) ρ) ⋙ pullbackCrystals (toCoordinates hL n ρ)).Faithful := by
    rw [e]
    exact ⟨‹_›, ‹_›⟩
  obtain ⟨_, _⟩ := h
  exact ⟨Functor.Full.of_comp_faithful _ (pullbackCrystals (toCoordinates hL n ρ)),
    Functor.Faithful.of_comp _ (pullbackCrystals (toCoordinates hL n ρ))⟩

section Reductive

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom]
  (hH : IsReductive k H) (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (n : ℕ)
  {ρ : FactorisationOperation.{u + 1}} {W : ClassicalPrestack k}

include hH

/-- **Reduced chains with coordinates** come from algebras of finite type. -/
theorem exists_descended_coordinates (t : (elementFibre hL (chainCoordinates k H X n) ρ).obj)
    (ht : IsReduced ((elementFibre hL (chainCoordinates k H X n) ρ).p.obj t)) :
    ∃ v : (elementFibre hL (chainCoordinates k H X n) ρ).obj, Nonempty (v ⟶ t) ∧
      Algebra.FiniteType k ((elementFibre hL (chainCoordinates k H X n) ρ).p.obj v) := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨v, ⟨f⟩, hv, -⟩ := exists_rootedFibre_descend hμ
    (LanglandsSpectral.invertible_runDet_chainPoint hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P _ _ _ h => (RunMul.exists_bijective_runCompositeMap hH P h).imp fun _ hm => hm.2)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') ((elementForget hL _ ρ).obj t) ht
  let P := localFibre hL ρ
  obtain ⟨B, j, x, hj, hB⟩ := BunUnipotent.exists_isFreeExtension (P.p.obj v) n
  obtain ⟨w, m, y, hy, hm⟩ := exists_hom_of_map (W := P) (a := v) (P := fun {B} j =>
    ∃ x : Fin n → B, BunUnipotent.IsFreeExtension j x ∧ j.hom.toRingHom.FinitePresentation)
      ⟨x, hj, hB⟩
  obtain ⟨h, ⟨h₁, h₂⟩, -⟩ := hy _ (P.p.map f) t.1.2.down
  obtain ⟨g, hg, -⟩ := P.exists_factor m f h h₁.symm
  have hw := (RingHom.FiniteType.of_finitePresentation hm).comp (RingHom.finiteType_algebraMap.2 hv)
  exact ⟨(toCoordinates hL n ρ).obj ⟨w, y⟩, ⟨(toCoordinates hL n ρ).map
    (Y := ⟨(elementForget hL _ ρ).obj t, t.1.2.down⟩) ⟨g, funext fun i =>
      (congrArg (fun q => q.hom (y i)) hg).trans (h₂ i)⟩⟩,
      RingHom.finiteType_algebraMap.1 ((P.p.map m).hom.comp_algebraMap ▸ hw)⟩

/-- **Inverse images of crystals on the chains with coordinates** come from the chains. -/
theorem nonempty_sheafPullback_iso_withZero
    (b : (elementFibre hL (chainCoordinates k H X n) ρ).toBasedCategory ⥤ᵇ W.toBasedCategory)
    (hb : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {E E' : (localFibre hL ρ).obj}
      (m : E ⟶ E') (_ : E.1.chain.algebra ≅ CommAlgCat.of k K) (x : E'.1.chain.algebra),
        BunUnipotent.IsFreeExtension m.1.chain.map (fun _ : Fin 1 => x) →
          ∀ z : (elementFibre hL (chainCoordinates k H X n) ρ).obj,
            (elementForget hL _ ρ).obj z = E' → ∃ φ : b.obj z ⟶ b.obj ((withZero hL n ρ).obj E'),
              W.p.IsHomLift (𝟙 ((localFibre hL ρ).p.obj E')) φ) :
    Nonempty (sheafPullback (deRhamMap b) ≅ sheafPullback (deRhamMap
      ((elementForget hL (chainCoordinates k H X n) ρ).comp ((withZero hL n ρ).comp b)))) := by
  let T := elementFibre hL (chainCoordinates k H X n) ρ
  have h₁ : (elementsConstant T 1).comp (scaleCoordinates hL n ρ) = BasedFunctor.id _ :=
    toElementFibre_congr (K := elementForget hL (chainCoordinates k H X n) ρ)
      (he := fun y z m => (((elementsConstant T 1).comp (scaleCoordinates hL n ρ)).map m).1.2)
      (he' := fun _ _ m => m.1.2) fun z => ULift.ext _ _ (funext fun i =>
        (congrArg (· * z.1.2.down i) (map_one (algebraMap k z.1.1.chain.algebra))).trans
          (one_mul _))
  have h₀ : (elementsConstant T 0).comp (scaleCoordinates hL n ρ) =
      (elementForget hL (chainCoordinates k H X n) ρ).comp (withZero hL n ρ) :=
    toElementFibre_congr (K := elementForget hL (chainCoordinates k H X n) ρ)
      (he := fun y z m => (((elementsConstant T 0).comp (scaleCoordinates hL n ρ)).map m).1.2)
      (he' := fun y z m => (((elementForget hL (chainCoordinates k H X n) ρ).comp
        (withZero hL n ρ)).map m).1.2) fun z => ULift.ext _ _ (funext fun i =>
        (congrArg (· * z.1.2.down i) (map_zero (algebraMap k z.1.1.chain.algebra))).trans
          (zero_mul _))
  have key := nonempty_sheafPullback_elementsConstant_iso (T := T)
    (exists_descended_coordinates hH hL n) ((scaleCoordinates hL n ρ).comp b)
    fun {K} _ _ _ {t t'} m i x hx => by
      let y : (elementsPrestack T (T.p ⋙ forget (CommAlgCat.{u} k))).obj := ⟨t', x⟩
      let y₀ : (elementsPrestack T (T.p ⋙ forget (CommAlgCat.{u} k))).obj := ⟨t', (0 : T.p.obj t')⟩
      have h : (scaleCoordinates hL n ρ).obj y₀ =
          (withZero hL n ρ).obj ((elementForget hL _ ρ).obj t') :=
        Subtype.ext (congrArg (Sigma.mk t'.1.1) (ULift.ext _ _ (funext fun i =>
          zero_mul (t'.1.2.down i))))
      exact (congrArg (fun c => ∃ φ : b.obj ((scaleCoordinates hL n ρ).obj y) ⟶ b.obj c,
        W.p.IsHomLift (𝟙 (T.p.obj t')) φ) h).mpr (hb ((elementForget hL _ ρ).map m) i x hx
          ((scaleCoordinates hL n ρ).obj y) rfl)
  change Nonempty (sheafPullback (deRhamMap (((elementsConstant T 1).comp
    (scaleCoordinates hL n ρ)).comp b)) ≅ sheafPullback (deRhamMap (((elementsConstant T 0).comp
      (scaleCoordinates hL n ρ)).comp b))) at key
  rwa [h₁, h₀] at key

end Reductive

end MainEquivalence

end
