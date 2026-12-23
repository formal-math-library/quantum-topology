import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.Unique
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ComoduleSheaf
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorRetract
import Canon.Lemmas.SatakeTheory.Existence.Representations.PowerComodule
import Canon.Lemmas.SatakeTheory.Existence.Representations.TupleAlgebra
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.WholeClasses
import Canon.Lemmas.SatakeTheory.Unique.Proofs.ClassifyingSheaves
import Canon.Lemmas.SatakeTheory.Unique.Proofs.DegreeZeroTensor
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationSheaf

/-!
# Sheaves of exterior products

Representations of `G` give sheaves on a classifying stack `pt/G`, and their tensor products have
products of classes.  The power `(pt/G)ⁿ⁺¹` is a classifying stack of `Gⁿ⁺¹`, whose representations
are retracts of exterior products if `G` is connected reductive.  So a sheaf of a representation of
`Gⁿ⁺¹` is a retract of one whose class is a product of classes from the factors.

## Main results

* `SatakeTheory.exists_representationFunctor`: representations as sheaves, as a functor.
* `SatakeTheory.exists_representationClass`: classes of tensor products.
* `SatakeTheory.exists_retract_exteriorClass`: sheaves on the power as retracts.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors LanglandsStatement
  LanglandsTheory SatakeTheory.RepValue LanglandsSpectral.LineBundleMaps
open DerivedGeometry.ClassicalPrestack (animatedPointsMap classifyingHom)
open SSet.Truncated (mapHomotopyCategory)
open scoped TensorProduct

namespace SatakeTheory

/-- An invariant that is multiplicative in products of objects. -/
theorem map_foldr_ofFn {C : Type*} [Category C] [MonoidalCategory C] {M : Type*} [CommMonoid M]
    {χ : C → M} (hiso : ∀ {X Y}, (X ≅ Y) → χ X = χ Y) (hmul : ∀ X Y, χ (X ⊗ Y) = χ X * χ Y)
    {n : ℕ} (A : Fin (n + 1) → C) :
    χ ((List.ofFn A).foldr (· ⊗ ·) (𝟙_ C)) = ∏ i, χ (A i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_one]
    exact hiso (ρ_ (A 0))
  | succ n ih =>
    rw [List.ofFn_succ, Fin.prod_univ_succ, ← ih]
    exact hmul _ _

variable {k : Type u} [Field k] {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K]

/-- Representations as tuples with one member. -/
def memberFunctor (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    FDComod.{u, u} k H ⥤ ComoduleTuple k H where
  obj V := vectorTuple fun _ : Fin 1 => V
  map := mapVectors
  map_id V := congrArg StepTuple.Hom.map ((StepTuple.ofRepFunctor (k := k) (H := H)).map_id V)
  map_comp f g :=
    congrArg StepTuple.Hom.map ((StepTuple.ofRepFunctor (k := k) (H := H)).map_comp f g)

/-- These tuples have one member. -/
theorem nerveMap_memberFunctor_proj :
    nerveMap (memberFunctor k H) ≫ ComoduleTuple.proj k H = SSet.const (NFin.pt.{u + 1} 1) := by
  ext n x
  exact Functor.ext_of_iso (Iso.refl _) (fun _ => rfl) fun _ => rfl

section Functor

variable [CharZero k] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **Representations as sheaves on a classifying stack**, with the modules of the representation
at given dg points lifting the trivial torsors. -/
theorem exists_representationFunctor (hη : IsClassifyingStack k H η)
    {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) :
    ∃ (Φ : FDComod.{u, u} k H ⥤ ((truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory)
      (x : FDComod.{u, u} k H → (QCoh Z : SSet.{u + 1}) _⦋0⦌), (∀ V, Φ.obj V = hoObj (x V)) ∧
        ∀ V, AreNaturallyEquivalentOver (moduleFamilyProj k) (s ≫ sectionMap Z (x V))
          (torsorModules (ComoduleTuple.single (degreeZero V))) := by
  obtain ⟨G, hG, hGs⟩ := exists_sectionsSheaf hη hs
  let i : nerve (FDComod.{u, u} k H) ⟶ (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) :=
    Subcomplex.lift (nerveMap (memberFunctor k H))
      (range_le_fibre _ _ _ nerveMap_memberFunctor_proj)
  let F : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1}) :=
    fibreMap (ComoduleTuple.toSections k H) (ComoduleTuple.toSections_proj k H)
      (NFin.pt.{u + 1} 1) ≫ fibreMap G hG.1 (NFin.pt.{u + 1} 1)
  refine ⟨nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (i ≫ F)),
    fun V => F.app _ (ComoduleTuple.objectVertex (degreeZero V)), fun V => ?_, fun V => ?_⟩
  · have hi : i.app (op ⦋0⦌) (nerveEquiv.symm V) = ComoduleTuple.objectVertex (degreeZero V) :=
      Subtype.ext (ComposableArrows.ext₀ rfl)
    exact congrArg (fun v => hoObj (F.app (op ⦋0⦌) v)) hi
  · rw [← vertexModules_toSections]
    exact hGs _

end Functor

section Exterior

variable {W : Prestack k} {η : classifyingPoints k H ⟶ W.obj}

/-- The factors of the map of classifying prestacks to the power are induced by the projections. -/
theorem isInducedClassifyingMap_powerEval (η : classifyingPoints k H ⟶ W.obj) {m : ℕ}
    (e : affineGroupFunctor k K ≅ LanglandsStatement.powerGroup k H m) {p : Fin m → (H →ₐc[k] K)}
    (hp : ∀ (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k K R) i,
      (e.hom.app R).hom g i = pointsPrecomp (p i) R g) (i : Fin m) :
    IsInducedClassifyingMap (Z' := prestackPower W m) (p i)
      (animatedPointsMap (classifyingHom e.hom) ≫ powerClassifyingMap η m) η
      (ObjectProperty.homMk (powerEval W m i)) := by
  have h : animatedPointsMap (classifyingHom e.hom) ≫ powerClassifyingProj i =
      classifyingPointsMap (p i) := by
    refine Over.OverMorphism.ext (SSet.hom_ext fun n => ?_)
    ext x
    refine Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
    exact ActedFunctor.QuotientPoint.Hom.ext rfl (hp _ _ i)
  have key : (animatedPointsMap (classifyingHom e.hom) ≫ powerClassifyingMap η m) ≫
      powerEval W m i = classifyingPointsMap (p i) ≫ η := by
    rw [Category.assoc, powerClassifyingMap_powerEval, ← Category.assoc, h]
  have := W.property.innerFibration
  exact (congrArg (fun f => AreNaturallyEquivalentOver W.proj f
    (classifyingPointsMap (p i) ≫ η).left) (congrArg Over.Hom.left key)).mpr
      (CatTransfer.areNaturallyEquivalentOver_rfl _)

variable [CharZero k]

/-- The classes of tensor products of representations are products of classes. -/
theorem exists_representationClass (hη : IsClassifyingStack k H η) :
    ∃ χ : FDComod.{u, u} k H → SheafClasses W, (∀ V, IsRepresentationClass η (degreeZero V) (χ V)) ∧
      ∀ U V, χ (U ⊗ V) = χ U * χ V := by
  obtain ⟨c, hc, -, hm⟩ := exists_isRepresentationClass hη
  refine ⟨fun V => c (degreeZero V), fun V => hc _, fun U V => hm _ _ _ ?_⟩
  exact nonempty_tensorPoint_iso (M := degreeZero U) (N := degreeZero V) (T := degreeZero (U ⊗ V))
    rfl rfl rfl (LinearEquiv.refl k _) fun x y => rfl

/-- **The sheaf of a representation of a power is a retract of an exterior product** of sheaves of
representations of the group. -/
theorem exists_retract_exteriorClass [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η) {n : ℕ}
    {V : PowerRepresentation k H (n + 1)} {E : (QCoh (prestackPower W (n + 1)) : SSet.{u + 1}) _⦋0⦌}
    (hE : IsRepresentationSheaf (powerClassifyingMap η (n + 1)) V E) :
    ∃ (U : Fin (n + 1) → FDComod.{u, u} k H) (c : Fin (n + 1) → SheafClasses W)
      (J : (QCoh (prestackPower W (n + 1)) : SSet.{u + 1}) _⦋0⦌),
      (∀ i, IsRepresentationClass η (degreeZero (U i)) (c i)) ∧
      sheafClass J = ∏ i, pullbackClass (ObjectProperty.homMk (powerEval W (n + 1) i)) (c i) ∧
      Nonempty (Retract (hoObj E) (hoObj J)) := by
  obtain ⟨K, _, _, e, hK⟩ := exists_isClassifyingStack_power hη (n + 1)
  let η' : classifyingPoints k K ⟶ (prestackPower W (n + 1)).obj :=
    animatedPointsMap (classifyingHom e.hom) ≫ powerClassifyingMap η (n + 1)
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k K) ⟶
      (dgPoints (prestackPower W (n + 1)) : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k K)) η'.left s := exists_isResolvedLift (Over.w η')
  obtain ⟨Φ, x, hΦ, hx⟩ := exists_representationFunctor hK hs
  obtain ⟨M, φ, hφ⟩ := exists_powerComodule e V
  obtain ⟨p, hp⟩ := exists_powerProjections e
  obtain ⟨U, ⟨r⟩⟩ := exists_retract_exterior hH e hp M
  obtain ⟨c, hc, -⟩ := exists_representationClass hη
  obtain ⟨χ, hχ, hmul⟩ := exists_representationClass hK
  have hxχ : ∀ N, sheafClass (x N) = χ N := fun N =>
    IsRepresentationClass.unique hK ⟨s, x N, hs, rfl, hx N⟩ (hχ N)
  have hEx : sheafClass E = sheafClass (x M) :=
    sheafClass_eq_of_sectionMap (areNaturallyEquivalentOver_sectionMap_of_isRepresentationSheaf hη
      hE (isRepresentationSheaf_of_comodule e hs φ hφ (hx M)))
  refine ⟨U, fun i => c (U i), x ((List.ofFn fun i =>
    FDComod.corestrictObj (p i).toCoalgHom (U i)).foldr (· ⊗ ·) (𝟙_ _)), fun i => hc _, ?_, ?_⟩
  · rw [hxχ]
    refine (map_foldr_ofFn (fun {N N'} i => ?_) hmul _).trans (Finset.prod_congr rfl fun i _ => ?_)
    · rw [← hxχ, ← hxχ]
      exact sheafClass_eq_iff.2 ⟨eqToIso (hΦ N).symm ≪≫ Φ.mapIso i ≪≫ eqToIso (hΦ N')⟩
    · exact IsRepresentationClass.unique hK (hχ _)
        ((hc (U i)).pullbackClass (isInducedClassifyingMap_powerEval η e hp i))
  · exact ⟨(Retract.ofIso (sheafClass_eq_iff.1 hEx).some).trans ((Retract.ofIso
      (eqToIso (hΦ M).symm)).trans ((r.map Φ).trans (.ofIso (eqToIso (hΦ _)))))⟩

end Exterior

end SatakeTheory
