import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PointSheaves
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreConvolution
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ProperPairs
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.AdjointableCompose

/-!
# Modifications of one bundle and pairs of bundles

Let `τ : T ⟶ B` be a morphism of prestacks in groupoids.  The pairs of points of `T` with isomorphic
images restrict to the points of `T` whose image is that of a given one.  So if the projection from
pairs to the second point is universally left adjointable, for instance since it is ind-proper, the
points whose image is a given one have the same property.  This is used for the modifications of a
bundle at the zeros of a section of a line.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_fiberProduct`: 2-fibre products with isomorphic
  morphisms.
* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_fiberProductSnd_point`: the points whose
  image is a given one.
* `MainEquivalence.SectionOfLine.HasDegree.isUniversallyLeftAdjointable_modifications`:
  modifications.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open LanglandsTheory.Hecke (pairTransformation)
open ClassicalLanglands LanglandsSpectral DerivedGeometry LanglandsStatement SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open SatakeTheory.CoarseFunctor (invTransformation isIso_transformation_app)

namespace SatakeTheory.MainEquivalence

section Equivalence

variable {k : Type u} [CommRing k] {T S B : ClassicalPrestack k}
  (τ : T.toBasedCategory ⥤ᵇ B.toBasedCategory) {b b' : S.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- **Isomorphic morphisms have equivalent 2-fibre products.** -/
theorem isPointEquivalence_fiberProduct (θ : b ⟶ b') :
    IsPointEquivalence (pairLift (fiberProductFst τ b) (fiberProductSnd τ b)
      (pairTransformation τ b ≫ BasedCategory.whiskerLeft (fiberProductSnd τ b) θ)) := by
  let t (y : S.obj) : b.obj y ⟶ b'.obj y := θ.toNatTrans.app y
  have ht (y : S.obj) : IsIso (t y) := isIso_transformation_app θ y
  have h (P Q : FiberProductPoint τ b) (m₁ : P.fst ⟶ Q.fst) (m₂ : P.snd ⟶ Q.snd)
      (e : τ.map m₁ ≫ Q.iso.hom ≫ t Q.snd = (P.iso.hom ≫ t P.snd) ≫ b'.map m₂) :
      τ.map m₁ ≫ Q.iso.hom = P.iso.hom ≫ b.map m₂ := by
    have hn : b.map m₂ ≫ t Q.snd = t P.snd ≫ b'.map m₂ := θ.toNatTrans.naturality m₂
    rw [← cancel_mono (t Q.snd), Category.assoc, e, Category.assoc, Category.assoc, hn]
  refine ⟨fun P Q => ⟨fun m m' e => ?_, fun m => ?_⟩, fun P => ?_⟩
  · have e₁ := congrArg FiberProductPoint.Hom.fst e
    have e₂ := congrArg FiberProductPoint.Hom.snd e
    exact FiberProductPoint.Hom.ext e₁ e₂
  · let m₁ := FiberProductPoint.Hom.fst m
    let m₂ := FiberProductPoint.Hom.snd m
    have hw := FiberProductPoint.Hom.w m
    exact ⟨⟨m₁, m₂, h P Q m₁ m₂ hw⟩, FiberProductPoint.Hom.ext rfl rfl⟩
  · have h₁ : B.p.IsHomLift (𝟙 (S.p.obj P.snd)) (inv (t P.snd)) :=
      have := θ.isHomLift' P.snd
      IsHomLift.lift_id_inv_isIso B.p (S.p.obj P.snd) (t P.snd)
    have h₂ : B.p.IsHomLift (𝟙 (T.p.obj P.fst)) (inv (t P.snd)) :=
      FiberProductPoint.base_eq P ▸ h₁
    have := P.isHomLift
    have h₃ : τ.map (𝟙 P.fst) ≫ P.iso.hom =
        ((P.iso.hom ≫ inv (t P.snd)) ≫ t P.snd) ≫ b'.map (𝟙 P.snd) := by
      simp
    exact ⟨⟨P.fst, P.snd, P.iso.trans (asIso (t P.snd)).symm,
      IsHomLift.comp_lift_id_left' B.p (T.p.obj P.fst) P.iso.hom (𝟙 _) (inv (t P.snd))⟩,
      ⟨𝟙 P.fst, 𝟙 P.snd, h₃⟩, IsHomLift.of_fac' (fiberProduct τ b').p _ _ rfl rfl
        ((T.p.map_id P.fst).trans (by simp; rfl))⟩

end Equivalence

variable {k : Type u} [Field k] [CharZero k] {T S B : ClassicalPrestack k}
  {τ : T.toBasedCategory ⥤ᵇ B.toBasedCategory} {b b' : S.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- Projections of 2-fibre products with isomorphic morphisms are universally left adjointable
together. -/
theorem isUniversallyLeftAdjointable_fiberProductSnd_congr (θ : b ⟶ b')
    (h : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ b'))) :
    IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ b)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have h₁ := SatakeTheory.Hecke.IsUniversallyLeftAdjointable.of_pointwiseEquivalence_comp
    (isPointEquivalence_fiberProduct τ θ).isPointwiseEquivalence h
  rwa [← deRhamMap_comp'] at h₁

/-- **The points whose image is a given one** have a universally left adjointable projection if the
pairs of points with the same image do. -/
theorem isUniversallyLeftAdjointable_fiberProductSnd_point
    (h : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ τ))) {a : T.obj}
    {F : (ofFunctor (coyoneda.obj (op (T.p.obj a)))).toBasedCategory ⥤ᵇ B.toBasedCategory}
    {m : τ.obj a ⟶ F.obj ⟨_, 𝟙 _⟩} (hm : B.p.IsHomLift (𝟙 (T.p.obj a)) m) :
    IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ F)) := by
  obtain ⟨θ⟩ := nonempty_pointsTo_comp_natTrans τ F hm
  exact isUniversallyLeftAdjointable_fiberProductSnd_congr (invTransformation θ)
    (isUniversallyLeftAdjointable_fiberProductSnd h (pointsTo a))

end SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ}

/-- **The modifications of one bundle** at the zeros of a section have a universally left
adjointable projection if the pairs of bundles with an isomorphism off the zeros do. -/
theorem SectionOfLine.isUniversallyLeftAdjointable_modifications
    (h : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd
      (restrictBundles s.partToBase G s.partToCurve)
      (restrictBundles s.partToBase G s.partToCurve)))) (E : BunPoint X G) (g : E.algebra ⟶ S) :
    IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd
      (restrictBundles s.partToBase G s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase G) (s.partBundle E g)))) := by
  let e : BunPoint X G := ⟨S, E.torsor.pullback (X ◁ (algSpec (.of k)).map g.op)⟩
  let a : ((bunStack X G).prod (affineBase S)).obj :=
    ⟨e, basePoint S, Iso.refl S, IsHomLift.id rfl⟩
  exact isUniversallyLeftAdjointable_fiberProductSnd_point h (a := a)
    ((partialBundles s.partToBase G).exists_lift (s.partBundle E g) (𝟙 S)).choose_spec.choose_spec

/-- **The modifications of one bundle** at the zeros of a section of a line are ind-proper over the
base. -/
theorem SectionOfLine.HasDegree.isUniversallyLeftAdjointable_modifications [IsAlgClosed k]
    [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    [Algebra.FiniteType k S] {m : ℕ} (hs : s.HasDegree m) (E : BunPoint X (hopfGroup k H))
    (g : E.algebra ⟶ S) :
    IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd
      (restrictBundles s.partToBase (hopfGroup k H) s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H)) (s.partBundle E g)))) :=
  s.isUniversallyLeftAdjointable_modifications (hs.isUniversallyLeftAdjointable_pairs hH) E g

end MainEquivalence

end
