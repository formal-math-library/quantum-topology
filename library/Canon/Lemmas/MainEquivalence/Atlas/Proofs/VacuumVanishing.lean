import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects
import Canon.Lemmas.MainEquivalence.Atlas.Proofs.VacuumAtlas

/-!
# The vacuum coefficient vanishes if its value along an atlas does

The twisted cohomology of a crystal vanishes if its coefficient along a free atlas does, and so does
the vacuum coefficient of a half-twisted crystal.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_of_isZero_coefficient`: twisted cohomology.
* `SatakeTheory.MainEquivalence.isZero_coeff_of_isZero_coefficient`: the vacuum coefficient.
-/

noncomputable section

universe w v u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat Limits Simplicial
  ClassicalLanglands LanglandsStatement HopfAlgebra BunUnipotent MainEquivalence SSet
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

/-- Compact generators detect zero objects of homotopy categories. -/
theorem SatakeTheory.StableHomotopy.isZero_of_isCompactGenerator {C : SSet.{v}}
    {hC : IsStableCategory C} {x : C _⦋0⦌} (hx : IsCompactGenerator.{w} x) {X : StableHomotopy hC}
    (h : ∀ (n : ℤ) (g : (StableHomotopy.mk hC x)⟦n⟧ ⟶ X), g = 0) : IsZero X := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  exact InfinityCat.isZero_of_isCompactGenerator hC (fun _ => Iff.rfl) hx h

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Twisted cohomology vanishes** if the coefficient along a free atlas does. -/
theorem SatakeTheory.CoarseFunctor.Joint.isZero_of_isZero_coefficient {X : ClassicalPrestack k}
    {a₀ : X.obj} [Algebra.Smooth k (X.p.obj a₀)] (ha : MainEquivalence.IsFreeAtlas X.p a₀)
    {D : SSet.{u + 1}} (hD : IsStableCategory D) {Q : D ⟶ QCoh X.deRham}
    {χ : X.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e) {n : ℤ}
    {c : D ⟶ QCoh (Prestack.point k)}
    (hc : IsTwistedCohomology Q ((underlyingPullback (deRhamMap χ)).app _ e) n c)
    {N : StableHomotopy hD}
    (h : IsZero ((coefficient a₀ (Algebra.ofId k (X.p.obj a₀)) (lineValue χ a₀)).obj
      ((StableHomotopy.map hD (isStableCategory_qcoh X.deRham) Q).obj N))) :
    IsZero ((StableHomotopy.map hD (isStableCategory_qcoh _) c).obj N) := by
  have := hD.quasicategory
  have := (isStableCategory_qcoh (Prestack.point k)).quasicategory
  obtain ⟨z, rfl⟩ := StableHomotopy.mk_surjective N
  obtain ⟨S, hS, hv⟩ := exists_linearEquiv_of_isTwistedCohomology hc
  obtain ⟨t⟩ := hS.nonempty_chartComplex_iso he χ a₀ z
  have h₀ := (isZero_directImage_chartComplex_iff ha (.mk _ (S.app _ z))).1
    (h.of_iso ((directImage _).mapIso t))
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh (Prestack.point k)) (hD := isStableCategory_qcoh X.deRham)
    (F := underlyingPullback (Prestack.toPoint X.deRham))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  let V : StableHomotopy (isStableCategory_qcoh (Prestack.point k)) := .mk _ (c.app _ z)
  suffices h' : IsZero (V⟦-n⟧) from
    ((shiftFunctor _ n).map_isZero h').of_iso (shiftNegShift V n).symm
  refine StableHomotopy.isZero_of_isCompactGenerator.{u}
    Prestack.isCompactGenerator_structureSheaf_point fun m g => ?_
  let p := hoPull (k := k) (Prestack.toPoint X.deRham)
  obtain ⟨l⟩ := hv ((unitObject (Prestack.point k))⟦m⟧) z
  have i : p.obj ((unitObject (Prestack.point k))⟦m⟧) ≅ (unitObject X.deRham)⟦m⟧ :=
    (p.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso
      (eqToIso (hoPull_obj_unitObject (Prestack.toPoint X.deRham)))
  have := h₀ (-m)
  have : Subsingleton ((unitObject X.deRham)⟦m⟧ ⟶
      (StableHomotopy.mk (isStableCategory_qcoh X.deRham) (S.app _ z))) :=
    ⟨fun f g => (shiftFunctor _ (-m)).map_injective
      ((cancel_epi (shiftShiftNeg (unitObject X.deRham) m).inv).1 (Subsingleton.elim _ _))⟩
  have : Subsingleton (p.obj ((unitObject (Prestack.point k))⟦m⟧) ⟶
      (StableHomotopy.mk (isStableCategory_qcoh X.deRham) (S.app _ z))) :=
    (i.homCongr (Iso.refl _)).subsingleton
  exact (l.toEquiv.subsingleton_congr.2 this).elim _ _

namespace SatakeTheory.MainEquivalence

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {P : HopfAlgebra.Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {M : ModuleCat.{u} k} [Module.Invertible k M]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory}
  {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} {δ : ℤ}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}

/-- **The vacuum coefficient vanishes** if the coefficient along an atlas does. -/
theorem isZero_coeff_of_isZero_coefficient (he : IsExponentialCrystal e)
    (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)))
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e) (2 * δ) coeff)
    {a : BunUnipotentPoint P.toBorelTorus X F}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot i a))]
    (ha : IsFreeAtlas (bunUnipotentStack P.toBorelTorus X F).p a)
    (h : IsZero ((coefficient (X := squareRootGerbe L) (unipotentRoot i a) (Algebra.ofId k _)
      (lineValue χ a)).obj ((ofHalfTwisted L).obj N))) :
    IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _)
      coeff).obj N) := by
  let G := rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i
  let Y := bunUnipotentStack P.toBorelTorus X F
  have : Algebra.Smooth k (Y.p.obj a) := ‹Algebra.Smooth k _›
  obtain ⟨j⟩ := nonempty_hoPull_coefficient_iso G (x := a) (y := G.obj a) (𝟙 (G.obj a))
    (φ := 𝟙 ((squareRootGerbe L).p.obj (G.obj a))) (hφ := IsHomLift.id rfl) Function.bijective_id
    (f := Algebra.ofId k _) (f' := Algebra.ofId k (Y.p.obj a)) (Subsingleton.elim _ _)
    (ψ := lineValue χ a) (ψ' := lineValue χ a) rfl
  exact isZero_of_isZero_coefficient (X := Y) ha (isStableCategory_halfTwisted L) he hcoeff
    (h.of_iso (j.app ((ofHalfTwisted L).obj N)))

end SatakeTheory.MainEquivalence

end
