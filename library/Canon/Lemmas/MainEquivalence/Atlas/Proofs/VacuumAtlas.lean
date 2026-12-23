import Canon.Lemmas.MainEquivalence.Atlas.Proofs.TwistedCohomology
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData
import Canon.LanglandsStatement.SatakeFunctor.DiscSections

/-!
# The vacuum coefficient along a free atlas

The twisted cohomology of a half-twisted crystal on the stack of bundles with a fixed torus bundle
is its coefficient along an atlas of this stack.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_linearEquiv_vacuum`: the isomorphism.
* `SatakeTheory.MainEquivalence.isZero_coefficient_of_isZero_coeff`: vanishing.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Limits Simplicial ClassicalLanglands
  LanglandsStatement HopfAlgebra BunUnipotent MainEquivalence
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {P : HopfAlgebra.Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {M : ModuleCat.{u} k} [Module.Invertible k M]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))

/-- The square root of the line at a point of the stack of bundles with fixed torus bundle. -/
abbrev unipotentRoot (a : BunUnipotentPoint P.toBorelTorus X F) : SquareRootPoint L :=
  (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a

variable {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory}
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} {δ : ℤ}
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (he : IsExponentialCrystal e)
    (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)))
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e) (2 * δ) coeff)
    {a : BunUnipotentPoint P.toBorelTorus X F}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot i a))] {r : ℕ}
    (ha : ∀ b : BunUnipotentPoint P.toBorelTorus X F, ∃ (d : BunUnipotentPoint P.toBorelTorus X F)
      (m₁ : b ⟶ d) (m₀ : a ⟶ d) (y : Fin r → d.borel.algebra), IsFreeExtension m₁.borel.map y ∧
        ∀ {z : BunUnipotentPoint P.toBorelTorus X F} (f₁ : b ⟶ z) (f₀ : a ⟶ z),
          ∃! t : d ⟶ z, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
include ha in
/-- An atlas with free coproducts. -/
theorem isFreeAtlas : IsFreeAtlas (bunUnipotentStack P.toBorelTorus X F).p a := fun b => by
  obtain ⟨d, m₁, m₀, y, hy, h⟩ := ha b
  exact ⟨.mk m₁ m₀, BinaryCofan.IsColimit.mk _ (fun f₁ f₀ => (h f₁ f₀).choose)
    (fun f₁ f₀ => (h f₁ f₀).choose_spec.1.1) (fun f₁ f₀ => (h f₁ f₀).choose_spec.1.2)
    fun f₁ f₀ t h₁ h₀ => (h f₁ f₀).choose_spec.2 t ⟨h₁, h₀⟩, r, y, hy⟩

include he hcoeff ha in
/-- **The vacuum coefficient along an atlas.** -/
theorem nonempty_linearEquiv_vacuum (N : StableHomotopy (isStableCategory_halfTwisted L)) (m : ℤ) :
    Nonempty ((unitObject (Prestack.point k) ⟶
      ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff).obj
        (N⟦m⟧))⟦-(2 * δ)⟧) ≃ₗ[k] (DerivedCategory.freeObject (differentialOperators k k) ⟶
          ((coefficient (X := squareRootGerbe L) (unipotentRoot i a) (Algebra.ofId k _)
            (lineValue χ a)).obj ((ofHalfTwisted L).obj N))⟦m⟧)) := by
  let G := rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i
  let Y := bunUnipotentStack P.toBorelTorus X F
  have : Algebra.Smooth k (Y.p.obj a) := ‹Algebra.Smooth k _›
  obtain ⟨l⟩ := nonempty_linearEquiv_coefficient (X := Y) (a₀ := a) (isFreeAtlas ha)
    (isStableCategory_halfTwisted L) (Q := (halfTwisted L).ι ≫ Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap G)) (InfinityCat.PresentableObj.preservesSmallColimits_comp
        (preservesSmallColimits_halfTwisted_ι L)
        (Prestack.preservesSmallColimits_underlyingPullback_field _)) he hcoeff N m
  obtain ⟨j⟩ := nonempty_hoPull_coefficient_iso G (x := a) (y := G.obj a) (𝟙 (G.obj a))
    (φ := 𝟙 ((squareRootGerbe L).p.obj (G.obj a))) (hφ := IsHomLift.id rfl) Function.bijective_id
    (f := Algebra.ofId k _) (f' := Algebra.ofId k (Y.p.obj a)) (Subsingleton.elim _ _)
    (ψ := lineValue χ a) (ψ' := lineValue χ a) rfl
  exact ⟨l.trans (Linear.homCongr k (Iso.refl _) ((shiftFunctor (DerivedCategory _) m).mapIso
    (j.app ((ofHalfTwisted L).obj N))))⟩

include he hcoeff ha in
/-- **The vacuum coefficient along an atlas** vanishes if all coefficients do. -/
theorem isZero_coefficient_of_isZero_coeff
    (h : ∀ n : ℤ, IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (Prestack.isStableCategory_qcoh _) coeff).obj (N⟦n⟧))) :
    IsZero ((coefficient (X := squareRootGerbe L) (unipotentRoot i a) (Algebra.ofId k _)
      (lineValue χ a)).obj ((ofHalfTwisted L).obj N)) :=
  (isZero_obj_iff_subsingleton Adjunction.id _).2 fun m =>
    (nonempty_linearEquiv_vacuum i he hcoeff ha N m).elim fun l =>
      have : Subsingleton _ := ⟨((shiftFunctor _ (-(2 * δ))).map_isZero (h m)).eq_of_tgt⟩
      @Equiv.subsingleton _ _ l.symm.toEquiv this

end SatakeTheory.MainEquivalence

end
