import Canon.Lemmas.MainEquivalence.Covectors.FormBaseChange
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwistedCharts
import Canon.Lemmas.MainEquivalence.Higgs.NilpotentFields
import Mathlib.RingTheory.Etale.Field

/-!
# Nilpotent crystals and derivations of the constants

A covector of the stack of bundles at a bundle over a field has values on the derivations of the
field.  If the covectors of a half-twisted crystal are nilpotent, these values are zero.

## Main results

* `DerivedGeometry.ClassicalPrestack.Covector.IsMap.toFun_id_eq_zero`: smooth maps.
* `SatakeTheory.MainEquivalence.IsCovectorOf.toFun_id_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor

/-- **Values on the derivations of the constants** are zero if they are so over a larger smooth
algebra. -/
theorem DerivedGeometry.ClassicalPrestack.Covector.IsMap.toFun_id_eq_zero {k : Type u} [CommRing k]
    {X : ClassicalPrestack k} {x y : X.obj} {ξ : Covector x} {ξ' : Covector y} {u : x ⟶ y}
    (hu : ξ.IsMap u ξ') (hs : (X.p.map u).hom.toRingHom.FormallySmooth)
    (hi : Function.Injective (X.p.map u).hom) (h : ∀ D, ξ'.toFun (𝟙 y) D = 0) (D) :
    ξ.toFun (𝟙 x) D = 0 := by
  have hg : 𝟙 x ≫ u = u ≫ 𝟙 y := (Category.id_comp u).trans (Category.comp_id u).symm
  have h₁ (a) : (X.p.map (u ≫ 𝟙 y)).hom a = (X.p.map (𝟙 y)).hom ((X.p.map u).hom a) := by
    rw [Functor.map_comp]
    rfl
  obtain ⟨E, hE, hED⟩ := exists_tangentVector_comp_eq hs (X.p.map (𝟙 y)).hom
    (D := (tangentPush u hg D).1) fun a b ↦ ((tangentPush u hg D).2 a b).trans (by
      rw [h₁, h₁]
      rfl)
  refine hi (((hu.apply hg D).symm.trans ?_).trans (map_zero _).symm)
  refine Eq.trans ?_ ((ξ'.map_comp u (𝟙 y) ⟨E, hE⟩).trans (h _))
  exact congrArg _ (Subtype.ext hED.symm)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {L : StackLine (bunStack C (hopfGroup k H))} {A : Type u}
  [CommRing A] [Algebra k A] {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)}

/-- **Crystals with nilpotent covectors**: their covectors vanish on the derivations of the
constants. -/
theorem IsCovectorOf.toFun_id_eq_zero (hG : HopfAlgebra.IsReductive k H)
    (hnil : ∀ (E : BunPoint C (hopfGroup k H)) (_ : IsField E.algebra)
      (ξ : Covector (X := bunStack C (hopfGroup k H)) E), IsCovectorOf α ξ →
        ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C)
          (t : C.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
          IsNilpotentAt ht ξ)
    {E : BunPoint C (hopfGroup k H)} (hE : IsField E.algebra)
    {ξ : Covector (X := bunStack C (hopfGroup k H)) E} (hξ : IsCovectorOf α ξ) (D) :
    ξ.toFun (𝟙 E) D = 0 := by
  let := hE.toField
  let K := AlgebraicClosure E.algebra
  let f : E.algebra ⟶ .of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k E.algebra K)
  let y : BunPoint C (hopfGroup k H) :=
    ⟨.of k K, E.torsor.pullback (C ◁ (algSpec (.of k)).map f.op)⟩
  let u : E ⟶ y := { map := f, torsor := .ofPullback _ _ }
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨ξ', hu, -⟩ := existsUnique_isMap_bunStack hμ ξ u
  have hy : IsField y.algebra := Field.toIsField K
  have hξ' : IsCovectorOf α ξ' := (isCovectorOf_iff_of_isMap α hG hE hy hu).2 hξ
  refine hu.toFun_id_eq_zero ?_ (algebraMap E.algebra K).injective
    (fun D ↦ toFun_id_eq_zero_of_isAlgClosed hG (hnil y hy ξ' hξ' _ _) D) D
  have : CharZero E.algebra := charZero_of_injective_algebraMap (algebraMap k E.algebra).injective
  have := Algebra.FormallyEtale.of_isSeparable E.algebra K
  exact (RingHom.formallySmooth_algebraMap (R := E.algebra) (S := K)).2 inferInstance

end SatakeTheory.MainEquivalence
