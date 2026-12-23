import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwistedCharts

/-!
# Covectors of half-twisted crystals at points of the spectrum

Let an algebra act on a half-twisted crystal.  Its covectors lie over the spectrum of the algebra:
a covector over a field belongs to the crystal together with a map from the algebra to the field.

## Main definition

* `SatakeTheory.MainEquivalence.IsCovectorFor`: covectors at a point of the spectrum.

## Main results

* `SatakeTheory.MainEquivalence.exists_isMap_of_isField`: images over larger fields.
* `SatakeTheory.MainEquivalence.IsCovectorOf.exists_isCovectorFor`: algebraically closed fields.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open AlgebraicGeometry ClassicalLanglands SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open Opposite MonoidalCategory

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {L : StackLine X} {A : Type u} [CommRing A] [Algebra k A]
  {N : StableHomotopy (isStableCategory_halfTwisted L)}
  (α : A →ₐ[k] End ((ofHalfTwisted L).obj N)) {x : X.obj}

/-- **Covectors of a half-twisted crystal at a point of the spectrum** of the algebra that acts:
over a larger field, and at a square root of the line, they are covectors of the crystal on the
gerbe. -/
def IsCovectorFor (χ : A →ₐ[k] X.p.obj x) (ξ : Covector x) : Prop :=
  ∃ (P : SquareRootPoint L) (u : x ⟶ P.point) (ξ' : Covector P.point)
    (_ : IsDomain ((squareRootGerbe L).p.obj P)),
    IsField (X.p.obj P.point) ∧ ξ.IsMap u ξ' ∧
      IsCharacteristic α (χ := (X.p.map u).hom.comp χ) (rootCovector ξ')

variable {α}

/-- They are covectors of the crystal. -/
theorem IsCovectorFor.isCovectorOf {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}
    (h : IsCovectorFor α χ ξ) : IsCovectorOf α ξ :=
  let ⟨P, u, ξ', hd, hP, hu, h⟩ := h
  ⟨P, u, ξ', hd, _, hP, hu, h⟩

/-- Covectors of a crystal go to covectors under isomorphisms. -/
theorem IsCovectorFor.of_isIso {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x} (h : IsCovectorFor α χ ξ)
    {y : X.obj} {u : x ⟶ y} [IsIso u] {ξ' : Covector y} (hu : ξ.IsMap u ξ') :
    IsCovectorFor α ((X.p.map u).hom.comp χ) ξ' := by
  obtain ⟨P, v, ξ₁, hd, hP, hv, h⟩ := h
  refine ⟨P, inv u ≫ v, ξ₁, hd, hP, hu.inv.comp hv, ?_⟩
  have e : (X.p.map (inv u ≫ v)).hom.comp ((X.p.map u).hom.comp χ) = (X.p.map v).hom.comp χ := by
    have e₁ : X.p.map u ≫ X.p.map (inv u ≫ v) = X.p.map v := by
      rw [← X.p.map_comp, IsIso.hom_inv_id_assoc]
    exact AlgHom.ext fun a => congrArg (fun f => f.hom (χ a)) e₁
  exact e ▸ h

end

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {L : StackLine (bunStack C (hopfGroup k H))} {A : Type u} [CommRing A]
  [Algebra k A] {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)} (hG : HopfAlgebra.IsReductive k H)

variable (L) in
include L hG in
omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- Covectors of bundles over fields have images over larger fields. -/
theorem exists_isMap_of_isField {x y : BunPoint C (hopfGroup k H)} (hx : IsField x.algebra)
    (hy : IsField y.algebra) (u : x ⟶ y) (ξ : Covector (X := bunStack C (hopfGroup k H)) x) :
    ∃ ξ' : Covector (X := bunStack C (hopfGroup k H)) y, ξ.IsMap u ξ' := by
  obtain ⟨P, rfl⟩ := LanglandsTheory.exists_squareRootPoint_of_isField L hx
  obtain ⟨N', hN, sq, hs, m, rfl⟩ := LanglandsSpectral.exists_squareRootPoint_push P u
  let P' : SquareRootPoint L := ⟨y, N', hN, sq, hs⟩
  have hl : IsLocalRing ((bunStack C (hopfGroup k H)).p.obj P.point) :=
    let := hx.toField
    inferInstanceAs (IsLocalRing P.point.algebra)
  have hl' : IsLocalRing ((bunStack C (hopfGroup k H)).p.obj P'.point) :=
    let := hy.toField
    inferInstanceAs (IsLocalRing P'.point.algebra)
  have hlP : IsLocalRing ((squareRootGerbe L).p.obj P) := hl
  obtain ⟨w, n, c, g, hw, _⟩ := exists_chart hG P
  obtain ⟨Ξ, hΞ, -⟩ := Covector.existsUnique_isMap hw (exists_gerbeCoproduct L w)
    (haveSmoothCoproduct L hw hw) (rootCovector ξ) g (y := P') m
  obtain ⟨ξ', rfl⟩ := (bijective_rootCovector (P := P') (isUnit_iff_ne_zero.2 two_ne_zero)).2 Ξ
  exact ⟨ξ', isMap_rootCovector_iff.1 hΞ⟩

omit [CharZero k] [IsAlgClosed k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- Fields have algebraically closed extensions. -/
theorem exists_algHom_isAlgClosed {E : CommAlgCat.{u} k} (hE : IsField E) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K) (f : E →ₐ[k] K),
      Function.Injective f := by
  let := hE.toField
  exact ⟨AlgebraicClosure E, inferInstance, inferInstance, inferInstance,
    IsScalarTower.toAlgHom k E (AlgebraicClosure E), (algebraMap E (AlgebraicClosure E)).injective⟩

include hG in
/-- A covector of a half-twisted crystal over a field gives one over an algebraically closed
field. -/
theorem IsCovectorOf.exists_isCovectorFor {x : BunPoint C (hopfGroup k H)}
    {ξ : Covector (X := bunStack C (hopfGroup k H)) x} (h : IsCovectorOf α ξ) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K) (f : x.algebra →ₐ[k] K)
      (χ : A →ₐ[k] K), ∀ {T : SchemeTorsor (hopfGroup k H) (C ⊗ (algSpec (.of k)).obj
        (op (.of k K)))} (w : x ⟶ ⟨.of k K, T⟩), w.map.hom = f →
        ∃ ξ₁ : Covector (X := bunStack C (hopfGroup k H)) ⟨.of k K, T⟩,
          ξ.IsMap w ξ₁ ∧
            IsCovectorFor (x := (⟨.of k K, T⟩ : BunPoint C (hopfGroup k H))) α χ ξ₁ := by
  obtain ⟨P, u, ξ', _, χ, hP, hu, h⟩ := h
  obtain ⟨K, _, _, _, j, -⟩ := exists_algHom_isAlgClosed (E := P.point.algebra) hP
  refine ⟨K, inferInstance, inferInstance, inferInstance, j.comp u.map.hom, j.comp χ,
    fun {T} w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (bunStack C (hopfGroup k H)).exists_factor u w (CommAlgCat.ofHom j)
    (CommAlgCat.hom_ext hw)
  obtain ⟨N', hN, sq, hs, m, rfl⟩ := LanglandsSpectral.exists_squareRootPoint_push P v
  obtain ⟨ξ₁, h₁⟩ := exists_isMap_of_isField L hG hP (Field.toIsField _) m.point ξ'
  have hK : IsField (CommAlgCat.of k K) := Field.toIsField K
  let P' : SquareRootPoint L := ⟨⟨.of k K, T⟩, N', hN, sq, hs⟩
  have : IsDomain ((squareRootGerbe L).p.obj P') := hK.isDomain
  refine ⟨ξ₁, hu.comp h₁, P', 𝟙 _, ξ₁, this, hK, ξ₁.isMap_id, ?_⟩
  have : IsLocalRing ((bunStack C (hopfGroup k H)).p.obj P.point) :=
    let := hP.toField
    inferInstanceAs (IsLocalRing ((bunStack C (hopfGroup k H)).p.obj P.point))
  have h₂ := h.map (y := P') (isMap_rootCovector_iff.2 h₁)
  have e : ((squareRootGerbe L).p.map m).hom.comp χ =
      ((bunStack C (hopfGroup k H)).p.map (𝟙 P'.point)).hom.comp (j.comp χ) := by
    rw [CategoryTheory.Functor.map_id]
    exact AlgHom.ext fun a => congrArg (fun f => f.hom (χ a)) hv
  exact e ▸ h₂

end SatakeTheory.MainEquivalence

end
