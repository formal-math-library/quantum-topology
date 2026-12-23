import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.RootLifts
import Canon.Lemmas.MainEquivalence.Covectors.CommonExtension
import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.Covectors.PointCharts
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.BundleCharts
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.LargerFields
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.RootCovectors

/-!
# Covectors of half-twisted crystals on charts

An algebra acts on a half-twisted crystal on the stack of bundles. A covector at a bundle over a
field belongs to the crystal if and only if on a smooth chart of the gerbe of square roots it is the
image of a point of the characteristic variety. This does not depend on the square root at the
bundle, or on the field.

## Main results

* `SatakeTheory.MainEquivalence.isCovectorOf_iff`: covectors on a chart.
* `SatakeTheory.MainEquivalence.exists_isCovectorOf`: points of the characteristic variety.
* `SatakeTheory.MainEquivalence.isCovectorOf_iff_of_isMap`: larger fields.
* `SatakeTheory.MainEquivalence.IsCovectorOf.smul`: multiples.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open AlgebraicGeometry ClassicalLanglands SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Multiples of covectors** of a half-twisted crystal belong to it. -/
theorem IsCovectorOf.smul {X : ClassicalPrestack k} {L : StackLine X} {A : Type u} [CommRing A]
    [Algebra k A] {N : StableHomotopy (isStableCategory_halfTwisted L)}
    {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)} {x : X.obj} {ξ : Covector x}
    (h : IsCovectorOf α ξ) (a : X.p.obj x) : IsCovectorOf α (a • ξ) := by
  obtain ⟨P, u, ξ', _, χ, hP, hu, h⟩ := h
  exact ⟨P, u, (X.p.map u).hom a • ξ', inferInstance, χ, hP, fun w g D =>
    (congrArg ((X.p.map u).hom a * ·) (hu g D)).trans (map_mul (X.p.map u).hom _ _).symm, h.smul _⟩

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {L : StackLine (bunStack C ((Spec (.of H)).asOver (Spec (.of k))))} {A : Type u} [CommRing A]
  [Algebra k A] {N : StableHomotopy (isStableCategory_halfTwisted L)}
  (α : A →ₐ[k] End ((ofHalfTwisted L).obj N)) {P : SquareRootPoint L}
  (hP : IsField ((squareRootGerbe L).p.obj P))

variable (L) in
omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- Points of the gerbe have coproducts. -/
theorem exists_gerbeCoproduct (a b : (squareRootGerbe L).obj) :
    ∃ (v : (squareRootGerbe L).obj) (m : a ⟶ v) (n : b ⟶ v), ∀ ⦃y : (squareRootGerbe L).obj⦄
      (f : a ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g :=
  let ⟨v, m, n, h, _⟩ := exists_coproduct_squareRootGerbe_bunStack L a b
  ⟨v, m, n, fun _ => h⟩

include hP

/-- **The choice of the square root does not matter**: a covector at the point beneath a square root
belongs to a half-twisted crystal if and only if it does at this root, over a larger field. -/
theorem isCovectorOf_iff_exists (ξ : Covector P.point) : IsCovectorOf α ξ ↔
    ∃ (R : (squareRootGerbe L).obj) (f : P ⟶ R) (Ξ : Covector R)
      (_ : IsDomain ((squareRootGerbe L).p.obj R)) (χ : A →ₐ[k] (squareRootGerbe L).p.obj R),
      IsField ((squareRootGerbe L).p.obj R) ∧
        Covector.IsMap (X := squareRootGerbe L) (rootCovector ξ) f Ξ ∧ IsCharacteristic α χ Ξ := by
  have h2 : IsUnit (2 : k) := isUnit_iff_ne_zero.2 two_ne_zero
  have hl {R : SquareRootPoint L} (hR : IsField ((squareRootGerbe L).p.obj R)) :
      IsLocalRing ((bunStack C ((Spec (.of H)).asOver (Spec (.of k)))).p.obj R.point) :=
    let := hR.toField
    inferInstanceAs (IsLocalRing ((squareRootGerbe L).p.obj R))
  have := hl hP
  refine ⟨fun ⟨Q, u, ξ₁, _, χ, hQ, hu, h⟩ => ?_, fun ⟨R, f, Ξ, _, χ, hR, hf, h⟩ => ?_⟩
  · have := hQ.nontrivial
    have := hl hQ
    obtain ⟨R, f, b, hR, hfb⟩ := SquareRootPoint.exists_common_isField (x := P.point) h2 hP (P := P)
      (Q := Q) (𝟙 _) u
    obtain ⟨w, _, n, c, g, i, hw, hi⟩ := id h
    obtain ⟨Ξ, hΞ, -⟩ := Covector.existsUnique_isMap hw (exists_gerbeCoproduct L w)
      (haveSmoothCoproduct L hw hw) (rootCovector ξ₁) g b
    have := hl hR
    obtain ⟨ξ', rfl⟩ := (bijective_rootCovector (P := R) h2).2 Ξ
    have : IsDomain ((squareRootGerbe L).p.obj R) := hR.isDomain
    refine ⟨R, f, _, this, _, hR, isMap_rootCovector_iff.2 ?_, h.map hΞ⟩
    have h1 := hu.comp (isMap_rootCovector_iff.1 hΞ)
    rwa [← hfb, Category.id_comp] at h1
  · have := hl hR
    obtain ⟨ξ', rfl⟩ := (bijective_rootCovector (P := R) h2).2 Ξ
    exact ⟨R, SquareRootPoint.Hom.point f, ξ', inferInstance, χ, hR, isMap_rootCovector_iff.1 hf, h⟩

omit hP in
/-- **Larger fields**: a covector belongs to the crystal if and only if its image over a larger
field does. -/
theorem isCovectorOf_iff_of_isMap [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {x y : BunPoint C ((Spec (.of H)).asOver (Spec (.of k)))}
    (hx : IsField x.algebra) (hy : IsField y.algebra) {u : x ⟶ y}
    {ξ : Covector (X := bunStack C ((Spec (.of H)).asOver (Spec (.of k)))) x}
    {ξ' : Covector (X := bunStack C ((Spec (.of H)).asOver (Spec (.of k)))) y}
    (hu : ξ.IsMap u ξ') : IsCovectorOf α ξ' ↔ IsCovectorOf α ξ := by
  refine ⟨fun h => h.of_isMap hu, fun h => ?_⟩
  obtain ⟨P, rfl⟩ := LanglandsTheory.exists_squareRootPoint_of_isField L hx
  obtain ⟨N', hN, sq, hs, m, rfl⟩ := LanglandsSpectral.exists_squareRootPoint_push P u
  let P' : SquareRootPoint L := ⟨y, N', hN, sq, hs⟩
  have hl : IsLocalRing ((bunStack C ((Spec (.of H)).asOver (Spec (.of k)))).p.obj P.point) :=
    let := hx.toField
    inferInstanceAs (IsLocalRing P.point.algebra)
  have hlP : IsLocalRing ((squareRootGerbe L).p.obj P) := hl
  obtain ⟨w, n, c, g, hw, _⟩ := exists_chart hG P
  obtain ⟨R, f, Ξ, _, χ, hR, hf, h⟩ := (isCovectorOf_iff_exists α hx ξ).1 h
  have := hR.nontrivial
  have : Nontrivial ((squareRootGerbe L).p.obj P') := hy.nontrivial
  obtain ⟨z, f', m', hz, hfm⟩ := exists_common_isField (X := squareRootGerbe L) hx f (b := P') m
  have hX := haveSmoothCoproduct L hw hw
  obtain ⟨Ξ₁, h₁, -⟩ := Covector.existsUnique_isMap hw (exists_gerbeCoproduct L w) hX Ξ (g ≫ f) f'
  obtain ⟨Ξ₂, h₂, -⟩ := Covector.existsUnique_isMap hw (exists_gerbeCoproduct L w) hX
    (rootCovector (P := P') ξ') (g ≫ m) m'
  have : IsDomain ((squareRootGerbe L).p.obj z) := hz.isDomain
  have h₃ : Covector.IsMap (X := squareRootGerbe L) (rootCovector ξ) m
      (rootCovector (P := P') ξ') := isMap_rootCovector_iff.2 hu
  obtain rfl : Ξ₁ = Ξ₂ := (Covector.existsUnique_isMap hw (exists_gerbeCoproduct L w) hX
    (rootCovector ξ) g (f ≫ f')).unique (hf.comp h₁) (hfm ▸ h₃.comp h₂)
  exact (isCovectorOf_iff_exists α (P := P') hy ξ').2 ⟨z, m', Ξ₁, this, _, hz, h₂, h.map h₁⟩

variable {w : (squareRootGerbe L).obj} [Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
  [IsNoetherianRing A] (hw : (squareRootGerbe L).HasInfinitesimalLifting w) {n : ℕ}
  (c : CoordinateSystem k ((squareRootGerbe L).p.obj w) (Fin n)) (g : w ⟶ P)

include hw

/-- **Covectors of a half-twisted crystal on a chart**: a covector belongs to the crystal if and
only if on a given smooth chart it is the image of a point of the characteristic variety. -/
theorem isCovectorOf_iff (ξ : Covector P.point) :
    IsCovectorOf α ξ ↔ ∃ (K : Type u) (_ : Field K) (_ : Algebra k K)
      (f : (squareRootGerbe L).p.obj P →ₐ[k] K) (χ : A →ₐ[k] K) (i : ℤ),
      c.IsCharacteristic (chartAction α w i) (Algebra.TensorProduct.productMap χ
        (f.comp ((squareRootGerbe L).p.map g).hom)).toRingHom
          fun l => f ((rootCovector ξ).coordinates c g l) :=
  (isCovectorOf_iff_exists α hP ξ).trans (exists_isCharacteristic_iff α
    (fun _ _ _ _ ha hb => haveSmoothCoproduct L ha hb) hw (exists_gerbeCoproduct L w) c g
    (rootCovector ξ))

/-- **The points of the characteristic variety on a chart** come from covectors of the crystal. -/
theorem exists_isCovectorOf [IsDomain ((squareRootGerbe L).p.obj P)]
    {χ : A →ₐ[k] (squareRootGerbe L).p.obj P} {i : ℤ} {η : Fin n → (squareRootGerbe L).p.obj P}
    (hη : c.IsCharacteristic (chartAction α w i) (Algebra.TensorProduct.productMap χ
      ((squareRootGerbe L).p.map g).hom).toRingHom η) :
    ∃ ξ : Covector P.point, (rootCovector ξ).coordinates c g = η ∧ IsCovectorOf α ξ := by
  obtain ⟨Ξ, rfl, h⟩ := exists_covector_of_isCharacteristic α χ
    (fun _ _ _ _ ha hb => haveSmoothCoproduct L ha hb) hP hw c g (exists_gerbeCoproduct L w) hη
  have : IsLocalRing ((bunStack C ((Spec (.of H)).asOver (Spec (.of k)))).p.obj P.point) :=
    let := hP.toField
    inferInstanceAs (IsLocalRing ((squareRootGerbe L).p.obj P))
  obtain ⟨ξ, rfl⟩ := (bijective_rootCovector (P := P) (isUnit_iff_ne_zero.2 two_ne_zero)).2 Ξ
  exact ⟨ξ, rfl, P, 𝟙 _, ξ, inferInstance, χ, hP, ξ.isMap_id, h⟩

end SatakeTheory.MainEquivalence
