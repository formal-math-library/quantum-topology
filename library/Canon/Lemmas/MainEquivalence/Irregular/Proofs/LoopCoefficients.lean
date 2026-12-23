import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.LatticeFunctor
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.BundleValues
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.CommonRoots
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.WhittakerIntegral
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.ArcInvariance

/-!
# Whittaker coefficients as integrals over loops

A Whittaker coefficient of a half-twisted crystal is, smooth locally on the base, a Whittaker
integral of the complexes at the bundles that loops make of another bundle.

## Main results

* `SatakeTheory.MainEquivalence.exists_isZero_derivedPullback`: if these integrals vanish, so does the
  coefficient.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement ClassicalLanglands HopfAlgebra SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor.Joint (chartComplex derivedPullback directImage exponentialTwist)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Translates of the universal point of an orbit and changes of the base. -/
theorem map_mul_orbitPoint {ι : Type u} {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
    {D : CellDatum k H ι Λ Λ'} {b : D.P.Base} {m : ι → ℤ} (ν : Λ') {S S' W : CommAlgCat.{u} k}
    (q : S ⟶ S') (i : CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) S') ⟶ W)
    (h : LoopGroup k H S) :
    pointsMap k H (mapCoeffAlgHom (mapPolynomial (D.OrbitIndex b m ν) q ≫ i).hom)
        (pointsMap k H (mapCoeffAlgHom (toPolynomial _ S).hom) h * D.orbitPoint b m ν S) =
      pointsMap k H (mapCoeffAlgHom i.hom) (pointsMap k H (mapCoeffAlgHom (toPolynomial _ S').hom)
        (pointsMap k H (mapCoeffAlgHom q.hom) h) * D.orbitPoint b m ν S') := by
  have e : (mapPolynomial (D.OrbitIndex b m ν) q).hom.comp (toPolynomial _ S).hom =
      (toPolynomial _ S').hom.comp q.hom :=
    AlgHom.ext fun s => MvPolynomial.map_C q.hom.toRingHom s
  rw [CommAlgCat.hom_comp, LaurentSeries.mapCoeffAlgHom_comp, ← pointsMap_pointsMap, map_mul,
    pointsMap_pointsMap, ← LaurentSeries.mapCoeffAlgHom_comp, e, LaurentSeries.mapCoeffAlgHom_comp,
    ← pointsMap_pointsMap]
  exact congrArg _ (congrArg _ (D.map_orbitPoint b m ν q.hom))

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

namespace LoopValues

variable {R : Type u} [CommRing R] [Algebra k R] {Z : ClassicalPrestack k}
  (M : LoopValues k H R (StableHomotopy (isStableCategory_qcoh Z.deRham))) {w : Z.obj}
  [Algebra.Smooth k (Z.p.obj w)]

/-- Complexes at loops that are those of crystals at a point are so at the points under it. -/
theorem nonempty_iso_chartComplex {B : Type u} [CommRing B] [Algebra k B] [Algebra.Smooth k B]
    (φ : R →ₐ[k] B) (g : LoopGroup k H B) {c : Z.obj} [Algebra.Smooth k (Z.p.obj c)] (a : c ⟶ w)
    {v : B →ₐ[k] Z.p.obj c} (j : Nonempty (M.obj φ g ⋙ derivedPullback v ≅ chartComplex c))
    {l : B →ₐ[k] Z.p.obj w} (hl : (Z.p.map a).hom.comp v = l) :
    Nonempty (M.obj (l.comp φ) (pointsMap k H (mapCoeffAlgHom l) g) ≅ chartComplex w) := by
  subst hl
  obtain ⟨j⟩ := j
  obtain ⟨i⟩ := Joint.nonempty_chartComplex_iso a
  obtain ⟨e⟩ := M.pullback φ g ((Z.p.map a).hom.comp v)
  exact ⟨e.symm ≪≫ Functor.isoWhiskerLeft (M.obj φ g) (Joint.derivedPullbackComp _ _).symm ≪≫
    Functor.isoWhiskerRight j _ ≪≫ i⟩

/-- Coefficients of crystals are twisted integrals of their complexes at loops. -/
theorem isZero_coefficient {S B : CommAlgCat.{u} k} [Algebra.Smooth k S] [Algebra.Smooth k B]
    (φ : R →ₐ[k] B) (g : LoopGroup k H B) (ψ : B) (f : S ⟶ B) (i : B ≅ Z.p.obj w)
    (e : Nonempty (M.obj (i.hom.hom.comp φ) (pointsMap k H (mapCoeffAlgHom i.hom.hom) g) ≅
      chartComplex w)) {N : StableHomotopy (isStableCategory_qcoh Z.deRham)}
    (h : IsZero ((M.obj φ g ⋙ exponentialTwist (k := k) ψ ⋙ directImage f.hom).obj N)) :
    IsZero ((Joint.coefficient w (f ≫ i.hom).hom (i.hom.hom ψ)).obj N) := by
  obtain ⟨e⟩ := e
  obtain ⟨j⟩ := M.nonempty_iso_of_algEquiv φ g ψ f.hom (CommAlgCat.algEquivOfIso i)
  exact h.of_iso ((Functor.isoWhiskerRight e.symm (exponentialTwist (k := k) (i.hom.hom ψ) ⋙
    directImage (i.hom.hom.comp f.hom)) ≪≫ j.symm).app N)

end LoopValues

variable {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {ι : Type u} [Finite ι] {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
  {D : CellDatum k H ι Λ Λ'} {b : D.P.Base} {m : ι → ℤ}
  {N : StableHomotopy (isStableCategory_halfTwisted L)}

/-- The coefficients on an orbit vanish after a change of the base if a twisted integral of
complexes at loops does. -/
theorem RegluedRoot.isZero_derivedPullback_coefficient {ν : Λ'} {C : DiscCover X}
    {P : OffPoint (hopfGroup k H) C} [Algebra.Smooth k P.algebra]
    {g : C.meet.obj (.op (.of k (MvPolynomial (D.OrbitIndex b m ν) P.algebra))) ⟶ hopfGroup k H}
    (c : RegluedRoot L P (toOrbit D b m ν P.algebra) g)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] {B : CommAlgCat.{u} k}
    [Algebra.Smooth k B] (f : P.algebra ⟶ B) {w : (squareRootGerbe L).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj w)] (n : c.point ⟶ w)
    (d : .of k (MvPolynomial (D.OrbitIndex b m ν) B) ≅ (squareRootGerbe L).p.obj w)
    (h : c.hom.map ≫ (squareRootGerbe L).p.map n =
      CommAlgCat.ofHom (MvPolynomial.mapAlgHom f.hom) ≫ d.hom) {R : Type u} [CommRing R]
    [Algebra k R]
    (M : LoopValues k H R (StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)))
    (φ : R →ₐ[k] MvPolynomial (D.OrbitIndex b m ν) B)
    (l : LoopGroup k H (MvPolynomial (D.OrbitIndex b m ν) B))
    (e : Nonempty (M.obj (d.hom.hom.comp φ) (pointsMap k H (mapCoeffAlgHom d.hom.hom) l) ≅
      chartComplex w))
    (hz : IsZero ((M.obj φ l ⋙ exponentialTwist (k := k) (D.orbitCharacter b m ν B) ⋙
      directImage (toOrbit D b m ν B).hom).obj ((ofHalfTwisted L).obj N))) :
    IsZero ((derivedPullback f.hom).obj
      ((c.coefficient (D.orbitCharacter b m ν P.algebra)).obj N)) := by
  have : Algebra.Smooth k (CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) B)) :=
    inferInstanceAs (Algebra.Smooth k (MvPolynomial (D.OrbitIndex b m ν) B))
  obtain ⟨i⟩ := c.nonempty_coefficient_comp_derivedPullback f n d h
  exact (M.isZero_coefficient φ l _ (toOrbit D b m ν B) d e hz).of_iso (i.app N)

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {P E : OffPoint (hopfGroup k H) (pointCover ht)}
  [Algebra.Smooth k P.algebra]
  {Θ : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
    StableHomotopy (isStableCategory_qcoh (framedLoops H E.algebra).deRham)}

/-- **Whittaker coefficients are integrals over loops**: if a loop `h` makes of one bundle another
one, and the Whittaker integrals at `h` vanish, the coefficients on the orbit of `1` vanish smooth
locally on the base. -/
theorem exists_isZero_derivedPullback (hΘ : IsBundleFamily E Θ) {S : CommAlgCat.{u} k}
    [Algebra.Smooth k S] {f : P.algebra ⟶ S} {φ : E.algebra ⟶ S} {h : LoopGroup k H S}
    {n : (E.push φ).move (loopSection k H S h) ⟶ P.push f} (hn : n.map = 𝟙 S)
    (hz : ∀ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (q : S ⟶ S'),
      IsZero (((LoopValues.ofCrystals Θ).whittakerIntegral D b m 0 (φ ≫ q).hom
        (pointsMap k H (mapCoeffAlgHom q.hom) h)).obj ((ofHalfTwisted L).obj N)))
    (c : RegluedRoot L P (toOrbit D b m 0 P.algebra)
      (loopSection k H _ (D.orbitLoop b m 0 P.algebra)))
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] (p : PrimeSpectrum S) :
    ∃ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (q : S ⟶ S'), q.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap q.hom.toRingHom) ∧
        IsZero ((derivedPullback (f ≫ q).hom).obj
          ((c.coefficient (D.orbitCharacter b m 0 P.algebra)).obj N)) := by
  have h₀ (R : CommAlgCat.{u} k) : D.orbitPoint b m 0 R = D.orbitLoop b m 0 R := by
    rw [CellDatum.orbitPoint, ofAdd_zero, map_one]
    exact (congrArg _ (map_one _)).trans (mul_one _)
  have hg : D.orbitPoint b m 0 S = pointsMap k H (mapCoeffAlgHom
      (mapPolynomial (D.OrbitIndex b m 0) f).hom) (D.orbitLoop b m 0 P.algebra) := by
    rw [← h₀]
    exact (D.map_orbitPoint b m 0 f.hom).symm
  obtain ⟨c', _, j⟩ := hΘ.exists_chartComplex_iso (.of k (MvPolynomial (D.OrbitIndex b m 0) S))
    (φ ≫ toPolynomial _ S) (pointsMap k H (mapCoeffAlgHom (toPolynomial _ S).hom) h *
      D.orbitPoint b m 0 S)
  obtain ⟨S', q, w, i, a, a', _, hq, hp, ha, ha'⟩ := exists_common_root hn c (congrArg _ hg) c' p
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj w) :=
    .of_equiv (A := MvPolynomial (D.OrbitIndex b m 0) S') (CommAlgCat.algEquivOfIso i)
  refine ⟨S', ‹_›, q, hq, hp, ?_⟩
  have e := (LoopValues.ofCrystals Θ).nonempty_iso_chartComplex (φ ≫ toPolynomial _ S).hom _ a' j
    (l := (mapPolynomial (D.OrbitIndex b m 0) q ≫ i.hom).hom) (congrArg CommAlgCat.Hom.hom ha')
  have hmap : (mapPolynomial (D.OrbitIndex b m 0) q ≫ i.hom).hom.comp (φ ≫ toPolynomial _ S).hom =
      i.hom.hom.comp ((toPolynomial _ S').hom.comp (φ ≫ q).hom) :=
    AlgHom.ext fun s => congrArg i.hom.hom (MvPolynomial.map_C q.hom.toRingHom _)
  rw [hmap, map_mul_orbitPoint] at e
  exact c.isZero_derivedPullback_coefficient (f ≫ q) a i ha (.ofCrystals Θ) _ _ e (hz S' ‹_› q)

end SatakeTheory.MainEquivalence

end
