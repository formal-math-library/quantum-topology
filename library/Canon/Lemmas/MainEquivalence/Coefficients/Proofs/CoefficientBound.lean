import Canon.Lemmas.MainEquivalence.AffineImages.Proofs.DirectImageDegrees
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ScaledCoefficient
import Canon.Lemmas.MainEquivalence.PrincipalSteps.Proofs.StratumBound
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees

/-!
# Upper bounds for coefficients

Inverse images of complexes of modules over operators and twists by exponentials keep upper bounds.
A direct image along an affine space raises degrees by its dimension at most. A half-twisted crystal
that is bounded above on charts has the same bound at all points over smooth algebras.

## Main results

* `MainEquivalence.isLE_directImage`: direct images.
* `MainEquivalence.isLE_derivedPullback`: inverse images.
* `MainEquivalence.isLE_chartComplex`: half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (chartComplex derivedPullback directImage directImageAdjunction
  exponentialTwist)
open DerivedCategory.TStructure
open DerivedGeometry.SmoothCrystals (twist)

namespace MainEquivalence

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section

variable {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] (f : A →ₐ[k] B) {b : ℤ}

/-- Direct images keep lower bounds. -/
theorem isGE_directImage {K : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    (hK : K.IsGE b) : ((directImage f).obj K).IsGE b := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (f.commutes r).symm
  obtain ⟨e⟩ : Nonempty ((derivedPullback f).obj
      (DerivedCategory.freeObject (differentialOperators k A)) ≅ transferObject k A B) :=
    Joint.nonempty_derivedPullback_freeObject_iso k A B
  refine (DerivedCategory.isGE_iff _ _).2 fun i hi =>
    DerivedCategory.isZero_homologyFunctor fun g => ?_
  have := t.isGE_shift K b i (b - i)
  have key (g : (derivedPullback f).obj (DerivedCategory.freeObject (differentialOperators k A)) ⟶
      K⟦i⟧) : g = 0 := by
    rw [← cancel_epi e.inv, Limits.comp_zero]
    exact t.zero _ 0 (b - i) (by lia)
  refine (cancel_mono (((directImage f).commShiftIso i).app K).inv).1
    (((directImageAdjunction f).homEquiv _ _).symm.injective ?_)
  exact (key _).trans (key _).symm

/-- **Inverse images keep upper bounds.** -/
theorem isLE_derivedPullback {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hK : K.IsLE b) : ((derivedPullback f).obj K).IsLE b :=
  (t.isLE_iff_orthogonal b (b + 1) rfl _).2 fun Y g hY => by
    have := isGE_directImage f hY
    refine ((directImageAdjunction f).homEquiv _ _).injective ?_
    exact (t.zero _ b (b + 1)).trans (t.zero _ b (b + 1)).symm

end

variable [CharZero k]

/-- **The direct image along an affine space** raises degrees by its dimension at most. -/
theorem isLE_directImage {A B : CommAlgCat.{u} k} [Algebra.Smooth k A] [Algebra.Smooth k B]
    {p : A ⟶ B} {n : ℕ} {x : Fin n → B} (h : BunUnipotent.IsFreeExtension p x)
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k B))} {b : ℤ} (hK : K.IsLE b) :
    ((directImage p.hom).obj K).IsLE (b + n) := by
  obtain ⟨e, he⟩ := h.exists_iso_mvPolynomial
  simpa using Joint.isLE_directImage (CommAlgCat.algEquivOfIso e) (f := p.hom)
    (fun r => ConcreteCategory.congr_hom he r) hK

/-- **Twists keep upper bounds.** -/
theorem isLE_exponentialTwist {B : Type u} [CommRing B] [Algebra k B] [Algebra.Smooth k B]
    (ψ : B) {K : DerivedCategory (ModuleCat.{u} (differentialOperators k B))} {b : ℤ}
    (hK : K.IsLE b) : ((exponentialTwist ψ).obj K).IsLE b :=
  (DerivedCategory.isLE_iff _ _).2 fun i hi =>
    ((twist (k := k) ψ).map_isZero ((DerivedCategory.isLE_iff _ _).1 hK i hi)).of_iso
      (((twist (k := k) ψ).mapDerivedHomologyIso i).app K)

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hG : HopfAlgebra.IsReductive k H)
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))

/-- **Half-twisted crystals that are bounded above on charts** are so at all smooth points. -/
theorem isLE_chartComplex {F : StableHomotopy (isStableCategory_halfTwisted L)} {b : ℤ}
    (hF : (halfTwistedTStructure hG L).le b F) (w : (squareRootGerbe L).obj)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj w)] :
    ((chartComplex w).obj ((ofHalfTwisted L).obj F)).IsLE b := by
  obtain ⟨I, a, ha, hl, h⟩ := exists_smooth_gerbeCharts hG X L
  refine (DerivedCategory.isLE_iff _ _).2 fun i hi => ?_
  obtain ⟨e⟩ := Joint.nonempty_chartModule_shift_iso w ((ofHalfTwisted L).obj F) i
  refine (isZero_chartModule_of_smooth fun p => ?_).of_iso e.symm
  obtain ⟨j, y, m, ⟨n⟩, hm, hp⟩ := h w p
  have hy : Algebra.Smooth k ((squareRootGerbe L).p.obj y) :=
    let := ((squareRootGerbe L).p.map m).hom.toRingHom.toAlgebra
    have : IsScalarTower k ((squareRootGerbe L).p.obj w) ((squareRootGerbe L).p.obj y) :=
      .of_algebraMap_eq fun r => (((squareRootGerbe L).p.map m).hom.commutes r).symm
    have : Algebra.Smooth ((squareRootGerbe L).p.obj w) ((squareRootGerbe L).p.obj y) := hm
    .comp k ((squareRootGerbe L).p.obj w) _
  have := ha j
  have h₁ : ((chartComplex (a j)).obj ((ofHalfTwisted L).obj F)).IsLE b :=
    (DerivedCategory.isLE_iff _ _).2 fun l hl' => by
      obtain ⟨e⟩ := Joint.nonempty_chartModule_shift_iso (a j) ((ofHalfTwisted L).obj F) l
      have := ((isReadOn_halfTwistedTStructure hG L).le_iff b F).1 hF ⟨a j, ha j, hl j⟩ l hl'
      exact ((isZero_chartHomology_iff (a j) (hl j) _).1 (this.of_iso ((chartHomology _).mapIso
        (((ofHalfTwisted L).commShiftIso l).app F).symm))).of_iso e.symm
  obtain ⟨c⟩ := Joint.nonempty_chartComplex_iso n
  obtain ⟨e'⟩ := Joint.nonempty_chartModule_shift_iso y ((ofHalfTwisted L).obj F) i
  exact ⟨y, hy, m, hm, hp, ((DerivedCategory.isLE_iff _ _).1
    (isLE_derivedPullback ((squareRootGerbe L).p.map n).hom h₁) i hi).of_iso
      (e' ≪≫ (DerivedCategory.homologyFunctor _ i).mapIso (c.app _).symm)⟩

end MainEquivalence

end
