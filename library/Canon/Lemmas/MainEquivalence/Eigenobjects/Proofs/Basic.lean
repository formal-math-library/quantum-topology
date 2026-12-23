import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwisted
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints
import Canon.Lemmas.SatakeTheory.Existence.Representations.DegreeZero
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# Eigenobjects

Let a field `K` act on a half-twisted crystal on the stack of bundles.  It is an eigenobject if each
representation of the dual group takes it to a finite sum of copies of itself, at every point of the
curve, and if the crystal that the representation gives along the curve does not vary: its covectors
vanish on the vectors that move the point and keep the bundle.

## Main definitions

* `SatakeTheory.MainEquivalence.HasNoCodirection`: crystals that do not vary along the curve.
* `SatakeTheory.MainEquivalence.IsEigenobject`: eigenobjects over a field.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  (η : classifyingPoints k Hd ⟶ BG.obj) {L : StackLine (bunStack X (hopfGroup k H))}
  (b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
  {N : StableHomotopy (isStableCategory_halfTwisted L)}

/-- The values of a colour along the curve, as crystals on the gerbe with a point of the curve. -/
abbrev valuesAlong (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :
    StableHomotopy (isStableCategory_halfTwisted L) ⥤ StableHomotopy (isStableCategory_qcoh
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham) :=
  StableHomotopy.map _ _ ((lift (SSet.const O) (𝟙 _) ≫ b) ≫ (halfTwistedProd L _).ι)

section Algebra

variable {A : Type u} [CommRing A] [Algebra k A]

/-- For given values of colours, **the crystals of representations do not vary along the curve**, in
terms of an algebra that acts: their covectors vanish on the vectors that keep the bundle. -/
def HasNoCodirectionFor (α : A →ₐ[k] End ((ofHalfTwisted L).obj N)) : Prop :=
  ∀ {V : FDComod.{u, u} k Hd} {c : SheafClasses BG}, IsRepresentationClass η (degreeZero V) c →
    ∀ {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
      sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c →
    ∀ β : A →ₐ[k] End ((valuesAlong b O).obj N),
      (∀ (a : A) (f : N ⟶ N), (ofHalfTwisted L).map f = α a → β a = (valuesAlong b O).map f) →
      ∀ {z : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj}
        [IsDomain (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj z)]
        {χ : A →ₐ[k] ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj z}
        {ξ : ClassicalPrestack.Covector z}, Joint.IsCharacteristic β χ ξ →
          ∀ {v : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj} (g : v ⟶ z)
            (D : tangentVectors
              (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.map g).hom)
            {w : (squareRootGerbe L).obj} (m : w ⟶ v.fst),
              D.1 ∘ₗ ((squareRootGerbe L).p.map m).hom.toLinearMap = 0 → ξ.toFun g D = 0

/-- **The crystals of representations do not vary along the curve**, in terms of an algebra that
acts. -/
def HasNoCodirection (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))
    (α : A →ₐ[k] End ((ofHalfTwisted L).obj N)) : Prop :=
  ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))),
    IsColourValue hS hG b ∧ HasNoCodirectionFor η b α

end Algebra

variable {K : Type u} [Field K] [Algebra k K]

/-- **Eigenobjects** for given values of colours. -/
structure IsEigenobjectFor (α : K →ₐ[k] End ((ofHalfTwisted L).obj N)) : Prop where
  /-- At a point of the curve a representation gives a finite sum of copies, linearly over `K`. -/
  exists_sum {V : FDComod.{u, u} k Hd} {c : SheafClasses BG}
    (hV : IsRepresentationClass η (degreeZero V) c)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c)
    (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)) :
    let F := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
      (actionAtPoint b x O)
    ∃ (n : ℕ) (i : Fin n → (N ⟶ F.obj N)) (p : Fin n → (F.obj N ⟶ N)),
      (∀ j l, i j ≫ p l = if j = l then 𝟙 N else 0) ∧ ∑ j, p j ≫ i j = 𝟙 (F.obj N) ∧
        ∀ (a : K) (f : N ⟶ N), (ofHalfTwisted L).map f = α a → ∀ j, i j ≫ F.map f = f ≫ i j
  /-- The crystals of representations do not vary along the curve. -/
  hasNoCodirection : HasNoCodirectionFor η b α

/-- **Eigenobjects**: half-twisted crystals on which a field acts, with trivial values of all
representations. -/
def IsEigenobject (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))
    (α : K →ₐ[k] End ((ofHalfTwisted L).obj N)) : Prop :=
  ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))),
    IsColourValue hS hG b ∧ IsEigenobjectFor η b α

variable {η} in
/-- Eigenobjects do not vary along the curve. -/
theorem IsEigenobject.hasNoCodirection
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)} (h : IsEigenobject η S α) :
    HasNoCodirection η S α := by
  obtain ⟨χ, hχ, hS, hG, b, hb, h⟩ := h
  exact ⟨χ, hχ, hS, hG, b, hb, h.hasNoCodirection⟩

end SatakeTheory.MainEquivalence

end
