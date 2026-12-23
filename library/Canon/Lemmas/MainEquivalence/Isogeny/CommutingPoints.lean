import Canon.Lemmas.LanglandsTheory.ChainMoves.Basic
import Canon.Lemmas.MainEquivalence.Isogeny.ChainPoints
import Canon.MainEquivalence.IsogenyHom

/-!
# Points that commute with the image of a homomorphism

A map from a bundle to one of a second group along a homomorphism stays one when it is multiplied by
a point of the second group that commutes with the image of the first one.  So a chain of induced
bundles is induced in several ways.

## Main definitions

* `MainEquivalence.twistAlong`: the map multiplied by a point.
* `MainEquivalence.InducedBundles.twist`: the induced bundles of a chain.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral
open LanglandsTheory.ChainMoves
open SatakeTheory.MainEquivalence (isogenyHom)
open scoped MonObj

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁}

section Torsors

variable {Y : Over (Spec (CommRingCat.of k))}

variable (φ) in
/-- A point of the second group commutes with the image of the first one. -/
def CommutesWithImage (z : Y ⟶ hopfGroup k H₂) : Prop :=
  ∀ {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ Y) (c : T ⟶ hopfGroup k H₁),
    Commute (t ≫ z) (c ≫ isogenyHom φ)

/-- A map along a homomorphism multiplied by a point that commutes with the image. -/
def twistAlong {P' : SchemeTorsor (hopfGroup k H₁) Y} {P : SchemeTorsor (hopfGroup k H₂) Y}
    (w : TorsorMapAlong φ P' P) {z : Y ⟶ hopfGroup k H₂} (hz : CommutesWithImage φ z) :
    TorsorMapAlong φ P' P where
  hom := lift w.hom (P'.proj ≫ z) ≫ P.act
  hom_proj := by rw [Category.assoc, P.act_proj, lift_fst_assoc, w.hom_proj]
  act_hom := by
    have h := hz (P'.act ≫ P'.proj) (snd _ _)
    rw [Category.assoc] at h
    rw [comp_lift_assoc, w.act_hom, ← P.action.act_mul, ← h.eq, P.action.act_mul,
      ← Category.assoc P'.act, P'.act_proj, comp_lift_assoc, Category.assoc]

end Torsors

namespace InducedBundles

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A : ChainPoint.{u, w} X (hopfGroup k H₁)}

/-- The induced bundles of a chain with the maps to them multiplied by arcs that commute with the
image. -/
@[reducible] def twist (T : InducedBundles φ A)
    {z : ∀ n : ChainNode A.operation, Disc A n ⟶ hopfGroup k H₂}
    (hz : ∀ n, CommutesWithImage φ (z n))
    (h : ∀ {n n' : ChainNode A.operation} (hn : n ≤ n'), discMap hn ≫ z n = z n') :
    InducedBundles φ A :=
  { T with
    along := fun n => twistAlong (T.along n) (hz n)
    restrict_along := fun {n n'} hn => by
      change (A.restrict hn).hom ≫ lift (T.along n).hom ((A.torsor n).proj ≫ z n) ≫
        (T.torsor n).act = (lift (T.along n').hom ((A.torsor n').proj ≫ z n') ≫
          (T.torsor n').act) ≫ (T.restrict hn).hom
      rw [Category.assoc, (T.restrict hn).act_hom, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc,
        lift_snd, T.restrict_along, ← h hn, ← Category.assoc (A.restrict hn).hom,
        (A.restrict hn).isPullback.w, Category.assoc] }

end InducedBundles

end MainEquivalence
