import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ImageValues
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.VanishingAtPoints
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SmoothSupport

/-!
# Crystals that vanish over a class of points

Let a class of points of a prestack in groupoids be closed under maps.  Whether a crystal vanishes
over it can be seen at extensions of the smooth connected families in it.

## Main result

* `SatakeTheory.MainEquivalence.zeroOver_of_smoothFamilies`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback)
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)
open SatakeTheory.OneLabel (ZeroOver zeroOver_reached)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {U : ObjectProperty W.obj}
  (hU : ∀ {a b : W.obj}, (a ⟶ b) → U a → U b)

include hU

/-- **Crystals vanish over a class of points** if they do so at an extension of every smooth
connected family. -/
theorem zeroOver_of_smoothFamilies
    (hW : ∀ a : W.obj, U a → IsReduced (W.p.obj a) →
      ∃ x : W.obj, U x ∧ Algebra.FiniteType k (W.p.obj x) ∧ Nonempty (x ⟶ a))
    {F : StableHomotopy (isStableCategory_qcoh W.deRham)}
    (hF : ∀ a, U a → Algebra.Smooth k (W.p.obj a) → IsDomain (W.p.obj a) →
      ∃ (b : W.obj) (m : a ⟶ b), Nontrivial (W.p.obj b) ∧ Function.Injective (W.p.map m).hom ∧
        IsZero ((chartRestriction b).obj F)) : ZeroOver {a | U a} F := by
  let ι := restrictPointsι W U hU
  suffices h : IsZero ((OneLabel.crystalPullback ι).obj F) from
    fun y hy => (isZero_pullback_iff ι F).1 h y ⟨⟨_, hy⟩, rfl⟩
  refine isZero_of_smoothPoints (fun a ha => ?_) fun a ha ha' => ?_
  · obtain ⟨x, hx, hx', ⟨m⟩⟩ := hW a.1 a.2 ha
    exact ⟨⟨x, hx⟩, hx', ⟨U.homMk m⟩⟩
  · obtain ⟨b, m, hb, hm, h⟩ := hF a.1 a.2 ha ha'
    refine ⟨⟨b, hU m a.2⟩, U.homMk m, hb, hm, ?_⟩
    have h₀ : ZeroOver {y | Nonempty (b ⟶ y)} F :=
      (zeroOver_iff_forall_isZero (U := fun y => Nonempty (b ⟶ y)) fun g ⟨f⟩ => ⟨f ≫ g⟩).2
        fun c ⟨f⟩ => ((schemeInverse (pointSpecMap f)).map_isZero h).of_iso
          ((nonempty_chartRestriction_map_iso f).some.app F).symm
    refine (isZero_pullback_iff _ _).2 fun y hy => (zeroOver_pullback_iff (G := ι)).2
      (fun y hy => h₀ y hy.1) y ?_
    obtain ⟨z, hz⟩ := hy
    exact (congrArg (fun y : (restrictPoints W U hU).obj => Nonempty (b ⟶ y.obj)) hz).mp
      ⟨(LanglandsSpectral.pointLiftHom _ z).hom⟩

end SatakeTheory.MainEquivalence

end
