/-
A central homomorphism with a counting point exhibits a Drinfeld centre.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.Nondegenerate
import Canon.Lemmas.TopologicalTheories.Fusion.CentreEssSurj
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.Free
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Injective
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.CountingPoint
import Canon.Lemmas.TopologicalTheories.Fusion.Transport.EndsPoints
import Canon.Lemmas.SemisimpleAbelian.Schur

/-!
# The Drinfeld centre from a counting point

A linear central homomorphism out of a nondegenerate braided fusion 2-category into
`2Vect_G^ω` that has a counting point and dominant images and reaches every degree exhibits
the Drinfeld centre.

* `FarTopology.Fusion.isDrinfeldCentre_of_countingPoint`: the criterion.
-/

universe z w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.GradedTwoVect

/-- **A counting point exhibits the Drinfeld centre.** -/
theorem isDrinfeldCentre_of_countingPoint {k : Type z} [Field k] [CharZero k] [IsAlgClosed k]
    {Z : Type u} [Bicategory.{w, v} Z]
    [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] {MZ : MonoidalBicategory Z}
    {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
      MZ.tensorUnit MZ.twoUnitors}
    (hB : IsFusionTwoCategory k MZ) (hnd : IsNondegenerate k Br)
    {G : Type} [Group G] [Finite G] {ω : (Fin 4 → G) → kˣ} {hω : IsNormalizedCocycle ω}
    (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω))
    (hK : K.toPseudofunctor.IsLinear k) (hcov : ∀ g : G, ∃ b x, (K.obj b).deg x = g)
    (hpt : HasCountingPoint k MZ K.toPseudofunctor)
    (hdom : HasDominantImages K.toPseudofunctor) : K.IsDrinfeldCentre := by
  have := hB.isLinear.toLocallyLinear
  have hF := hB.isFiniteSemisimpleTwoCategory
  have : Fintype G := Fintype.ofFinite G
  have hG : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have : ∀ b b' : Z, IsPresemisimple (b ⟶ b') := fun b b' =>
    (hF.isFiniteSemisimple b b').1.toIsPresemisimple
  have : ∀ b b' : Z, IsIdempotentComplete (b ⟶ b') := fun b b' => by
    have := (hF.isFiniteSemisimple b b').1
    infer_instance
  have : ∀ b b' : Z, HasKernels (b ⟶ b') := fun b b' =>
    SemisimpleAbelian.hasKernels_of_regular _ fun {X Y} f => by
      have := (hF.isFiniteSemisimple b b').1
      refine SemisimpleAbelian.exists_regular_of_schur (P := fun S => Simple S)
        (fun hS hT t ht => ?_) (fun X => ?_) f
      · have := hS; have := hT; exact (hF.isFiniteSemisimple b b').isIso_of_ne_zero ht
      · obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
        refine ⟨n, S, fun j => c.ι j ≫ e.hom, fun j => e.inv ≫ c.π j, hS, ?_⟩
        have ht := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hc)
        simpa [Preadditive.comp_sum, Preadditive.sum_comp] using ht
  have := hB.simple_unit
  obtain ⟨D⟩ := hpt.nonempty_pointData K hK hB.isLinear (fun a => hF.hasAdjoints a)
    fun a η r η_r hη hb => exists_map₂_eq_of_central_of_bijective hnd hF.hasAdjoints
      hB.exists_leftDual hη η_r hb
  have hlift : ∀ b b', (K.lift b b').IsEquivalence := fun b b' =>
    D.isEquivalence_lift hK hB.isLinear hG (fun _ => Detection.eq_one_of_pointConj_eq D hK
      hB.isLinear hG hF.separableMonadsSplit hnd hdom hcov) b b' (hdom b b')
  have := hF.hasFiniteDirectSums
  exact TwistedCentre.isDrinfeldCentre_of_degrees K hF.separableMonadsSplit hG hlift hcov

end FarTopology.Fusion

end
