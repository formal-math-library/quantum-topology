import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.AttachSum
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Symmetrisation

The legs of one colour are attached to a new circle in all possible orders and the results are
averaged. For open diagrams of one colour this is the map `χ` from `B` to the space of closed
diagrams on a circle.

## Main definitions

* `Canon.FiniteType.JacobiSpace.symmetrizeLegs`: symmetrisation of the legs sent to `none`.
* `Canon.FiniteType.chi`: the symmetrisation map `χ : B → C`.
* `Canon.FiniteType.mixedSymmetrization`: symmetrisation of one label modulo link relations.
-/

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

noncomputable section

variable (R : Type*) [CommRing R] [Algebra ℚ R] {X : Skeleton} {C C' : Type*}

namespace JacobiSpace

/-- One over the number of orders of the legs to be attached. -/
def orderWeight {L : ℕ} (f : C → Option C') (colour : Fin L → C) : R :=
  algebraMap ℚ R (1 / (Nat.factorial (attachedLegs f colour).card : ℚ))

/-- The mean, over all orders, of the classes of `D` with legs attached to a new circle. -/
def attachMean (f : C → Option C') (D : JacobiDiagram X C) : StarredSpace R X.addCircle C' :=
  orderWeight R f D.colour • attachSum R f D

theorem linearCombination_attachMean (f : C → Option C') (r : JacobiDiagram X C →₀ R)
    (hr : r ∈ jacobiRelations R) :
    Finsupp.linearCombination R (attachMean R f) r = 0 := by
  rcases hr with ((⟨D, E, ⟨e⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩ <;>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  · rw [attachMean, attachMean, orderWeight, orderWeight, attachSum_eq_of_iso f e,
      e.card_attachedLegs f, sub_self]
  · show orderWeight R f D.colour • attachSum R f D +
      orderWeight R f D.colour • attachSum R f (D.flipVertex w) = 0
    rw [attachSum_flipVertex, smul_neg, add_neg_cancel]
  · show orderWeight R f D.colour • attachSum R f D +
      orderWeight R f D.colour • attachSum R f (D.rewire (D.ihxCycle u i w j)) +
      orderWeight R f D.colour •
        attachSum R f (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) = 0
    rw [← smul_add, ← smul_add, attachSum_ihx f D huw h, smul_zero]
  · show orderWeight R f T.colour • attachSum R f (T.mergePoints x p hp) -
      orderWeight R f T.colour • attachSum R f T +
      orderWeight R f T.colour • attachSum R f (T.swapPoints x p hp) = 0
    rw [attachSum_stu, smul_sub]
    abel

/-- The symmetrisation of the legs whose colour `f` sends to `none`, before link relations are
imposed: the mean over all orders of attaching them to a new circle, the last one; the other legs
take the colour given by `f`. `chi` and `mixedSymmetrization` are made from it. -/
def symmetrizeLegs (f : C → Option C') : StarredSpace R X C →ₗ[R] StarredSpace R X.addCircle C' :=
  JacobiModule.lift (fun D => attachMean R f D.1) fun r hr =>
    (Finsupp.linearCombination_mapDomain (v' := attachMean R f) R Subtype.val r).symm.trans
      (linearCombination_attachMean R f _ hr)

@[simp]
theorem symmetrizeLegs_mk (f : C → Option C') (D : JacobiDiagram X C)
    (h : D.HasNoClosedComponent) :
    symmetrizeLegs R f (JacobiModule.mk D h) = attachMean R f D :=
  JacobiModule.lift_mk _ _ D h

theorem symmetrizeLegs_mem_linkRelations [DecidableEq C] [DecidableEq C'] (e : C ≃ Option C')
    {v : StarredSpace R X C} (hv : v ∈ linkRelations R) :
    symmetrizeLegs R e v ∈ linkRelations R := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  | mem u hu =>
    obtain ⟨D, a, y, h, hD, rfl⟩ := hu
    rw [map_sum]
    simp only [symmetrizeLegs_mk]
    show ∑ b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y},
      orderWeight R e (skipColour D.colour a) • attachSum R e (D.graft a b b.2.1) ∈ _
    rw [← Finset.smul_sum]
    refine Submodule.smul_mem _ _ ?_
    let E := D.recolour (Function.update D.colour a y)
    let a' : Fin E.numLegs := a
    have hE : E.HasNoClosedComponent := hD
    have hmem : ∀ b : Fin D.numLegs, (b ≠ a ∧ D.colour b = y) ↔
        ((b : Fin E.numLegs) ≠ a' ∧ E.colour b = y) := fun b =>
      and_congr_right fun hb => by
        show D.colour b = y ↔ Function.update D.colour a y b = y
        rw [Function.update_of_ne hb]
    let G : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y} →
        {b : Fin E.numLegs // b ≠ a' ∧ E.colour b = y} := fun b => ⟨b.1, (hmem b.1).1 b.2⟩
    have hsum : ∑ b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y},
        attachSum R e (D.graft a b b.2.1) =
        ∑ b : {b : Fin E.numLegs // b ≠ a' ∧ E.colour b = y},
          attachSum R e (E.graft a' b b.2.1) :=
      Fintype.sum_bijective G
        ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h :),
          fun b => ⟨⟨b.1, (hmem b.1).2 b.2⟩, rfl⟩⟩ _ _ fun b =>
        congrArg (attachSum R e) (D.graft_recolour_update a b.1 b.2.1 y).symm
    rw [hsum]
    have hca : E.colour a' = y := by simp [E, a', recolour]
    rcases hy : e y with _ | z
    · rw [attachSum_link_attached (⇑e) E a' (by simp [attachedLegs, hca, hy]) y fun c =>
        ⟨fun hc => e.injective (hc.trans hy.symm), fun hc => hc ▸ hy⟩]
      exact Submodule.zero_mem _
    · exact attachSum_link_kept (⇑e) E hE a' (by simp [keptLegs, hca, hy]) y z fun c =>
        ⟨fun hc => e.injective (hc.trans hy.symm), fun hc => hc ▸ hy⟩

end JacobiSpace

/-- The symmetrisation map `χ : B → C`: an open diagram goes to the mean, over all orders of its
legs, of the diagrams with the legs attached to the circle in that order.


-/
def chi : OpenJacobiSpace R Unit →ₗ[R] ClosedJacobiSpace R Skeleton.circle :=
  JacobiSpace.symmetrizeLegs R (X := Skeleton.circles 0) fun _ : Unit => (none : Option Empty)

/-- The symmetrisation `χ_y` with respect to one label of a space of mixed diagrams: the label
that `e` sends to `none` becomes the new circle.


-/
def mixedSymmetrization [DecidableEq C] [DecidableEq C'] (e : C ≃ Option C') :
    MixedJacobiSpace R X C →ₗ[R]
      MixedJacobiSpace R ⟨X.numCircles + 1, X.numIntervals⟩ C' :=
  Submodule.mapQ (linkRelations R) (linkRelations R) (symmetrizeLegs R e)
    fun _ hv => symmetrizeLegs_mem_linkRelations R e hv

end

end Canon.FiniteType
