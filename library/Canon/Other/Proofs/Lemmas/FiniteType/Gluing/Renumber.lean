import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Partial
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaRename

/-!
# Gluings with the circles in another order

Renumbering the circles of a gluing, and starting each of them at another piece, renames the
circles of the glued diagrams; so `ι_n` of a glued series does not change.

## Main results

* `Canon.FiniteType.FramedChordSpace.mapCircles_glue`
* `Canon.FiniteType.LMO.iotaSeries_glue_eq_of_isRotated`
-/

noncomputable section

namespace Canon.FiniteType

open Gluing

variable {k k' m n : ℕ} {p : Fin k → List (Fin m × Bool)} {p' : Fin k' → List (Fin m × Bool)}

namespace Gluing

/-- Gluings renumbered and rotated have the same number of pieces on each strand. -/
theorem IsGluing.of_isRotated (hp : IsGluing p) (e : Fin k ≃ Fin k')
    (h : ∀ c, p' (e c) ~r p c) : IsGluing p' := fun s => by
  rw [← hp s]
  exact (Fintype.sum_equiv e _ _ fun c => ((h c).perm.map Prod.fst).count_eq s |>.symm).symm

end Gluing

namespace FramedChordSpace

variable {R : Type*} [CommRing R]

/-- Renaming the circles of a glued diagram is gluing along the renumbered gluing. -/
theorem mapCircles_glue (hp : IsGluing p) (hp' : IsGluing p') (e : Fin k ≃ Fin k')
    (h : ∀ c, p' (e c) ~r p c) (x : FramedChordSpace R (Skeleton.strands m) n) :
    mapCircles e (glue hp x) = glue hp' x := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [glue_ofDiagram_mk, glue_ofDiagram_mk, glueClass, glueClass, map_zsmul,
      mapCircles_classOf e (Fintype.card_fin n) fun a =>
        (count_glueWord hp _ a).trans (w.count_eq_two a),
      show glueSign p' w.word = glueSign p w.word from
        (Fintype.prod_equiv e _ _ fun c => ((h c).perm.map _).prod_eq.symm).symm]
    refine congrArg (_ • ·) (ChordWord.classOf_congr_order fun c => ?_)
    rcases c with c | c
    · obtain ⟨c, rfl⟩ := e.surjective c
      show (Skeleton.circles k').SameOrder (.inl (e c))
        (glueWord p w.word (.inl (e.symm (e c)))) (glueWord p' w.word (.inl (e c)))
      rw [e.symm_apply_apply]
      exact isRotated_flatMap (h c).symm _
    · exact c.elim0
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

end FramedChordSpace

/-- The class of `ι_n` of a glued series does not depend on the numbering of the circles nor on
the pieces at which they begin. -/
theorem LMO.iotaSeries_glue_eq_of_isRotated {R : Type} [CommRing R] [Algebra ℚ R]
    (hp : IsGluing p) (hp' : IsGluing p') (e : Fin k ≃ Fin k') (h : ∀ c, p' (e c) ~r p c)
    (x : ∀ d, FramedChordSpace R (Skeleton.strands m) d) :
    iotaSeries n (fun d => FramedChordSpace.glue hp' (x d)) =
      iotaSeries n fun d => FramedChordSpace.glue hp (x d) := by
  rw [← iotaSeries_mapCircles e fun d => FramedChordSpace.glue hp (x d)]
  simp only [FramedChordSpace.mapCircles_glue hp hp' e h]

end Canon.FiniteType

end
