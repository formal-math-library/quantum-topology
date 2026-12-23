/-
One surface closed by discs under two namings of its discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ClosureUnique
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelClosure

/-!
# Renamed discs

A triangulated surface has one closure by discs, so two closures of it that only name the discs
differently are relabellings of each other by the identity of the vertices.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.of_marked_eq`: the relabelling.
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open PreAbstractSimplicialComplex
open _root_.TuraevViro

variable {n : ℕ} {ι ι' : Type} {K K' : PreAbstractSimplicialComplex (Fin n)}
  {P P' : Set (Fin 3 → Fin n)} {v : ι → Fin n} {v' : ι' → Fin n}

/-- **Two closures of one surface that name the discs differently.** -/
theorem IsRelabelling.of_marked_eq (S : DiscClosure K P v) (S' : DiscClosure K' P' v')
    (hK : K' = K) (hP : P' = P) (e : ι ≃ ι') (hv : ∀ a, v' (e a) = v a) :
    IsRelabelling S S' (Equiv.refl _) e := by
  classical
  subst hK hP
  have hface : ∀ d x, Sum.map id e.symm (S'.face d) = Sum.inr x → S'.face d = Sum.inr (e x) := by
    intro d x hd
    rcases h : S'.face d with t | y <;> rw [h] at hd <;>
      simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inr.injEq] at hd
    rw [← hd, e.apply_symm_apply]
  let S₁ : DiscClosure K' P' v :=
    { rot := S'.rot
      face := Sum.map id e.symm ∘ S'.face
      discBase := S'.discBase ∘ e
      vert_surjective := S'.vert_surjective
      card_le_three := S'.card_le_three
      vert_eq_iff := S'.vert_eq_iff
      face_eq_iff := fun d d' => ⟨fun h => (S'.face_eq_iff d d').1
          ((Function.Injective.sumMap Function.injective_id e.symm.injective) h),
        fun h => congrArg (Sum.map id e.symm) ((S'.face_eq_iff d d').2 h)⟩
      face_side := fun t => congrArg (Sum.map id e.symm) (S'.face_side t)
      next_side := S'.next_side
      face_discBase := fun a => by simp [S'.face_discBase]
      vert_discBase := fun a => (S'.vert_discBase (e a)).trans (hv a)
      disc_vertex_inj := fun d d' x x' h h' => S'.disc_vertex_inj d d' _ _ (hface d x h)
        (hface d' x' h')
      disc_opposite := fun d x h => by
        obtain ⟨t, ht⟩ := S'.disc_opposite d _ (hface d x h)
        exact ⟨t, congrArg (Sum.map id e.symm) ht⟩ }
  obtain rfl : S₁ = S := ShortProofs.TuraevViro.subsingleton_discClosure.elim _ _
  refine ⟨fun a b _ => Iff.rfl, fun d d' hd => ?_, fun a => rfl⟩
  obtain rfl : d' = d := Subtype.ext hd
  rfl

end ShortProofs.TuraevViroExtended.Pieces
