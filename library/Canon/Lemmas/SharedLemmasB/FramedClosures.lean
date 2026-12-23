/-
Framed closures of a braid in space and in the sphere.
-/
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Lemmas.Braid.FramedClosureVertical
import Canon.Lemmas.Export.FiniteType.BlackboardClosure

/-!
# Framed closures of a braid in space and in the sphere

The closure of a braid with its blackboard framing is a link in `ℝ³` with a field of vectors, or a
link in the 3-sphere with integers, the signed numbers of crossings of a component with itself.  The
integers are the self-linking numbers of the field, and the two notions agree.

## Main result

* `SharedLemmasB.isBlackboardClosure_iff`: a framed link in `ℝ³` is a closure of a braid with the
  blackboard framing exactly when this holds for its image in the sphere with its self-linking
  numbers.
-/

open scoped Manifold

namespace SharedLemmasB

open Braid Export ReshetikhinTuraev

variable {n m : ℕ}

/-- **Framed closures of a braid.** Let `K` be a framed link in `ℝ³` and `L` its image in the
3-sphere, framed by the self-linking numbers of the components of `K`.  Then `K` is a closure of a
braid with the blackboard framing exactly when `L` is one, for some names of the components through
the positions of the braid. -/
theorem isBlackboardClosure_iff {β : BraidGroup n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hL : L.toLink = K.toLink.toSphere)
    (hK : ∀ c, (K.component c).IsSelfLinkingNumber (L.framing c)) :
    IsBlackboardClosure β K ↔ ∃ g, IsFramedBraidClosure β g L := by
  constructor
  · rintro ⟨w, K₀, rfl, ⟨f, h₀⟩, hb, hiso⟩
    refine exists_isFramedBraidClosure_of_isFramedClosure (e := fun c => Component.mk w (f c))
      ⟨f, K₀.toLink, h₀, ?_, fun _ => rfl, fun c => ?_⟩
    · rw [hL]
      exact Knot.Link.isotopic_toSphere_iff.2 hiso.toLink.symm
    · obtain ⟨δ₁, hδ₁, e₁⟩ := (hK c).exists_linkingIntegral_pushoff_eq
      obtain ⟨δ₂, hδ₂, e₂⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
      obtain ⟨δ₃, hδ₃, e₃⟩ := h₀.exists_pos_linkingIntegral_pushoff_eq hb c
      have hδ : 0 < min δ₁ (min δ₂ δ₃) := lt_min hδ₁ (lt_min hδ₂ hδ₃)
      have h := (e₂ _ hδ ((min_le_right _ _).trans (min_le_left _ _)) c).trans
        (e₁ _ hδ (min_le_left _ _))
      rw [e₃ _ hδ ((min_le_right _ _).trans (min_le_right _ _))] at h
      exact Int.cast_injective (mul_left_cancel₀ (by positivity) h.symm)
  · rintro ⟨g, hg⟩
    obtain ⟨w, e, rfl, h⟩ := hg.exists_isFramedClosure
    obtain ⟨f, L₀, h₀, -, hiso⟩ := h.exists_isotopicB_upright hL hK
    exact (isBlackboardClosure_upright ⟨f, h₀⟩).of_isotopic hiso.symm

end SharedLemmasB
