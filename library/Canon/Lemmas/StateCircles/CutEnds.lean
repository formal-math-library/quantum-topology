import Canon.Lemmas.LinkPoly.Contraction

/-!
# Free ends of a diagram closed up by a pairing

A diagram with free ends is recorded by darts of two kinds: the darts `H` at its crossings and
its free ends `P`; every free end `p` is joined by an arc to a dart `att p` at a crossing.
Closing the diagram up along a pairing `κ` of the free ends and forgetting the free ends gives
a diagram on the darts `H` alone, in which an arc joins `att p` to `att (κ p)`.  The two have
the same circles: `StateCircles.numCircles_sumMap_eq`.
-/

namespace StateCircles

open Sum

variable {H P : Type*}

/-- **Free ends closed up by a pairing.**  Let `ε` be the arcs of a diagram with darts `H` at
the crossings and free ends `P`, the free end `p` being joined to the dart `att p`.  Let `α` be
arcs on `H` alone that join `att p` to `att (κ p)` and agree with `ε` at the other darts.  Then
for every smoothing `σ` of the crossings, the diagram with its free ends closed up by `κ` has as
many circles as the diagram with arcs `α`. -/
theorem numCircles_sumMap_eq [Finite H] [Finite P] (ε : H ⊕ P → H ⊕ P) (α σ : H → H)
    (κ : P → P) (att : P → H) (hε₁ : ∀ p, ε (inl (att p)) = inr p)
    (hε₂ : ∀ p, ε (inr p) = inl (att p))
    (hε₃ : ∀ x, (∀ p, att p ≠ x) → ε (inl x) = inl (α x))
    (hα : ∀ p, α (att p) = att (κ p)) :
    numCircles ε (Sum.map σ κ) = numCircles α σ := by
  refine Contraction.numCircles_eq ε (Sum.map σ κ) α σ inl (Sum.elim id att) (fun _ => rfl)
    (fun u => ?_) (fun u => Contraction.rel_snd _ _ _) (fun h => ?_) (fun h => ?_) (fun h => ?_)
  · by_cases hu : ∃ p, att p = u
    · obtain ⟨p, rfl⟩ := hu
      have h1 : (circleSetoid ε (Sum.map σ κ)).r (inl (att p)) (inr p) := by
        have := Contraction.rel_fst ε (Sum.map σ κ) (inl (att p))
        rwa [hε₁] at this
      have h2 : (circleSetoid ε (Sum.map σ κ)).r (inr p) (inr (κ p)) :=
        Contraction.rel_snd ε (Sum.map σ κ) (inr p)
      have h3 : (circleSetoid ε (Sum.map σ κ)).r (inr (κ p)) (inl (att (κ p))) := by
        have := Contraction.rel_fst ε (Sum.map σ κ) (inr (κ p))
        rwa [hε₂] at this
      rw [hα]
      exact Contraction.rel_trans h1 (Contraction.rel_trans h2 h3)
    · have := Contraction.rel_fst ε (Sum.map σ κ) (inl u)
      rwa [hε₃ u fun p hp => hu ⟨p, hp⟩] at this
  · rcases h with x | p
    · by_cases hx : ∃ p, att p = x
      · obtain ⟨p, rfl⟩ := hx
        exact Or.inl (by rw [hε₁]; rfl)
      · exact Or.inr (Or.inl (by rw [hε₃ x fun p hp => hx ⟨p, hp⟩]; rfl))
    · exact Or.inl (by rw [hε₂]; rfl)
  · rcases h with x | p
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (hα p).symm)
  · rcases h with x | p
    · exact Contraction.rel_refl _ _ _
    · have := Contraction.rel_fst ε (Sum.map σ κ) (inr p)
      rwa [hε₂] at this

end StateCircles
