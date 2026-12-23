import Canon.Other.Proofs.Category.RightExactLinear

/-!
# Stability of right exact linear functors

Right exact linear functors are stable under composition and under isomorphism.
-/

open CategoryTheory Limits

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [CommRing k] {L : Type u₁} [Category.{v₁} L] [Preadditive L] [Linear k L]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

/-- A composite of right exact linear functors is right exact linear. -/
theorem IsRightExactLinear.comp {F : L ⥤ M} {G : M ⥤ N} (hF : IsRightExactLinear k F)
    (hG : IsRightExactLinear k G) : IsRightExactLinear k (F ⋙ G) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hG
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits F G⟩

/-- A functor isomorphic to a right exact linear functor is one. -/
theorem IsRightExactLinear.of_iso {F G : L ⥤ M} (e : F ≅ G) (h : IsRightExactLinear k F) :
    IsRightExactLinear k G := by
  obtain ⟨_, _, _⟩ := h
  have := Functor.additive_of_iso e
  exact ⟨inferInstance, Functor.linear_of_iso k e, preservesFiniteColimits_of_natIso e⟩

end Canon
