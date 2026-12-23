import Canon.Other.Proofs.Category.DeligneKellyProduct

/-!
# Composites and isomorphs of cocontinuous linear functors
-/

open CategoryTheory Limits

namespace Canon

universe w v u₁ u₂ u₃

variable {k : Type w} [CommRing k]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N]

/-- A composite of cocontinuous linear functors is cocontinuous and linear. -/
theorem IsCocontinuousLinear.comp {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L]
    {F : M ⥤ N} {G : N ⥤ L} (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G) :
    IsCocontinuousLinear k (F ⋙ G) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hG
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A functor isomorphic to a cocontinuous linear one is cocontinuous and linear. -/
theorem IsCocontinuousLinear.of_iso {F G : M ⥤ N} (h : IsCocontinuousLinear k F) (e : F ≅ G) :
    IsCocontinuousLinear k G := by
  obtain ⟨_, _, _⟩ := h
  exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩

end Canon
