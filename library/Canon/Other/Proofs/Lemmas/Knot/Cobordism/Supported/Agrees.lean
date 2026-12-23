import Canon.Other.Proofs.Knot.Cobordism.Supported
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks

/-!
# Cobordisms that agree over a disc

Two cobordisms, possibly between different links, agree over a disc when they have the same points
over the closed disc and the same orientation over the open one. Agreement of links over a part of
the plane is transitive.

## Main definitions

* `Canon.LinkCobordism.AgreesOver`: cobordisms that agree over a disc.
-/

noncomputable section

open Set

namespace Canon

/-- Agreement of links over a part of the plane is transitive. -/
theorem Link.AgreesOn.trans {L M N : Link} {Ω : Set (ℝ × ℝ)} (h : L.AgreesOn M Ω)
    (h' : M.AgreesOn N Ω) : L.AgreesOn N Ω where
  mem_iff x hx := (h'.mem_iff x hx).trans (h.mem_iff x hx)
  exists_pos_smul i s hs j t hjt := by
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 ((h.mem_iff (L.curve i s) hs).2
      (mem_iUnion.2 ⟨i, s, rfl⟩))
    obtain ⟨a, ha, hd⟩ := h.exists_pos_smul i s hs k u hu
    obtain ⟨a', ha', hd'⟩ := h'.exists_pos_smul k u
      (show ((M.curve k u 0, M.curve k u 1) : ℝ × ℝ) ∈ Ω by rw [hu]; exact hs) j t
      (hjt.trans hu.symm)
    exact ⟨a * a', mul_pos ha ha', by rw [hd, hd', smul_smul]⟩

namespace LinkCobordism

variable {L₀ L₁ M₀ M₁ N₀ N₁ : Link}

/-- Over the disc of centre `c` and radius `r` the cobordisms have the same points, and inside it
the same positive frames. -/
def AgreesOver (S : LinkCobordism L₀ L₁) (T : LinkCobordism M₀ M₁) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  (∀ p : SpaceTime, shadowPoint p ∈ roundDisc c r → (p ∈ S.carrier ↔ p ∈ T.carrier)) ∧
    ∀ p u v, shadowPoint p ∈ openRoundDisc c r →
      (S.IsPositiveFrame p u v ↔ T.IsPositiveFrame p u v)

namespace AgreesOver

variable {S : LinkCobordism L₀ L₁} {T : LinkCobordism M₀ M₁} {U : LinkCobordism N₀ N₁}
  {c : ℝ × ℝ} {r : ℝ}

theorem mem_iff (h : S.AgreesOver T c r) :
    ∀ p : SpaceTime, shadowPoint p ∈ roundDisc c r → (p ∈ S.carrier ↔ p ∈ T.carrier) :=
  h.1

theorem isPositiveFrame_iff (h : S.AgreesOver T c r) :
    ∀ p u v, shadowPoint p ∈ openRoundDisc c r →
      (S.IsPositiveFrame p u v ↔ T.IsPositiveFrame p u v) :=
  h.2

theorem trans (h : S.AgreesOver T c r) (h' : T.AgreesOver U c r) : S.AgreesOver U c r :=
  ⟨fun p hp => (h.mem_iff p hp).trans (h'.mem_iff p hp),
    fun p u v hp => (h.isPositiveFrame_iff p u v hp).trans (h'.isPositiveFrame_iff p u v hp)⟩

theorem mono (h : S.AgreesOver T c r) {c' : ℝ × ℝ} {r' : ℝ}
    (hsub : roundDisc c' r' ⊆ openRoundDisc c r) : S.AgreesOver T c' r' :=
  ⟨fun p hp => h.mem_iff p (le_of_lt (α := ℝ) (hsub hp)),
    fun p u v hp => h.isPositiveFrame_iff p u v (hsub (le_of_lt (α := ℝ) hp))⟩

end AgreesOver

end LinkCobordism

end Canon

end
