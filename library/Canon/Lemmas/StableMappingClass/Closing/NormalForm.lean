/-
Framed automorphisms normalised at one hole.
-/
import Canon.Lemmas.StableMappingClass.Closing.DiscGroup

/-!
# Normalised representatives

In every class of framed automorphisms modulo the inner ones exactly one has trivial conjugator
at a given hole `k`; so the disc group is isomorphic to this subgroup, and for the last hole its
elements are the automorphisms fixing `∏ [a, b] · c 0 ⋯ c (p - 1)` with conjugators at the other
holes.

## Main definitions

* `StableMappingClass.Closing.normalisedAut g p k`: the subgroup.
* `StableMappingClass.Closing.normalisedEquiv`: its isomorphism with the disc group.
-/

noncomputable section

namespace StableMappingClass.Closing

variable {g p q : ℕ}

/-- The framed automorphisms with trivial conjugator at the hole `k`. -/
def normalisedAut (g p : ℕ) (k : Fin (p + 1)) : Subgroup (framedAut g p) where
  carrier := {s | s.1.left k = 1}
  one_mem' := rfl
  mul_mem' {s t} hs ht := by
    simp only [Set.mem_ofPred_eq] at *
    simp [hs, ht]
  inv_mem' {s} hs := by
    simp only [Set.mem_ofPred_eq] at *
    have h : s.1.right⁻¹ ((s.1.left k)⁻¹) = 1 := by simp [hs]
    exact h

/-- Membership in the normalised subgroup. -/
@[simp]
theorem mem_normalisedAut {k : Fin (p + 1)} {s : framedAut g p} :
    s ∈ normalisedAut g p k ↔ s.1.left k = 1 := Iff.rfl

/-- A normalised framed automorphism fixes the loop of its hole. -/
theorem apply_circle_of_mem {k : Fin (p + 1)} {s : framedAut g p}
    (h : s ∈ normalisedAut g p k) : s.1.right (circle g p k) = circle g p k := by
  rw [s.2 k, mem_normalisedAut.1 h]; simp

/-- The class of a normalised framed automorphism. -/
def normalisedToDisc (g p : ℕ) (k : Fin (p + 1)) : normalisedAut g p k →* discGroup g p :=
  (QuotientGroup.mk' _).comp (normalisedAut g p k).subtype

/-- Two normalised representatives of one class are equal. -/
theorem normalisedToDisc_injective (k : Fin (p + 1)) :
    Function.Injective (normalisedToDisc g p k) := by
  refine (injective_iff_map_eq_one _).2 fun s hs => Subtype.ext ?_
  obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff _).1 hs
  have h : (innerPair g p x).1.left k = 1 := by rw [hx]; exact s.2
  rw [innerPair_left, inv_eq_one] at h
  change innerPair g p x = (s : framedAut g p) at hx
  rw [← hx, h, map_one]
  rfl

/-- Every class has a normalised representative. -/
theorem normalisedToDisc_surjective (k : Fin (p + 1)) :
    Function.Surjective (normalisedToDisc g p k) := by
  intro c
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨⟨innerPair g p (s.1.left k) * s, by simp⟩, ?_⟩
  change QuotientGroup.mk (innerPair g p (s.1.left k) * s) = QuotientGroup.mk s
  refine QuotientGroup.eq.2 ?_
  rw [mul_inv_rev]
  simpa [mul_assoc] using Subgroup.Normal.conj_mem (inferInstance : (innerPair g p).range.Normal) _
    (inv_mem (MonoidHom.mem_range.2 ⟨s.1.left k, rfl⟩)) s⁻¹

/-- **The disc group is the group of normalised framed automorphisms.** -/
def normalisedEquiv (g p : ℕ) (k : Fin (p + 1)) : normalisedAut g p k ≃* discGroup g p :=
  MulEquiv.ofBijective (normalisedToDisc g p k)
    ⟨normalisedToDisc_injective k, normalisedToDisc_surjective k⟩

/-- Transport keeps normalised representatives normalised. -/
theorem framedMap_mem_normalisedAut (θ : Fin (q + 1) →o Fin (p + 1)) {j : Fin (q + 1)}
    {k : Fin (p + 1)} (h : θ j = k) {s : framedAut g p} (hs : s ∈ normalisedAut g p k) :
    framedMap g θ s ∈ normalisedAut g q j := by
  rw [mem_normalisedAut, framedMap_left, h, mem_normalisedAut.1 hs, map_one]

end StableMappingClass.Closing
