import Canon.Other.Proofs.TQFT.FiniteGauge.HomConj

/-!
# Conjugation of homomorphisms

Conjugacy is an equivalence relation, and the centraliser of the image is the stabiliser.
-/

universe u v

namespace Canon.FiniteGauge

variable {A : Type v} [Group A] {G : Type u} [Group G]

theorem IsConjHom.refl (β : A →* G) : IsConjHom β β :=
  ⟨1, fun a ↦ by simp⟩

theorem IsConjHom.symm {β β' : A →* G} (h : IsConjHom β β') : IsConjHom β' β := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g⁻¹, fun a ↦ by simp [hg, mul_assoc]⟩

theorem IsConjHom.trans {β β' β'' : A →* G} (h : IsConjHom β β') (h' : IsConjHom β' β'') :
    IsConjHom β β'' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨g' * g, fun a ↦ by simp [hg, hg', mul_assoc]⟩

/-- Two homomorphisms have one orbit exactly when they are conjugate. -/
theorem homConjClass_eq_iff {β β' : A →* G} :
    homConjClass β = homConjClass β' ↔ IsConjHom β β' :=
  ⟨fun h ↦ (Equivalence.mk IsConjHom.refl IsConjHom.symm IsConjHom.trans).eqvGen_iff.mp
    (Quot.eqvGen_exact h), fun h ↦ Quot.sound h⟩

theorem exists_homConjClass_eq (c : HomConjClasses A G) : ∃ β : A →* G, homConjClass β = c :=
  Quot.exists_rep c

theorem mem_imageCentralizer_iff {β : A →* G} {g : G} :
    g ∈ imageCentralizer β ↔ ∀ a, g * β a * g⁻¹ = β a := by
  simp only [imageCentralizer, Subgroup.mem_centralizer_iff, Set.forall_mem_range,
    mul_inv_eq_iff_eq_mul]
  exact forall_congr' fun a ↦ eq_comm

end Canon.FiniteGauge
