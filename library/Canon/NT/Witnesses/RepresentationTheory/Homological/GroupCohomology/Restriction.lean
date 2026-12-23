import Canon.RepresentationTheory.Homological.GroupCohomology.Restriction

namespace NT.Witnesses.RepresentationTheory.Homological.GroupCohomology.Restriction

/-- The cyclic group of order `4`, written multiplicatively. -/
abbrev G4 : Type := Multiplicative (ZMod 4)

/-- The subgroup `2ℤ/4ℤ` of order `2` of `ℤ/4ℤ`. -/
abbrev S2 : Subgroup G4 := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))

/-- The regular representation `ℤ[ℤ/4ℤ]`. -/
noncomputable abbrev regRep : Rep ℤ G4 := Rep.ofMulAction ℤ G4 G4

/-- The restriction pair (`2ℤ/4ℤ ↪ ℤ/4ℤ`, `id`) on the regular representation `ℤ[ℤ/4ℤ]` is
compatible (Milne, *Class field theory*, Chapter II, Example 1.27(b), p. 68).
Catalogue: nt-def-compatible-pair-of-homomorphisms. -/
theorem restrictionZMod4 :
    Rep.IsCompatiblePair regRep (Rep.res S2.subtype regRep) S2.subtype LinearMap.id :=
  ⟨fun _ _ => rfl⟩

/-- The inflation pair (`ℤ/4ℤ → (ℤ/4ℤ)/(2ℤ/4ℤ)`, `ℤ[ℤ/4ℤ]^{2ℤ/4ℤ} ↪ ℤ[ℤ/4ℤ]`) is compatible;
the quotient map is not injective (Milne, *Class field theory*, Chapter II, Example 1.27(c),
p. 68).
Catalogue: nt-def-compatible-pair-of-homomorphisms. -/
theorem inflationZMod4 :
    Rep.IsCompatiblePair (regRep.quotientToInvariants S2) regRep (QuotientGroup.mk' S2)
      (Representation.invariants (regRep.ρ.comp S2.subtype)).subtype :=
  ⟨fun _ _ => rfl⟩

/-- The quotient map `ℤ/4ℤ → (ℤ/4ℤ)/(2ℤ/4ℤ)` of the inflation pair is not injective. -/
theorem not_injective_mk' : ¬ Function.Injective (QuotientGroup.mk' S2) := by
  intro h
  have h2 : Multiplicative.ofAdd (2 : ZMod 4) ∈ S2 := Subgroup.mem_zpowers _
  have := h (a₁ := Multiplicative.ofAdd (2 : ZMod 4)) (a₂ := 1)
    (by rw [map_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact h2)
  exact absurd this (by decide)

end NT.Witnesses.RepresentationTheory.Homological.GroupCohomology.Restriction

