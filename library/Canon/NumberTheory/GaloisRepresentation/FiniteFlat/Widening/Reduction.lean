import Canon.NumberTheory.GaloisRepresentation.FiniteFlat

noncomputable section

open IsLocalRing Matrix.GeneralLinearGroup

namespace FiniteFlatWidening.Reduction

/-- For `R = O` a local ring, the map of residue fields induced by `O → O` is bijective.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 63.

Catalogue: nt-not-reduction-of-a-representation. -/
theorem bijective_residueField_map_self (O : Type*) [CommRing O] [IsLocalRing O] :
    Function.Bijective (ResidueField.map (algebraMap O O)) :=
  ⟨fun x y h => by simpa [ResidueField.map_id_apply] using h,
    fun x => ⟨x, ResidueField.map_id_apply x⟩⟩

/-- The representation `ρ : ℤ → GL_3(ℤ_3)`, `m ↦ (-1)^m`, of the (multiplicatively written)
group `ℤ` on `ℤ_3^3`.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 63.
Catalogue: nt-not-reduction-of-a-representation. -/
def signRep : Multiplicative ℤ →* GL (Fin 3) ℤ_[3] :=
  zpowersHom (GL (Fin 3) ℤ_[3]) (-1)

/-- The reduction `ρ̄ : ℤ → GL_3(k)`, `k = 𝔽_3`, sends the generator to `-1`.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 63.
Catalogue: nt-not-reduction-of-a-representation. -/
theorem reduction_signRep_ofAdd_one :
    reduction (bijective_residueField_map_self ℤ_[3]) signRep (Multiplicative.ofAdd 1) = -1 := by
  ext i j
  simp [reduction, signRep]
  rw [RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply, RingHom.id_apply, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- The index type `Fin 3` of `signRep` does not have `2` elements: the size `2`
is refuted at this instance.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 63.
Catalogue: nt-not-reduction-of-a-representation. -/
theorem card_fin_three_ne_two : Fintype.card (Fin 3) ≠ 2 := by
  simp

end FiniteFlatWidening.Reduction
