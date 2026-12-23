import Canon.Models.QuantumSl2.Bridge
import Canon.Models.QuantumSl2.SmallDefs


namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

open LibraryPresentation

namespace SmallBridge

abbrev toLibrarySmall (q : kˣ) (ℓ : ℕ) : QuantumGroup.Uqsl2 q →ₐ[k] QuantumGroup.SmallUqsl2 q ℓ :=
  RingQuot.mkAlgHom k (QuantumGroup.SmallUqsl2.Rel q ℓ)

theorem rel_to ⦃x y : U q⦄ (h : SmallRel q ℓ x y) :
    (toLibrarySmall q ℓ).comp (equivUqsl2 q).toAlgHom x =
      (toLibrarySmall q ℓ).comp (equivUqsl2 q).toAlgHom y := by
  cases h
  · simpa [toGen] using
      RingQuot.mkAlgHom_rel k (QuantumGroup.SmallUqsl2.Rel.E_pow (q := q) (ℓ := ℓ))
  · simpa [toGen] using
      RingQuot.mkAlgHom_rel k (QuantumGroup.SmallUqsl2.Rel.F_pow (q := q) (ℓ := ℓ))
  · simpa [toGen] using
      RingQuot.mkAlgHom_rel k (QuantumGroup.SmallUqsl2.Rel.K_pow (q := q) (ℓ := ℓ))

theorem rel_of ⦃x y : QuantumGroup.Uqsl2 q⦄ (h : QuantumGroup.SmallUqsl2.Rel q ℓ x y) :
    (toSmall q ℓ).comp (equivUqsl2 q).symm.toAlgHom x =
      (toSmall q ℓ).comp (equivUqsl2 q).symm.toAlgHom y := by
  cases h
  · simpa [ofGen] using Small.toSmall_E_pow (q := q) (ℓ := ℓ)
  · simpa [ofGen] using Small.toSmall_F_pow (q := q) (ℓ := ℓ)
  · simpa [ofGen] using Small.toSmall_K_pow (q := q) (ℓ := ℓ)

end SmallBridge

open SmallBridge

variable (q ℓ) in
noncomputable def equivSmallUqsl2 : SmallU q ℓ ≃ₐ[k] QuantumGroup.SmallUqsl2 q ℓ :=
  AlgEquiv.ofAlgHom
    (RingQuot.liftAlgHom k ⟨(toLibrarySmall q ℓ).comp (equivUqsl2 q).toAlgHom, rel_to⟩)
    (RingQuot.liftAlgHom k ⟨(toSmall q ℓ).comp (equivUqsl2 q).symm.toAlgHom, rel_of⟩)
    (RingQuot.ringQuot_ext' k _ _ (LibraryPresentation.lalgHom_ext fun g => by
      cases g <;> simp [ofGen, toGen]))
    (Small.smallAlgHom_ext fun g => by cases g <;> simp [ofGen, toGen])

theorem equivSmallUqsl2_toSmall (x : U q) :
    equivSmallUqsl2 q ℓ (toSmall q ℓ x) = toLibrarySmall q ℓ (equivUqsl2 q x) := by
  simp [equivSmallUqsl2]

end UqSl2
