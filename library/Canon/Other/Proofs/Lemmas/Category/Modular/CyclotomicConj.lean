import Canon.Other.Proofs.Category.Modular.CyclotomicClosure

/-!
# Complex conjugation of the maximal cyclotomic subfield

Every embedding of the maximal cyclotomic subfield into the complex numbers turns a cyclotomic
conjugation into complex conjugation.
-/

namespace Canon

variable {k : Type*} [Field k]

/-- In an embedding into the complex numbers every cyclotomic conjugation is complex
conjugation. -/
theorem IsCyclotomicConj.map_eq_conj {σ : maxCyclotomicSubfield k →+* maxCyclotomicSubfield k}
    (hσ : IsCyclotomicConj σ) (φ : maxCyclotomicSubfield k →+* ℂ) (z : maxCyclotomicSubfield k) :
    φ (σ z) = (starRingEnd ℂ) (φ z) := by
  refine RingHom.congr_fun (maxCyclotomicSubfield_hom_ext (f := φ.comp σ)
    (g := (starRingEnd ℂ).comp φ) fun w hw => ?_) z
  rw [RingHom.comp_apply, RingHom.comp_apply, hσ w hw, map_inv_eq_conj φ hw]

end Canon
