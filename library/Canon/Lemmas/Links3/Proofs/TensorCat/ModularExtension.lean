import Canon.Bridge.Proofs.ModularExtension

/-!
# Minimal modular extensions

The proofs about minimal modular extensions of a braided category `B` use
`Canon.MinimalModularExtension`: a modular category with its ribbon structure and a braided full
embedding of `B`, which is minimal; it is called unitary if its category admits a unitary structure
and its simple objects have positive dimensions. The official `TensorCat.ModularExtension` carries
the unitary structure and leaves the ribbon structure out.

## Main results

* `isMinimalExtension_incl`: an extension of the proofs, unitary or not, is an official minimal
  extension.
* `exists_minimalModularExtension_iff`: up to equivalence of extensions the unitary ones are the
  official modular extensions.
* `exists_mext_equiv`: the sets of equivalence classes are the same.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.Links.ModularExtension

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- A minimal modular extension of the proofs is an official minimal extension. -/
theorem isMinimalExtension_incl (M : Canon.MinimalModularExtension B) :
    IsMinimalExtension M.incl := by
  let _ := M.ribbon
  have : IsFusion ℂ M.carrier := IsFusion.of_otherFusionCategory ℂ M.carrier
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := M.carrier)
  exact
    { isFusion := inferInstance
      hasTrivialMugerCenter :=
        Canon.hasTrivialMuegerCentre_of_isUnit_sMatrix ℂ M.isModular.isUnit_sMatrix
      additive := inferInstance
      linear := inferInstance
      full := inferInstance
      faithful := inferInstance
      centralizer_map_mugerCenter := M.centralizer_eq }

/-- **The extensions agree.** A braided functor from `B` is equivalent, as an extension, to a
unitary minimal modular extension of the proofs exactly when it is equivalent to an official modular
extension. -/
theorem exists_minimalModularExtension_iff {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] (ι : B ⥤ C) [ι.Braided] :
    (∃ M : Canon.MinimalModularExtension B,
        M.IsUnitaryExtension ∧ IsEquivalentExtension M.incl ι) ↔
      ∃ E : TensorCat.ModularExtension B, IsEquivalentExtension E.ι ι := by
  constructor
  · rintro ⟨M, hM, h⟩
    obtain ⟨E, hE⟩ := TensorCat.ModularExtension.exists_of_otherExtension M hM
    exact ⟨E, hE.trans h⟩
  · rintro ⟨E, h⟩
    obtain ⟨M, hM, hE⟩ := E.exists_otherExtension
    exact ⟨M, hM, hE.symm.trans h⟩

/-- Two minimal modular extensions of the proofs are equivalent exactly when they are equivalent as
extensions in the official sense. -/
theorem isEquivalent_iff (M N : Canon.MinimalModularExtension B) :
    M.IsEquivalent N ↔ IsEquivalentExtension M.incl N.incl :=
  ⟨fun ⟨F, b, ha, hl, he, i, hi⟩ => ⟨F, b, he, ha, hl, i, hi⟩,
    fun ⟨F, b, he, ha, hl, i, hi⟩ => ⟨F, b, ha, hl, he, i, hi⟩⟩

variable (B) in
/-- **The sets of classes of extensions agree.** There is a bijection from the official set `Mext B`
to the classes of unitary minimal modular extensions of the proofs for which the class of `E`
corresponds to that of `M` exactly when the two extensions are equivalent. -/
theorem exists_mext_equiv : ∃ e : Mext B ≃ Canon.UnitaryMext B,
    ∀ (E : TensorCat.ModularExtension B)
      (M : {M : Canon.MinimalModularExtension B // M.IsUnitaryExtension}),
      e (Mext.mk E) = Quotient.mk _ M ↔ IsEquivalentExtension E.ι M.1.incl := by
  choose M hM hrel using TensorCat.ModularExtension.exists_otherExtension (B := B)
  let f : Mext B → Canon.UnitaryMext B :=
    Quot.lift (fun E => Quotient.mk _ ⟨M E, hM E⟩) fun E E' h => Quotient.sound
      ((isEquivalent_iff _ _).2 (((hrel E).symm.trans h.isEquivalentExtension).trans (hrel E')))
  have hf (E : TensorCat.ModularExtension B)
      (N : {M : Canon.MinimalModularExtension B // M.IsUnitaryExtension}) :
      f (Mext.mk E) = Quotient.mk _ N ↔ IsEquivalentExtension E.ι N.1.incl :=
    ⟨fun h => (hrel E).trans ((isEquivalent_iff _ _).1 (Quotient.exact h)),
      fun h => Quotient.sound ((isEquivalent_iff _ _).2 ((hrel E).symm.trans h))⟩
  refine ⟨Equiv.ofBijective f ⟨?_, fun q => ?_⟩, hf⟩
  · rintro ⟨E⟩ ⟨E'⟩ h
    exact TensorCat.ModularExtension.mk_eq_mk_of_isEquivalentExtension E E'
      (((hf E ⟨M E', hM E'⟩).1 h).trans (hrel E').symm)
  · induction q using Quotient.inductionOn with
    | h N =>
      obtain ⟨E, hE⟩ := TensorCat.ModularExtension.exists_of_otherExtension N.1 N.2
      exact ⟨Mext.mk E, (hf E N).2 hE⟩

end Published3.Links.ModularExtension
