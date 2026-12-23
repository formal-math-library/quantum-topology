import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.MainEquivalence.LeviDatum.InnerMaps
import Canon.MainEquivalence.ParabolicStack

/-!
# Classifying stacks of conjugate parabolic subgroups

Every parabolic subgroup has a classifying stack with its maps to those of the group and of the Levi
subgroup.  Conjugation in the group does not change it.

## Main definitions and results

* `MainEquivalence.nonempty_parabolicStack`: the stack exists.
* `MainEquivalence.ParabolicStack.conjugate`: the same stack, for a conjugate subgroup.
-/

universe u

open CategoryTheory DerivedGeometry HopfAlgebra LanglandsTheory

noncomputable section

namespace MainEquivalence

variable {k H A B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing A]
  [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {BG BM : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj}

/-- **The same stack for a conjugate subgroup.** -/
def ParabolicStack.conjugate (D : ParabolicStack π ι ρ η ηM) (g : H →ₐ[k] k) :
    ParabolicStack (π.comp (pointConjugationHom g)) ι ρ η ηM :=
  { D with
    isInduced_toWhole :=
      isInducedClassifyingMap_comp_pointConjugationHom D.isInduced_toWhole g }

omit [CharZero k] in
/-- **Parabolic subgroups have classifying stacks.** -/
theorem nonempty_parabolicStack (hη : IsClassifyingStack k H η) (hηM : IsClassifyingStack k B ηM) :
    Nonempty (ParabolicStack π ι ρ η ηM) := by
  obtain ⟨Z, θ, hθ⟩ : ∃ (Z : Prestack k) (θ : classifyingPoints k A ⟶ Z.obj),
      IsClassifyingStack k A θ :=
    have ⟨W, θ, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k A)
    ⟨⟨W, h.1⟩, θ, h⟩
  obtain ⟨f, hf⟩ := exists_inducedMap hθ hη π
  obtain ⟨g, hg⟩ := exists_inducedMap hηM hθ ι
  obtain ⟨q, hq⟩ := exists_inducedMap hθ hηM ρ
  exact ⟨⟨Z, θ, hθ, f, hf, g, hg, q, hq⟩⟩

end MainEquivalence

end
