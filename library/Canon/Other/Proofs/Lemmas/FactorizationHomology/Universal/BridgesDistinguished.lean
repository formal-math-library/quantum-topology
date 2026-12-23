import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Extension.Lift

/-!
# The distinguished object of an extended cocone

Extending a cocone from an open subsurface does not change the distinguished object.

## Main results

* `Canon.DiscCocone.extendDistinguishedIso`
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.DiscCocone

universe w v u vE uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {U : Set M} {hU : IsOpen U}
  [∀ r, (DiscEmbeddings.openFunctor (o := o) hU r).Full]
  [∀ r, (DiscEmbeddings.openFunctor (o := o) hU r).EssSurj]
  {τ : DiscCocone k A E (o.restrict hU)} (hτ : τ.RespectsInclusion hU)

/-- The distinguished object of the extended cocone is that of the cocone. -/
def extendDistinguishedIso : (extend hτ).distinguished ≅ τ.distinguished :=
  have h : DiscEmbeddings.empty o =
      DiscEmbeddings.includeOpen hU (DiscEmbeddings.empty (o.restrict hU)) :=
    Subtype.ext (ContinuousMap.ext fun p => p.1.elim0)
  (extendValue hτ).cast h rfl ≪≫ ((extendIso hτ 0).app ⟨DiscEmbeddings.empty _⟩).app Fin.elim0

end Canon.DiscCocone

end
