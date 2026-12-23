/-
The web spaces of the G2 spider are the spaces of invariants.
-/
import Canon.Lemmas.FurtherNotions.G2Spider.Surjective
import Canon.Lemmas.Skein.Spider.G2.SpiderMorphism

/-!
# Web spaces and invariants

Over `ℂ(q)` every interpretation of the G2 spider identifies the web space of a word with the
invariants of the tensor product of the word, for webs of single strands and for those of both kinds.

## Main results

* `Skein.G2.SpiderFunctor.exists_webSpace_equiv`.
-/

open CategoryTheory MonoidalCategory QuantumGroup FurtherNotions.G2Spider

namespace Skein.G2

open PlanarWebSignature

/-- Over `ℂ(q)` every interpretation of the G2 webs is full and faithful. -/
theorem SpiderFunctor.full_and_faithful {S : PlanarWebSignature}
    [h : Inhabited ((S = singleSignature) ⊕' (S = signature))]
    (Φ : SpiderFunctor (genericParameter ℂ) S) : Φ.functor.Full ∧ Φ.functor.Faithful := by
  obtain ⟨rfl | rfl⟩ := h
  · have := (equivalence_and_basis_of_card_le finite_nonElliptic card_nonElliptic_le Φ).1
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨_, _, -⟩ := full_faithful_essImage Φ
    exact toSpider_comp_onSpider Φ ▸ ⟨inferInstance, inferInstance⟩

/-- **Webs are invariants.**  Over `ℂ(q)` an interpretation of the G2 spider identifies the web
space of `s` with the invariants of `V_s`: a linear isomorphism takes each web to its invariant
tensor. -/
theorem SpiderFunctor.exists_webSpace_equiv {S : PlanarWebSignature}
    [Inhabited ((S = singleSignature) ⊕' (S = signature))]
    (Φ : SpiderFunctor (genericParameter ℂ) S) (s : List S.Colour) :
    ∃ T : (𝟙_ (Web (genericParameter ℂ) S) ⟶ ⟨s⟩) ≃ₗ[RatFunc ℂ]
        (𝟙_ _ ⟶ tensorWord (strandRep (genericParameter ℂ) S) s),
      ∀ w : S.WebClass [] s, T (PlanarWebCategory.ofWebClass w) = Φ.invariant w := by
  obtain ⟨_, _⟩ := Φ.full_and_faithful
  refine ⟨LinearEquiv.ofBijective
    { toFun := PlanarWebCategory.tensorOf Φ.functor Φ.strandIso (s := s)
      map_add' := fun u v => by simp [PlanarWebCategory.tensorOf, Φ.functor.map_add]
      map_smul' := fun r u => by simp [PlanarWebCategory.tensorOf, Φ.functor.map_smul] }
    (((Functor.Monoidal.εIso Φ.functor).symm.homCongr
      (PlanarWebCategory.wordIso Φ.functor Φ.strandIso s)).bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful Φ.functor).map_bijective _ _)), fun _ => rfl⟩

end Skein.G2
