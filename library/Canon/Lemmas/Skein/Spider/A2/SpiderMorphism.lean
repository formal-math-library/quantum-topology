/-
Interpretations of the A2 spider are morphisms of spiders.
-/
import Canon.Lemmas.WebCategory.SpiderMorphism
import Canon.Skein.Spider.A2Invariant

/-!
# Interpretations preserve join, stitch and rotation

An interpretation of the A2 spider is a linear monoidal functor.  The map that it induces from the
web spaces to the spaces of invariant tensors is a morphism of spiders.

## Main results

* `Skein.A2.SpiderFunctor.exists_preserves`.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.A2

variable {K : Type} [Field K] {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- An interpretation `Φ` of the A2 spider is a **morphism of spiders**.  With a copairing `b c` and
a pairing `d c` of the modules of a sign `c` and its opposite, it takes a bare strand to `b c`, the
join of two webs to the tensor product of their invariants, a web with two neighbouring ends `c`,
`-c` stitched to the contraction of its invariant by `d c`, and a web with its first end `-c` bent
over to the last place to its invariant with the first factor moved there by `b c` and `d c`. -/
theorem SpiderFunctor.exists_preserves (Φ : SpiderFunctor q) :
    ∃ (b : ∀ c : signature.Colour, 𝟙_ _ ⟶ strandRep q c ⊗ strandRep q (signature.dual c))
      (d : ∀ c : signature.Colour, strandRep q c ⊗ strandRep q (signature.dual c) ⟶ 𝟙_ _),
      (∀ c, @SpiderFunctor.invariant _ _ _ _ Φ [c, signature.dual c] (PlanarWebCategory.cup _ c) =
        b c ≫ strandRep q c ◁ (ρ_ _).inv) ∧
      (∀ (s t : List signature.Colour) (u : 𝟙_ (Spider q) ⟶ ⟨s⟩) (v : 𝟙_ (Spider q) ⟶ ⟨t⟩),
        @SpiderFunctor.invariant _ _ _ _ Φ (s ++ t) (u ⊗ₘ v) =
          (λ_ (𝟙_ _)).inv ≫ (Φ.invariant u ⊗ₘ Φ.invariant v) ≫
            (tensorWordAppend (strandRep q) s t).hom) ∧
      (∀ (c : signature.Colour) (t : List signature.Colour)
          (u : 𝟙_ (Spider q) ⟶ ⟨c :: signature.dual c :: t⟩),
        @SpiderFunctor.invariant _ _ _ _ Φ t (u ≫ PlanarWebCategory.cap _ c ▷ (⟨t⟩ : Spider q)) =
          Φ.invariant u ≫ (α_ _ _ (tensorWord (strandRep q) t)).inv ≫
            d c ▷ tensorWord (strandRep q) t ≫ (λ_ _).hom) ∧
      ∀ (c : signature.Colour) (t : List signature.Colour)
          (u : 𝟙_ (Spider q) ⟶ ⟨signature.dual c :: t⟩),
        @SpiderFunctor.invariant _ _ _ _ Φ (t ++ [signature.dual c]) (PlanarWebCategory.cup _ c ≫
            (PlanarWebCategory.ofColour _ c ◁ u ≫
              PlanarWebCategory.cap _ c ▷ (⟨t⟩ : Spider q)) ▷
                PlanarWebCategory.ofColour _ (signature.dual c)) =
          b c ≫ ((ρ_ (strandRep q c)).inv ≫ strandRep q c ◁ Φ.invariant u ≫
            (α_ _ _ (tensorWord (strandRep q) t)).inv ≫ d c ▷ tensorWord (strandRep q) t ≫
              (λ_ _).hom) ▷ strandRep q (signature.dual c) ≫
                tensorWord (strandRep q) t ◁ (ρ_ _).inv ≫
                  (tensorWordAppend (strandRep q) t [signature.dual c]).hom :=
  ⟨PlanarWebCategory.cupValue Φ.functor Φ.strandIso,
    PlanarWebCategory.capValue Φ.functor Φ.strandIso,
    PlanarWebCategory.tensorOf_cup Φ.functor Φ.strandIso,
    fun _ _ => PlanarWebCategory.tensorOf_join Φ.functor Φ.strandIso,
    fun _ _ => PlanarWebCategory.tensorOf_stitch Φ.functor Φ.strandIso,
    fun _ _ => PlanarWebCategory.tensorOf_rotate Φ.functor Φ.strandIso⟩

end Skein.A2
