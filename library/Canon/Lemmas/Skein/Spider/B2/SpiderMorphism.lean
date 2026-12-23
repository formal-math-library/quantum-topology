/-
Interpretations of the B2 spider are morphisms of spiders.
-/
import Canon.Lemmas.WebCategory.SpiderMorphism
import Canon.Skein.Spider.B2Functor

/-!
# Interpretations of B2 webs preserve join, stitch and rotation

An interpretation of the B2 spider is a linear monoidal functor.  The maps that it induces from the
web spaces to the spaces of invariant tensors are a morphism of spiders.

## Main results

* `Skein.B2.SpiderFunctor.exists_preserves`.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.B2

variable {K : Type} [Field K] {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- An interpretation `Φ` of the B2 spider is a **morphism of spiders**: a family of linear maps `T`
from the web spaces to the invariants of the `V(s)`, on webs the invariants of `Φ`.  With a
copairing `b c` and a pairing `d c` of the module of a strand `c` with itself, it takes a bare
strand to `b c`, the join of two webs to the tensor product of their invariants, a web with two
neighbouring ends `c` stitched to the contraction of its invariant by `d c`, and a web with its
first end `c` bent over to the last place to its invariant with the first factor moved there by
`b c` and `d c`. -/
theorem SpiderFunctor.exists_preserves (Φ : SpiderFunctor q) :
    ∃ (T : ∀ {s : List signature.Colour},
        (𝟙_ (Spider q) ⟶ ⟨s⟩) →ₗ[K] (𝟙_ _ ⟶ tensorWord (strandRep q) s))
      (b : ∀ c : signature.Colour, 𝟙_ _ ⟶ strandRep q c ⊗ strandRep q c)
      (d : ∀ c : signature.Colour, strandRep q c ⊗ strandRep q c ⟶ 𝟙_ _),
      (∀ {s : List signature.Colour} (w : extendedSignature.WebClass [] s),
        T (expandClass q w) = Φ.invariant w) ∧
      (∀ c, @T [c, c] (PlanarWebCategory.cup _ c) = b c ≫ strandRep q c ◁ (ρ_ _).inv) ∧
      (∀ (s t : List signature.Colour) (u : 𝟙_ (Spider q) ⟶ ⟨s⟩) (v : 𝟙_ (Spider q) ⟶ ⟨t⟩),
        @T (s ++ t) (u ⊗ₘ v) =
          (λ_ (𝟙_ _)).inv ≫ (T u ⊗ₘ T v) ≫ (tensorWordAppend (strandRep q) s t).hom) ∧
      (∀ (c : signature.Colour) (t : List signature.Colour)
          (u : 𝟙_ (Spider q) ⟶ ⟨c :: c :: t⟩),
        @T t (u ≫ PlanarWebCategory.cap _ c ▷ (⟨t⟩ : Spider q)) =
          T u ≫ (α_ _ _ (tensorWord (strandRep q) t)).inv ≫
            d c ▷ tensorWord (strandRep q) t ≫ (λ_ _).hom) ∧
      ∀ (c : signature.Colour) (t : List signature.Colour) (u : 𝟙_ (Spider q) ⟶ ⟨c :: t⟩),
        @T (t ++ [c]) (PlanarWebCategory.cup _ c ≫
            (PlanarWebCategory.ofColour _ c ◁ u ≫
              PlanarWebCategory.cap _ c ▷ (⟨t⟩ : Spider q)) ▷ PlanarWebCategory.ofColour _ c) =
          b c ≫ ((ρ_ (strandRep q c)).inv ≫ strandRep q c ◁ T u ≫
            (α_ _ _ (tensorWord (strandRep q) t)).inv ≫ d c ▷ tensorWord (strandRep q) t ≫
              (λ_ _).hom) ▷ strandRep q c ≫
                tensorWord (strandRep q) t ◁ (ρ_ _).inv ≫
                  (tensorWordAppend (strandRep q) t [c]).hom :=
  ⟨fun {s} =>
      { toFun := PlanarWebCategory.tensorOf Φ.functor Φ.strandIso (s := s)
        map_add' := fun u v => by
          simp [PlanarWebCategory.tensorOf, Φ.functor.map_add]
        map_smul' := fun r u => by
          simp [PlanarWebCategory.tensorOf, Φ.functor.map_smul] },
    PlanarWebCategory.cupValue Φ.functor Φ.strandIso,
    PlanarWebCategory.capValue Φ.functor Φ.strandIso,
    fun _ => rfl,
    PlanarWebCategory.tensorOf_cup Φ.functor Φ.strandIso,
    fun _ _ => PlanarWebCategory.tensorOf_join Φ.functor Φ.strandIso,
    fun _ _ => PlanarWebCategory.tensorOf_stitch Φ.functor Φ.strandIso,
    fun _ _ => PlanarWebCategory.tensorOf_rotate Φ.functor Φ.strandIso⟩

end Skein.B2
