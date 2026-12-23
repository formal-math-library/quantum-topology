/-
Interpretations of the G2 spider are morphisms of spiders.
-/
import Canon.Lemmas.WebCategory.SpiderMorphism
import Canon.Skein.Spider.G2Functor

/-!
# Interpretations of G2 webs preserve join, stitch and rotation

An interpretation of the G2 webs is a linear monoidal functor.  The maps that it induces from the
web spaces to the spaces of invariant tensors are a morphism of spiders.

## Main definitions

* `Skein.G2.SpiderFunctor.Web`: the webs on which the interpretations are defined.

## Main results

* `Skein.G2.SpiderFunctor.exists_preserves`.
-/

open CategoryTheory MonoidalCategory QuantumGroup FurtherNotions.G2Spider

namespace Skein.G2

variable {K : Type} [Field K] {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]
  {S : PlanarWebSignature} [h : Inhabited ((S = singleSignature) ⊕' (S = signature))]

variable (q S) in
/-- The webs of the signature `S` modulo the relations of the G2 spider: the domain of the
interpretations. -/
abbrev SpiderFunctor.Web : Type :=
  PlanarWebCategory S (match S, h with
    | _, ⟨.inl rfl⟩ => singleRelations q
    | _, ⟨.inr rfl⟩ => relations q :
  List S.Colour → List S.Colour → Set (FreeAlgebra K (List S.Colour × S.Piece × List S.Colour)))

/-- An interpretation `Φ` of the G2 webs is a **morphism of spiders**: a family of linear maps `T`
from the web spaces to the invariants of the `V_s`, on webs the invariants of `Φ`.  With a copairing
`b c` and a pairing `d c` of the modules of a strand `c` and its dual, here `c` again, it takes a
bare strand to `b c`, the join of two webs to the tensor product of their invariants, a web with two
neighbouring ends stitched to the contraction of its invariant by `d c`, and a web with its first
end bent over to the last place to its invariant with the first factor moved there by `b c` and
`d c`. -/
theorem SpiderFunctor.exists_preserves (Φ : SpiderFunctor q S) :
    ∃ (T : ∀ {s : List S.Colour},
        (𝟙_ (Web q S) ⟶ ⟨s⟩) →ₗ[K] (𝟙_ _ ⟶ tensorWord (strandRep q S) s))
      (b : ∀ c : S.Colour, 𝟙_ _ ⟶ strandRep q S c ⊗ strandRep q S (S.dual c))
      (d : ∀ c : S.Colour, strandRep q S c ⊗ strandRep q S (S.dual c) ⟶ 𝟙_ _),
      (∀ {s : List S.Colour} (w : S.WebClass [] s),
        T (PlanarWebCategory.ofWebClass (s := 𝟙_ (Web q S)) (t := ⟨s⟩) w) = Φ.invariant w) ∧
      (∀ c, T (s := [c, S.dual c]) (PlanarWebCategory.cup _ c) =
        b c ≫ strandRep q S c ◁ (ρ_ _).inv) ∧
      (∀ (s t : List S.Colour) (u : 𝟙_ (Web q S) ⟶ ⟨s⟩) (v : 𝟙_ (Web q S) ⟶ ⟨t⟩),
        T (s := s ++ t) (u ⊗ₘ v) =
          (λ_ (𝟙_ _)).inv ≫ (T u ⊗ₘ T v) ≫ (tensorWordAppend (strandRep q S) s t).hom) ∧
      (∀ (c : S.Colour) (t : List S.Colour) (u : 𝟙_ (Web q S) ⟶ ⟨c :: S.dual c :: t⟩),
        T (s := t) (u ≫ PlanarWebCategory.cap _ c ▷ (⟨t⟩ : Web q S)) =
          T u ≫ (α_ _ _ (tensorWord (strandRep q S) t)).inv ≫
            d c ▷ tensorWord (strandRep q S) t ≫ (λ_ _).hom) ∧
      ∀ (c : S.Colour) (t : List S.Colour) (u : 𝟙_ (Web q S) ⟶ ⟨S.dual c :: t⟩),
        T (s := t ++ [S.dual c]) (PlanarWebCategory.cup _ c ≫
            (PlanarWebCategory.ofColour _ c ◁ u ≫ PlanarWebCategory.cap _ c ▷ (⟨t⟩ : Web q S)) ▷
              PlanarWebCategory.ofColour _ (S.dual c)) =
          b c ≫ ((ρ_ (strandRep q S c)).inv ≫ strandRep q S c ◁ T u ≫
            (α_ _ _ (tensorWord (strandRep q S) t)).inv ≫ d c ▷ tensorWord (strandRep q S) t ≫
              (λ_ _).hom) ▷ strandRep q S (S.dual c) ≫
                tensorWord (strandRep q S) t ◁ (ρ_ _).inv ≫
                  (tensorWordAppend (strandRep q S) t [S.dual c]).hom :=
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

end Skein.G2
