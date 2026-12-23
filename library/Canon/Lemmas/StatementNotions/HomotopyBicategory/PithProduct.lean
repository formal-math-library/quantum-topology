/-
Products and the invertible 2-morphisms of bicategories.
-/
import Canon.Lemmas.StatementNotions.HomotopyBicategory.Pith
import Canon.StatementNotions.Trifunctor

/-!
# Products and the invertible 2-morphisms of bicategories

* `StatementNotions.isProduct_pith`: the functor that keeps only the invertible 2-morphisms respects
  products.
-/

universe w v u

open CategoryTheory Bicategory

namespace StatementNotions

/-- Keeping only the invertible 2-morphisms respects products. -/
theorem isProduct_pith {ι : Type} {A : Bicat.{w, v, u}} {B : ι → Bicat.{w, v, u}}
    {F : ∀ i, A ⥤ᵖ B i} (h : Trifunctor.IsProduct F) :
    Trifunctor.IsProduct fun i => pith.map (F i) := by
  refine ⟨fun a b => ?_, fun b => ?_⟩
  · let E := Functor.pi' fun i => (F i).mapFunctor a.as b.as
    have : E.IsEquivalence := h.1 a.as b.as
    refine
      { faithful := ⟨fun {f g} φ ψ e => Pith.hom₂_ext _ (E.map_injective (funext fun i => ?_))⟩
        full := ⟨fun {f g} τ => ?_⟩
        essSurj := ⟨fun t => ?_⟩ }
    · exact congrArg (fun s => s.iso.hom) (congrFun e i)
    · let e : E.obj f.of ≅ E.obj g.of := Pi.isoMk fun i => (τ i).iso
      exact ⟨⟨E.preimageIso e⟩,
        funext fun i => Pith.hom₂_ext _ (congrFun (E.map_preimage e.hom) i)⟩
    · let e := E.objObjPreimageIso fun i => (t i).of
      exact ⟨⟨E.objPreimage fun i => (t i).of⟩, ⟨Pi.isoMk fun i => Core.isoMk (Pi.isoApp e i)⟩⟩
  · obtain ⟨a, ha⟩ := h.2 fun i => (b i).as
    refine ⟨⟨a⟩, fun i => ?_⟩
    obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := ha i
    exact ⟨⟨f⟩, ⟨g⟩, ⟨Core.isoMk η⟩, ⟨Core.isoMk ε⟩⟩

end StatementNotions
