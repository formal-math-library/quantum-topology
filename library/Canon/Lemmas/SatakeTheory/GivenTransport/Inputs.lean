import Canon.Lemmas.LanglandsTheory.Family.RaisedValues
import Canon.Lemmas.SatakeTheory.GivenTransport.TransportedMap

/-!
# The inputs of an operator that are sent to an output

## Main definitions and results

* `SatakeTheory.toInput`: the map from the part over an output to an input sent to it.
* `SatakeTheory.card_leaves_startPart`: the number of these inputs.
-/

universe w

open CategoryTheory InfinityCat LanglandsTheory

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {Y Z : O} {f : Y ⟶ Z}
  {c : Fin (π.obj Z).card}

/-- The map from the part over an output to an input sent to it. -/
def toInput {i : Fin (π.obj Y).card} (h : positionMap π f i = some c) :
    startPart (σ := ComposableArrows.mk₁ f) c ⟶ inputPart i :=
  ⟨le_rfl, le_rfl, Fin.zero_le _, h⟩

/-- **The inputs sent to an output** are counted by any increasing list of them. -/
theorem card_leaves_startPart {r : ℕ} {i₀ : Fin r → Fin (π.obj Y).card} (hi₀ : StrictMono i₀)
    (h : ∀ i, positionMap π f i = some c ↔ i ∈ Set.range i₀) :
    (startPart (π := π) (σ := ComposableArrows.mk₁ f) c).leaves.card = r := by
  have key : ∀ {n : ℕ} {j : Fin r → Fin n} (_ : StrictMono j) (s : Finset (Fin n))
      (_ : ∀ i, i ∈ s ↔ i ∈ Set.range j), s.card = r := fun {n j} hj s hs => by
    rw [show s = Finset.univ.image j by ext i; simp [hs],
      Finset.card_image_of_injective _ hj.injective, Finset.card_univ, Fintype.card_fin]
  exact key hi₀ _ fun i => SubOperation.mem_leaves.trans (h i)

end SatakeTheory
