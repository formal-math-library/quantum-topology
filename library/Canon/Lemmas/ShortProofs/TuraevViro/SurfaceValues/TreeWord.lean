/-
The word of a plane tree and its evaluation in the Drinfeld centre.
-/
import Canon.Lemmas.Autonomous.ListTensor
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Data.List.Iterate
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The word of a plane tree

A sphere with discs can be cut into one ordinary 2-cell whose boundary runs once around a plane
tree: along a loop at every disc, and twice along every edge of the tree.  The shape of this word
is a `TreeShape`: a dart whose partner bounds a disc is a leaf, and a dart whose partner comes
later in the word encloses the word of a branch.  With a colour `z i` in the centre on every leaf,
a product of legs along the word maps to the product of these colours: every leaf leg by a given
morphism, every dart of the tree by carrying it across its branch with the inverse half-braiding
and pairing it with its partner.

## Main definitions

* `TreeShape`, `TreeShape.len`, `TreeShape.last`: the shapes and the darts of their words along
  an orbit.
* `TreeShape.block`: the product of the colours of the leaves.
* `TreeShape.value`: the morphism from the product of the legs to this product.
-/

universe v u t

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous

/-- The shape of the word along the boundary of the ordinary 2-cell around a plane tree: a leaf
is one dart, a spike is a dart, the word of its branch and the other dart of its edge. -/
inductive TreeShape : Type
  | nil
  | leaf (rest : TreeShape)
  | spike (branch rest : TreeShape)

namespace TreeShape

variable {ι : Type t} (s : ι → ι)

/-- The length of the word followed by `n` further darts. -/
def len : TreeShape → ℕ → ℕ
  | nil, n => n
  | leaf r, n => r.len n + 1
  | spike a r, n => a.len (r.len n + 1) + 1

/-- The dart after the word that starts at `i`, for the successor `s`. -/
def last : TreeShape → ι → ι
  | nil, i => i
  | leaf r, i => r.last (s i)
  | spike a r, i => r.last (s (a.last (s i)))

/-- Running through the word leads to the dart after it. -/
theorem iterate_len : ∀ (T : TreeShape) (n : ℕ) (i : ι), s^[T.len n] i = s^[n] (T.last s i)
  | nil, _, _ => rfl
  | leaf r, n, i => iterate_len r n (s i)
  | spike a r, n, i =>
    (iterate_len a (r.len n + 1) (s i)).trans (iterate_len r n (s (a.last s (s i))))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (z : ι → Center C)

/-- The product of the colours of the leaves of the word that starts at `i`, branch by branch. -/
noncomputable def block : TreeShape → ι → Center C
  | nil, _ => 𝟙_ (Center C)
  | leaf r, i => z i ⊗ r.block (s i)
  | spike a r, i => a.block (s i) ⊗ r.block (s (a.last s (s i)))

end TreeShape

section Cross

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A leg carried across an object of the centre by the inverse half-braiding and paired with
the leg behind it. -/
def crossPair (b : Center C) {A A' : C} (e : A ⊗ A' ⟶ 𝟙_ C) (W : C) :
    A ⊗ (b.1 ⊗ (A' ⊗ W)) ⟶ b.1 ⊗ W :=
  (α_ A b.1 (A' ⊗ W)).inv ≫ (b.2.β A).inv ▷ (A' ⊗ W) ≫ (α_ b.1 A (A' ⊗ W)).hom ≫
    b.1 ◁ ((α_ A A' W).inv ≫ e ▷ W ≫ (λ_ W).hom)

end Cross

namespace TreeShape

variable {ι : Type t} (s : ι → ι) {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (z : ι → Center C) {B : ι → C} (v : ∀ i, B i ⟶ (z i).1) (e : ∀ i j, B i ⊗ B j ⟶ 𝟙_ C)

/-- The evaluation of a product of legs along the word, followed by the morphism `g` on the
legs after it. -/
noncomputable def value : ∀ (T : TreeShape) (n : ℕ) (i : ι) {G : C}
    (_ : listObj B (List.iterate s (T.last s i) n) ⟶ G),
    listObj B (List.iterate s i (T.len n)) ⟶ (T.block s z i).1 ⊗ G
  | nil, _, _, G, g => g ≫ (λ_ G).inv
  | leaf r, n, i, G, g =>
    (v i ⊗ₘ r.value n (s i) g) ≫ (α_ (z i).1 (r.block s z (s i)).1 G).inv
  | spike a r, n, i, G, g =>
    B i ◁ a.value (r.len n + 1) (s i)
        (B (a.last s (s i)) ◁ r.value n (s (a.last s (s i))) g) ≫
      crossPair (a.block s z (s i)) (e i (a.last s (s i))) _ ≫
        (α_ (a.block s z (s i)).1 (r.block s z (s (a.last s (s i)))).1 G).inv

end TreeShape

end ShortProofs.TuraevViroExtended
