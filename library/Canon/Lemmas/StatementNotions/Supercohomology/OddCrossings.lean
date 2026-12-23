import Canon.Lemmas.StatementNotions.Supercohomology.ArrowWords
import Canon.Lemmas.StatementNotions.Supercohomology.OddInterchange
import Canon.Lemmas.StatementNotions.Supercohomology.OddWhiskers

/-!
# Words of interchanges

The interchanges of a linear Gray category as elements of the universal monoids of the 2-morphisms
of both parities.

## Main definitions

* `StatementNotions.OddCells.cross f g`: the element of an interchange.

## Main results

* `StatementNotions.OddCells.cross_natural_left`: the interchange is natural in its first 1-morphism.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open UniversalMonoid (word word_comp)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {i j l m : ι}

namespace OddHom

section

variable {x y : X.toGrayCat.hom i j} {f g : x ⟶ y}

/-- The element of a 2-morphism of parity zero does not depend on the names of its ends. -/
theorem word_ofEven_congr {x' y' : X.toGrayCat.hom i j} {f' g' : x' ⟶ y'} {η : f ⟶ g}
    {η' : f' ⟶ g'} (hx : x = x') (hy : y = y')
    (hf : UniversalMonoid.word f = UniversalMonoid.word f')
    (hg : UniversalMonoid.word g = UniversalMonoid.word g') (h : Cells.cell η = Cells.cell η') :
    (ofEven (F := F) η).word = (ofEven (F := F) η').word := by
  subst hx hy
  obtain rfl := UniversalMonoid.word_injective hf
  obtain rfl := UniversalMonoid.word_injective hg
  rw [Cells.cell_injective h]

/-- Multiples of 2-morphisms with the same element have the same element. -/
theorem smul_word_congr {x' y' : X.toGrayCat.hom i j} {f g : OddArrow X F x y}
    {f' g' : OddArrow X F x' y'} {η : OddHom f g} {θ : OddHom f' g'} (hx : x = x') (hy : y = y')
    (hf : UniversalMonoid.word f.toHom = UniversalMonoid.word f'.toHom)
    (hg : UniversalMonoid.word g.toHom = UniversalMonoid.word g'.toHom) (r : ℂ)
    (h : η.word = θ.word) : (r • η).word = (r • θ).word := by
  subst hx hy
  obtain ⟨f⟩ := f
  obtain ⟨f'⟩ := f'
  obtain ⟨g⟩ := g
  obtain ⟨g'⟩ := g'
  obtain rfl : f = f' := UniversalMonoid.word_injective hf
  obtain rfl : g = g' := UniversalMonoid.word_injective hg
  rw [word_injective h]

/-- Multiples of a 2-morphism do not depend on the names of its ends. -/
theorem smul_word_rename {x' y' : X.toGrayCat.hom i j} {f g : OddArrow X F x y}
    {f' g' : OddArrow X F x' y'} (η : OddHom f g) (hx : x = x') (hy : y = y')
    (hf : UniversalMonoid.word f.toHom = UniversalMonoid.word f'.toHom)
    (hg : UniversalMonoid.word g.toHom = UniversalMonoid.word g'.toHom) (r : ℂ) :
    (r • η.rename hx hy hf hg).word = (r • η).word :=
  smul_word_congr hx.symm hy.symm hf.symm hg.symm r (word_rename η hx hy hf hg)

/-- A 2-morphism of parity zero, tensored with an object on its left. -/
theorem ofEven_tensorLeft (a : X.toGrayCat.hom l i) (η : f ⟶ g) :
    (ofEven (F := F) η).tensorLeft a = ofEven (((X.toGrayCat.left a).map x y).map η) :=
  OddHom.ext rfl <| by
    rw [cell_tensorLeft, cell_ofEven, cell_ofEven, map_mul, Cells.mapFun_left, ← Cells.mapFun_cell,
      tensorLeft_lineOne, Cells.mapFun_cell]

/-- A 2-morphism of parity zero, tensored with an object on its right. -/
theorem ofEven_tensorRight (b : X.toGrayCat.hom j l) (η : f ⟶ g) :
    (ofEven (F := F) η).tensorRight b = ofEven (((X.toGrayCat.right b).map x y).map η) :=
  OddHom.ext rfl <| by
    rw [cell_tensorRight, cell_ofEven, cell_ofEven, map_mul, Cells.mapFun_left, ← Cells.mapFun_cell,
      mul_assoc, ← map_mul]
    exact congrArg (fun t => _ * Cells.left _ t) (lineOne_lineBraiding X F y b)

end

end OddHom

namespace OddCells

variable (F) in
/-- The element of an interchange. -/
def cross {a a' : X.toGrayCat.hom i j} {b b' : X.toGrayCat.hom j l} (f : a ⟶ a') (g : b ⟶ b') :
    OddCells X F i l :=
  (OddHom.ofEven (X.toGrayCat.interchange f g).hom).word

section

variable {a a' : X.toGrayCat.hom i j} {b b' : X.toGrayCat.hom j l}

/-- The interchange does not depend on the names of the ends. -/
theorem cross_of_word {a₁ a₁' : X.toGrayCat.hom i j} {b₁ b₁' : X.toGrayCat.hom j l} {f : a ⟶ a'}
    {f₁ : a₁ ⟶ a₁'} {g : b ⟶ b'} {g₁ : b₁ ⟶ b₁'} (ha : a = a₁) (ha' : a' = a₁') (hb : b = b₁)
    (hb' : b' = b₁') (hf : word f = word f₁) (hg : word g = word g₁) :
    cross F f g = cross F f₁ g₁ := by
  subst ha ha' hb hb'
  rw [UniversalMonoid.word_injective hf, UniversalMonoid.word_injective hg]

/-- Tensoring on the left preserves interchanges. -/
theorem tensorLeft_cross (c : X.toGrayCat.hom m i) (f : a ⟶ a') (g : b ⟶ b') :
    tensorLeft c (cross F f g) = cross F (((X.toGrayCat.left c).map a a').obj f) g := by
  rw [cross, tensorLeft_word, OddHom.ofEven_tensorLeft]
  refine OddHom.word_ofEven_congr (X.toGrayCat.tensor_assoc _ _ _).symm
    (X.toGrayCat.tensor_assoc _ _ _).symm ?_ ?_
      ((Cells.mapFun_cell _ _).symm.trans (Cells.tensorLeft_cross X.toGrayCat c f g))
  · simp only [← leftWord_word, ← rightWord_word, word_comp, map_mul, leftWord_rightWord,
      leftWord_tensor]
  · simp only [← leftWord_word, ← rightWord_word, word_comp, map_mul, leftWord_rightWord,
      leftWord_tensor]

/-- The interchange is natural in its first 1-morphism. -/
theorem cross_natural_left {f f' : OddArrow X F a a'} (θ : OddHom f f') (g : b ⟶ b') :
    right (((X.toGrayCat.left a').map b b').obj g) (tensorRight b θ.word) * cross F f'.toHom g =
      cross F f.toHom g * left (((X.toGrayCat.left a).map b b').obj g) (tensorRight b' θ.word) := by
  rw [tensorRight_word, tensorRight_word, right_word, left_word, cross, cross, ← OddHom.word_comp,
    ← OddHom.word_comp, OddHom.interchange_left]

end

/-- An object in the middle of an interchange may be tensored onto either side. -/
theorem cross_middle (c : X.toGrayCat.hom j l) {a a' : X.toGrayCat.hom i j}
    {b b' : X.toGrayCat.hom l m} (f : a ⟶ a') (g : b ⟶ b') :
    cross F (((X.toGrayCat.right c).map a a').obj f) g =
      cross F f (((X.toGrayCat.left c).map b b').obj g) := by
  refine OddHom.word_ofEven_congr (X.toGrayCat.tensor_assoc _ _ _) (X.toGrayCat.tensor_assoc _ _ _)
    ?_ ?_ (Cells.cross_middle X.toGrayCat c f g)
  · simp only [← leftWord_word, ← rightWord_word, word_comp, leftWord_tensor, rightWord_tensor]
  · simp only [← leftWord_word, ← rightWord_word, word_comp, leftWord_tensor, rightWord_tensor]

end OddCells

end StatementNotions
