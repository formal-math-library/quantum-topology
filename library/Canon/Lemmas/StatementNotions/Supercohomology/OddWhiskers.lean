import Canon.Lemmas.StatementNotions.Supercohomology.OddWords

/-!
# Laws of the whiskerings of odd 2-morphisms

Whiskerings and tensor products act by homomorphisms on the universal monoids of the 2-morphisms of
both parities of a linear Gray category.  They satisfy the laws of the actions on 2-morphisms,
without the names of their ends.

## Main results

* `StatementNotions.OddCells.exchange`: the exchange law, with multiples.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace StatementNotions.OddCells

open FurtherProofs RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open UniversalMonoid (word)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {i j l m : ι}

section Whisker

variable {x y z t : X.toGrayCat.hom i j}

/-- Whiskering on the left by a 1-morphism does not depend on the names of its ends. -/
theorem left_of_word {x' y' : X.toGrayCat.hom i j} (hx : x = x') (hy : y = y') {p : x ⟶ y}
    {p' : x' ⟶ y'} (h : word p = word p') : left (F := F) p = left p' := by
  subst hx hy
  rw [UniversalMonoid.word_injective h]

/-- Whiskering on the right by a 1-morphism does not depend on the names of its ends. -/
theorem right_of_word {x' y' : X.toGrayCat.hom i j} (hx : x = x') (hy : y = y') {p : x ⟶ y}
    {p' : x' ⟶ y'} (h : word p = word p') : right (F := F) p = right p' := by
  subst hx hy
  rw [UniversalMonoid.word_injective h]

/-- Whiskering by a composite is whiskering twice. -/
theorem right_comp (p : y ⟶ z) (q : z ⟶ t) {f g : OddArrow X F x y} (η : OddHom f g) :
    right (p ≫ q) η.word = right q (right p η.word) := by
  rw [right_word, right_word, right_word]
  refine OddHom.word_eq rfl rfl ?_ ?_ rfl ?_
  · exact congrArg word (Bicategory.Strict.assoc f.toHom p q).symm
  · exact congrArg word (Bicategory.Strict.assoc g.toHom p q).symm
  · rw [OddHom.cell_whiskerRight, OddHom.cell_whiskerRight, OddHom.cell_whiskerRight, map_mul,
      linePass_comp, map_mul, Cells.right_comp_apply, Cells.left_right_apply,
      ← Cells.left_comp_apply, mul_assoc]
    rfl

/-- Whiskering on the left commutes with whiskering on the right. -/
theorem left_right (p : x ⟶ y) (q : z ⟶ t) {f g : OddArrow X F y z} (η : OddHom f g) :
    left p (right q η.word) = right q (left p η.word) := by
  rw [left_word, right_word, left_word, right_word]
  refine OddHom.word_eq rfl rfl ?_ ?_ rfl ?_
  · exact congrArg word (Bicategory.Strict.assoc p f.toHom q).symm
  · exact congrArg word (Bicategory.Strict.assoc p g.toHom q).symm
  · rw [OddHom.cell_whiskerRight, OddHom.cell_whiskerLeft, OddHom.cell_whiskerLeft,
      OddHom.cell_whiskerRight, map_mul, Cells.left_right_apply, ← Cells.left_comp_apply]
    rfl

/-- Whiskering on the right by an identity changes nothing. -/
theorem right_id {f g : OddArrow X F x y} (η : OddHom f g) : right (𝟙 y) η.word = η.word := by
  rw [right_word]
  refine OddHom.word_eq rfl rfl (congrArg word (Bicategory.Strict.comp_id _))
    (congrArg word (Bicategory.Strict.comp_id _)) rfl ?_
  rw [OddHom.cell_whiskerRight, OddHom.cell, Cells.right_id_cell, cell_linePass,
    Cells.crossInv_id_left, map_one, mul_one]

end Whisker

section Left

variable (a : X.toGrayCat.hom i j) {x y z : X.toGrayCat.hom j l}

/-- Tensoring on the left preserves whiskering on the left. -/
theorem tensorLeft_left (p : x ⟶ y) {f g : OddArrow X F y z} (η : OddHom f g) :
    tensorLeft a (left p η.word) =
      left (((X.toGrayCat.left a).map _ _).obj p) (tensorLeft a η.word) := by
  rw [left_word, tensorLeft_word, tensorLeft_word, left_word]
  refine OddHom.word_eq rfl rfl (congrArg word ((X.toGrayCat.left a).map_comp _ _))
    (congrArg word ((X.toGrayCat.left a).map_comp _ _)) rfl ?_
  rw [OddHom.cell_tensorLeft, OddHom.cell_whiskerLeft, OddHom.cell_whiskerLeft,
    OddHom.cell_tensorLeft, OddHom.cell, Cells.mapFun_left, Cells.mapFun_cell]

/-- Tensoring on the left preserves whiskering on the right. -/
theorem tensorLeft_right (q : y ⟶ z) {f g : OddArrow X F x y} (η : OddHom f g) :
    tensorLeft a (right q η.word) =
      right (((X.toGrayCat.left a).map _ _).obj q) (tensorLeft a η.word) := by
  rw [right_word, tensorLeft_word, tensorLeft_word, right_word]
  refine OddHom.word_eq rfl rfl (congrArg word ((X.toGrayCat.left a).map_comp _ _))
    (congrArg word ((X.toGrayCat.left a).map_comp _ _)) rfl ?_
  rw [OddHom.cell_tensorLeft, OddHom.cell_whiskerRight, OddHom.cell_whiskerRight,
    OddHom.cell_tensorLeft, map_mul, OddHom.cell, Cells.mapFun_right, Cells.mapFun_left,
    ← Cells.mapFun_cell, ← Cells.mapFun_cell, cell_linePass, cell_linePass,
    Cells.tensorLeft_crossInv]
  rfl

end Left

section Right

variable (b : X.toGrayCat.hom j l) {x y z : X.toGrayCat.hom i j}

/-- Tensoring on the right preserves whiskering on the left. -/
theorem tensorRight_left (p : x ⟶ y) {f g : OddArrow X F y z} (η : OddHom f g) :
    tensorRight b (left p η.word) =
      left (((X.toGrayCat.right b).map _ _).obj p) (tensorRight b η.word) := by
  rw [left_word, tensorRight_word, tensorRight_word, left_word]
  refine OddHom.word_eq rfl rfl (congrArg word ((X.toGrayCat.right b).map_comp _ _))
    (congrArg word ((X.toGrayCat.right b).map_comp _ _)) rfl ?_
  rw [OddHom.cell_tensorRight, OddHom.cell_whiskerLeft, OddHom.cell_whiskerLeft,
    OddHom.cell_tensorRight, OddHom.cell, map_mul, Cells.mapFun_left, ← Cells.mapFun_cell,
    ← Cells.left_comp_apply, ← (X.toGrayCat.right b).map_comp]
  rfl

/-- A line passes an object and a 1-morphism on its left, in either order. -/
theorem linePass_lineBraiding (q : y ⟶ z) (s : ZMod 2) {p : X.toGrayCat.tensor y b ⟶ _}
    (hp : ((X.toGrayCat.right b).map y z).obj q = p) :
    Cells.tensorRight X.toGrayCat b (Cells.cell (linePass X F q s).hom) *
        Cells.left p (Cells.cell (lineBraiding X F z b s).hom) =
      Cells.right p (Cells.cell (lineBraiding X F y b s).hom) *
        Cells.cell (linePass X F p s).hom := by
  subst hp
  have h := Cells.crossInv_natural_right X.toGrayCat q (X.central.halfBraiding (F.line s) b).hom
  rw [cell_linePass, cell_linePass, cell_lineBraiding, cell_lineBraiding, ← Cells.crossInv_actRight,
    ← Cells.crossInv_actLeft]
  exact h.symm

/-- Tensoring on the right preserves whiskering on the right. -/
theorem tensorRight_right (q : y ⟶ z) {f g : OddArrow X F x y} (η : OddHom f g) :
    tensorRight b (right q η.word) =
      right (((X.toGrayCat.right b).map _ _).obj q) (tensorRight b η.word) := by
  rw [right_word, tensorRight_word, tensorRight_word, right_word]
  refine OddHom.word_eq rfl rfl (congrArg word ((X.toGrayCat.right b).map_comp _ _))
    (congrArg word ((X.toGrayCat.right b).map_comp _ _)) rfl ?_
  rw [OddHom.cell_tensorRight, OddHom.cell_whiskerRight, OddHom.cell_whiskerRight,
    OddHom.cell_tensorRight, OddHom.cell, map_mul, map_mul, Cells.mapFun_right, Cells.mapFun_left,
    ← Cells.mapFun_cell, ← Cells.mapFun_cell, ← Cells.left_right_apply, mul_assoc, mul_assoc,
    (X.toGrayCat.right b).map_comp, Cells.left_comp_apply, ← map_mul, ← map_mul]
  exact congrArg (fun t => _ * Cells.left _ t) (linePass_lineBraiding b q η.parity rfl)

end Right

section Multiples

variable {x y z : X.toGrayCat.hom i j} (r : ℂ)

theorem smul_whiskerLeft (p : x ⟶ y) {f g : OddArrow X F y z} (η : OddHom f g) :
    (r • η).whiskerLeft p = r • η.whiskerLeft p := by
  obtain ⟨s, η⟩ := η
  refine congrArg (OddHom.mk s) ?_
  change p ◁ (r • η) ≫ _ = r • (p ◁ η ≫ _)
  rw [LocallyLinear.whiskerLeft_smul, Linear.smul_comp]
  rfl

theorem smul_whiskerRight (q : y ⟶ z) {f g : OddArrow X F x y} (η : OddHom f g) :
    (r • η).whiskerRight q = r • η.whiskerRight q := by
  obtain ⟨s, η⟩ := η
  refine congrArg (OddHom.mk s) ?_
  change (r • η) ▷ q ≫ _ = r • (η ▷ q ≫ _)
  rw [LocallyLinear.smul_whiskerRight, Linear.smul_comp]
  rfl

theorem smul_tensorLeft (a : X.toGrayCat.hom l i) {f g : OddArrow X F x y} (η : OddHom f g) :
    (r • η).tensorLeft a = r • η.tensorLeft a := by
  obtain ⟨s, η⟩ := η
  have h := ((X.toGrayCat.left a).linear x y).2
  refine congrArg (OddHom.mk s) ?_
  exact (congrArg (· ≫ _) (Functor.map_smul _ _ _)).trans (Linear.smul_comp _ _ _ _ _ _)

theorem smul_tensorRight (b : X.toGrayCat.hom j l) {f g : OddArrow X F x y} (η : OddHom f g) :
    (r • η).tensorRight b = r • η.tensorRight b := by
  obtain ⟨s, η⟩ := η
  have h := ((X.toGrayCat.right b).linear x y).2
  refine congrArg (OddHom.mk s) ?_
  exact (congrArg (· ≫ _) (Functor.map_smul _ _ _)).trans (Linear.smul_comp _ _ _ _ _ _)

variable {r}

/-- **The exchange law**, with multiples. -/
theorem exchange {f f' : OddArrow X F x y} {g g' : OddArrow X F y z} {s r' s' : ℂ}
    (η : OddHom f f') (θ : OddHom g g') (e : r * s * sign (η.parity * θ.parity) = r' * s') :
    right g.toHom (r • η).word * left f'.toHom (s • θ).word =
      left f.toHom (s' • θ).word * right g'.toHom (r' • η).word := by
  rw [right_word, left_word, left_word, right_word, ← OddHom.word_comp, ← OddHom.word_comp,
    smul_whiskerLeft, smul_whiskerLeft, smul_whiskerRight, smul_whiskerRight, OddHom.smul_comp,
    OddHom.comp_smul, OddHom.smul_comp, OddHom.comp_smul, OddHom.exchange, smul_smul, smul_smul,
    smul_smul, e, mul_comm s']

end Multiples

end StatementNotions.OddCells
