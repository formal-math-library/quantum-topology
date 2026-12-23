import Canon.Lemmas.StatementNotions.Supercohomology.OddTensors

/-!
# Words of odd 2-morphisms

The 2-morphisms of both parities between 1-morphisms with the same end vertices have elements in one
monoid, in which a composite is the product of its factors.  Whiskerings and tensor products act on
these monoids, so that equations between pasted 2-morphisms are equations of words, without the
names of their ends.

## Main definitions

* `StatementNotions.OddCells X F i j`: the monoid.
* `StatementNotions.OddHom.word η`: the element of a 2-morphism with a parity.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] (X : CentralCat.{0, u} ℂ ι E) (F : FermionLines E)
  {i j l m : ι}

/-- The universal monoid of the 2-morphisms of both parities. -/
abbrev OddCells (i j : ι) := UniversalMonoid
  (Σ xy : X.toGrayCat.hom i j × X.toGrayCat.hom i j, OddArrow X F xy.1 xy.2)

variable {X F}

namespace OddHom

section

variable {x y : X.toGrayCat.hom i j} {f g h : OddArrow X F x y}

/-- The element of a 2-morphism with a parity. -/
def word (η : OddHom f g) : OddCells X F i j :=
  UniversalMonoid.word (Sigma.SigmaHom.mk
    (C := fun xy : X.toGrayCat.hom i j × X.toGrayCat.hom i j => OddArrow X F xy.1 xy.2)
    (i := (x, y)) η)

theorem word_comp (η : OddHom f g) (θ : OddHom g h) : (η.comp θ).word = η.word * θ.word :=
  UniversalMonoid.word_comp (C := Σ xy : X.toGrayCat.hom i j × X.toGrayCat.hom i j,
    OddArrow X F xy.1 xy.2) (f := ⟨(x, y), f⟩) (g := ⟨(x, y), g⟩) (h := ⟨(x, y), h⟩)
    (Sigma.SigmaHom.mk (i := (x, y)) η) (Sigma.SigmaHom.mk (i := (x, y)) θ)

variable (f) in
theorem word_id : (OddHom.id f).word = 1 :=
  UniversalMonoid.word_id (C := Σ xy : X.toGrayCat.hom i j × X.toGrayCat.hom i j,
    OddArrow X F xy.1 xy.2) ⟨(x, y), f⟩

theorem word_injective : Function.Injective (word : OddHom f g → OddCells X F i j) := by
  intro η θ h
  have h := UniversalMonoid.word_injective h
  injection h

/-- 2-morphisms with equal parities and elements, between equal ends, have the same word. -/
theorem word_eq {x' y' : X.toGrayCat.hom i j} {f' g' : OddArrow X F x' y'} {η : OddHom f g}
    {θ : OddHom f' g'} (hx : x = x') (hy : y = y')
    (hf : UniversalMonoid.word f.toHom = UniversalMonoid.word f'.toHom)
    (hg : UniversalMonoid.word g.toHom = UniversalMonoid.word g'.toHom)
    (hs : η.parity = θ.parity) (h : η.cell = θ.cell) : η.word = θ.word := by
  subst hx hy
  obtain ⟨f⟩ := f
  obtain ⟨f'⟩ := f'
  obtain ⟨g⟩ := g
  obtain ⟨g'⟩ := g'
  obtain rfl : f = f' := UniversalMonoid.word_injective hf
  obtain rfl : g = g' := UniversalMonoid.word_injective hg
  exact congrArg word (OddHom.ext hs h)

/-- 2-morphisms with the same word, between equal ends, have the same parity and element. -/
theorem eq_of_word {x' y' : X.toGrayCat.hom i j} {f' g' : OddArrow X F x' y'} {η : OddHom f g}
    {θ : OddHom f' g'} (hx : x = x') (hy : y = y')
    (hf : UniversalMonoid.word f.toHom = UniversalMonoid.word f'.toHom)
    (hg : UniversalMonoid.word g.toHom = UniversalMonoid.word g'.toHom) (h : η.word = θ.word) :
    η.parity = θ.parity ∧ η.cell = θ.cell := by
  subst hx hy
  obtain ⟨f⟩ := f
  obtain ⟨f'⟩ := f'
  obtain ⟨g⟩ := g
  obtain ⟨g'⟩ := g'
  obtain rfl : f = f' := UniversalMonoid.word_injective hf
  obtain rfl : g = g' := UniversalMonoid.word_injective hg
  rw [word_injective h]
  exact ⟨rfl, rfl⟩

/-- A 2-morphism with a parity, for other names of its ends. -/
def rename {x' y' : X.toGrayCat.hom i j} {f' g' : OddArrow X F x' y'} (η : OddHom f g)
    (hx : x = x') (hy : y = y')
    (hf : UniversalMonoid.word f.toHom = UniversalMonoid.word f'.toHom)
    (hg : UniversalMonoid.word g.toHom = UniversalMonoid.word g'.toHom) : OddHom f' g' where
  parity := η.parity
  arrow := by
    subst hx hy
    exact eqToHom (UniversalMonoid.word_injective hf.symm) ≫ η.arrow ≫
      eqToHom (congrArg (· ≫ _) (UniversalMonoid.word_injective hg))

theorem cell_rename {x' y' : X.toGrayCat.hom i j} {f' g' : OddArrow X F x' y'} (η : OddHom f g)
    (hx : x = x') (hy : y = y')
    (hf : UniversalMonoid.word f.toHom = UniversalMonoid.word f'.toHom)
    (hg : UniversalMonoid.word g.toHom = UniversalMonoid.word g'.toHom) :
    (rename η hx hy hf hg).cell = η.cell := by
  subst hx hy
  exact (Cells.cell_comp _ _).trans ((congrArg₂ (· * ·) (Cells.cell_eqToHom _)
    ((Cells.cell_comp _ _).trans (congrArg (_ * ·) (Cells.cell_eqToHom _)))).trans
      ((one_mul _).trans (mul_one _)))

theorem word_rename {x' y' : X.toGrayCat.hom i j} {f' g' : OddArrow X F x' y'} (η : OddHom f g)
    (hx : x = x') (hy : y = y')
    (hf : UniversalMonoid.word f.toHom = UniversalMonoid.word f'.toHom)
    (hg : UniversalMonoid.word g.toHom = UniversalMonoid.word g'.toHom) :
    (rename η hx hy hf hg).word = η.word :=
  (word_eq hx hy hf hg rfl (cell_rename η hx hy hf hg).symm).symm

end

end OddHom

namespace OddCells

section Lift

variable {M : Type*} [Monoid M]
  (m : ∀ {x y : X.toGrayCat.hom i j} {f g : OddArrow X F x y}, OddHom f g → M)

/-- A map of 2-morphisms on the disjoint union of the categories of 1-morphisms. -/
private def onSigma : ∀ {x y : Σ xy : X.toGrayCat.hom i j × X.toGrayCat.hom i j,
    OddArrow X F xy.1 xy.2}, (x ⟶ y) → M
  | _, _, .mk η => m η

variable (hc : ∀ {x y : X.toGrayCat.hom i j} {f g h : OddArrow X F x y} (η : OddHom f g)
    (θ : OddHom g h), m (η.comp θ) = m η * m θ)
  (hi : ∀ {x y : X.toGrayCat.hom i j} (f : OddArrow X F x y), m (OddHom.id f) = 1)

/-- The homomorphism given by functors from all categories of 1-morphisms to a monoid. -/
def lift : OddCells X F i j →* M :=
  UniversalMonoid.lift (fun η => onSigma m η)
    (fun η θ => by obtain ⟨η⟩ := η; obtain ⟨θ⟩ := θ; exact hc _ _) (fun f => hi f.2)

/-- Homomorphisms that agree on the elements of 2-morphisms are equal. -/
theorem hom_ext {φ ψ : OddCells X F i j →* M}
    (h : ∀ {x y : X.toGrayCat.hom i j} {f g : OddArrow X F x y} (η : OddHom f g),
      φ η.word = ψ η.word) : φ = ψ :=
  UniversalMonoid.hom_ext fun η => by obtain ⟨η⟩ := η; exact h _

end Lift

/-- Tensoring with an object on the left. -/
def tensorLeft (a : X.toGrayCat.hom i j) : OddCells X F j l →* OddCells X F i l :=
  lift (fun η => (η.tensorLeft a).word)
    (fun η θ => (congrArg OddHom.word ((OddArrow.tensorLeft a _ _).map_comp η θ)).trans
      (OddHom.word_comp _ _))
    (fun f => (congrArg OddHom.word ((OddArrow.tensorLeft a _ _).map_id f)).trans
      (OddHom.word_id _))

/-- Tensoring with an object on the right. -/
def tensorRight (b : X.toGrayCat.hom j l) : OddCells X F i j →* OddCells X F i l :=
  lift (fun η => (η.tensorRight b).word)
    (fun η θ => (congrArg OddHom.word ((OddArrow.tensorRight b _ _).map_comp η θ)).trans
      (OddHom.word_comp _ _))
    (fun f => (congrArg OddHom.word ((OddArrow.tensorRight b _ _).map_id f)).trans
      (OddHom.word_id _))

theorem tensorLeft_word (a : X.toGrayCat.hom i j) {x y : X.toGrayCat.hom j l}
    {f g : OddArrow X F x y} (η : OddHom f g) : tensorLeft a η.word = (η.tensorLeft a).word := rfl

theorem tensorRight_word (b : X.toGrayCat.hom j l) {x y : X.toGrayCat.hom i j}
    {f g : OddArrow X F x y} (η : OddHom f g) : tensorRight b η.word = (η.tensorRight b).word := rfl

/-- Tensoring on the left is associative. -/
theorem tensorLeft_tensor (a : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l)
    (ω : OddCells X F l m) :
    tensorLeft (X.toGrayCat.tensor a b) ω = tensorLeft a (tensorLeft b ω) := by
  refine DFunLike.congr_fun (g := (tensorLeft a).comp (tensorLeft b)) (hom_ext fun η => ?_) ω
  refine OddHom.word_eq (X.toGrayCat.tensor_assoc _ _ _) (X.toGrayCat.tensor_assoc _ _ _)
    (GrayWords.word_tensor_left _ a b _).symm (GrayWords.word_tensor_left _ a b _).symm rfl ?_
  rw [OddHom.cell_tensorLeft, OddHom.cell_tensorLeft, OddHom.cell_tensorLeft,
    Cells.tensorLeft_tensor]

/-- A line passes a tensor product. -/
theorem lineBraiding_tensor (y : X.toGrayCat.hom i j) (a : X.toGrayCat.hom j l)
    (b : X.toGrayCat.hom l m) (s : ZMod 2) :
    cell (lineBraiding X F y (X.toGrayCat.tensor a b) s).hom =
      Cells.tensorRight X.toGrayCat b (cell (lineBraiding X F y a s).hom) *
        cell (lineBraiding X F (X.toGrayCat.tensor y a) b s).hom := by
  rw [cell_lineBraiding, cell_lineBraiding, cell_lineBraiding, half_tensorObj, map_mul,
    Cells.tensorLeft_tensorRight, Cells.tensorLeft_tensor]

/-- Tensoring on the right is associative. -/
theorem tensorRight_tensor (a : X.toGrayCat.hom j l) (b : X.toGrayCat.hom l m)
    (ω : OddCells X F i j) :
    tensorRight (X.toGrayCat.tensor a b) ω = tensorRight b (tensorRight a ω) := by
  refine DFunLike.congr_fun (g := (tensorRight b).comp (tensorRight a)) (hom_ext fun η => ?_) ω
  refine OddHom.word_eq (X.toGrayCat.tensor_assoc _ _ _).symm (X.toGrayCat.tensor_assoc _ _ _).symm
    (GrayWords.word_tensor_right _ a b _).symm (GrayWords.word_tensor_right _ a b _).symm rfl ?_
  rw [OddHom.cell_tensorRight, OddHom.cell_tensorRight, OddHom.cell_tensorRight,
    Cells.tensorRight_tensor, lineBraiding_tensor, map_mul, map_mul, ← mul_assoc, mapFun_left,
    ← mapFun_cell, GrayWords.left_tensor_right]
  rfl

/-- Tensoring on the left commutes with tensoring on the right. -/
theorem tensorLeft_tensorRight (a : X.toGrayCat.hom i j) (b : X.toGrayCat.hom l m)
    (ω : OddCells X F j l) :
    tensorLeft a (tensorRight b ω) = tensorRight b (tensorLeft a ω) := by
  refine DFunLike.congr_fun (f := (tensorLeft a).comp (tensorRight b))
    (g := (tensorRight b).comp (tensorLeft a)) (hom_ext fun η => ?_) ω
  refine OddHom.word_eq (X.toGrayCat.tensor_assoc _ _ _).symm (X.toGrayCat.tensor_assoc _ _ _).symm
    (GrayWords.word_left_right _ a b _) (GrayWords.word_left_right _ a b _) rfl ?_
  rw [OddHom.cell_tensorRight, OddHom.cell_tensorLeft, OddHom.cell_tensorLeft,
    OddHom.cell_tensorRight, map_mul, Cells.tensorLeft_tensorRight, mapFun_left, ← mapFun_cell,
    cell_lineBraiding, cell_lineBraiding, Cells.tensorLeft_tensor, GrayWords.left_left_right]
  rfl

/-- Tensoring on the left with a unit changes nothing. -/
theorem tensorLeft_unit (ω : OddCells X F i j) : tensorLeft (X.toGrayCat.unit i) ω = ω := by
  refine DFunLike.congr_fun (g := MonoidHom.id _) (hom_ext fun η => ?_) ω
  refine OddHom.word_eq (X.toGrayCat.unit_tensor _) (X.toGrayCat.unit_tensor _)
    (GrayWords.word_unit_left _ _) (GrayWords.word_unit_left _ _) rfl ?_
  rw [OddHom.cell_tensorLeft, Cells.tensorLeft_unit]

/-- Tensoring on the right with a unit changes nothing. -/
theorem tensorRight_unit (ω : OddCells X F i j) : tensorRight (X.toGrayCat.unit j) ω = ω := by
  refine DFunLike.congr_fun (g := MonoidHom.id _) (hom_ext fun η => ?_) ω
  refine OddHom.word_eq (X.toGrayCat.tensor_unit _) (X.toGrayCat.tensor_unit _)
    (GrayWords.word_unit_right _ _) (GrayWords.word_unit_right _ _) rfl ?_
  have h := half_mul_halfInv X (F.line η.parity) (X.toGrayCat.unit j)
  rw [halfInv_unitObj, mul_one] at h
  rw [OddHom.cell_tensorRight, Cells.tensorRight_unit, cell_lineBraiding, h, map_one, map_one,
    mul_one]

section Whisker

variable {x y z : X.toGrayCat.hom i j}

open Classical in
/-- The element of `η`, whiskered on the left, when this is defined, and `1` otherwise. -/
private def leftWord (p : x ⟶ y) {y' z : X.toGrayCat.hom i j} {f g : OddArrow X F y' z}
    (η : OddHom f g) : OddCells X F i j :=
  if e : y = y' then by subst e; exact (η.whiskerLeft p).word else 1

private theorem leftWord_self (p : x ⟶ y) {f g : OddArrow X F y z} (η : OddHom f g) :
    leftWord p η = (η.whiskerLeft p).word := dif_pos rfl

/-- Whiskering on the left by a 1-morphism, as a homomorphism; it sends the 2-morphisms that cannot
be whiskered to `1`. -/
def left (p : x ⟶ y) : OddCells X F i j →* OddCells X F i j :=
  lift (fun η => leftWord p η)
    (fun {y' z _ _ _} η θ => by
      by_cases e : y = y'
      · subst e
        rw [leftWord_self, leftWord_self, leftWord_self, ← OddHom.word_comp]
        exact congrArg OddHom.word ((OddArrow.whiskerLeft p).map_comp η θ)
      · simp only [leftWord, dif_neg e, mul_one])
    (fun {y' _} f => by
      by_cases e : y = y'
      · subst e
        rw [leftWord_self, ← OddHom.word_id ⟨p ≫ f.toHom⟩]
        exact congrArg OddHom.word ((OddArrow.whiskerLeft p).map_id f)
      · simp only [leftWord, dif_neg e])

theorem left_word (p : x ⟶ y) {f g : OddArrow X F y z} (η : OddHom f g) :
    left p η.word = (η.whiskerLeft p).word := leftWord_self p η

open Classical in
/-- The element of `η`, whiskered on the right, when this is defined, and `1` otherwise. -/
private def rightWord (q : y ⟶ z) {x y' : X.toGrayCat.hom i j} {f g : OddArrow X F x y'}
    (η : OddHom f g) : OddCells X F i j :=
  if e : y' = y then by subst e; exact (η.whiskerRight q).word else 1

private theorem rightWord_self (q : y ⟶ z) {f g : OddArrow X F x y} (η : OddHom f g) :
    rightWord q η = (η.whiskerRight q).word := dif_pos rfl

/-- Whiskering on the right by a 1-morphism, as a homomorphism; it sends the 2-morphisms that cannot
be whiskered to `1`. -/
def right (q : y ⟶ z) : OddCells X F i j →* OddCells X F i j :=
  lift (fun η => rightWord q η)
    (fun {_ y' _ _ _} η θ => by
      by_cases e : y' = y
      · subst e
        rw [rightWord_self, rightWord_self, rightWord_self, ← OddHom.word_comp]
        exact congrArg OddHom.word ((OddArrow.whiskerRight q).map_comp η θ)
      · simp only [rightWord, dif_neg e, mul_one])
    (fun {_ y'} f => by
      by_cases e : y' = y
      · subst e
        rw [rightWord_self, ← OddHom.word_id ⟨f.toHom ≫ q⟩]
        exact congrArg OddHom.word ((OddArrow.whiskerRight q).map_id f)
      · simp only [rightWord, dif_neg e])

theorem right_word (q : y ⟶ z) {f g : OddArrow X F x y} (η : OddHom f g) :
    right q η.word = (η.whiskerRight q).word := rightWord_self q η

end Whisker

end OddCells

end StatementNotions
