/-
The plugs of the coupons of a ribbon diagram in a ribbon category.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeValue

/-!
# The plugs of the coupons of a ribbon diagram

Let `V` be a ribbon category. When a coupon of a `V`-coloured ribbon diagram is cut out, the
ribbons attached to it are led down a band to the bottom of the cube, where they end side by
side at the feet of the coupon: first the ribbons of the bottom base, in the reversed order, then
those of the top base. The colour of the coupon, with its source turned to the left by the
pairings of the letters, is a morphism from the unit object to the tensor product of the objects
of the feet: the plug of the coupon. The value of the diagram is the value of the diagram
without coupons that is left, with the plugs of the coupons put in at the feet.

* `RibbonGraphB.Diagram.footWord`: the word of colours with directions of the feet of a coupon.
* `RibbonGraphB.wordPairing`: the pairing of a reversed word with the opposite word.
* `RibbonGraphB.Diagram.plug`: the plug of a coupon.
* `RibbonGraphB.Diagram.plugs`: the tensor product of a list of morphisms from the unit to the
  products of the words of the feet of a list of coupons.
* `RibbonGraphB.Diagram.plugVal`: the value of a diagram without coupons whose bottom is the
  bottom of the given diagram followed by the feet of its coupons, with morphisms from the unit
  put in at the feet.
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

/-! ### The pairing of a reversed word with the opposite word -/

/-- The opposite word: the same colours with the opposite directions. -/
def flipWord (w : List (V × Bool)) : List (V × Bool) :=
  w.map fun x => (x.1, !x.2)

/-- The pairing of the object of a letter with the object of the opposite letter, for an
automorphism `θ` of the identity functor: the duality of the colour for the direction `+`, and
the pairing of the dual with the colour twisted by `θ` for the direction `-`. They are the
pairings that the cups and the caps of a tangle are sent to. -/
@[instance_reducible]
def letterPairing (θ : 𝟭 V ≅ 𝟭 V) (x : V × Bool) :
    ExactPairing (signedObj x) (signedObj (x.1, !x.2)) :=
  (valuation θ x.1).pairing x.2

/-- The product of a reversed word with a first letter: the product of the reversed rest, then
the object of the letter. -/
def listObjReverseCons (x : V × Bool) (w : List (V × Bool)) :
    listObj signedObj (x :: w).reverse ≅ listObj signedObj w.reverse ⊗ signedObj x :=
  castIso signedObj List.reverse_cons ≪≫ appIso signedObj w.reverse [x] ≪≫
    whiskerLeftIso _ (ρ_ (signedObj x))

/-- **The pairing of a reversed word with the opposite word**: the product of the objects of
the letters `xₙ, …, x₁` is paired with the product of the objects of the opposite letters
`x₁', …, xₙ'`, by the nested pairings of the letters. -/
@[instance_reducible]
def wordPairing (θ : 𝟭 V ≅ 𝟭 V) : ∀ w : List (V × Bool),
    ExactPairing (listObj signedObj w.reverse) (listObj signedObj (flipWord w))
  | [] => exactPairingUnit
  | x :: w =>
    letI := wordPairing θ w
    letI := letterPairing θ x
    exactPairingCongrLeft (X' := listObj signedObj w.reverse ⊗ signedObj x)
      (Y := signedObj (x.1, !x.2) ⊗ listObj signedObj (flipWord w)) (listObjReverseCons x w)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The object that a base of a ribbon contributes to a coupon is the object of the colour of
the ribbon with the direction of the ribbon at the base as sign. -/
theorem legColour_eq_signedObj (Γ : RibbonGraphB) (col : Fin Γ.ribbons → V) (below : Bool)
    (b : Fin Γ.ribbons × Bool) :
    Γ.legColour col below b = signedObj (col b.1, Γ.upward b below) := by
  unfold legColour
  split <;> rename_i h
  · rw [h]
    rfl
  · rw [Bool.not_eq_true] at h
    rw [h]
    rfl

namespace Diagram

variable {A B : Boundary V} (D : Diagram A B)

/-! ### The words of a coupon -/

/-- The word of a base of a coupon: the colours of the ribbons attached to it, each with the
direction in which the ribbon would pass the bottom of the cube if it were led down to it. -/
def baseWord (c : Fin D.graph.coupons) (top : Bool) : List (V × Bool) :=
  (D.graph.legs c top).map fun b => (D.colouring.ribbon b.1, D.graph.upward b false)

/-- **The word of the feet of a coupon**: the word of its bottom base reversed, followed by the
word of its top base. -/
def footWord (c : Fin D.graph.coupons) : List (V × Bool) :=
  (D.baseWord c false).reverse ++ D.baseWord c true

/-- The word of the feet of a list of coupons: the words of the feet of the coupons, one after
the other. -/
def footWords : List (Fin D.graph.coupons) → List (V × Bool)
  | [] => []
  | c :: σ => D.footWord c ++ footWords σ

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the feet of a list of coupons is the concatenation of the words of the feet. -/
theorem footWords_eq_flatten (σ : List (Fin D.graph.coupons)) :
    D.footWords σ = (σ.map D.footWord).flatten := by
  induction σ with
  | nil => rfl
  | cons c σ ih => rw [footWords, ih, List.map_cons, List.flatten_cons]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the feet of a concatenation of lists of coupons. -/
theorem footWords_append (σ σ' : List (Fin D.graph.coupons)) :
    D.footWords (σ ++ σ') = D.footWords σ ++ D.footWords σ' := by
  induction σ with
  | nil => rfl
  | cons c σ ih => rw [List.cons_append, footWords, footWords, ih, List.append_assoc]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The objects of the opposite of the word of the bottom base of a coupon are the objects that
the ribbons attached to that base contribute to the coupon. -/
theorem map_signedObj_flipWord_baseWord (c : Fin D.graph.coupons) :
    (flipWord (D.baseWord c false)).map signedObj =
      (D.graph.legs c false).map (D.graph.legColour D.colouring.ribbon true) := by
  rw [flipWord, baseWord, List.map_map, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  rw [legColour_eq_signedObj]
  simp only [Function.comp_apply, upward]
  congr 2
  cases b.2 <;> cases D.graph.dir b.1 <;> rfl

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The objects of the word of the top base of a coupon are the objects that the ribbons
attached to that base contribute to the coupon. -/
theorem map_signedObj_baseWord_true (c : Fin D.graph.coupons) :
    (D.baseWord c true).map signedObj =
      (D.graph.legs c true).map (D.graph.legColour D.colouring.ribbon false) := by
  rw [baseWord, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  rw [legColour_eq_signedObj]
  rfl

/-- The colour of a coupon, as a morphism from the product of the opposite of the word of its
bottom base to the product of the word of its top base. -/
def couponHom (c : Fin D.graph.coupons) :
    listObj signedObj (flipWord (D.baseWord c false)) ⟶ listObj signedObj (D.baseWord c true) :=
  (tensorListIso signedObj (flipWord (D.baseWord c false))).inv ≫
    eqToHom (congrArg tensorList (D.map_signedObj_flipWord_baseWord c)) ≫
      D.colouring.coupon c ≫
        eqToHom (congrArg tensorList (D.map_signedObj_baseWord_true c).symm) ≫
          (tensorListIso signedObj (D.baseWord c true)).hom

/-- **The plug of a coupon**, for an automorphism `θ` of the identity functor: the morphism from
the unit object to the product of the word of the feet of the coupon that is the colour of the
coupon with its source turned to the left by the pairing of the reversed word of the bottom base
with its opposite. -/
def plug (θ : 𝟭 V ≅ 𝟭 V) (c : Fin D.graph.coupons) :
    𝟙_ V ⟶ listObj signedObj (D.footWord c) :=
  (wordPairing θ (D.baseWord c false)).coevaluation' ≫
    listObj signedObj (D.baseWord c false).reverse ◁ D.couponHom c ≫
      (appIso signedObj (D.baseWord c false).reverse (D.baseWord c true)).inv

/-! ### Putting morphisms from the unit in at the feet -/

/-- The tensor product of morphisms from the unit object to the products of the words of the
feet of a list of coupons, as a morphism from the unit object to the product of the word of the
feet of the list. -/
def plugs (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) :
    ∀ σ : List (Fin D.graph.coupons), 𝟙_ V ⟶ listObj signedObj (D.footWords σ)
  | [] => 𝟙 _
  | c :: σ => (λ_ (𝟙_ V)).inv ≫ (p c ⊗ₘ plugs p σ) ≫
      (appIso signedObj (D.footWord c) (D.footWords σ)).inv

/-- The morphism that puts morphisms from the unit in at the feet of a list of coupons, to the
right of the bottom of the diagram: from the evaluation of the bottom `A` to the evaluation of a
boundary whose word is the word of `A` followed by the word of the feet. -/
def plugInsert (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ : List (Fin D.graph.coupons)) {A' : Boundary V}
    (hw : A'.colWord = A.colWord ++ D.footWords σ) : A.evalObj ⟶ A'.evalObj :=
  A.evalObjIso.hom ≫ (ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p σ ≫
    (appIso signedObj A.colWord (D.footWords σ)).inv ≫ (castIso signedObj hw.symm).hom ≫
      A'.evalObjIso.inv

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of a cut diagram with plugs.** Let `E` be a diagram without coupons, between
centred boundaries, whose bottom reads as the bottom of the diagram `D` followed by the feet of
the coupons of `D` in the order `σ`. Its value with the morphisms `p c` from the unit put in at
the feet is a morphism from the evaluation of the bottom of `D` to the evaluation of the top. -/
def plugVal (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ : List (Fin D.graph.coupons)) {A' : Boundary V} (E : Diagram A' B)
    (h0 : E.graph.coupons = 0) (hA' : A'.IsCentred) (hB : B.IsCentred)
    (hw : A'.colWord = A.colWord ++ D.footWords σ) : A.evalObj ⟶ B.evalObj :=
  D.plugInsert p σ hw ≫ E.freeVal hθ h0 hA' hB

/-- The value of a cut diagram with plugs is the value of the cut diagram after the morphism
that puts in the plugs. -/
theorem plugVal_eq (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ : List (Fin D.graph.coupons)) {A' : Boundary V} (E : Diagram A' B)
    (h0 : E.graph.coupons = 0) (hA' : A'.IsCentred) (hB : B.IsCentred)
    (hw : A'.colWord = A.colWord ++ D.footWords σ) :
    D.plugVal hθ p σ E h0 hA' hB hw = D.plugInsert p σ hw ≫ E.freeVal hθ h0 hA' hB := rfl

/-- The value with plugs depends only on the class of the cut diagram: two cut diagrams with
the same value have the same value with plugs. -/
theorem plugVal_congr (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ : List (Fin D.graph.coupons)) {A' : Boundary V} {E E' : Diagram A' B}
    (h0 : E.graph.coupons = 0) (h0' : E'.graph.coupons = 0) (hA' : A'.IsCentred)
    (hB : B.IsCentred) (hw : A'.colWord = A.colWord ++ D.footWords σ)
    (h : E.freeVal hθ h0 hA' hB = E'.freeVal hθ h0' hA' hB) :
    D.plugVal hθ p σ E h0 hA' hB hw = D.plugVal hθ p σ E' h0' hA' hB hw := by
  rw [plugVal, plugVal, h]

end Diagram

end RibbonGraphB

end
