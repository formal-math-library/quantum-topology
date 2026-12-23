/-
Trifunctors from the nerve of a monoid that are given by 2-cocycles.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CellLabels
import Canon.Lemmas.StatementNotions.Trifunctor.HomotopyPseudofunctor
import Canon.Lemmas.StatementNotions.Trifunctor.MonoidNerve
import Canon.Lemmas.StatementNotions.Trifunctor.NerveValues

/-!
# Cocycles as trifunctors

A commutative group `A` gives a tricategory with one object, one 1-morphism and the elements of `A`
as 2-morphisms. A 2-cocycle `c` on a monoid `G` with values in `A` is a trifunctor from the nerve of
`G` to this tricategory: the comparison of composites `χ` consists of the values of `c`.

## Main definitions and results

* `StatementNotions.NerveCocycle.trifunctor c hc`: the trifunctor of a cocycle `c`.
* `StatementNotions.NerveCocycle.label_compositeComparison`: on classes of 2-morphisms, the comparison
  of the composite of `f` and `g` has the label `c f g`.
* `StatementNotions.NerveCocycle.label_identityComparison`: the comparison of identities has the
  inverse of `c 1 1` as label.
-/

universe w v u

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie CobordismLurie.LabelledSimplex
open CobordismLurie.IsSegalDiagram HigherCat FieldTheoryResults AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions.NerveCocycle

open NerveValues Trifunctor

/-! ### A tricategory with labelled 2-morphisms -/

section Cells

/-- The tricategory with one object, one 1-morphism and the elements of a commutative group `A` as
2-morphisms. -/
abbrev cells (A : Type) [CommGroup A] : AlgebraicTricategory.{0, 0, 0, 0} :=
  (LabelledCells.dicategory PUnit.{1} A).tricategory

variable {A : Type} [CommGroup A] {a b c d : (cells A).Obj} {D E F : (cells A).Hom a b}

/-- Parallel 3-morphisms are equal. -/
theorem hom₂_eq {f g : D ⟶ E} (x y : f ⟶ g) : x = y :=
  Subtype.ext (Subsingleton.elim (α := PLift _) _ _)

/-- The element that a 2-morphism is. -/
def element (f : D ⟶ E) : A := (DegreeCategory.val f.1).2

/-- A 2-morphism is determined by its element. -/
theorem hom_ext {f g : D ⟶ E} (h : element f = element g) : f = g :=
  Subtype.ext (DegreeCategory.ext (Prod.ext rfl h))

variable (D E) in
/-- The 2-morphism of an element. -/
def cell (x : A) : D ⟶ E :=
  ⟨(⟨(⟨⟩, x)⟩ : DegreeCategory (MonoidHom.id (PUnit × A))), DegreeCategory.ext rfl,
    DegreeCategory.ext rfl⟩

/-- Vertical composition multiplies elements. -/
@[simp] theorem element_comp (f : D ⟶ E) (g : E ⟶ F) :
    element (f ≫ g) = element f * element g := rfl

/-- The identity is the element `1`. -/
@[simp] theorem element_id : element (𝟙 D) = 1 := rfl

/-- Horizontal composition multiplies elements. -/
@[simp] theorem element_compHom {D' E' : (cells A).Hom b c} (f : D ⟶ E) (g : D' ⟶ E') :
    element (compHom (cells A).comp f g) = element f * element g := rfl

/-- The associator consists of the elements `1`. -/
@[simp] theorem element_assocApp (D : (cells A).Hom a b) (E : (cells A).Hom b c)
    (F : (cells A).Hom c d) : element (assocApp (cells A).associator D E F) = 1 :=
  (congrArg Prod.snd (HomBicategory.assocTight D E F).chosen.2.1.hom.down).symm

/-- The left unitor consists of the elements `1`. -/
@[simp] theorem element_lApp : element (lApp (cells A).leftUnitor D) = 1 := rfl

/-- The right unitor consists of the elements `1`. -/
@[simp] theorem element_rApp : element (rApp (cells A).rightUnitor D) = 1 := rfl

section Constraints

variable {f₀₁ : (cells A).Hom a b} {f₁₂ : (cells A).Hom b c} {f₂₃ : (cells A).Hom c d}
  {f₀₂ : (cells A).Hom a c} {f₁₃ : (cells A).Hom b d} {f₀₃ : (cells A).Hom a d}
  {χ₀₁₂ χ₀₁₂' : compObj (cells A).comp f₀₁ f₁₂ ⟶ f₀₂}
  {χ₀₂₃ χ₀₂₃' : compObj (cells A).comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₁₂₃ χ₁₂₃' : compObj (cells A).comp f₁₂ f₂₃ ⟶ f₁₃}
  {χ₀₁₃ χ₀₁₃' : compObj (cells A).comp f₀₁ f₁₃ ⟶ f₀₃}

/-- A cell `ω` exists when the products of elements agree. -/
def assocCell (h : element χ₀₁₂ * element χ₀₂₃ = element χ₁₂₃ * element χ₀₁₃) :
    AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃ :=
  eqToIso (hom_ext (by simp [h]))

/-- Cells `ω` between the same 2-morphisms are equal. -/
theorem assocCell_heq (h₀₁₂ : χ₀₁₂ = χ₀₁₂') (h₀₂₃ : χ₀₂₃ = χ₀₂₃') (h₁₂₃ : χ₁₂₃ = χ₁₂₃')
    (h₀₁₃ : χ₀₁₃ = χ₀₁₃') (ω : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃)
    (ω' : AssocCell χ₀₁₂' χ₀₂₃' χ₁₂₃' χ₀₁₃') : ω ≍ ω' := by
  subst h₀₁₂ h₀₂₃ h₁₂₃ h₀₁₃
  exact heq_of_eq (Iso.ext (hom₂_eq _ _))

variable {i : (cells A).Hom a a} {ι : idObj (cells A).id a ⟶ i}
  {χ χ' : compObj (cells A).comp i f₀₁ ⟶ f₀₁} {j : (cells A).Hom b b}
  {κ : idObj (cells A).id b ⟶ j} {ξ ξ' : compObj (cells A).comp f₀₁ j ⟶ f₀₁}

/-- A cell `γ` exists when the product of the elements is trivial. -/
def leftCell (h : element ι * element χ = 1) : LeftCell ι χ :=
  eqToIso (hom_ext (by simp [h]))

/-- Cells `γ` between the same 2-morphisms are equal. -/
theorem leftCell_heq (h : χ = χ') (γ : LeftCell ι χ) (γ' : LeftCell ι χ') : γ ≍ γ' := by
  subst h
  exact heq_of_eq (Iso.ext (hom₂_eq _ _))

/-- A cell `δ` exists when the product of the elements is trivial. -/
def rightCell (h : element κ * element ξ = 1) : RightCell κ ξ :=
  eqToIso (hom_ext (by simp [h]))

/-- Cells `δ` between the same 2-morphisms are equal. -/
theorem rightCell_heq (h : ξ = ξ') (δ : RightCell κ ξ) (δ' : RightCell κ ξ') : δ ≍ δ' := by
  subst h
  exact heq_of_eq (Iso.ext (hom₂_eq _ _))

end Constraints

section Transformations

variable {X : Type u} [Bicategory.{w, v} X] {F G F' G' : X ⥤ᵖ (cells A).Hom a b}

/-- Transformations with the same elements are equal. -/
theorem heq_of_element (hF : F = F') (hG : G = G') {η : Pseudofunctor.StrongTrans F G}
    {θ : Pseudofunctor.StrongTrans F' G'} (h : ∀ x, element (η.app x) = element (θ.app x)) :
    η ≍ θ := by
  subst hF hG
  rcases η with ⟨η₀, η₁⟩
  rcases θ with ⟨θ₀, θ₁⟩
  obtain rfl : η₀ = θ₀ := funext fun x => hom_ext (h x)
  obtain rfl : @η₁ = @θ₁ := by
    funext
    exact Iso.ext (hom₂_eq _ _)
  rfl

/-- The transformation with given elements. -/
def transformation (u : X → A)
    (h : ∀ {x y : X} (f : x ⟶ y), element (F.map f) * u y = u x * element (G.map f)) :
    F.StrongTrans G where
  app x := cell _ _ (u x)
  naturality f := eqToIso (hom_ext (h f))
  naturality_naturality _ := hom₂_eq _ _
  naturality_id _ := hom₂_eq _ _
  naturality_comp _ _ := hom₂_eq _ _

/-- The equivalence with given elements. -/
def equivalence (u : X → A)
    (h : ∀ {x y : X} (f : x ⟶ y), element (F.map f) * u y = u x * element (G.map f)) :
    Bicategory.Equivalence F G where
  hom := transformation u h
  inv := transformation (fun x => (u x)⁻¹) fun {x y} f => by
    rw [← mul_left_inj (u y), inv_mul_cancel_right, mul_assoc, h, inv_mul_cancel_left]
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun x => eqToIso (hom_ext (mul_inv_cancel (u x)).symm)) fun _ => hom₂_eq _ _
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun x => eqToIso (hom_ext (inv_mul_cancel (u x)))) fun _ => hom₂_eq _ _
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun _ => hom₂_eq _ _)

/-- Adjoint equivalences with the same elements are equal. -/
theorem equivalence_heq (hF : F = F') (hG : G = G') {e : Bicategory.Equivalence F G}
    {e' : Bicategory.Equivalence F' G'} (h : ∀ x, element (e.hom.app x) = element (e'.hom.app x))
    (h' : ∀ x, element (e.inv.app x) = element (e'.inv.app x)) : e ≍ e' := by
  subst hF hG
  obtain ⟨f, g, _, _, _⟩ := e
  obtain ⟨f', g', _, _, _⟩ := e'
  obtain rfl : f = f' := eq_of_heq (heq_of_element rfl rfl h)
  obtain rfl : g = g' := eq_of_heq (heq_of_element rfl rfl h')
  exact Trifunctor.equivalence_heq rfl rfl .rfl .rfl (fun _ => heq_of_eq (hom₂_eq _ _))
    fun _ => heq_of_eq (hom₂_eq _ _)

end Transformations

end Cells

/-! ### The elements of a string -/

section Elements

variable {G : Type} [Monoid G] {hV : IsNFoldSegal (nerveThree (SingleObj Gᵐᵒᵖ))}
  {s : LabelledSimplex (nerveThree (SingleObj Gᵐᵒᵖ)).Obj}
  (τ : (homotopyTricategory hV).obj (op s)) {i j k : Fin (s.len + 1)}

/-- The element of the monoid on the edge from `i` to `j` of a string. -/
def elementOn (ij : i ≤ j) : G := edge (chain τ) ij

/-- Elements multiply along a string. -/
theorem elementOn_mul (ij : i ≤ j) (jk : j ≤ k) :
    elementOn τ ij * elementOn τ jk = elementOn τ (ij.trans jk) :=
  edge_mul_edge _ ij jk

/-- A degenerate edge has the element `1`. -/
theorem elementOn_self (i : Fin (s.len + 1)) : elementOn τ (le_refl i) = 1 := edge_self _ i

/-- The elements of a restricted string. -/
theorem elementOn_restrict {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j : Fin (m + 1)}
    (ij : i ≤ j) :
    elementOn ((restrict (homotopyTricategory hV) s θ).obj τ) ij = elementOn τ (θ.monotone ij) :=
  congrArg (fun σ : ComposableArrows (SingleObj Gᵐᵒᵖ) m => edge σ ij)
    (chain_map (s := ⟨m, s.vert ∘ θ⟩) ⟨SimplexCategory.mkHom θ, fun _ => rfl⟩ τ)

variable {τ} in
/-- Strings with a morphism between them have the same elements. -/
theorem elementOn_eq_of_hom {τ' : (homotopyTricategory hV).obj (op s)} (g : τ ⟶ τ') (ij : i ≤ j) :
    elementOn τ ij = elementOn τ' ij :=
  congrArg (fun σ : ComposableArrows (SingleObj Gᵐᵒᵖ) s.len => edge σ ij) (chain_eq_of_hom g)

end Elements

/-! ### The trifunctor of a cocycle -/

section Trifunctor

variable {G : Type} [Monoid G] {A : Type} [CommGroup A] (c : G → G → A)

/-- The values of a cocycle on the elements of a restricted string. -/
theorem cell_restrict {a b : (cells A).Obj} (D E : (cells A).Hom a b)
    {hV : IsNFoldSegal (nerveThree (SingleObj Gᵐᵒᵖ))}
    {s : LabelledSimplex (nerveThree (SingleObj Gᵐᵒᵖ)).Obj}
    (τ : (homotopyTricategory hV).obj (op s)) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    cell D E (c (elementOn ((restrict (homotopyTricategory hV) s θ).obj τ) ij)
        (elementOn ((restrict (homotopyTricategory hV) s θ).obj τ) jk)) =
      cell D E (c (elementOn τ (θ.monotone ij)) (elementOn τ (θ.monotone jk))) :=
  congrArg (cell D E) (congrArg₂ c (elementOn_restrict τ θ ij) (elementOn_restrict τ θ jk))

variable (hc : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z))

include hc

/-- A 2-cocycle is constant on the pairs `(1, x)`. -/
theorem one_left (x : G) : c 1 x = c 1 1 := by
  have := hc 1 1 x
  rw [one_mul, one_mul] at this
  exact (mul_right_cancel this).symm

/-- A 2-cocycle is constant on the pairs `(x, 1)`. -/
theorem one_right (x : G) : c x 1 = c 1 1 := by
  have := hc x 1 1
  rw [mul_one, mul_one] at this
  exact mul_right_cancel this

/-- The trifunctor of a 2-cocycle `c`: the comparison of composites is `c`. -/
def trifunctor (hV : IsNFoldSegal (nerveThree (SingleObj Gᵐᵒᵖ))) :
    Trifunctor (homotopyTricategory hV) (cells A) where
  segal := isSegal_homotopyTricategory hV
  obj _ := (⟨⟨⟩⟩ : DegreeCategory (MonoidHom.id PUnit))
  hom _ _ _ _ := identity _ _
  hom_restrict _ _ _ _ _ _ := comp_identity _ _
  χ s _ _ _ ij jk := equivalence (fun τ => c (elementOn τ ij) (elementOn τ jk)) fun g => by
    rw [elementOn_eq_of_hom g, elementOn_eq_of_hom g]
    exact (congrArg (· * _) (mul_one (1 : A))).trans (mul_comm _ _)
  χ_restrict s _ θ _ _ _ ij jk :=
    have h τ := congrArg₂ c (elementOn_restrict τ θ ij) (elementOn_restrict τ θ jk)
    equivalence_heq
      ((comp_tensor _ _ _).trans (congrArg₂ tensor (comp_identity _ _) (comp_identity _ _)))
      (comp_identity _ _) h fun τ => congrArg (·⁻¹) (h τ)
  ι _ _ := equivalence (fun _ => (c 1 1)⁻¹) fun _ => mul_comm _ _
  ι_restrict _ _ _ _ :=
    equivalence_heq (comp_identity _ _) (comp_identity _ _) (fun _ => rfl) fun _ => rfl
  ω _ _ _ _ _ ij jk kl τ := assocCell (by
    change c _ _ * c _ _ = c _ _ * c _ _
    rw [← elementOn_mul τ ij jk, ← elementOn_mul τ jk kl, hc])
  ω_naturality _ _ _ _ _ _ _ _ _ _ _ := hom₂_eq _ _
  ω_restrict _ _ θ _ _ _ _ ij jk kl τ := assocCell_heq (cell_restrict c _ _ τ θ ij jk)
    (cell_restrict c _ _ τ θ _ kl) (cell_restrict c _ _ τ θ jk kl)
    (cell_restrict c _ _ τ θ ij _) _ _
  γ _ _ _ ij τ := leftCell (by
    change (c 1 1)⁻¹ * c _ _ = 1
    rw [elementOn_self, one_left c hc (elementOn τ ij), inv_mul_cancel])
  γ_naturality _ _ _ _ _ _ _ := hom₂_eq _ _
  γ_restrict _ _ θ _ _ ij τ := leftCell_heq (cell_restrict c _ _ τ θ _ ij) _ _
  δ _ _ _ ij τ := rightCell (by
    change (c 1 1)⁻¹ * c _ _ = 1
    rw [elementOn_self, one_right c hc (elementOn τ ij), inv_mul_cancel])
  δ_naturality _ _ _ _ _ _ _ := hom₂_eq _ _
  δ_restrict _ _ θ _ _ ij τ := rightCell_heq (cell_restrict c _ _ τ θ ij _) _ _
  hta1 _ _ _ _ _ _ _ _ _ _ _ := hom₂_eq _ _
  hta2 _ _ _ _ _ _ _ := hom₂_eq _ _

end Trifunctor

/-! ### The labels of the comparisons -/

section Labels

open HomotopyOneCategory HomotopyTwoCategory

variable {A : Type} [CommGroup A]

/-- Equalities of 1-morphisms do not change labels. -/
theorem label_eqToIso {X Y : HomotopyTwoCategory (LabelledCells.dicategory PUnit.{1} A)}
    {f f' g g' : X ⟶ Y} (h : f = f') (e : f' ≅ g') (h' : g' = g) :
    label (eqToIso h ≪≫ e ≪≫ eqToIso h').hom = label e.hom := by
  subst h h'
  exact congrArg label ((Category.id_comp _).trans (Category.comp_id _))

/-- If the values of all 2-morphisms have trivial labels, a comparison of composites has the label
of the value of a string. -/
theorem label_composeIso {O : Type w} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}}
    (hP : IsSegalDiagram P) {obj : O → HomotopyTwoCategory (LabelledCells.dicategory PUnit.{1} A)}
    (edge : ∀ a b, level P (pair a b) ⥤ (obj a ⟶ obj b))
    (glue : ∀ {a b c : O} (T : level P (triple a b c)),
      (edge a b).obj ((pr P (edge₀₁ a b c)).obj T) ≫ (edge b c).obj ((pr P (edge₁₂ a b c)).obj T) ≅
        (edge a c).obj ((pr P (edge₀₂ a b c)).obj T))
    (h : ∀ {a b} {x y : level P (pair a b)} (η : x ⟶ y), label ((edge a b).map η) = 1)
    {a b c : O} (x : level P (pair a b)) (y : level P (pair b c)) :
    label (composeIso hP edge glue x y).hom = label (glue (chosenSimplex hP x y)).hom :=
  (label_comp _ _).trans ((congrArg₂ (· * ·) ((label_whiskerRight _ _).trans (h _))
    ((label_comp _ _).trans (congrArg (· * _) ((label_whiskerLeft _ _).trans (h _))))).trans
      ((one_mul _).trans (one_mul _)))

variable {G : Type} [Monoid G] {hV : IsNFoldSegal (nerveThree (SingleObj Gᵐᵒᵖ))}

/-- The element of the monoid that a 1-morphism is. -/
def elementOf {a b : HomotopyBicategory (nerveThree (SingleObj Gᵐᵒᵖ)) hV} (f : a ⟶ b) : G :=
  elementOn ((Simplices.classes hV (pair a.obj b.obj)).obj f).as (Fin.zero_le (1 : Fin 2))

/-- 1-morphisms with a 2-morphism between them have the same element. -/
theorem elementOf_eq_of_hom {a b : HomotopyBicategory (nerveThree (SingleObj Gᵐᵒᵖ)) hV}
    {f g : a ⟶ b} (η : f ⟶ g) : elementOf f = elementOf g := by
  obtain ⟨x, -⟩ := Quotient.exists_rep ((Simplices.classes hV (pair a.obj b.obj)).map η)
  exact elementOn_eq_of_hom x _

section Strings

variable {a b c : (nerveThree (SingleObj Gᵐᵒᵖ)).Obj}
  (τ : level (simplexDiagram (n := 1) hV).toFunctor (triple a b c))

/-- The element of the first 1-morphism of a string. -/
theorem elementOn_first :
    elementOn ((Simplices.classes hV (triple a b c)).obj τ).as (Fin.zero_le (1 : Fin 3)) =
      elementOf (a := ⟨a⟩) (b := ⟨b⟩) ((pr _ (edge₀₁ a b c)).obj τ) :=
  (congrArg (fun σ : ComposableArrows (SingleObj Gᵐᵒᵖ) 1 => edge σ (Fin.zero_le (1 : Fin 2)))
    (chain_map (edge₀₁ a b c) ((Simplices.classes hV (triple a b c)).obj τ).as)).symm

/-- The element of the second 1-morphism of a string. -/
theorem elementOn_second :
    elementOn ((Simplices.classes hV (triple a b c)).obj τ).as (show (1 : Fin 3) ≤ 2 by decide) =
      elementOf (a := ⟨b⟩) (b := ⟨c⟩) ((pr _ (edge₁₂ a b c)).obj τ) :=
  (congrArg (fun σ : ComposableArrows (SingleObj Gᵐᵒᵖ) 1 => edge σ (Fin.zero_le (1 : Fin 2)))
    (chain_map (edge₁₂ a b c) ((Simplices.classes hV (triple a b c)).obj τ).as)).symm

end Strings

variable (c : G → G → A) (hc : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z))

/-- The values of the classes of 2-morphisms have the label `1`. -/
theorem label_map {a b : (nerveThree (SingleObj Gᵐᵒᵖ)).Obj}
    {x y : HomotopyOneCategory ((homotopyTricategory hV).obj (op (pair a b)))} (ζ : x ⟶ y) :
    label (N := PUnit) (A := A) (X := ⟨(trifunctor c hc hV).obj a⟩)
      (Y := ⟨(trifunctor c hc hV).obj b⟩)
      (f := (map ((trifunctor c hc hV).hom (pair a b) (Fin.zero_le (1 : Fin 2)))).obj x)
      (g := (map ((trifunctor c hc hV).hom (pair a b) (Fin.zero_le (1 : Fin 2)))).obj y)
        ((map ((trifunctor c hc hV).hom (pair a b) (Fin.zero_le (1 : Fin 2)))).map ζ) = 1 :=
  Quotient.inductionOn ζ fun _ => rfl

/-- The values of the 2-morphisms of the nerve have the label `1`. -/
theorem label_arrows {a b : (nerveThree (SingleObj Gᵐᵒᵖ)).Obj}
    {x y : level (simplexDiagram (n := 1) hV).toFunctor (pair a b)} (η : x ⟶ y) :
    label (((trifunctor c hc hV).arrows a b).map η) = 1 :=
  label_map c hc ((Simplices.classes hV (pair a b)).map η)

/-- At a string, the comparison of composites has the value of the cocycle as label. -/
theorem label_composite {a b d : (nerveThree (SingleObj Gᵐᵒᵖ)).Obj}
    (τ : level (simplexDiagram (n := 1) hV).toFunctor (triple a b d)) :
    label ((trifunctor c hc hV).composite τ).hom =
      c (elementOf (a := ⟨a⟩) (b := ⟨b⟩) ((pr _ (edge₀₁ a b d)).obj τ))
        (elementOf (a := ⟨b⟩) (b := ⟨d⟩) ((pr _ (edge₁₂ a b d)).obj τ)) :=
  (label_eqToIso _ _ _).trans (congrArg₂ c (elementOn_first τ) (elementOn_second τ))

/-- The comparison of the composite of `f` and `g` has the label `c f g`. -/
theorem label_compositeComparison {a b d : HomotopyBicategory (nerveThree (SingleObj Gᵐᵒᵖ)) hV}
    (f : a ⟶ b) (g : b ⟶ d) :
    label (composeIso (isSegalDiagram_simplexDiagram hV) (trifunctor c hc hV).arrows
      (trifunctor c hc hV).composite f g).hom = c (elementOf f) (elementOf g) := by
  let i := chosenPair (isSegalDiagram_simplexDiagram (n := 1) hV) f g
  exact (label_composeIso _ _ _ (label_arrows c hc) f g).trans ((label_composite c hc _).trans
    (congrArg₂ c (elementOf_eq_of_hom i.hom.1) (elementOf_eq_of_hom i.hom.2)))

/-- The comparison of identities has the inverse of `c 1 1` as label. -/
theorem label_identityComparison (a : (nerveThree (SingleObj Gᵐᵒᵖ)).Obj) :
    label ((trifunctor c hc hV).identityIso a).hom = (c 1 1)⁻¹ :=
  (congrArg label (Category.id_comp _).symm).trans (label_eqToIso rfl _ _)

end Labels

end StatementNotions.NerveCocycle
