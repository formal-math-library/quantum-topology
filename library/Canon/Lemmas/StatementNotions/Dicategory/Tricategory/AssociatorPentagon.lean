/-
The pentagon of the associator of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorLaws
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompositionCompanions

/-!
# The pentagon of the associator

The associators of four 1-morphisms of a dicategory object satisfy the pentagon equation, and so do
the associators of four 2-morphisms side by side, as isomorphisms of 2-cells.

## Main definitions

* `StatementNotions.HomBicategory.Square`: morphisms of 2-cells over isomorphisms of 1-cells.

## Main results

* `StatementNotions.HomBicategory.assocTight_pentagon`: the pentagon of 1-morphisms.
* `StatementNotions.HomBicategory.assocBeside_pentagon`: the pentagon of 2-morphisms.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

open CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d e : ZeroCell C}

/-! ### Squares -/

/-- The morphisms of 2-cells over two isomorphisms of 1-cells over identities. -/
def Square {D D' E E' : HomBicategory C a b} (φ : Tight D D') (ψ : Tight E E') (f : D ⟶ E)
    (f' : D' ⟶ E') : Type v :=
  {p : f.1 ⟶ f'.1 // IsOver φ.1.hom ψ.1.hom p}

namespace Square

section

variable {D E G H D' E' G' H' : HomBicategory C a b} {F F' : HomBicategory C b c}
  {B B' : HomBicategory C e a} {f g : D ⟶ E} {f' g' : D' ⟶ E'} {h : E ⟶ G} {h' : E' ⟶ G'}
  {k : G ⟶ H} {k' : G' ⟶ H'} {φ : Tight D D'} {ψ : Tight E E'} {χ : Tight G G'} {ω : Tight H H'}

/-- One square above another. -/
def stack (p : Square φ ψ f f') (q : Square ψ χ h h') : Square φ χ (f ≫ h) (f' ≫ h') :=
  ⟨HomBicategory.stack p.1 q.1 (p.2.composable q.2), p.2.stack q.2⟩

/-- A square followed by another. -/
def trans {D'' E'' : HomBicategory C a b} {f'' : D'' ⟶ E''} {φ' : Tight D' D''} {ψ' : Tight E' E''}
    (p : Square φ ψ f f') (q : Square φ' ψ' f' f'') : Square (φ.trans φ') (ψ.trans ψ') f f'' :=
  ⟨p.1 ≫ q.1, p.2.comp q.2⟩

/-- Composites of squares, one above the other. -/
theorem stack_comp_stack {D'' E'' G'' : HomBicategory C a b} {f'' : D'' ⟶ E''} {h'' : E'' ⟶ G''}
    {φ' : Tight D' D''} {ψ' : Tight E' E''} {χ' : Tight G' G''} (p : Square φ ψ f f')
    (q : Square ψ χ h h') (p' : Square φ' ψ' f' f'') (q' : Square ψ' χ' h' h'') :
    (p.stack q).1 ≫ (p'.stack q').1 = ((p.trans p').stack (q.trans q')).1 :=
  HomBicategory.stack_comp_stack (p.2.composable q.2) (p'.2.composable q'.2)

/-- Equal squares, one above the other. -/
theorem stack_congr {φ' : Tight D D'} {ψ' : Tight E E'} {χ' : Tight G G'} {p : Square φ ψ f f'}
    {q : Square ψ χ h h'} {p' : Square φ' ψ' f f'} {q' : Square ψ' χ' h h'} (hp : p.1 = p'.1)
    (hq : q.1 = q'.1) : (p.stack q).1 = (p'.stack q').1 := by
  obtain ⟨p, w⟩ := p
  obtain ⟨q, v⟩ := q
  subst hp hq
  rfl

/-- Pentagons of squares, one above the other. -/
theorem stack_pentagon {X₀ X₁ X₂ X₃ X₄ Y₀ Y₁ Y₂ Y₃ Y₄ Z₀ Z₁ Z₂ Z₃ Z₄ : HomBicategory C a b}
    {x₀ : X₀ ⟶ Y₀} {x₁ : X₁ ⟶ Y₁} {x₂ : X₂ ⟶ Y₂} {x₃ : X₃ ⟶ Y₃} {x₄ : X₄ ⟶ Y₄} {y₀ : Y₀ ⟶ Z₀}
    {y₁ : Y₁ ⟶ Z₁} {y₂ : Y₂ ⟶ Z₂} {y₃ : Y₃ ⟶ Z₃} {y₄ : Y₄ ⟶ Z₄} {φ₀ : Tight X₀ X₁}
    {φ₁ : Tight X₁ X₂} {φ₂ : Tight X₂ X₃} {φ₃ : Tight X₀ X₄} {φ₄ : Tight X₄ X₃} {ψ₀ : Tight Y₀ Y₁}
    {ψ₁ : Tight Y₁ Y₂} {ψ₂ : Tight Y₂ Y₃} {ψ₃ : Tight Y₀ Y₄} {ψ₄ : Tight Y₄ Y₃} {χ₀ : Tight Z₀ Z₁}
    {χ₁ : Tight Z₁ Z₂} {χ₂ : Tight Z₂ Z₃} {χ₃ : Tight Z₀ Z₄} {χ₄ : Tight Z₄ Z₃}
    {p₀ : Square φ₀ ψ₀ x₀ x₁}
    {p₁ : Square φ₁ ψ₁ x₁ x₂} {p₂ : Square φ₂ ψ₂ x₂ x₃} {p₃ : Square φ₃ ψ₃ x₀ x₄}
    {p₄ : Square φ₄ ψ₄ x₄ x₃} {q₀ : Square ψ₀ χ₀ y₀ y₁} {q₁ : Square ψ₁ χ₁ y₁ y₂}
    {q₂ : Square ψ₂ χ₂ y₂ y₃} {q₃ : Square ψ₃ χ₃ y₀ y₄} {q₄ : Square ψ₄ χ₄ y₄ y₃}
    (hp : p₀.1 ≫ p₁.1 ≫ p₂.1 = p₃.1 ≫ p₄.1) (hq : q₀.1 ≫ q₁.1 ≫ q₂.1 = q₃.1 ≫ q₄.1) :
    (p₀.stack q₀).1 ≫ (p₁.stack q₁).1 ≫ (p₂.stack q₂).1 = (p₃.stack q₃).1 ≫ (p₄.stack q₄).1 := by
  rw [stack_comp_stack, stack_comp_stack, stack_comp_stack]
  exact stack_congr hp hq

/-- A square with an isomorphism of 1-cells on its right. -/
def sideR (p : Square φ ψ f f') (θ : Tight F F') :
    Square (φ.hcomp θ) (ψ.hcomp θ) (whiskerR f F) (whiskerR f' F') :=
  ⟨HomBicategory.sideR p.1 θ.1.hom (p.2.right θ), p.2.sideR θ⟩

/-- A square with an isomorphism of 1-cells on its left. -/
def sideL (θ : Tight B B') (p : Square φ ψ f f') :
    Square (θ.hcomp φ) (θ.hcomp ψ) (whiskerL B f) (whiskerL B' f') :=
  ⟨HomBicategory.sideL θ.1.hom p.1 (p.2.left θ), p.2.sideL θ⟩

/-- Two squares side by side. -/
def beside (p : Square φ ψ f f') {F₁ F₁' : HomBicategory C b c} {x : F ⟶ F₁} {x' : F' ⟶ F₁'}
    {θ : Tight F F'} {θ' : Tight F₁ F₁'} (q : Square θ θ' x x') : Square (φ.hcomp θ) (ψ.hcomp θ')
      (HomBicategory.beside f x) (HomBicategory.beside f' x') :=
  (p.sideR θ).stack ⟨HomBicategory.sideL ψ.1.hom q.1 (q.2.left ψ), q.2.sideL ψ⟩

/-- The associators correspond. -/
theorem associator (p : Square φ ψ f f') (q : Square ψ χ h h') (r : Square χ ω k k') :
    Corresponds ((p.stack q).stack r).1 (p.stack (q.stack r)).1 (α_ f h k).hom (α_ f' h' k').hom :=
  corresponds_associator p.1 q.1 r.1 (p.2.composable q.2) (q.2.composable r.2)
    ((p.stack q).2.composable r.2) (p.2.composable (q.stack r).2)

/-- Corresponding 3-morphisms below a square. -/
theorem whiskerLeft (p : Square φ ψ f f') {h₁ : E ⟶ G} {h₁' : E' ⟶ G'} {q : Square ψ χ h h'}
    {r : Square ψ χ h₁ h₁'} {x : h ⟶ h₁} {y : h' ⟶ h₁'} (w : Corresponds q.1 r.1 x y) :
    Corresponds (p.stack q).1 (p.stack r).1 (f ◁ x) (f' ◁ y) :=
  Corresponds.whiskerLeft w (p.2.composable q.2) (p.2.composable r.2)

/-- Corresponding 3-morphisms above a square. -/
theorem whiskerRight {p : Square φ ψ f f'} {q : Square φ ψ g g'} {x : f ⟶ g} {y : f' ⟶ g'}
    (w : Corresponds p.1 q.1 x y) (r : Square ψ χ h h') :
    Corresponds (p.stack r).1 (q.stack r).1 (x ▷ h) (y ▷ h') :=
  Corresponds.whiskerRight w (p.2.composable r.2) (q.2.composable r.2)

/-- Corresponding 3-morphisms with an isomorphism of 1-cells on the right. -/
theorem whiskerRMap {p : Square φ ψ f f'} {q : Square φ ψ g g'} {x : f ⟶ g} {y : f' ⟶ g'}
    (w : Corresponds p.1 q.1 x y) (θ : Tight F F') : Corresponds (p.sideR θ).1 (q.sideR θ).1
      (HomBicategory.whiskerRMap x F) (HomBicategory.whiskerRMap y F') :=
  Corresponds.whiskerRMap w (p.2.right θ) (q.2.right θ)

/-- Corresponding 3-morphisms with an isomorphism of 1-cells on the left. -/
theorem whiskerLMap {p : Square φ ψ f f'} {q : Square φ ψ g g'} {x : f ⟶ g} {y : f' ⟶ g'}
    (θ : Tight B B') (w : Corresponds p.1 q.1 x y) : Corresponds (p.sideL θ).1 (q.sideL θ).1
      (HomBicategory.whiskerLMap B x) (HomBicategory.whiskerLMap B' y) :=
  Corresponds.whiskerLMap w (p.2.left θ) (q.2.left θ)

/-- The distributions over a 1-morphism on the right correspond. -/
theorem dewhiskerR (p : Square φ ψ f f') (q : Square ψ χ h h') (θ : Tight F F') :
    Corresponds ((p.stack q).sideR θ).1 ((p.sideR θ).stack (q.sideR θ)).1
      (HomBicategory.dewhiskerR f h F).hom (HomBicategory.dewhiskerR f' h' F').hom :=
  (sideR_dewhiskerR (p.2.composable q.2) ((p.stack q).2.right θ) (p.2.right θ) (q.2.right θ)
    ((p.sideR θ).2.composable (q.sideR θ).2)).symm

/-- The distributions over a 1-morphism on the left correspond. -/
theorem dewhiskerL (θ : Tight B B') (p : Square φ ψ f f') (q : Square ψ χ h h') :
    Corresponds ((p.stack q).sideL θ).1 ((p.sideL θ).stack (q.sideL θ)).1
      (HomBicategory.dewhiskerL B f h).hom (HomBicategory.dewhiskerL B' f' h').hom :=
  (sideL_dewhiskerL (p.2.composable q.2) ((p.stack q).2.left θ) (p.2.left θ) (q.2.left θ)
    ((p.sideL θ).2.composable (q.sideL θ).2)).symm

end

end Square

/-! ### One 2-morphism -/

section

variable {A A' : HomBicategory C a b} {B B' : HomBicategory C b c} {D D' : HomBicategory C c d}
  {E E' : HomBicategory C d e}

/-- The pentagon of the associators of 1-morphisms. -/
theorem assocTight_pentagon (A : HomBicategory C a b) (B : HomBicategory C b c)
    (D : HomBicategory C c d) (E : HomBicategory C d e) :
    ((assocTight A B D).hcomp (Tight.refl E)).trans ((assocTight A (hcomp B D) E).trans
        ((Tight.refl A).hcomp (assocTight B D E))) =
      (assocTight (hcomp A B) D E).trans (assocTight A B (hcomp D E)) := by
  have := C.pentagon.hassoc_pentagon A.1 B.1 D.1 E.1 (composable A B) (composable B D)
    (composable D E)
  refine Subtype.ext (Iso.ext (eq_of_isEqUpTo (.symm (.trans ?_ ((isEqUpTo_of_agree this).trans
    ?_)))))
  · exact isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _)
  · exact (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _))).symm

/-- The identity of a 2-morphism as a square. -/
def Square.refl (f : A ⟶ A') : Square (Tight.refl A) (Tight.refl A') f f :=
  ⟨𝟙 f.1, isOver_refl_id f⟩

/-- The square of a 2-morphism with two 1-morphisms on its right. -/
def assocR (f : A ⟶ A') (B : HomBicategory C b c) (D : HomBicategory C c d) :
    Square (assocTight A B D) (assocTight A' B D) (whiskerR (whiskerR f B) D)
      (whiskerR f (hcomp B D)) :=
  ⟨(whiskerAssocR f B D).hom, isOver_whiskerAssocR f B D⟩

/-- The square of a 2-morphism between two 1-morphisms. -/
def assocM (A : HomBicategory C a b) (g : B ⟶ B') (D : HomBicategory C c d) :
    Square (assocTight A B D) (assocTight A B' D) (whiskerR (whiskerL A g) D)
      (whiskerL A (whiskerR g D)) :=
  ⟨(whiskerAssocM A g D).hom, isOver_whiskerAssocM A g D⟩

/-- The square of a 2-morphism with two 1-morphisms on its left. -/
def assocL (A : HomBicategory C a b) (B : HomBicategory C b c) (h : D ⟶ D') :
    Square (assocTight A B D) (assocTight A B D') (whiskerL (hcomp A B) h)
      (whiskerL A (whiskerL B h)) :=
  ⟨(whiskerAssocL A B h).hom, isOver_whiskerAssocL A B h⟩

/-- The pentagon of a 2-morphism and three 1-morphisms on its right. -/
theorem assocR_pentagon (f : A ⟶ A') (B : HomBicategory C b c) (D : HomBicategory C c d)
    (E : HomBicategory C d e) :
    ((assocR f B D).sideR (Tight.refl E)).1 ≫ (assocR f (hcomp B D) E).1 ≫
        ((Square.refl f).sideR (assocTight B D E)).1 =
      (assocR (whiskerR f B) D E).1 ≫ (assocR f B (hcomp D E)).1 := by
  have := C.pentagon.whiskerAssocR_pentagon f.1 B.1 D.1 E.1 (composableR f B) (composable B D)
    (composable D E)
  refine eq_of_isEqUpTo (.symm (.trans ?_ ((isEqUpTo_of_agree this).trans ?_)))
  · exact isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _)
  · exact (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _))).symm

/-- The pentagon of a 2-morphism with one 1-morphism on its left and two on its right. -/
theorem assocM_pentagon (A : HomBicategory C a b) (g : B ⟶ B') (D : HomBicategory C c d)
    (E : HomBicategory C d e) :
    ((assocM A g D).sideR (Tight.refl E)).1 ≫ (assocM A (whiskerR g D) E).1 ≫
        ((assocR g D E).sideL (Tight.refl A)).1 =
      (assocR (whiskerL A g) D E).1 ≫ (assocM A g (hcomp D E)).1 := by
  have := C.pentagon.whiskerAssocM_right A.1 g.1 D.1 E.1 (composableL A g) (composableR g D)
    (composable D E)
  refine eq_of_isEqUpTo (.symm (.trans ?_ ((isEqUpTo_of_agree this).trans ?_)))
  · exact isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _)
  · exact (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _))).symm

/-- The pentagon of a 2-morphism with two 1-morphisms on its left and one on its right. -/
theorem assocLM_pentagon (A : HomBicategory C a b) (B : HomBicategory C b c) (h : D ⟶ D')
    (E : HomBicategory C d e) :
    ((assocL A B h).sideR (Tight.refl E)).1 ≫ (assocM A (whiskerL B h) E).1 ≫
        ((assocM B h E).sideL (Tight.refl A)).1 =
      (assocM (hcomp A B) h E).1 ≫ (assocL A B (whiskerR h E)).1 := by
  have := C.pentagon.whiskerAssocM_left A.1 B.1 h.1 E.1 (composable A B) (composableL B h)
    (composableR h E)
  refine eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))
  · exact isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _))
  · exact (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _)).symm

/-- The pentagon of a 2-morphism and three 1-morphisms on its left. -/
theorem assocL_pentagon (A : HomBicategory C a b) (B : HomBicategory C b c)
    (D : HomBicategory C c d) (k : E ⟶ E') :
    ((Square.refl k).sideL (assocTight A B D)).1 ≫ (assocL A (hcomp B D) k).1 ≫
        ((assocL B D k).sideL (Tight.refl A)).1 =
      (assocL (hcomp A B) D k).1 ≫ (assocL A B (whiskerL D k)).1 := by
  have := C.pentagon.whiskerAssocL_pentagon A.1 B.1 D.1 k.1 (composable A B) (composable B D)
    (composableL D k)
  refine eq_of_isEqUpTo (.symm (.trans ?_ ((isEqUpTo_of_agree this).trans ?_)))
  · exact isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _)
  · exact (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _))).symm

end

/-! ### Three 2-morphisms -/

section

variable {A A' : HomBicategory C a b} {B B' : HomBicategory C b c} {D D' : HomBicategory C c d}

/-- Three 2-morphisms side by side, the first two first, as a composite of three. -/
def besideLeftIso (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') : beside (beside f g) h ≅
    whiskerR (whiskerR f B) D ≫ whiskerR (whiskerL A' g) D ≫ whiskerL (hcomp A' B') h :=
  whiskerRightIso (dewhiskerR (whiskerR f B) (whiskerL A' g) D) _ ≪≫ α_ _ _ _

/-- Three 2-morphisms side by side, the last two first, as a composite of three. -/
def besideRightIso (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') : beside f (beside g h) ≅
    whiskerR f (hcomp B D) ≫ whiskerL A' (whiskerR g D) ≫ whiskerL A' (whiskerL B' h) :=
  whiskerLeftIso _ (dewhiskerL A' (whiskerR g D) (whiskerL B' h))

/-- The square of three 2-morphisms side by side. -/
def assocBeside (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') : Square (assocTight A B D)
    (assocTight A' B' D') (beside (beside f g) h) (beside f (beside g h)) :=
  ⟨(assocCell f g h).hom, isOver_assocCell f g h⟩

/-- It corresponds to the squares of the three 2-morphisms, one above the other. -/
theorem corresponds_assocBeside (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') :
    Corresponds (assocBeside f g h).1
      ((assocR f B D).stack ((assocM A' g D).stack (assocL A' B' h))).1 (besideLeftIso f g h).hom
        (besideRightIso f g h).hom := by
  have hp := isOver_assocPair f g D
  have k := ((corresponds_assocPair f g D).whiskerRight (hp.composable (assocL A' B' h).2)
    (((assocR f B D).stack (assocM A' g D)).2.composable (assocL A' B' h).2)).comp
      (Square.associator (assocR f B D) (assocM A' g D) (assocL A' B' h))
  have e : 𝟙 (beside f (whiskerR g D)) ▷ whiskerL A' (whiskerL B' h) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom := by rw [id_whiskerRight, Category.id_comp]
  exact Eq.trans (k.congr' rfl e) (assocCell_comp_stack f g h ((isOver_id _).composable
    (isOver_val (dewhiskerL A' (whiskerR g D) (whiskerL B' h)).hom))).symm

end

/-! ### Composites of three -/

section

variable {X₀ X₁ X₂ X₃ X₄ Y₀ Y₁ Y₂ Y₃ Y₄ : HomBicategory C a b} {Z Z' : HomBicategory C b c}
  {V V' : HomBicategory C e a}

/-- A composite of three with a 1-morphism on its right. -/
def distribR (x : X₀ ⟶ X₁) (y : X₁ ⟶ X₂) (z : X₂ ⟶ X₃) (Z : HomBicategory C b c) :
    whiskerR (x ≫ y ≫ z) Z ⟶ whiskerR x Z ≫ whiskerR y Z ≫ whiskerR z Z :=
  (dewhiskerR x (y ≫ z) Z).hom ≫ _ ◁ (dewhiskerR y z Z).hom

/-- A composite of three with a 1-morphism on its left. -/
def distribL (V : HomBicategory C e a) (x : X₀ ⟶ X₁) (y : X₁ ⟶ X₂) (z : X₂ ⟶ X₃) :
    whiskerL V (x ≫ y ≫ z) ⟶ whiskerL V x ≫ whiskerL V y ≫ whiskerL V z :=
  (dewhiskerL V x (y ≫ z)).hom ≫ _ ◁ (dewhiskerL V y z).hom

/-- A composite of three above a 2-morphism. -/
def regroup (x : X₀ ⟶ X₁) (y : X₁ ⟶ X₂) (z : X₂ ⟶ X₃) (w : X₃ ⟶ X₄) :
    (x ≫ y ≫ z) ≫ w ⟶ x ≫ y ≫ z ≫ w :=
  (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom

variable {x : X₀ ⟶ X₁} {y : X₁ ⟶ X₂} {z : X₂ ⟶ X₃} {w : X₃ ⟶ X₄} {x' : Y₀ ⟶ Y₁} {y' : Y₁ ⟶ Y₂}
  {z' : Y₂ ⟶ Y₃} {w' : Y₃ ⟶ Y₄} {φ₀ : Tight X₀ Y₀} {φ₁ : Tight X₁ Y₁} {φ₂ : Tight X₂ Y₂}
  {φ₃ : Tight X₃ Y₃} {φ₄ : Tight X₄ Y₄} (p : Square φ₀ φ₁ x x') (q : Square φ₁ φ₂ y y')
  (r : Square φ₂ φ₃ z z') (s : Square φ₃ φ₄ w w')

/-- Distributions on the right correspond. -/
theorem corresponds_distribR (θ : Tight Z Z') : Corresponds ((p.stack (q.stack r)).sideR θ).1
    ((p.sideR θ).stack ((q.sideR θ).stack (r.sideR θ))).1 (distribR x y z Z)
      (distribR x' y' z' Z') :=
  (p.dewhiskerR (q.stack r) θ).comp ((p.sideR θ).whiskerLeft (q.dewhiskerR r θ))

/-- Distributions on the left correspond. -/
theorem corresponds_distribL (θ : Tight V V') : Corresponds ((p.stack (q.stack r)).sideL θ).1
    ((p.sideL θ).stack ((q.sideL θ).stack (r.sideL θ))).1 (distribL V x y z)
      (distribL V' x' y' z') :=
  (p.dewhiskerL θ (q.stack r)).comp ((p.sideL θ).whiskerLeft (q.dewhiskerL θ r))

/-- Groupings correspond. -/
theorem corresponds_regroup : Corresponds ((p.stack (q.stack r)).stack s).1
    (p.stack (q.stack (r.stack s))).1 (regroup x y z w) (regroup x' y' z' w') :=
  (p.associator (q.stack r) s).comp (p.whiskerLeft (q.associator r s))

end

/-! ### Four 2-morphisms -/

section

variable {A A' : HomBicategory C a b} {B B' : HomBicategory C b c} {D D' : HomBicategory C c d}
  {E E' : HomBicategory C d e} (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') (k : E ⟶ E')

/-- The associator of the first three. -/
theorem corresponds_assocBeside_beside : Corresponds
    ((assocBeside f g h).beside (Square.refl k)).1
    (((assocR f B D).sideR (Tight.refl E)).stack (((assocM A' g D).sideR (Tight.refl E)).stack
      (((assocL A' B' h).sideR (Tight.refl E)).stack
        ((Square.refl k).sideL (assocTight A' B' D'))))).1
    (whiskerRMap (besideLeftIso f g h).hom E ▷ _ ≫ distribR _ _ _ E ▷ _ ≫ regroup _ _ _ _)
    (whiskerRMap (besideRightIso f g h).hom E ▷ _ ≫ distribR _ _ _ E ▷ _ ≫ regroup _ _ _ _) :=
  (Square.whiskerRight (Square.whiskerRMap (corresponds_assocBeside f g h) (Tight.refl E)) _).comp
    ((Square.whiskerRight (corresponds_distribR (assocR f B D) (assocM A' g D) (assocL A' B' h)
      (Tight.refl E)) _).comp (corresponds_regroup _ _ _ _))

/-- The associator with two 2-morphisms in the middle. -/
theorem corresponds_assocBeside_middle : Corresponds (assocBeside f (beside g h) k).1
    ((assocR f (hcomp B D) E).stack ((assocM A' (whiskerR g D) E).stack
      ((assocM A' (whiskerL B' h) E).stack (assocL A' (hcomp B' D') k)))).1
    ((besideLeftIso f (beside g h) k).hom ≫
      _ ◁ ((whiskerRMap (dewhiskerL A' (whiskerR g D) (whiskerL B' h)).hom E ≫
        (dewhiskerR _ _ E).hom) ▷ _ ≫ (α_ _ _ _).hom))
    ((besideRightIso f (beside g h) k).hom ≫
      _ ◁ ((whiskerLMap A' (dewhiskerR (whiskerR g D) (whiskerL B' h) E).hom ≫
        (dewhiskerL A' _ _).hom) ▷ _ ≫ (α_ _ _ _).hom)) :=
  (corresponds_assocBeside f (beside g h) k).comp ((assocR f (hcomp B D) E).whiskerLeft
    ((Square.whiskerRight (p := assocM A' (beside g h) E)
      (q := (assocM A' (whiskerR g D) E).stack (assocM A' (whiskerL B' h) E))
        (corresponds_whiskerAssocM_comp A' (whiskerR g D) (whiskerL B' h) E
          ((assocM A' (whiskerR g D) E).2.composable (assocM A' (whiskerL B' h) E).2)) _).comp
          (Square.associator _ _ _)))

/-- The associator of the last three. -/
theorem corresponds_beside_assocBeside : Corresponds
    ((Square.refl f).beside (assocBeside g h k)).1
    (((Square.refl f).sideR (assocTight B D E)).stack (((assocR g D E).sideL (Tight.refl A')).stack
      (((assocM B' h E).sideL (Tight.refl A')).stack
        ((assocL B' D' k).sideL (Tight.refl A'))))).1
    (_ ◁ (whiskerLMap A' (besideLeftIso g h k).hom ≫ distribL A' _ _ _))
    (_ ◁ (whiskerLMap A' (besideRightIso g h k).hom ≫ distribL A' _ _ _)) :=
  ((Square.refl f).sideR (assocTight B D E)).whiskerLeft
    ((Square.whiskerLMap (Tight.refl A') (corresponds_assocBeside g h k)).comp
      (corresponds_distribL (assocR g D E) (assocM B' h E) (assocL B' D' k) (Tight.refl A')))

/-- The associator with two 2-morphisms on the left. -/
theorem corresponds_assocBeside_left : Corresponds (assocBeside (beside f g) h k).1
    ((assocR (whiskerR f B) D E).stack ((assocR (whiskerL A' g) D E).stack
      ((assocM (hcomp A' B') h E).stack (assocL (hcomp A' B') D' k)))).1
    ((besideLeftIso (beside f g) h k).hom ≫
      (whiskerRMap (dewhiskerR (whiskerR f B) (whiskerL A' g) D).hom E ≫
        (dewhiskerR _ _ E).hom) ▷ _ ≫ (α_ _ _ _).hom)
    ((besideRightIso (beside f g) h k).hom ≫
      (dewhiskerR (whiskerR f B) (whiskerL A' g) (hcomp D E)).hom ▷ _ ≫ (α_ _ _ _).hom) :=
  (corresponds_assocBeside (beside f g) h k).comp
    ((Square.whiskerRight (p := assocR (beside f g) D E)
      (q := (assocR (whiskerR f B) D E).stack (assocR (whiskerL A' g) D E))
        (corresponds_whiskerAssocR_comp (whiskerR f B) (whiskerL A' g) D E
          ((assocR (whiskerR f B) D E).2.composable (assocR (whiskerL A' g) D E).2)) _).comp
          (Square.associator _ _ _))

/-- The associator with two 2-morphisms on the right. -/
theorem corresponds_assocBeside_right : Corresponds (assocBeside f g (beside h k)).1
    ((assocR f B (hcomp D E)).stack ((assocM A' g (hcomp D E)).stack
      ((assocL A' B' (whiskerR h E)).stack (assocL A' B' (whiskerL D' k))))).1
    ((besideLeftIso f g (beside h k)).hom ≫
      _ ◁ _ ◁ (dewhiskerL (hcomp A' B') (whiskerR h E) (whiskerL D' k)).hom)
    ((besideRightIso f g (beside h k)).hom ≫
      _ ◁ _ ◁ (whiskerLMap A' (dewhiskerL B' (whiskerR h E) (whiskerL D' k)).hom ≫
        (dewhiskerL A' _ _).hom)) :=
  (corresponds_assocBeside f g (beside h k)).comp ((assocR f B (hcomp D E)).whiskerLeft
    ((assocM A' g (hcomp D E)).whiskerLeft (q := assocL A' B' (beside h k))
      (r := (assocL A' B' (whiskerR h E)).stack (assocL A' B' (whiskerL D' k)))
        (corresponds_whiskerAssocL_comp A' B' (whiskerR h E) (whiskerL D' k)
          ((assocL A' B' (whiskerR h E)).2.composable (assocL A' B' (whiskerL D' k)).2))))

/-- The two ways to distribute, from the first three. -/
theorem distribute_left :
    whiskerRMap (besideLeftIso f g h).hom E ▷ whiskerL (hcomp (hcomp A' B') D') k ≫
        distribR _ _ _ E ▷ _ ≫ regroup _ _ _ _ =
      (besideLeftIso (beside f g) h k).hom ≫
        (whiskerRMap (dewhiskerR (whiskerR f B) (whiskerL A' g) D).hom E ≫
          (dewhiskerR _ _ E).hom) ▷ _ ≫ (α_ _ _ _).hom := by
  have e₁ := whiskerRMap_whiskerRight (dewhiskerR (whiskerR f B) (whiskerL A' g) D).hom
    (whiskerL (hcomp A' B') h) E
  have e₂ := dewhiskerR_assoc (whiskerR (whiskerR f B) D) (whiskerR (whiskerL A' g) D)
    (whiskerL (hcomp A' B') h) E
  have e := (whiskerRMap ((dewhiskerR (whiskerR f B) (whiskerL A' g) D).hom ▷
    whiskerL (hcomp A' B') h) E ≫= e₂).trans ((reassoc_of% e₁) _)
  rw [← comp_whiskerRight_assoc]
  simp only [besideLeftIso, Iso.trans_hom, whiskerRightIso_hom, whiskerRMap_comp, Category.assoc,
    distribR, e, regroup]
  bicategory

/-- The two ways to distribute, with two 2-morphisms in the middle. -/
theorem distribute_middle :
    whiskerRMap (besideRightIso f g h).hom E ▷ whiskerL (hcomp A' (hcomp B' D')) k ≫
        distribR _ _ _ E ▷ _ ≫ regroup _ _ _ _ =
      (besideLeftIso f (beside g h) k).hom ≫
        _ ◁ ((whiskerRMap (dewhiskerL A' (whiskerR g D) (whiskerL B' h)).hom E ≫
          (dewhiskerR _ _ E).hom) ▷ _ ≫ (α_ _ _ _).hom) := by
  have e := whiskerRMap_whiskerLeft (whiskerR f (hcomp B D))
    (dewhiskerL A' (whiskerR g D) (whiskerL B' h)).hom E
  rw [← comp_whiskerRight_assoc, distribR]
  simp only [besideRightIso, whiskerLeftIso_hom, reassoc_of% e]
  simp only [besideLeftIso, Iso.trans_hom, whiskerRightIso_hom, regroup]
  bicategory

/-- The two ways to distribute, from the last three. -/
theorem distribute_right :
    (besideRightIso f (beside g h) k).hom ≫
        _ ◁ ((whiskerLMap A' (dewhiskerR (whiskerR g D) (whiskerL B' h) E).hom ≫
          (dewhiskerL A' _ _).hom) ▷ _ ≫ (α_ _ _ _).hom) =
      _ ◁ (whiskerLMap A' (besideLeftIso g h k).hom ≫ distribL A' _ _ _) := by
  have e₁ := whiskerLMap_whiskerRight A' (dewhiskerR (whiskerR g D) (whiskerL B' h) E).hom
    (whiskerL (hcomp B' D') k)
  have e₂ := dewhiskerL_assoc A' (whiskerR (whiskerR g D) E) (whiskerR (whiskerL B' h) E)
    (whiskerL (hcomp B' D') k)
  have e := (whiskerLMap A' ((dewhiskerR (whiskerR g D) (whiskerL B' h) E).hom ▷
    whiskerL (hcomp B' D') k) ≫= e₂).trans ((reassoc_of% e₁) _)
  simp only [besideLeftIso, besideRightIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLMap_comp, Category.assoc, distribL, e]
  bicategory

/-- The two ways to distribute all on the left. -/
theorem distribute_all_left :
    (besideRightIso (beside f g) h k).hom ≫
        (dewhiskerR (whiskerR f B) (whiskerL A' g) (hcomp D E)).hom ▷ _ ≫ (α_ _ _ _).hom =
      (besideLeftIso f g (beside h k)).hom ≫
        _ ◁ _ ◁ (dewhiskerL (hcomp A' B') (whiskerR h E) (whiskerL D' k)).hom := by
  simp only [besideRightIso, besideLeftIso, whiskerLeftIso_hom, Iso.trans_hom, whiskerRightIso_hom]
  rw [whisker_exchange_assoc]
  bicategory

/-- The two ways to distribute all on the right. -/
theorem distribute_all_right :
    whiskerR f (hcomp B (hcomp D E)) ◁ (whiskerLMap A' (besideRightIso g h k).hom ≫
        distribL A' _ _ _) =
      (besideRightIso f g (beside h k)).hom ≫
        _ ◁ _ ◁ (whiskerLMap A' (dewhiskerL B' (whiskerR h E) (whiskerL D' k)).hom ≫
          (dewhiskerL A' _ _).hom) := by
  have e := whiskerLMap_whiskerLeft A' (whiskerR g (hcomp D E))
    (dewhiskerL B' (whiskerR h E) (whiskerL D' k)).hom
  simp only [besideRightIso, whiskerLeftIso_hom, distribL, reassoc_of% e]
  bicategory

/-- The pentagon of the associators of four 2-morphisms side by side. -/
theorem assocBeside_pentagon :
    ((assocBeside f g h).beside (Square.refl k)).1 ≫ (assocBeside f (beside g h) k).1 ≫
        ((Square.refl f).beside (assocBeside g h k)).1 =
      (assocBeside (beside f g) h k).1 ≫ (assocBeside f g (beside h k)).1 := by
  have l := (corresponds_assocBeside_beside f g h k).trans
    (((corresponds_assocBeside_middle f g h k).congr' (distribute_middle f g h k).symm rfl).trans
      ((corresponds_beside_assocBeside f g h k).congr' (distribute_right f g h k).symm rfl))
  have r := ((corresponds_assocBeside_left f g h k).congr' (distribute_left f g h k).symm
    (distribute_all_left f g h k)).trans
      ((corresponds_assocBeside_right f g h k).congr' rfl (distribute_all_right f g h k).symm)
  let δ := whiskerLeftIso (whiskerR f (hcomp B (hcomp D E))) ((leftWhisker e A').map₂Iso
    (besideRightIso g h k) ≪≫ dewhiskerL A' _ _ ≪≫ whiskerLeftIso _ (dewhiskerL A' _ _))
  refine (cancel_mono (toCellIso δ).hom).1 (Eq.trans (Eq.symm l)
    (Eq.trans (congrArg (_ ≫ ·) ?_) r))
  exact Square.stack_pentagon (assocR_pentagon f B D E) (Square.stack_pentagon
    (assocM_pentagon A' g D E) (Square.stack_pentagon (assocLM_pentagon A' B' h E)
      (assocL_pentagon A' B' D' k)))

/-- The pentagon of the cores of the associator. -/
theorem core_pentagon :
    Core.trans (Core.beside (some (assocCell f g h)) (some (Iso.refl k.1)))
        (Core.trans (some (assocCell f (beside g h) k))
          (Core.beside (some (Iso.refl f.1)) (some (assocCell g h k)))) =
      Core.trans (some (assocCell (beside f g) h k)) (some (assocCell f g (beside h k))) := by
  have w := ((assocBeside f g h).2.right (Tight.refl E)).trans
    ((Square.refl k).2.1.map C.s₀.toFunctor).symm
  have w' := ((Square.refl f).2.right (assocTight B D E)).trans
    ((assocBeside g h k).2.1.map C.s₀.toFunctor).symm
  rw [Core.beside_some _ _ w, Core.beside_some _ _ w']
  refine congrArg some (Iso.ext ?_)
  refine Eq.trans ?_ (assocBeside_pentagon f g h k)
  exact congrArg₂ (· ≫ ·)
    (besideIso_hom (q := Iso.refl k.1) (assocBeside f g h).2 (Square.refl k).2 w)
    (congrArg (_ ≫ ·)
      (besideIso_hom (p := Iso.refl f.1) (Square.refl f).2 (assocBeside g h k).2 w'))

end

end StatementNotions.HomBicategory
