/-
The isomorphisms between functionals that a system of corresponding words gives.
-/
import Canon.Lemmas.StatementNotions.Functional.System
import Canon.Lemmas.StatementNotions.Functional.Words

/-!
# Functionals of evaluated words

Let a system of words compare two symmetric monoidal homomorphisms, and let `P` be a balanced
pseudomonoid with models of its two images.  The values of a word under a 1-cell to `P` are objects
of the two models, and their morphisms to the unit correspond.  These isomorphisms form a family in
the sense of `StatementNotions.Functional.Family`.

## Main definitions

* `StatementNotions.Functional.Evaluated`: a word with a 1-cell to `P`.
* `StatementNotions.Functional.WordSystem.family`: the family of isomorphisms between functionals.
-/

open CategoryTheory Bicategory MonoidalCategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w v u t

noncomputable section

namespace StatementNotions.Functional

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {Z Z₀ : SymmetricMonoidalHomomorphism B V.toSymMonBicat} {P : BalancedPseudomonoid B}
  {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The unit of `A` is compared with the value of the unit of `P` in agreement with a comparison of
the product of this value with itself. -/
def Model.IsNormal (M : Model Z P A) {d : B.monoidal.tensorUnit.unit ⟶
      B.monoidal.tensorObj B.monoidal.tensorUnit.unit B.monoidal.tensorUnit.unit}
    (θ : ext Z (generator Z) (generator Z) ≅ point (linear Z) (generator Z) d)
    (ξ : union d P.one P.one ≫ P.mul ≅ P.one) : Prop :=
  M.functor.map (λ_ (𝟙_ A)).hom ≫ M.unit.hom = (M.tensor (𝟙_ A) (𝟙_ A)).hom ≫
    (image (linear Z) P.mul).functor.map (extHom Z M.unit.hom M.unit.hom) ≫
      (mulUnion Z P θ P.one P.one).hom ≫ cell (linear Z) (generator Z) ξ.hom

/-- The value of a product of functionals. -/
theorem Model.IsNormal.mulIso_comp {M : Model Z P A} {d : B.monoidal.tensorUnit.unit ⟶
      B.monoidal.tensorObj B.monoidal.tensorUnit.unit B.monoidal.tensorUnit.unit}
    {θ : ext Z (generator Z) (generator Z) ≅ point (linear Z) (generator Z) d}
    {ξ : union d P.one P.one ≫ P.mul ≅ P.one} (H : M.IsNormal θ ξ) {a b : B.carrier}
    {h : a ⟶ P.carrier} {l : b ⟶ P.carrier} {x : (linear Z).obj a} {y : (linear Z).obj b} {X Y : A}
    (i : (image (linear Z) h).functor.obj x ≅ M.functor.obj X)
    (j : (image (linear Z) l).functor.obj y ≅ M.functor.obj Y) (φ : X ⟶ 𝟙_ A) (ψ : Y ⟶ 𝟙_ A) :
    (M.mulIso i j).hom ≫ M.functor.map (φ ▷ Y ≫ (λ_ Y).hom ≫ ψ) ≫ M.unit.hom =
      ((prodValue Z P h l x y).hom ≫ (image (linear Z) P.mul).functor.map
        (extHom Z (i.hom ≫ M.functor.map φ ≫ M.unit.hom) (j.hom ≫ M.functor.map ψ ≫ M.unit.hom)) ≫
          (mulUnion Z P θ P.one P.one).hom) ≫ cell (linear Z) (generator Z) ξ.hom := by
  have h₁ : φ ▷ Y ≫ (λ_ Y).hom ≫ ψ = (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ A)).hom := by
    rw [tensorHom_def, Category.assoc, MonoidalCategory.leftUnitor_naturality]
  have h₂ := M.natural φ ψ
  rw [h₁, Functor.map_comp, Category.assoc, H, reassoc_of% h₂, M.mulIso_hom, extHom_comp,
    extHom_comp]
  simp

variable [Preadditive A] [Linear k A]

/-- Morphisms to the unit, as morphisms to the value of the unit of `P`. -/
def Model.functional (M : Model Z P A) [M.functor.Full] [M.functor.Faithful] [M.functor.Additive]
    [M.functor.Linear k] {X : A} {x : (linear Z).obj P.carrier} (i : x ≅ M.functor.obj X) :
    (X ⟶ 𝟙_ A) ≃ₗ[k] (x ⟶ point (linear Z) (generator Z) P.one) :=
  LinearEquiv.ofBijective
    (Linear.leftComp k _ i.hom ∘ₗ Linear.rightComp k _ M.unit.hom ∘ₗ M.functor.mapLinearMap k)
    ⟨fun φ ψ h => M.functor.map_injective
        ((cancel_mono M.unit.hom).1 ((cancel_epi i.hom).1 h)),
      fun ψ => ⟨M.functor.preimage (i.inv ≫ ψ ≫ M.unit.inv), by simp⟩⟩

variable {A₀ : Type u} [Category.{v} A₀] [Preadditive A₀] [Linear k A₀] [MonoidalCategory A₀]
  [BraidedCategory A₀] (M : Model Z P A) (M₀ : Model Z₀ P A₀)
  {d : B.monoidal.tensorUnit.unit ⟶
    B.monoidal.tensorObj B.monoidal.tensorUnit.unit B.monoidal.tensorUnit.unit}
  {θ : ext Z (generator Z) (generator Z) ≅ point (linear Z) (generator Z) d}
  {θ₀ : ext Z₀ (generator Z₀) (generator Z₀) ≅ point (linear Z₀) (generator Z₀) d}
  {c : B.carrier} {L : A₀ ⥤ (linear Z).obj c} {L₀ : A₀ ⥤ (linear Z₀).obj c}
  (W : WordSystem.{w₁, v₁, u₁, w, v, u, t} Z Z₀ θ θ₀ L L₀)

/-- A word with a 1-cell under which its values are given objects. -/
structure Evaluated (X : A) (X₀ : A₀) where
  /-- The object of the word. -/
  base : B.carrier
  /-- The first value. -/
  fst : (linear Z).obj base
  /-- The second value. -/
  snd : (linear Z₀).obj base
  /-- The word. -/
  word : W.Word base fst snd
  /-- The 1-cell. -/
  hom : base ⟶ P.carrier
  isLeftAdjoint : IsLeftAdjoint hom
  /-- The image of the first value. -/
  iso : (image (linear Z) hom).functor.obj fst ≅ M.functor.obj X
  /-- The image of the second value. -/
  iso₀ : (image (linear Z₀) hom).functor.obj snd ≅ M₀.functor.obj X₀

instance {X : A} {X₀ : A₀} (w : Evaluated M M₀ W X X₀) : IsLeftAdjoint w.hom := w.isLeftAdjoint

namespace Evaluated

variable {M M₀ W} [M.functor.Full] [M.functor.Faithful] [M.functor.Additive] [M.functor.Linear k]
  [M₀.functor.Full] [M₀.functor.Faithful] [M₀.functor.Additive] [M₀.functor.Linear k]
  {X Y R : A} {X₀ Y₀ R₀ : A₀}

/-- The isomorphism between the morphisms to the unit. -/
def map (w : Evaluated M M₀ W X X₀) : (X ⟶ 𝟙_ A) ≃ₗ[k] (X₀ ⟶ 𝟙_ A₀) :=
  M.functional w.iso ≪≫ₗ ((W.corr w.word).along w.hom).equiv P.one ≪≫ₗ (M₀.functional w.iso₀).symm

theorem map_eq_iff (w : Evaluated M M₀ W X X₀) (φ : X ⟶ 𝟙_ A) (ψ : X₀ ⟶ 𝟙_ A₀) :
    w.map φ = ψ ↔ ((W.corr w.word).along w.hom).equiv P.one
      (w.iso.hom ≫ M.functor.map φ ≫ M.unit.hom) =
        w.iso₀.hom ≫ M₀.functor.map ψ ≫ M₀.unit.hom :=
  LinearEquiv.symm_apply_eq _

theorem along_map (w : Evaluated M M₀ W X X₀) (φ : X ⟶ 𝟙_ A) :
    ((W.corr w.word).along w.hom).equiv P.one (w.iso.hom ≫ M.functor.map φ ≫ M.unit.hom) =
        w.iso₀.hom ≫ M₀.functor.map (w.map φ) ≫ M₀.unit.hom :=
  (w.map_eq_iff φ _).1 rfl

/-- The product of two words. -/
def mul (hP : IsLeftAdjoint P.mul) (w : Evaluated M M₀ W X X₀) (v : Evaluated M M₀ W Y Y₀) :
    Evaluated M M₀ W (X ⊗ Y) (X₀ ⊗ Y₀) where
  base := _
  fst := _
  snd := _
  word := W.mul w.word v.word
  hom := prod P w.hom v.hom
  isLeftAdjoint := isLeftAdjoint_comp
    (isLeftAdjoint_tensorHom B.monoidal.toTensorAssociator w.isLeftAdjoint v.isLeftAdjoint) hP
  iso := M.mulIso w.iso v.iso
  iso₀ := M₀.mulIso w.iso₀ v.iso₀

/-- A rearrangement of a word and a morphism that it gives. -/
theorem map_comp_of_moves {w : Evaluated M M₀ W X X₀} {v : Evaluated M M₀ W Y Y₀}
    {s : w.base ⟶ v.base} (hs : IsLeftAdjoint s)
    {κ : (image (linear Z) s).functor.obj w.fst ≅ v.fst}
    {κ₀ : (image (linear Z₀) s).functor.obj w.snd ≅ v.snd}
    (H : (W.corr w.word).Moves (W.corr v.word) s κ κ₀) (γ : w.hom ⟶ s ≫ v.hom) {f : X ⟶ Y}
    {f₀ : X₀ ⟶ Y₀} (h : cell (linear Z) w.fst γ ≫ (pointComp (linear Z) w.fst s v.hom).hom ≫
      (image (linear Z) v.hom).functor.map κ.hom ≫ v.iso.hom = w.iso.hom ≫ M.functor.map f)
    (h₀ : cell (linear Z₀) w.snd γ ≫ (pointComp (linear Z₀) w.snd s v.hom).hom ≫
      (image (linear Z₀) v.hom).functor.map κ₀.hom ≫ v.iso₀.hom =
        w.iso₀.hom ≫ M₀.functor.map f₀) (φ : Y ⟶ 𝟙_ A) : w.map (f ≫ φ) = f₀ ≫ v.map φ := by
  rw [map_eq_iff, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← reassoc_of% h, ← reassoc_of% h₀, ← along_map]
  exact Correspondence.along_move (Correspondence.Moves.carries H) γ _

variable (hP : IsLeftAdjoint P.mul)

theorem map_assoc {E : A} {E₀ : A₀} (w : Evaluated M M₀ W X X₀) (v : Evaluated M M₀ W Y Y₀)
    (r : Evaluated M M₀ W R R₀) (t : Evaluated M M₀ W E E₀) (φ : (X ⊗ (Y ⊗ R)) ⊗ E ⟶ 𝟙_ A) :
    (mul hP (mul hP (mul hP w v) r) t).map ((α_ X Y R).hom ▷ E ≫ φ) =
      (α_ X₀ Y₀ R₀).hom ▷ E₀ ≫ (mul hP (mul hP w (mul hP v r)) t).map φ :=
  map_comp_of_moves (isLeftAdjoint_tensorHom B.monoidal.toTensorAssociator
      (isLeftAdjoint_equivalence (B.monoidal.associator.appEquivalence
        ((w.base, v.base), r.base))) (isLeftAdjoint_id t.base))
    (W.moves_assoc w.word v.word r.word t.word)
    (prodWithin P (prodAssoc P w.hom v.hom r.hom) t.hom)
    (M.cell_within _ _ _ (M.cell_assoc w.iso v.iso r.iso))
    (M₀.cell_within _ _ _ (M₀.cell_assoc w.iso₀ v.iso₀ r.iso₀)) φ

theorem map_braid (w : Evaluated M M₀ W X X₀) (v : Evaluated M M₀ W Y Y₀)
    (r : Evaluated M M₀ W R R₀) (φ : (Y ⊗ X) ⊗ R ⟶ 𝟙_ A) :
    (mul hP (mul hP w v) r).map ((β_ X Y).hom ▷ R ≫ φ) =
      (β_ X₀ Y₀).hom ▷ R₀ ≫ (mul hP (mul hP v w) r).map φ :=
  map_comp_of_moves (isLeftAdjoint_tensorHom B.monoidal.toTensorAssociator
      (isLeftAdjoint_equivalence (B.symmetric.braiding.appEquivalence (w.base, v.base)))
        (isLeftAdjoint_id r.base))
    (W.moves_braid w.word v.word r.word) (prodWithin P (prodBraid P w.hom v.hom) r.hom)
    (M.cell_within _ _ _ (M.cell_braid w.iso v.iso))
    (M₀.cell_within _ _ _ (M₀.cell_braid w.iso₀ v.iso₀)) φ

/-- A 2-cell between the 1-cells of two words of the same letters, and a morphism that it gives. -/
theorem map_comp_of_cell {w : Evaluated M M₀ W X X₀} (γ : w.hom ⟶ w.hom) {f : X ⟶ X}
    {f₀ : X₀ ⟶ X₀} (h : cell (linear Z) w.fst γ ≫ w.iso.hom = w.iso.hom ≫ M.functor.map f)
    (h₀ : cell (linear Z₀) w.snd γ ≫ w.iso₀.hom = w.iso₀.hom ≫ M₀.functor.map f₀)
    (φ : X ⟶ 𝟙_ A) : w.map (f ≫ φ) = f₀ ≫ w.map φ := by
  rw [map_eq_iff, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← reassoc_of% h, ← reassoc_of% h₀, ← along_map]
  exact Correspondence.along_cell γ _

theorem map_end {e : 𝟭 A ⟶ 𝟭 A} {e₀ : 𝟭 A₀ ⟶ 𝟭 A₀} (ε : 𝟙 P.carrier ⟶ 𝟙 P.carrier)
    (he : ∀ X, M.functor.map (e.app X) = endHom (linear Z) ε (M.functor.obj X))
    (he₀ : ∀ X, M₀.functor.map (e₀.app X) = endHom (linear Z₀) ε (M₀.functor.obj X))
    (w : Evaluated M M₀ W X X₀) (v : Evaluated M M₀ W Y Y₀) (φ : X ⊗ Y ⟶ 𝟙_ A) :
    (mul hP w v).map (e.app X ▷ Y ≫ φ) = e₀.app X₀ ▷ Y₀ ≫ (mul hP w v).map φ := by
  refine map_comp_of_cell (w := mul hP w v) (prodCell P (endCell w.hom ε) v.hom)
    (M.cell_mul _ v.iso ?_) (M₀.cell_mul _ v.iso₀ ?_) φ
  · rw [cell_endCell, ← endHom_naturality]
    exact congrArg (_ ≫ ·) (he X).symm
  · rw [cell_endCell, ← endHom_naturality]
    exact congrArg (_ ≫ ·) (he₀ X₀).symm

theorem map_mul {ξ : union d P.one P.one ≫ P.mul ≅ P.one} (hM : M.IsNormal θ ξ)
    (hM₀ : M₀.IsNormal θ₀ ξ) (w : Evaluated M M₀ W X X₀) (v : Evaluated M M₀ W Y Y₀)
    (φ : X ⟶ 𝟙_ A) (ψ : Y ⟶ 𝟙_ A) : (mul hP w v).map (φ ▷ Y ≫ (λ_ Y).hom ≫ ψ) =
      w.map φ ▷ Y₀ ≫ (λ_ Y₀).hom ≫ v.map ψ := by
  have : IsLeftAdjoint (prod P w.hom v.hom) := (mul hP w v).isLeftAdjoint
  have h₁ := W.along_mul w.word v.word (h := w.hom) (l := v.hom)
    (w.iso.hom ≫ M.functor.map φ ≫ M.unit.hom) (v.iso.hom ≫ M.functor.map ψ ≫ M.unit.hom)
  rw [along_map, along_map] at h₁
  refine (map_eq_iff _ _ _).2 ?_
  refine (congrArg _ (hM.mulIso_comp w.iso v.iso φ ψ)).trans ?_
  refine (Correspondence.equiv_cell _ _ _).trans ?_
  refine (congrArg (· ≫ _) h₁).trans ?_
  exact (hM₀.mulIso_comp w.iso₀ v.iso₀ _ _).symm

/-- The word of one letter. -/
def letter {h : c ⟶ P.carrier} (hh : IsLeftAdjoint h) {G : A₀ ⥤ A}
    (ν : L ⋙ (image (linear Z) h).functor ≅ G ⋙ M.functor)
    (ν₀ : L₀ ⋙ (image (linear Z₀) h).functor ≅ M₀.functor) (X : A₀) :
    Evaluated M M₀ W (G.obj X) X where
  base := c
  fst := L.obj X
  snd := L₀.obj X
  word := W.letter X
  hom := h
  isLeftAdjoint := hh
  iso := ν.app X
  iso₀ := ν₀.app X

theorem map_letter {h : c ⟶ P.carrier} (hh : IsLeftAdjoint h) {G : A₀ ⥤ A}
    (ν : L ⋙ (image (linear Z) h).functor ≅ G ⋙ M.functor)
    (ν₀ : L₀ ⋙ (image (linear Z₀) h).functor ≅ M₀.functor) {X₀ X₁ : A₀} (g : X₀ ⟶ X₁)
    (w : Evaluated M M₀ W Y Y₀) (φ : G.obj X₁ ⊗ Y ⟶ 𝟙_ A) :
    (mul hP (letter hh ν ν₀ X₀) w).map (G.map g ▷ Y ≫ φ) =
      g ▷ Y₀ ≫ (mul hP (letter hh ν ν₀ X₁) w).map φ := by
  have : IsLeftAdjoint (prod P h w.hom) := (mul hP (letter hh ν ν₀ X₀) w).isLeftAdjoint
  have h₁ := M.map_mul (h := h) (L.map g) (i := ν.app X₀) (i' := ν.app X₁) (f := G.map g) w.iso
    (ν.hom.naturality g)
  have h₂ := M₀.map_mul (h := h) (L₀.map g) (i := ν₀.app X₀) (i' := ν₀.app X₁) (f := g) w.iso₀
    (ν₀.hom.naturality g)
  have h₃ := (W.carries_letter g w.word).along (prod P h w.hom) P.one
    ((mul hP (letter hh ν ν₀ X₁) w).iso.hom ≫ M.functor.map φ ≫ M.unit.hom)
  have h₄ := congrArg (· ≫ M.functor.map φ ≫ M.unit.hom) h₁
  have h₅ := congrArg (· ≫ M₀.functor.map ((mul hP (letter hh ν ν₀ X₁) w).map φ) ≫ M₀.unit.hom) h₂
  have h₆ := congrArg ((image (linear Z₀) (prod P h w.hom)).functor.map
    (extHom Z₀ (L₀.map g) (𝟙 w.snd)) ≫ ·) (along_map (mul hP (letter hh ν ν₀ X₁) w) φ)
  simp only [Category.assoc] at h₄ h₅
  refine (map_eq_iff _ _ _).2 ?_
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  refine (congrArg _ h₄.symm).trans (h₃.trans ?_)
  exact h₆.trans h₅

end Evaluated

variable {M M₀} [M.functor.Full] [M.functor.Faithful] [M.functor.Additive] [M.functor.Linear k]
  [M₀.functor.Full] [M₀.functor.Faithful] [M₀.functor.Additive] [M₀.functor.Linear k]

/-- **The isomorphisms between the functionals of words that a system of words gives.** -/
def WordSystem.family {ξ : union d P.one P.one ≫ P.mul ≅ P.one} (hM : M.IsNormal θ ξ)
    (hM₀ : M₀.IsNormal θ₀ ξ) (hP : IsLeftAdjoint P.mul) {h : c ⟶ P.carrier} (hh : IsLeftAdjoint h)
    {G : A₀ ⥤ A} (ν : L ⋙ (image (linear Z) h).functor ≅ G ⋙ M.functor)
    (ν₀ : L₀ ⋙ (image (linear Z₀) h).functor ≅ M₀.functor) {e : 𝟭 A ⟶ 𝟭 A} {e₀ : 𝟭 A₀ ⟶ 𝟭 A₀}
    (ε : 𝟙 P.carrier ⟶ 𝟙 P.carrier)
    (he : ∀ X, M.functor.map (e.app X) = endHom (linear Z) ε (M.functor.obj X))
    (he₀ : ∀ X, M₀.functor.map (e₀.app X) = endHom (linear Z₀) ε (M₀.functor.obj X)) :
    Family k G e₀ e where
  Word := Evaluated M M₀ W
  of := Evaluated.letter hh ν ν₀
  mul := Evaluated.mul hP
  map := Evaluated.map
  map_letter g _ _ w φ := Evaluated.map_letter hP hh ν ν₀ g w φ
  map_assoc := Evaluated.map_assoc hP
  map_braid := Evaluated.map_braid hP
  map_end := Evaluated.map_end hP ε he he₀
  map_mul := Evaluated.map_mul hP hM hM₀

end StatementNotions.Functional
