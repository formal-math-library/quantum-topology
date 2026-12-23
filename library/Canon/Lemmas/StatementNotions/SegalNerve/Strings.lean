/-
The bicategory of coherent strings of arrows.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Squares

/-!
# The bicategory of coherent strings of arrows

* `StatementNotions.SegalTricategory.CoherentString`: the bicategory of coherent strings of arrows on
  given vertices.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open Pseudofunctor (SqComm)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

namespace ArrowString.Over

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
  {associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d)}
  {leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))}
  {rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))}
  {n : ℕ} {v : Fin (n + 1) → Obj} {S S' S'' S₃ : ArrowString associator leftUnitor rightUnitor v}

instance : Category (Over S S') where
  Hom := Cell
  id M :=
    { app _ := 𝟙 _
      χ ij jk := SqComm.id (T := comp _ _ _) (k₀ := M.app ij ×ₘ M.app jk) (M.χ ij jk)
      ι i := by simp }
  comp φ ψ :=
    { app ij := φ.app ij ≫ ψ.app ij
      χ ij jk := SqComm.comp (T := comp _ _ _) (φ.χ ij jk) (ψ.χ ij jk)
      ι i := by rw [whiskerLeft_comp, Category.assoc, ψ.ι, φ.ι] }

@[ext]
theorem hom_ext {M N : Over S S'} {φ ψ : M ⟶ N}
    (h : ∀ {i j : Fin (n + 1)} (ij : i ≤ j), φ.app ij = ψ.app ij) : φ = ψ :=
  Cell.ext (by funext i j ij; exact h ij)

@[simp]
theorem id_app (M : Over S S') {i j : Fin (n + 1)} (ij : i ≤ j) : Cell.app (𝟙 M) ij = 𝟙 _ :=
  rfl

@[simp]
theorem comp_app {M N P : Over S S'} (φ : M ⟶ N) (ψ : N ⟶ P) {i j : Fin (n + 1)} (ij : i ≤ j) :
    (φ ≫ ψ).app ij = φ.app ij ≫ ψ.app ij :=
  rfl

/-- Isomorphisms of strings over a string. -/
def isoMk {M N : Over S S'} (φ : ∀ {i j : Fin (n + 1)} (ij : i ≤ j), M.app ij ≅ N.app ij)
    (hχ : ∀ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k), SqComm (T := comp _ _ _) (M.χ ij jk)
      (N.χ ij jk) (φ (ij.trans jk)).hom ((φ ij).hom ×ₘ (φ jk).hom))
    (hι : ∀ i, S.ι i ◁ (φ (le_refl i)).hom ≫ (N.ι i).hom = (M.ι i).hom) : M ≅ N where
  hom := ⟨fun ij => (φ ij).hom, hχ, hι⟩
  inv := ⟨fun ij => (φ ij).inv, fun ij jk => SqComm.inv (T := comp _ _ _)
    (k₀ := M.app ij ×ₘ M.app jk) (k₁ := N.app ij ×ₘ N.app jk) (ρ := φ (ij.trans jk))
    (κ := Iso.prod (φ ij) (φ jk)) (hχ ij jk), fun i => by simp [← hι]⟩
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- Whiskering on the left. -/
def whiskerLeft (M : Over S S') {N N' : Over S' S''} (φ : N ⟶ N') : M.trans N ⟶ M.trans N' :=
  Cell.mk (fun ij => M.app ij ◁ φ.app ij)
    (fun ij jk => SqComm.whiskerLeft (T := comp _ _ _) (k₀ := M.app ij ×ₘ M.app jk) (M.χ ij jk)
      (φ.χ ij jk))
    (fun i => by simp [trans, pushTri, ← φ.ι, ← whisker_exchange_assoc])

/-- Whiskering on the right. -/
def whiskerRight {M M' : Over S S'} (φ : M ⟶ M') (N : Over S' S'') : M.trans N ⟶ M'.trans N :=
  Cell.mk (fun ij => φ.app ij ▷ N.app ij)
    (fun ij jk => SqComm.whiskerRight (T := comp _ _ _) (φ.χ ij jk) (l₀ := N.app ij ×ₘ N.app jk)
      (N.χ ij jk))
    (fun i => by simp [trans, pushTri, ← φ.ι])

/-- The associator. -/
def assocIso (M : Over S S') (N : Over S' S'') (P : Over S'' S₃) :
    (M.trans N).trans P ≅ M.trans (N.trans P) :=
  isoMk (fun ij => α_ (M.app ij) (N.app ij) (P.app ij))
    (fun ij jk => SqComm.associator (T := comp _ _ _) (k₀ := M.app ij ×ₘ M.app jk)
      (l₀ := N.app ij ×ₘ N.app jk) (m := P.app ij ×ₘ P.app jk) (M.χ ij jk) (N.χ ij jk) (P.χ ij jk))
    (fun i => by simp [trans, pushTri])

/-- The left unitor. -/
def leftIso (M : Over S S') : (refl S).trans M ≅ M :=
  isoMk (fun ij => λ_ (M.app ij)) (fun ij jk => SqComm.leftUnitor (T := comp _ _ _)
    (k₀ := M.app ij ×ₘ M.app jk) (M.χ ij jk)) (fun i => by simp [trans, pushTri, refl])

/-- The right unitor. -/
def rightIso (M : Over S S') : M.trans (refl S') ≅ M :=
  isoMk (fun ij => ρ_ (M.app ij)) (fun ij jk => SqComm.rightUnitor (T := comp _ _ _)
    (k₀ := M.app ij ×ₘ M.app jk) (M.χ ij jk)) (fun i => by simp [trans, pushTri, refl])

section

variable {i j : Fin (n + 1)} (ij : i ≤ j)

@[simp]
theorem whiskerLeft_app (M : Over S S') {N N' : Over S' S''} (φ : N ⟶ N') :
    Cell.app (M.whiskerLeft φ) ij = M.app ij ◁ φ.app ij :=
  rfl

@[simp]
theorem whiskerRight_app {M M' : Over S S'} (φ : M ⟶ M') (N : Over S' S'') :
    Cell.app (whiskerRight φ N) ij = φ.app ij ▷ N.app ij :=
  rfl

@[simp]
theorem assocIso_hom_app (M : Over S S') (N : Over S' S'') (P : Over S'' S₃) :
    Cell.app (assocIso M N P).hom ij = (α_ (M.app ij) (N.app ij) (P.app ij)).hom :=
  rfl

@[simp]
theorem assocIso_inv_app (M : Over S S') (N : Over S' S'') (P : Over S'' S₃) :
    Cell.app (assocIso M N P).inv ij = (α_ (M.app ij) (N.app ij) (P.app ij)).inv :=
  rfl

@[simp]
theorem leftIso_hom_app (M : Over S S') : Cell.app (leftIso M).hom ij = (λ_ (M.app ij)).hom :=
  rfl

@[simp]
theorem leftIso_inv_app (M : Over S S') : Cell.app (leftIso M).inv ij = (λ_ (M.app ij)).inv :=
  rfl

@[simp]
theorem rightIso_hom_app (M : Over S S') : Cell.app (rightIso M).hom ij = (ρ_ (M.app ij)).hom :=
  rfl

@[simp]
theorem rightIso_inv_app (M : Over S S') : Cell.app (rightIso M).inv ij = (ρ_ (M.app ij)).inv :=
  rfl

@[simp]
theorem refl_app : (refl S).app ij = 𝟙 _ :=
  rfl

@[simp]
theorem trans_app (M : Over S S') (N : Over S' S'') : (M.trans N).app ij = M.app ij ≫ N.app ij :=
  rfl

end

end ArrowString.Over

/-- The coherent strings of arrows on given vertices. -/
structure CoherentString {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {n : ℕ}
    (v : Fin (n + 1) → 𝒯.Obj) extends
    ArrowString 𝒯.associator 𝒯.leftUnitor 𝒯.rightUnitor v where
  coherent : toArrowString.Coherent

open ArrowString in
instance {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {n : ℕ} (v : Fin (n + 1) → 𝒯.Obj) :
    Bicategory (CoherentString v) where
  Hom S S' := Over S.toArrowString S'.toArrowString
  id S := Over.refl S.toArrowString
  comp := Over.trans
  whiskerLeft := Over.whiskerLeft
  whiskerRight := Over.whiskerRight
  associator := Over.assocIso
  leftUnitor := Over.leftIso
  rightUnitor := Over.rightIso
  whisker_exchange φ ψ := Over.hom_ext fun _ => whisker_exchange _ _

end StatementNotions.SegalTricategory
