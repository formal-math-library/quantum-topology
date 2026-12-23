/-
Categories on pairs of chains that are determined by the boxes.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.ChainSystem
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.Plane

/-!
# Categories on pairs of chains that are determined by the boxes
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe v u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- Categories on the pairs of chains of elements of two preorders with restriction functors, such
that the category on a pair of chains is equivalent to the product of the cells of `B` over the
pairs of steps and restriction composes the cells. -/
structure GridSystem (B : PrePlane k P Q) where
  /-- The category on a pair of chains. -/
  obj : ∀ {m n : ℕ}, (Fin (m + 1) →o P) → (Fin (n + 1) →o Q) → Type v
  /-- Its morphisms. -/
  [category : ∀ {m n : ℕ} (x : Fin (m + 1) →o P) (y : Fin (n + 1) →o Q), Category.{u} (obj x y)]
  /-- Restriction along monotone maps. -/
  map : ∀ {m n m' n' : ℕ} (x : Fin (m + 1) →o P) (y : Fin (n + 1) →o Q)
    (f : Fin (m' + 1) →o Fin (m + 1)) (e : Fin (n' + 1) →o Fin (n + 1)),
    obj x y ⥤ obj (x.comp f) (y.comp e)
  /-- Restriction along composites. -/
  mapComp : ∀ {m n m' n' m'' n'' : ℕ} (x : Fin (m + 1) →o P) (y : Fin (n + 1) →o Q)
    (f : Fin (m' + 1) →o Fin (m + 1)) (e : Fin (n' + 1) →o Fin (n + 1))
    (f' : Fin (m'' + 1) →o Fin (m' + 1)) (e' : Fin (n'' + 1) →o Fin (n' + 1)),
    map x y f e ⋙ map (x.comp f) (y.comp e) f' e' ≅ map x y (f.comp f') (e.comp e')
  /-- The comparisons for composites are associative. -/
  mapComp_assoc : ∀ {m n m' n' m'' n'' a b : ℕ} (x : Fin (m + 1) →o P) (y : Fin (n + 1) →o Q)
    (f : Fin (m' + 1) →o Fin (m + 1)) (e : Fin (n' + 1) →o Fin (n + 1))
    (f' : Fin (m'' + 1) →o Fin (m' + 1)) (e' : Fin (n'' + 1) →o Fin (n' + 1))
    (f'' : Fin (a + 1) →o Fin (m'' + 1)) (e'' : Fin (b + 1) →o Fin (n'' + 1)) (V : obj x y),
    (map _ _ f'' e'').map ((mapComp x y f e f' e').hom.app V) ≫
        (mapComp x y (f.comp f') (e.comp e') f'' e'').hom.app V =
      (mapComp (x.comp f) (y.comp e) f' e' f'' e'').hom.app ((map x y f e).obj V) ≫
        (mapComp x y f e (f'.comp f'') (e'.comp e'')).hom.app V
  /-- The cell of an object over a box. -/
  cell : ∀ (x : Fin 2 →o P) (y : Fin 2 →o Q),
    obj x y ⥤ B.Cell (x 0) (x 1) (x.monotone le₀₁') (y 0) (y 1) (y.monotone le₀₁')
  /-- The cells over two boxes next to each other along `P` are composed. -/
  compIso : ∀ (x : Fin 3 →o P) (y : Fin 2 →o Q) (V : obj x y),
    (B.row (y 0) (y 1) (y.monotone le₀₁')).mul (x.monotone le₀₁) (x.monotone le₁₂)
        ((cell _ _).obj ((map x y (chain₁ le₀₁) (chain₁ le₀₁')).obj V))
        ((cell _ _).obj ((map x y (chain₁ le₁₂) (chain₁ le₀₁')).obj V)) ≅
      (cell _ _).obj ((map x y (chain₁ le₀₂) (chain₁ le₀₁')).obj V)
  /-- The comparisons of the composites along `P` are natural. -/
  compIso_naturality : ∀ (x : Fin 3 →o P) (y : Fin 2 →o Q) {V V' : obj x y} (f : V ⟶ V'),
    bimap ((B.row (y 0) (y 1) (y.monotone le₀₁')).comp (x.monotone le₀₁) (x.monotone le₁₂))
        ((cell _ _).map ((map x y (chain₁ le₀₁) (chain₁ le₀₁')).map f))
        ((cell _ _).map ((map x y (chain₁ le₁₂) (chain₁ le₀₁')).map f)) ≫ (compIso x y V').hom =
      (compIso x y V).hom ≫ (cell _ _).map ((map x y (chain₁ le₀₂) (chain₁ le₀₁')).map f)
  /-- The cells over two boxes next to each other along `Q` are composed. -/
  vcompIso : ∀ (x : Fin 2 →o P) (y : Fin 3 →o Q) (V : obj x y),
    ((B.vcomp (y.monotone le₀₁) (y.monotone le₁₂) (x 0) (x 1) (x.monotone le₀₁')).obj
        ((cell _ _).obj ((map x y (chain₁ le₀₁') (chain₁ le₀₁)).obj V))).obj
        ((cell _ _).obj ((map x y (chain₁ le₀₁') (chain₁ le₁₂)).obj V)) ≅
      (cell _ _).obj ((map x y (chain₁ le₀₁') (chain₁ le₀₂)).obj V)
  /-- The comparisons of the composites along `Q` are natural. -/
  vcompIso_naturality : ∀ (x : Fin 2 →o P) (y : Fin 3 →o Q) {V V' : obj x y} (f : V ⟶ V'),
    bimap (B.vcomp (y.monotone le₀₁) (y.monotone le₁₂) (x 0) (x 1) (x.monotone le₀₁'))
        ((cell _ _).map ((map x y (chain₁ le₀₁') (chain₁ le₀₁)).map f))
        ((cell _ _).map ((map x y (chain₁ le₀₁') (chain₁ le₁₂)).map f)) ≫ (vcompIso x y V').hom =
      (vcompIso x y V).hom ≫ (cell _ _).map ((map x y (chain₁ le₀₁') (chain₁ le₀₂)).map f)
  /-- The cell over a box that is degenerate along `P` is the unit along `P`. -/
  unitIso : ∀ (x : Fin 1 →o P) (y : Fin 2 →o Q) (V : obj x y),
    (B.row (y 0) (y 1) (y.monotone le₀₁')).unit (x 0) ≅
      (cell _ _).obj ((map x y (chain₁ (le_refl (0 : Fin 1))) (chain₁ le₀₁')).obj V)
  /-- The comparisons of the units along `P` are natural. -/
  unitIso_naturality : ∀ (x : Fin 1 →o P) (y : Fin 2 →o Q) {V V' : obj x y} (f : V ⟶ V'),
    (unitIso x y V).hom ≫
        (cell _ _).map ((map x y (chain₁ (le_refl (0 : Fin 1))) (chain₁ le₀₁')).map f) =
      (unitIso x y V').hom
  /-- The cell over a box that is degenerate along `Q` is the unit along `Q`. -/
  vunitIso : ∀ (x : Fin 2 →o P) (y : Fin 1 →o Q) (V : obj x y),
    B.vunit (y 0) (x 0) (x 1) (x.monotone le₀₁') ≅
      (cell _ _).obj ((map x y (chain₁ le₀₁') (chain₁ (le_refl (0 : Fin 1)))).obj V)
  /-- The comparisons of the units along `Q` are natural. -/
  vunitIso_naturality : ∀ (x : Fin 2 →o P) (y : Fin 1 →o Q) {V V' : obj x y} (f : V ⟶ V'),
    (vunitIso x y V).hom ≫
        (cell _ _).map ((map x y (chain₁ le₀₁') (chain₁ (le_refl (0 : Fin 1)))).map f) =
      (vunitIso x y V').hom
  /-- Every family of cells over the pairs of steps is that of an object. -/
  exists_obj : ∀ {m n : ℕ} (x : Fin (m + 1) →o P) (y : Fin (n + 1) →o Q)
    (c : ∀ (s : Fin m) (u : Fin n), B.Cell (x s.castSucc) (x s.succ)
      (x.monotone Fin.castSucc_lt_succ.le) (y u.castSucc) (y u.succ)
      (y.monotone Fin.castSucc_lt_succ.le)),
    ∃ V : obj x y, ∀ s u, Nonempty (c s u ≅
      (cell _ _).obj ((map x y (chain₁ (Fin.castSucc_lt_succ (i := s)).le)
        (chain₁ (Fin.castSucc_lt_succ (i := u)).le)).obj V))
  /-- Every family of morphisms of cells over the pairs of steps is that of a morphism. -/
  exists_hom : ∀ {m n : ℕ} (x : Fin (m + 1) →o P) (y : Fin (n + 1) →o Q) {V V' : obj x y}
    (f : ∀ (s : Fin m) (u : Fin n),
      (cell _ _).obj ((map x y (chain₁ (Fin.castSucc_lt_succ (i := s)).le)
          (chain₁ (Fin.castSucc_lt_succ (i := u)).le)).obj V) ⟶
        (cell _ _).obj ((map x y (chain₁ (Fin.castSucc_lt_succ (i := s)).le)
          (chain₁ (Fin.castSucc_lt_succ (i := u)).le)).obj V')),
    ∃ φ : V ⟶ V', ∀ s u, (cell _ _).map ((map x y (chain₁ (Fin.castSucc_lt_succ (i := s)).le)
      (chain₁ (Fin.castSucc_lt_succ (i := u)).le)).map φ) = f s u
  /-- Morphisms with the same morphisms of cells over the pairs of steps are equal. -/
  hom_ext : ∀ {m n : ℕ} (x : Fin (m + 1) →o P) (y : Fin (n + 1) →o Q) {V V' : obj x y}
    {φ ψ : V ⟶ V'}, (∀ (s : Fin m) (u : Fin n),
      (cell _ _).map ((map x y (chain₁ (Fin.castSucc_lt_succ (i := s)).le)
          (chain₁ (Fin.castSucc_lt_succ (i := u)).le)).map φ) =
        (cell _ _).map ((map x y (chain₁ (Fin.castSucc_lt_succ (i := s)).le)
          (chain₁ (Fin.castSucc_lt_succ (i := u)).le)).map ψ)) → φ = ψ

instance {B : PrePlane k P Q} (T : GridSystem.{v} B) {m n : ℕ} (x : Fin (m + 1) →o P)
    (y : Fin (n + 1) →o Q) : Category.{u} (T.obj x y) :=
  T.category x y

end BraidedDualizability.BrTensModel
