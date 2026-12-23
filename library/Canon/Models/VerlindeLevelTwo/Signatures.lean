import Canon.Models.VerlindeLevelTwo.Skeletal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

noncomputable section

open CategoryTheory MonoidalCategory

namespace VerlindeLevelTwo.Skeletal

variable {n : ℕ} {T : MonoidalTable n}

/-- The braiding matrix: `(x, y, c) ↦ R^{ch x, ch y}_c (y, x, c)` on genuine vectors. -/
def bM (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ) (X Y : Obj T) :
    Matrix (tObj X Y).B (tObj Y X).B ℂ := fun p q =>
  if q.1 = p.2.1 ∧ q.2.1 = p.1 ∧ q.2.2 = p.2.2 ∧ (tObj X Y).ok p = true then
    R (X.ch p.1) (Y.ch p.2.1) p.2.2
  else 0

/-- The inverse braiding matrix: `(y, x, c) ↦ (R^{ch x, ch y}_c)⁻¹ (x, y, c)`. -/
def bMinv (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ) (X Y : Obj T) :
    Matrix (tObj Y X).B (tObj X Y).B ℂ := fun q p =>
  if q.1 = p.2.1 ∧ q.2.1 = p.1 ∧ q.2.2 = p.2.2 ∧ (tObj X Y).ok p = true then
    (R (X.ch p.1) (Y.ch p.2.1) p.2.2)⁻¹
  else 0

/-- The named Props of the braiding: every identity of `BraidedCategory`, on the matrices. -/
structure BraidingLaws (T : MonoidalTable n) (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ) :
    Prop where
  /-- The braiding matrix is supported. -/
  supp : ∀ X Y : Obj T, MSupp (bM R X Y)
  /-- The inverse matrix is supported. -/
  suppInv : ∀ X Y : Obj T, MSupp (bMinv R X Y)
  /-- `β ≫ β⁻¹ = 𝟙`. -/
  hom_inv : ∀ X Y : Obj T, bM R X Y * bMinv R X Y = idM (tObj X Y)
  /-- `β⁻¹ ≫ β = 𝟙`. -/
  inv_hom : ∀ X Y : Obj T, bMinv R X Y * bM R X Y = idM (tObj Y X)
  /-- Naturality on the right: `X ◁ f ≫ β = β ≫ f ▷ X`. -/
  natRight : ∀ (X : Obj T) {Y Z : Obj T} (f : Matrix Y.B Z.B ℂ), MSupp f →
    tM (idM X) f * bM R X Z = bM R X Y * tM f (idM X)
  /-- Naturality on the left: `f ▷ Z ≫ β = β ≫ Z ◁ f`. -/
  natLeft : ∀ {X Y : Obj T} (f : Matrix X.B Y.B ℂ) (Z : Obj T), MSupp f →
    tM f (idM Z) * bM R Y Z = bM R X Z * tM (idM Z) f
  /-- The first hexagon, in the composite form of `BraidedCategory.hexagon_forward`. -/
  hexForward : ∀ X Y Z : Obj T,
    aM X Y Z * (bM R X (tObj Y Z) * aM Y Z X) =
      tM (bM R X Y) (idM Z) * (aM Y X Z * tM (idM Y) (bM R X Z))
  /-- The second hexagon, in the composite form of `BraidedCategory.hexagon_reverse`. -/
  hexReverse : ∀ X Y Z : Obj T,
    (aM X Y Z).transpose * (bM R (tObj X Y) Z * (aM Z X Y).transpose) =
      tM (idM X) (bM R Y Z) * ((aM X Z Y).transpose * tM (bM R X Z) (idM Y))

/-- The braiding of the skeletal category, BUILT DIRECTLY from the matrices and the named laws. -/
def braidedOf (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ) (L : BraidingLaws T R) :
    BraidedCategory (Obj T) where
  braiding X Y :=
    { hom := mkH (bM R X Y) (L.supp X Y)
      inv := mkH (bMinv R X Y) (L.suppInv X Y)
      hom_inv_id := HomM.ext' (L.hom_inv X Y)
      inv_hom_id := HomM.ext' (L.inv_hom X Y) }
  braiding_naturality_right X _ _ f := HomM.ext' (L.natRight X (HomM.m f) (HomM.supp f))
  braiding_naturality_left f Z := HomM.ext' (L.natLeft (HomM.m f) Z (HomM.supp f))
  hexagon_forward X Y Z := HomM.ext' (L.hexForward X Y Z)
  hexagon_reverse X Y Z := HomM.ext' (L.hexReverse X Y Z)

/-- ROW: the braiding of `braidedOf` is the matrix `bM R`. -/
theorem braidedOf_braiding_val (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ)
    (L : BraidingLaws T R) (X Y : Obj T) :
    HomM.m ((braidedOf R L).braiding X Y).hom = bM R X Y := rfl

/-- The cup `𝟙 → X ⊗ X`: `Σ_x c(ch x) · (x, x, 0)` over genuine vectors (all labels self-dual). -/
def coevM (c : Fin (n + 1) → ℂ) (X : Obj T) : Matrix (uObj T).B (tObj X X).B ℂ := fun _ q =>
  if q.1 = q.2.1 ∧ q.2.2 = 0 ∧ (tObj X X).ok q = true then c (X.ch q.1) else 0

/-- The cap `X ⊗ X → 𝟙`: `(x, x, 0) ↦ e(ch x)` on genuine vectors. -/
def evM (e : Fin (n + 1) → ℂ) (X : Obj T) : Matrix (tObj X X).B (uObj T).B ℂ := fun p _ =>
  if p.1 = p.2.1 ∧ p.2.2 = 0 ∧ (tObj X X).ok p = true then e (X.ch p.1) else 0

/-- The named Props of the duals: support and both zigzags of the pairing `(X, X)`, in the composite
form of Mathlib's `ExactPairing` fields. -/
structure DualLaws (T : MonoidalTable n) (c e : Fin (n + 1) → ℂ) : Prop where
  /-- The cup is supported. -/
  suppCoev : ∀ X : Obj T, MSupp (coevM c X)
  /-- The cap is supported. -/
  suppEv : ∀ X : Obj T, MSupp (evM e X)
  /-- `X ◁ η ≫ α⁻¹ ≫ ε ▷ X = ρ ≫ λ⁻¹`. -/
  zig : ∀ X : Obj T, tM (idM X) (coevM c X) * ((aM X X X).transpose * tM (evM e X) (idM X)) =
    rM X * (lM X).transpose
  /-- `η ▷ X ≫ α ≫ X ◁ ε = λ ≫ ρ⁻¹`. -/
  zag : ∀ X : Obj T, tM (coevM c X) (idM X) * (aM X X X * tM (idM X) (evM e X)) =
    lM X * (rM X).transpose

/-- The exact pairing `(X, X)` from the cup, the cap and the named laws. -/
def exactOf (c e : Fin (n + 1) → ℂ) (L : DualLaws T c e) (X : Obj T) : ExactPairing X X where
  coevaluation' := mkH (coevM c X) (L.suppCoev X)
  evaluation' := mkH (evM e X) (L.suppEv X)
  coevaluation_evaluation' := HomM.ext' (L.zig X)
  evaluation_coevaluation' := HomM.ext' (L.zag X)

/-- The rigid structure (every object its own left and right dual), BUILT DIRECTLY. -/
def rigidOf (c e : Fin (n + 1) → ℂ) (L : DualLaws T c e) : RigidCategory (Obj T) where
  rightDual X := { rightDual := X, exact := exactOf c e L X }
  leftDual X := { leftDual := X, exact := exactOf c e L X }

end VerlindeLevelTwo.Skeletal
