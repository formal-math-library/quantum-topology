import Canon.Models.VerlindeLevelTwo.Signatures
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced

noncomputable section

open CategoryTheory MonoidalCategory

namespace VerlindeLevelTwo.Skeletal

variable {n : ℕ} {T : MonoidalTable n}

/-- The twist matrix: `θ(ch x)` on each genuine basis vector. -/
def θM (θ : Fin (n + 1) → ℂ) (X : Obj T) : Matrix X.B X.B ℂ :=
  Matrix.diagonal fun x => if X.ok x then θ (X.ch x) else 0

/-- The named Props of the twist: every identity of `BalancedCategory`, on the matrices. -/
structure TwistLaws (T : MonoidalTable n) (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ)
    (θ : Fin (n + 1) → ℂ) : Prop where
  /-- The twist matrix is supported. -/
  supp : ∀ X : Obj T, MSupp (θM θ X)
  /-- The inverse twist matrix is supported. -/
  suppInv : ∀ X : Obj T, MSupp (θM (fun a => (θ a)⁻¹) X)
  /-- `θ ≫ θ⁻¹ = 𝟙`. -/
  hom_inv : ∀ X : Obj T, θM θ X * θM (fun a => (θ a)⁻¹) X = idM X
  /-- `θ⁻¹ ≫ θ = 𝟙`. -/
  inv_hom : ∀ X : Obj T, θM (fun a => (θ a)⁻¹) X * θM θ X = idM X
  /-- Naturality: `f ≫ θ_Y = θ_X ≫ f`. -/
  nat : ∀ {X Y : Obj T} (f : Matrix X.B Y.B ℂ), MSupp f → f * θM θ Y = θM θ X * f
  /-- The balance equation `θ_{X ⊗ Y} = β_{X,Y} ≫ β_{Y,X} ≫ (θ_X ⊗ θ_Y)`. -/
  tensor : ∀ X Y : Obj T, θM θ (tObj X Y) = bM R X Y * (bM R Y X * tM (θM θ X) (θM θ Y))

/-- The balanced structure over `braidedOf R LB`, BUILT DIRECTLY from the twist matrices and the
named laws. -/
def balancedOf (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ) (LB : BraidingLaws T R)
    (θ : Fin (n + 1) → ℂ) (L : TwistLaws T R θ) :
    @BalancedCategory (Obj T) _ _ (braidedOf R LB) :=
  letI := braidedOf R LB
  { twist X :=
      { hom := mkH (θM θ X) (L.supp X)
        inv := mkH (θM (fun a => (θ a)⁻¹) X) (L.suppInv X)
        hom_inv_id := HomM.ext' (L.hom_inv X)
        inv_hom_id := HomM.ext' (L.inv_hom X) }
    twist_naturality := fun f => HomM.ext' (L.nat (HomM.m f) (HomM.supp f))
    twist_tensor := fun X Y => HomM.ext' (L.tensor X Y) }

/-- The ribbon condition `θ_{X*} = (θ_X)*`, a named Prop on the structures built above. -/
def RibbonLaw (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ) (LB : BraidingLaws T R)
    (c e : Fin (n + 1) → ℂ) (LD : DualLaws T c e) (θ : Fin (n + 1) → ℂ) (L : TwistLaws T R θ) :
    Prop :=
  letI := braidedOf R LB
  letI := rigidOf c e LD
  letI := balancedOf R LB θ L
  ∀ X : Obj T, (BalancedCategory.twist Xᘁ).hom = (BalancedCategory.twist X).homᘁ

/-- The ribbon structure, BUILT DIRECTLY from the balanced structure and `RibbonLaw`. -/
def ribbonOf (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ) (LB : BraidingLaws T R)
    (c e : Fin (n + 1) → ℂ) (LD : DualLaws T c e) (θ : Fin (n + 1) → ℂ) (L : TwistLaws T R θ)
    (h : RibbonLaw R LB c e LD θ L) :
    @RibbonCategory (Obj T) _ _ (braidedOf R LB) (rigidOf c e LD).toRightRigidCategory :=
  letI := braidedOf R LB
  letI := rigidOf c e LD
  { balancedOf R LB θ L with twist_rightDual := h }

end VerlindeLevelTwo.Skeletal
