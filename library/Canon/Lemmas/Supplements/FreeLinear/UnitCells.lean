/-
The unit with its half-braiding in the free linearisation of a monoidal bicategory.
-/
import Canon.Lemmas.Supplements.FreeLinear.HalfBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitorCells

/-!
# The cells around the unit in the free linearisation

The unit of a monoidal bicategory `M` passes an object through the two unitors.  The cells that make
this a half-braiding and the unitors 1-morphisms between half-braidings are pasted from the
structure of `M`, in the same way in `M` and in its free linearisation.

* `Supplements.FreeLinear.unitMonoidality_of`: the monoidality cells of the unit.
* `Supplements.FreeLinear.leftUnitorCell_of`, `Supplements.FreeLinear.rightUnitorCell_of`: the
  cells over the unitors.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions
open scoped CategoryTheory.Prod

namespace Supplements.FreeLinear

variable (k : Type w₀) [Field k] {B : Type u} [Bicategory.{w, v} B]

section Paste

variable {b c d p₁ p₂ p₃ p₄ p₅ : B}

set_option maxRecDepth 1000 in
/-- A comparison of threefold composites in the linearisation. -/
theorem unitPaste_of {l₁ : b ⟶ c} {a₁ : b ⟶ p₁} {l : p₁ ⟶ c} {i : c ⟶ p₂} {r : p₂ ⟶ c}
    {a₂ : p₂ ⟶ p₃} {r₂ : p₃ ⟶ c} {i₂ : c ⟶ p₃} {i₁ : c ⟶ p₄} {r₁ : p₄ ⟶ c} {a₃ : p₄ ⟶ p₅}
    {l₂ : p₅ ⟶ c} {h₁ : b ⟶ p₄} {h₂ : p₅ ⟶ p₃}
    (eL : l₁ ≅ a₁ ≫ l) (eR : r ≅ a₂ ≫ r₂) (eM : r₁ ≅ a₃ ≫ l₂) (ε : i ≫ r ≅ 𝟙 c)
    (u₂ : 𝟙 p₃ ≅ r₂ ≫ i₂) (u₁ : 𝟙 c ≅ i₁ ≫ r₁) (s₁ : h₁ ≅ l₁ ≫ i₁) (s₂ : h₂ ≅ l₂ ≫ i₂) :
    @unitPaste (TwoHull k B) _ b c p₁ p₂ p₃ p₄ p₅ l₁ a₁ l i r a₂ r₂ i₂ i₁ r₁ a₃ l₂ h₁ h₂
        (isoOf k eL) (isoOf k eR) (isoOf k eM) (isoOf k ε) (isoOf k u₂) (isoOf k u₁) (isoOf k s₁)
        (isoOf k s₂) = (isoOf k (unitPaste eL eR eM ε u₂ u₁ s₁ s₂) :) :=
  (rfl)

/-- A unitor in terms of another one, in the linearisation. -/
theorem changeUnitor_of {R : b ⟶ c} {A₁ : b ⟶ p₁} {L₁ : p₁ ⟶ c} {J : c ⟶ p₂} {R₁ : p₂ ⟶ c}
    {H : p₁ ⟶ p₂} {A₂ : p₂ ⟶ p₃} {r : p₃ ⟶ c} (eL : R ≅ A₁ ≫ L₁) (s : H ≅ L₁ ≫ J)
    (u : 𝟙 c ≅ J ≫ R₁) (eR : R₁ ≅ A₂ ≫ r) :
    @changeUnitor (TwoHull k B) _ b c p₁ p₂ p₃ R A₁ L₁ J R₁ H A₂ r (isoOf k eL) (isoOf k s)
        (isoOf k u) (isoOf k eR) = (isoOf k (changeUnitor eL s u eR) :) :=
  (rfl)

/-- The passage of a unitor in the linearisation. -/
theorem unitorPass_of {R : b ⟶ c} {P : b ⟶ p₁} {r : p₁ ⟶ c} {g : c ⟶ d} {G : p₁ ⟶ p₂}
    {q : p₂ ⟶ d} {O : p₂ ⟶ p₃} {L : p₃ ⟶ d} {F : b ⟶ p₃} (τ : R ≅ P ≫ r) (n : G ≫ q ≅ r ≫ g)
    (e : q ≅ O ≫ L) (κ : F ≅ P ≫ G ≫ O) :
    @unitorPass (TwoHull k B) _ b c d p₁ p₂ p₃ R P r g G q O L F (isoOf k τ) (isoOf k n)
        (isoOf k e) (isoOf k κ) = (isoOf k (unitorPass τ n e κ) :) :=
  (rfl)

end Paste

variable (M : MonoidalBicategory B)

/-- The monoidality cells of the unit in the linearisation. -/
theorem unitMonoidality_of :
    unitMonoidality (monoidal k M) = (monoidalityOf k (unitMonoidality M) :) :=
  funext fun (x : B) => funext fun (y : B) => unitPaste_of k (M.twoUnitors.lambda x y)
    (M.twoUnitors.rho x y) (M.twoUnitors.mu x y) (M.rInvHomId (M.tensorObj x y))
    ((tensorLeftBy M.toTensorAssociator x).mapUnitIso (M.rHomInvId y).symm)
    ((tensorRightBy M.toTensorAssociator y).mapUnitIso (M.rInvHomId x).symm)
    (rightComp _ _ y) (leftComp x _ _)

/-- The change of a right unitor in the linearisation. -/
theorem rightUnitorChange_of (a x : B) :
    rightUnitorChange (monoidal k M) a x = (isoOf k (rightUnitorChange M a x) :) :=
  changeUnitor_of k (M.twoUnitors.mu a x) (leftComp a _ _)
    ((tensorLeftBy M.toTensorAssociator a).mapUnitIso (M.rInvHomId x).symm)
    (afterInverse (M.assocCounitIso a x M.tensorUnit.unit) (M.twoUnitors.rho a x))

/-- The change of a left unitor in the linearisation. -/
theorem leftUnitorChange_of (a x : B) :
    leftUnitorChange (monoidal k M) a x = (isoOf k (leftUnitorChange M a x) :) :=
  changeUnitor_of k
    (afterInverse (M.assocCounitIso M.tensorUnit.unit x a) (M.twoUnitors.lambda x a))
    (rightComp _ _ a) ((tensorRightBy M.toTensorAssociator a).mapUnitIso (M.rInvHomId x).symm)
    (M.twoUnitors.mu x a)

variable {a : B} (g : BraidFamily M.toTensorAssociator a)

/-- The cells over a right unitor in the linearisation. -/
theorem rightUnitorCell_of :
    rightUnitorCell (monoidal k M) g = (cellOf k (rightUnitorCell M g) :) :=
  funext fun x => (congrArg (unitorPass · _ _ _) (rightUnitorChange_of k M a x)).trans
    (unitorPass_of k (rightUnitorChange M a x) (M.tensorUnit.rNat (g x)) (M.twoUnitors.rho x a)
      (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm))

/-- The cells over a left unitor in the linearisation. -/
theorem leftUnitorCell_of :
    leftUnitorCell (monoidal k M) g = (cellOf k (leftUnitorCell M g) :) :=
  funext fun x => (congrArg (unitorPass _ _ · _) (leftUnitorChange_of k M a x)).trans
    (unitorPass_of k (M.twoUnitors.lambda a x) (M.tensorUnit.lNat (g x)) (leftUnitorChange M a x)
      (Iso.refl _))

end Supplements.FreeLinear
