/-
The associativity cell of a module 2-functor read along the inverse associativities.
-/
import Canon.Lemmas.Bicategory.MateSquare
import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Action
import Canon.HigherFusion.FusionTwo.ModuleFunctor

/-!
# The lift cell of a module 2-functor

For a module 2-functor `F` the mate of `ω` compares the two ways from `a ▷ (b ▷ F m)` to
`F ((a ⊗ b) ▷ m)`: joining first and then commuting with `F`, or commuting twice and then joining.
It is natural in `a`, `b` and `m`.

* `FarTopology.Fusion.liftCell`: the cell.
* `FarTopology.Fusion.liftCell_naturality`: its law.
* `FarTopology.Fusion.squareComm_mate`: mates of natural cells are natural.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Squares

variable {B : Type u} [Bicategory.{w, v} B]

/-- Mates of cells that satisfy the modification law satisfy it. -/
theorem squareComm_mate {a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : B} {l₁ : a₁ ⟶ a₂} {r₁ : a₂ ⟶ a₁}
    {l₂ : b₁ ⟶ b₂} {r₂ : b₂ ⟶ b₁} {g : a₁ ⟶ b₁} {h : a₂ ⟶ b₂} {l₁' : a₁' ⟶ a₂'}
    {r₁' : a₂' ⟶ a₁'} {l₂' : b₁' ⟶ b₂'} {r₂' : b₂' ⟶ b₁'} {g' : a₁' ⟶ b₁'} {h' : a₂' ⟶ b₂'}
    {p : a₁ ⟶ a₁'} {q : b₁ ⟶ b₁'} {s : a₂ ⟶ a₂'} {t : b₂ ⟶ b₂'} {η : 𝟙 b₁ ≅ l₂ ≫ r₂}
    {η' : 𝟙 b₁' ≅ l₂' ≫ r₂'} {ε : r₁ ≫ l₁ ≅ 𝟙 a₂} {ε' : r₁' ≫ l₁' ≅ 𝟙 a₂'}
    {ω : g ≫ l₂ ≅ l₁ ≫ h} {ω' : g' ≫ l₂' ≅ l₁' ≫ h'} {NG : p ≫ g' ≅ g ≫ q}
    {NH : s ≫ h' ≅ h ≫ t} {NL₁ : p ≫ l₁' ≅ l₁ ≫ s} {NR₁ : s ≫ r₁' ≅ r₁ ≫ p}
    {NL₂ : q ≫ l₂' ≅ l₂ ≫ t} {NR₂ : t ≫ r₂' ≅ r₂ ≫ q}
    (hη : SquareComm (idNat q) (Bicategory.pasteNat NL₂ NR₂) η.hom η'.hom)
    (hε : SquareComm (Bicategory.pasteNat NR₁ NL₁) (idNat s) ε.hom ε'.hom)
    (hω : SquareComm (Bicategory.pasteNat NG NL₂) (Bicategory.pasteNat NL₁ NH) ω.hom ω'.hom) :
    SquareComm (Bicategory.pasteNat NR₁ NG) (Bicategory.pasteNat NH NR₂)
      (Bicategory.mateSquare η ε ω.symm).hom (Bicategory.mateSquare η' ε' ω'.symm).hom := by
  have h₁ := ((SquareComm.inv (ρ_ g) (ρ_ g') (SquareComm.rightUnitor_hom NG)).comp
    ((hη.whiskerLeft NG).comp ((SquareComm.associator_inv NG NL₂ NR₂).comp
      ((hω.whiskerRight NR₂).comp (SquareComm.associator_hom NL₁ NH NR₂)))))
  exact (h₁.whiskerLeft NR₁).comp ((SquareComm.associator_inv NR₁ NL₁ _).comp
    ((hε.whiskerRight _).comp (SquareComm.leftUnitor_hom _)))

end Squares

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

variable (A) in
/-- The naturality of the inverse associativity at three 1-morphisms. -/
abbrev actInvNat {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :=
  A.assoc.inv.naturality ((f ×ₘ g) ×ₘ x : ((a, b), m) ⟶ ((a', b'), m'))

/-- The law of a modification is the modification law of its components. -/
theorem squareComm_modAppIso {B₀ : Type u₁} [Bicategory.{w₁, v₁} B₀] {F G : B₀ ⥤ᵖ N}
    {σ τ : F ⟶ G} (Γ : σ ≅ τ) {x y : B₀} (f : x ⟶ y) :
    SquareComm (σ.naturality f) (τ.naturality f) (modAppIso Γ x).hom (modAppIso Γ y).hom :=
  Γ.hom.as.naturality f

/-- The unit of the associativity satisfies the modification law. -/
theorem assocUnit_squareComm {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b')
    (x : m ⟶ m') :
    SquareComm (idNat (A.actHom (MC.tensorHom f g) x))
      (pasteNat (A.assocNat f g x) (actInvNat A f g x))
      (modAppIso A.assoc.unit ((a, b), m)).hom (modAppIso A.assoc.unit ((a', b'), m')).hom := by
  have h := squareComm_modAppIso A.assoc.unit ((f ×ₘ g) ×ₘ x : ((a, b), m) ⟶ ((a', b'), m'))
  rw [naturality_comp_eq_pasteNat, naturality_id_eq_idNat'] at h
  exact h

/-- The counit of the associativity satisfies the modification law. -/
theorem assocCounit_squareComm {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b')
    (x : m ⟶ m') :
    SquareComm (pasteNat (actInvNat A f g x) (A.assocNat f g x))
      (idNat (A.actHom f (A.actHom g x)))
      (modAppIso A.assoc.counit ((a, b), m)).hom
      (modAppIso A.assoc.counit ((a', b'), m')).hom := by
  have h := squareComm_modAppIso A.assoc.counit ((f ×ₘ g) ×ₘ x : ((a, b), m) ⟶ ((a', b'), m'))
  rw [naturality_comp_eq_pasteNat, naturality_id_eq_idNat'] at h
  exact h

variable (F : ModuleTwoFunctor A B)

/-- The two ways from `a ▷ (b ▷ F m)` to `F ((a ⊗ b) ▷ m)`. -/
def liftCell (a b : C) (m : M) :
    B.assoc.inv.app ((a, b), F.obj m) ≫ F.χApp (MC.tensorObj a b) m ≅
      (B.actHom (𝟙 a) (F.χApp b m) ≫ F.χApp a (A.actObj b m)) ≫
        F.map (A.assoc.inv.app ((a, b), m)) :=
  mateSquare (F.toPseudofunctor.mapUnitIso (modAppIso A.assoc.unit ((a, b), m)))
    (modAppIso B.assoc.counit ((a, b), F.obj m)) (F.ω a b m).symm

/-- The image of the unit of the associativity satisfies the modification law. -/
theorem mapUnitIso_squareComm {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b')
    (x : m ⟶ m') :
    SquareComm (idNat (F.map (A.actHom (MC.tensorHom f g) x)))
      (pasteNat (F.toPseudofunctor.mapSquare (A.assocNat f g x))
        (F.toPseudofunctor.mapSquare (actInvNat A f g x)))
      (F.toPseudofunctor.mapUnitIso (modAppIso A.assoc.unit ((a, b), m))).hom
      (F.toPseudofunctor.mapUnitIso (modAppIso A.assoc.unit ((a', b'), m'))).hom :=
  (SquareComm.inv (F.mapId _) (F.mapId _) (SquareComm.mapId_hom F.toPseudofunctor _)).comp
    (((assocUnit_squareComm f g x).map F.toPseudofunctor).comp
      (SquareComm.mapComp_hom F.toPseudofunctor _ _))

/-- **The lift cell is natural** in the two objects and the point. -/
theorem liftCell_naturality {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :
    SquareComm (pasteNat (actInvNat B f g (F.map x)) (F.χNat (MC.tensorHom f g) x))
      (pasteNat (pasteNat (B.actNat (idNat f) (F.χNat g x)) (F.χNat f (A.actHom g x)))
        (F.toPseudofunctor.mapSquare (actInvNat A f g x)))
      (liftCell F a b m).hom (liftCell F a' b' m').hom :=
  squareComm_mate (mapUnitIso_squareComm F f g x) (assocCounit_squareComm f g (F.map x))
    (F.ω_naturality f g x)

end FarTopology.Fusion

end
