import Canon.Models.KarBicategory
import Canon.Models.CondensationStar
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

universe w v u

open CategoryTheory

namespace KarCondensation.SigmaVec

open Bicategory Idempotents

section Plumbing

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- Whiskering on the left by `f` is injective on 2-morphisms when some `g` has `g ≫ f ≅ 𝟙`. -/
theorem whiskerLeft_injective_of_iso {f : a ⟶ b} {g : b ⟶ a} (ε : g ≫ f ≅ 𝟙 b)
    {h h' : b ⟶ c} {x y : h ⟶ h'} (hxy : f ◁ x = f ◁ y) : x = y := by
  have h1 : (g ≫ f) ◁ x = (g ≫ f) ◁ y := by rw [comp_whiskerLeft, comp_whiskerLeft, hxy]
  have h2 : 𝟙 b ◁ x = 𝟙 b ◁ y := by
    rw [← cancel_epi (ε.hom ▷ h), ← whisker_exchange, ← whisker_exchange, h1]
  rwa [id_whiskerLeft, id_whiskerLeft, cancel_epi, cancel_mono] at h2

/-- Whiskering on the right by `g` is injective on 2-morphisms when some `f` has `g ≫ f ≅ 𝟙`. -/
theorem whiskerRight_injective_of_iso {f : a ⟶ b} {g : b ⟶ a} (ε : g ≫ f ≅ 𝟙 b)
    {h h' : c ⟶ b} {x y : h ⟶ h'} (hxy : x ▷ g = y ▷ g) : x = y := by
  have h1 : x ▷ (g ≫ f) = y ▷ (g ≫ f) := by rw [whiskerRight_comp, whiskerRight_comp, hxy]
  have h2 : x ▷ 𝟙 b = y ▷ 𝟙 b := by
    rw [← cancel_epi (h ◁ ε.hom), whisker_exchange, whisker_exchange, h1]
  rwa [whiskerRight_id, whiskerRight_id, cancel_epi, cancel_mono] at h2

/-- Transport of a 2-endomorphism `θ` of `𝟙 a` to one of `𝟙 b` along an equivalence
`e : a ≌ b`: `𝟙 b ≅ e.inv ≫ e.hom`, then `e.inv ◁ (θ ▷ e.hom)` (up to unitors), then back. -/
def transEnd (e : a ≌ b) (θ : 𝟙 a ⟶ 𝟙 a) : 𝟙 b ⟶ 𝟙 b :=
  e.counit.inv ≫ e.inv ◁ ((λ_ e.hom).inv ≫ θ ▷ e.hom ≫ (λ_ e.hom).hom) ≫ e.counit.hom

/-- Transport along an equivalence respects composition of 2-endomorphisms of `𝟙`. -/
theorem transEnd_comp (e : a ≌ b) (θ θ' : 𝟙 a ⟶ 𝟙 a) :
    transEnd e (θ ≫ θ') = transEnd e θ ≫ transEnd e θ' := by
  simp only [transEnd, Category.assoc, ← whiskerLeft_comp_assoc,
    comp_whiskerRight, Iso.hom_inv_id_assoc]

/-- Transport along an equivalence is injective on 2-endomorphisms of `𝟙`. -/
theorem transEnd_injective (e : a ≌ b) : Function.Injective (transEnd e) := by
  intro θ θ' h
  rw [transEnd, transEnd, cancel_epi, cancel_mono] at h
  have h' := whiskerLeft_injective_of_iso e.unit.symm h
  rw [cancel_epi, cancel_mono] at h'
  exact whiskerRight_injective_of_iso e.unit.symm h'

/-- If `𝟙 a` has three distinct idempotent 2-endomorphisms and `𝟙 b` at most two, then `a` and
`b` are not equivalent: transport along an equivalence is injective and keeps idempotents. -/
theorem isEmpty_equivalence_of_idempotents
    (x y z : 𝟙 a ⟶ 𝟙 a) (hx : x ≫ x = x) (hy : y ≫ y = y) (hz : z ≫ z = z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hb : ∀ x y z : 𝟙 b ⟶ 𝟙 b, x ≫ x = x → y ≫ y = y → z ≫ z = z → x = y ∨ y = z ∨ x = z) :
    IsEmpty (a ≌ b) := by
  refine ⟨fun e => ?_⟩
  have idem : ∀ t : 𝟙 a ⟶ 𝟙 a, t ≫ t = t → transEnd e t ≫ transEnd e t = transEnd e t :=
    fun t ht => by rw [← transEnd_comp, ht]
  rcases hb _ _ _ (idem x hx) (idem y hy) (idem z hz) with h | h | h
  · exact hxy (transEnd_injective e h)
  · exact hyz (transEnd_injective e h)
  · exact hxz (transEnd_injective e h)

/-- The relative idempotent of the composite `fromStar P ∘ toStar P` (on `⋆`'s side) is
`mul ≫ comul` on `P.e ≫ P.e`: it is the right Frobenius law. -/
theorem relIdem_fromStar_toStar (P : KarObj B) :
    @Eq (P.e ≫ P.e ⟶ P.e ≫ P.e) (CondBimod.relIdem (fromStar P) (toStar P))
      (P.m.mul ≫ P.m.comul) :=
  P.m.frobenius_right

/-- An isomorphism of condensation bimodules gives an isomorphism of the underlying
1-morphisms of `𝓑`. -/
def isoX {P Q : KarObj B} {M N : CondBimod P Q} (i : M ≅ N) : M.X ≅ N.X where
  hom := i.hom.hom
  inv := i.inv.hom
  hom_inv_id := congrArg CondBimod.Hom.hom i.hom_inv_id
  inv_hom_id := congrArg CondBimod.Hom.hom i.inv_hom_id

/-- If `Y` is the image of an idempotent `π ≫ ι = m ≫ d` on `X` and `d ≫ m = 𝟙 E`, then
`ι ≫ m : Y ⟶ E` is an isomorphism with inverse `d ≫ π`. -/
def retractIso {C : Type*} [Category C] {X Y E : C} (π : X ⟶ Y) (ι : Y ⟶ X) (m : X ⟶ E)
    (d : E ⟶ X) (h₁ : ι ≫ π = 𝟙 Y) (h₂ : π ≫ ι = m ≫ d) (h₃ : d ≫ m = 𝟙 E) : Y ≅ E where
  hom := ι ≫ m
  inv := d ≫ π
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc m, ← h₂, Category.assoc, reassoc_of% h₁, h₁]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc π, h₂, Category.assoc, ← Category.assoc d, h₃,
      Category.id_comp]

variable [HomSplitting B]

/-- The underlying 1-morphism of the composite `fromStar P ∘ toStar P : ⋆ ⟶ ⋆` is `P.e`:
`compι ≫ mul` and `comul ≫ compπ` are inverse, since the relative idempotent is
`mul ≫ comul` and `comul ≫ mul = 𝟙`. -/
noncomputable def fromToIso (P : KarObj B) : CondBimod.compX (fromStar P) (toStar P) ≅ P.e :=
  retractIso (CondBimod.compπ (fromStar P) (toStar P)) (CondBimod.compι (fromStar P) (toStar P))
    P.m.mul P.m.comul (CondBimod.compι_compπ _ _)
    ((CondBimod.compπ_compι _ _).trans (relIdem_fromStar_toStar P)) P.m.comul_mul

end Plumbing

section Morita

variable {B : Type u} [Bicategory.{w, v} B] {X Y : B} (c : Bicategory.Condensation X Y)

/-- The induced multiplication is associative: the two retractions act on disjoint factors. -/
theorem condensation_mul_assoc :
    (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).inv ≫ c.mul ▷ (c.f ≫ c.g) ≫ c.mul =
      (c.f ≫ c.g) ◁ c.mul ≫ c.mul := by
  calc _ = 𝟙 _ ⊗≫ c.f ◁ ((c.retract.r ▷ (c.g ≫ c.f) ≫ 𝟙 Y ◁ c.retract.r) ▷ c.g) ⊗≫ 𝟙 _ := by
        unfold Condensation.mul
        bicategory
    _ = 𝟙 _ ⊗≫ c.f ◁ (((c.g ≫ c.f) ◁ c.retract.r ≫ c.retract.r ▷ 𝟙 Y) ▷ c.g) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        unfold Condensation.mul
        bicategory

/-- The induced comultiplication is a map of right modules: the section and the retraction act
on disjoint factors. -/
theorem condensation_frobenius_right :
    c.comul ▷ (c.f ≫ c.g) ≫ (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).hom ≫
      (c.f ≫ c.g) ◁ c.mul = c.mul ≫ c.comul := by
  calc _ = 𝟙 _ ⊗≫ c.f ◁ ((c.retract.i ▷ (c.g ≫ c.f) ≫ (c.g ≫ c.f) ◁ c.retract.r) ▷ c.g) ⊗≫
        𝟙 _ := by
        unfold Condensation.mul Condensation.comul
        bicategory
    _ = 𝟙 _ ⊗≫ c.f ◁ ((𝟙 Y ◁ c.retract.r ≫ c.retract.i ▷ 𝟙 Y) ▷ c.g) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        unfold Condensation.mul Condensation.comul
        bicategory

/-- The induced comultiplication is a map of left modules. -/
theorem condensation_frobenius_left :
    (c.f ≫ c.g) ◁ c.comul ≫ (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).inv ≫
      c.mul ▷ (c.f ≫ c.g) = c.mul ≫ c.comul := by
  calc _ = 𝟙 _ ⊗≫ c.f ◁ (((c.g ≫ c.f) ◁ c.retract.i ≫ c.retract.r ▷ (c.g ≫ c.f)) ▷ c.g) ⊗≫
        𝟙 _ := by
        unfold Condensation.mul Condensation.comul
        bicategory
    _ = 𝟙 _ ⊗≫ c.f ◁ ((c.retract.r ▷ 𝟙 Y ≫ 𝟙 Y ◁ c.retract.i) ▷ c.g) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        unfold Condensation.mul Condensation.comul
        bicategory

/-- The induced comultiplication is a section of the induced multiplication. -/
theorem condensation_comul_mul : c.comul ≫ c.mul = 𝟙 (c.f ≫ c.g) := by
  calc _ = 𝟙 _ ⊗≫ c.f ◁ ((c.retract.i ≫ c.retract.r) ▷ c.g) ⊗≫ 𝟙 _ := by
        unfold Condensation.mul Condensation.comul
        bicategory
    _ = _ := by
        rw [c.retract.retract]
        bicategory

/-- The condensation monad on `c.f ≫ c.g` induced by a condensation `c : X ↪ Y`, with Canon's
`Condensation.mul` and `Condensation.comul`. -/
abbrev condMonad : CondensationMonad (c.f ≫ c.g) where
  mul := c.mul
  comul := c.comul
  mul_assoc := condensation_mul_assoc c
  frobenius_right := condensation_frobenius_right c
  frobenius_left := condensation_frobenius_left c
  comul_mul := condensation_comul_mul c

/-- The object of `Kar(𝓑)` of the condensation monad induced by `c : X ↪ Y`. -/
abbrev condObj : KarObj B :=
  ⟨X, c.f ≫ c.g, condMonad c⟩

/-- The bimodule `condObj c → ⋆_Y` on `c.f`: on the left, `f ≫ g` acts through the retraction
`g ≫ f ⟶ 𝟙` and coacts through the section; on the right, unitors. -/
abbrev condF : CondBimod (condObj c) (star Y) where
  X := c.f
  actL := (α_ c.f c.g c.f).hom ≫ c.f ◁ c.retract.r ≫ (ρ_ c.f).hom
  coactL := (ρ_ c.f).inv ≫ c.f ◁ c.retract.i ≫ (α_ c.f c.g c.f).inv
  actR := (ρ_ c.f).hom
  coactR := (ρ_ c.f).inv
  coactL_actL := by
    calc _ = 𝟙 _ ⊗≫ c.f ◁ (c.retract.i ≫ c.retract.r) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by
        rw [c.retract.retract]
        bicategory
  coactR_actR := Iso.inv_hom_id _
  mul_actL := by
    change c.mul ▷ c.f ≫ _ = _
    calc _ = 𝟙 _ ⊗≫ c.f ◁ (c.retract.r ▷ (c.g ≫ c.f) ≫ 𝟙 Y ◁ c.retract.r) ⊗≫ 𝟙 _ := by
          unfold Condensation.mul
          bicategory
      _ = 𝟙 _ ⊗≫ c.f ◁ ((c.g ≫ c.f) ◁ c.retract.r ≫ c.retract.r ▷ 𝟙 Y) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by bicategory
  actR_mul := by bicategory
  coactL_comul := by
    change _ = _ ≫ c.comul ▷ c.f ≫ _
    calc _ = 𝟙 _ ⊗≫ c.f ◁ (c.retract.i ▷ 𝟙 Y ≫ (c.g ≫ c.f) ◁ c.retract.i) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ c.f ◁ (𝟙 Y ◁ c.retract.i ≫ c.retract.i ▷ (c.g ≫ c.f)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by
          unfold Condensation.comul
          bicategory
  actL_coactL := by
    change _ = _ ≫ _ ≫ c.mul ▷ c.f
    calc _ = 𝟙 _ ⊗≫ c.f ◁ (c.retract.r ▷ 𝟙 Y ≫ 𝟙 Y ◁ c.retract.i) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ c.f ◁ ((c.g ≫ c.f) ◁ c.retract.i ≫ c.retract.r ▷ (c.g ≫ c.f)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by
          unfold Condensation.mul
          bicategory
  coactR_comul := by bicategory
  actR_coactR := by bicategory
  actL_actR := by bicategory

/-- The bimodule `⋆_Y → condObj c` on `c.g`: on the left, unitors; on the right, `f ≫ g` acts
through the retraction `g ≫ f ⟶ 𝟙` and coacts through the section. -/
abbrev condG : CondBimod (star Y) (condObj c) where
  X := c.g
  actL := (λ_ c.g).hom
  coactL := (λ_ c.g).inv
  actR := (α_ c.g c.f c.g).inv ≫ c.retract.r ▷ c.g ≫ (λ_ c.g).hom
  coactR := (λ_ c.g).inv ≫ c.retract.i ▷ c.g ≫ (α_ c.g c.f c.g).hom
  coactL_actL := Iso.inv_hom_id _
  coactR_actR := by
    calc _ = 𝟙 _ ⊗≫ (c.retract.i ≫ c.retract.r) ▷ c.g ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by
        rw [c.retract.retract]
        bicategory
  mul_actL := by bicategory
  actR_mul := by
    change c.g ◁ c.mul ≫ _ = _
    calc _ = 𝟙 _ ⊗≫ ((c.g ≫ c.f) ◁ c.retract.r ≫ c.retract.r ▷ 𝟙 Y) ▷ c.g ⊗≫ 𝟙 _ := by
          unfold Condensation.mul
          bicategory
      _ = 𝟙 _ ⊗≫ (c.retract.r ▷ (c.g ≫ c.f) ≫ 𝟙 Y ◁ c.retract.r) ▷ c.g ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by bicategory
  coactL_comul := by bicategory
  coactR_comul := by
    change _ = _ ≫ c.g ◁ c.comul ≫ _
    calc _ = 𝟙 _ ⊗≫ (𝟙 Y ◁ c.retract.i ≫ c.retract.i ▷ (c.g ≫ c.f)) ▷ c.g ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (c.retract.i ▷ 𝟙 Y ≫ (c.g ≫ c.f) ◁ c.retract.i) ▷ c.g ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by
          unfold Condensation.comul
          bicategory
  actL_coactL := by bicategory
  actR_coactR := by
    change _ = _ ≫ _ ≫ c.g ◁ c.mul
    calc _ = 𝟙 _ ⊗≫ (𝟙 Y ◁ c.retract.r ≫ c.retract.i ▷ 𝟙 Y) ▷ c.g ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (c.retract.i ▷ (c.g ≫ c.f) ≫ (c.g ≫ c.f) ◁ c.retract.r) ▷ c.g ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by
          unfold Condensation.mul
          bicategory
  actL_actR := by bicategory

/-- The relative idempotent of `condG c ∘ condF c` (through `condObj c`) is `r ≫ i`: the section
inserted on the left commutes with the retraction on the right. -/
theorem relIdem_condG_condF :
    @Eq (c.g ≫ c.f ⟶ c.g ≫ c.f) (CondBimod.relIdem (condG c) (condF c))
      (c.retract.r ≫ c.retract.i) := by
  calc _ = 𝟙 _ ⊗≫ (c.retract.i ▷ (c.g ≫ c.f) ≫ (c.g ≫ c.f) ◁ c.retract.r) ⊗≫ 𝟙 _ := by
        unfold CondBimod.relIdem
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Y ◁ c.retract.r ≫ c.retract.i ▷ 𝟙 Y) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- A 2-cell of `Kar(𝓑)` whose underlying 2-morphism has an inverse `ψ` is an isomorphism:
`ψ` commutes with the actions too. -/
def isoOfHomInv {P Q : KarObj B} {M N : CondBimod P Q} (φ : M ⟶ N) (ψ : N.X ⟶ M.X)
    (h₁ : φ.hom ≫ ψ = 𝟙 M.X) (h₂ : ψ ≫ φ.hom = 𝟙 N.X) : M ≅ N where
  hom := φ
  inv :=
    { hom := ψ
      actL := by
        calc N.actL ≫ ψ = P.e ◁ ψ ≫ P.e ◁ φ.hom ≫ N.actL ≫ ψ := by
              rw [← whiskerLeft_comp_assoc, h₂, whiskerLeft_id, Category.id_comp]
          _ = P.e ◁ ψ ≫ M.actL := by rw [← φ.actL_assoc, h₁, Category.comp_id]
      actR := by
        calc N.actR ≫ ψ = ψ ▷ Q.e ≫ φ.hom ▷ Q.e ≫ N.actR ≫ ψ := by
              rw [← comp_whiskerRight_assoc, h₂, id_whiskerRight, Category.id_comp]
          _ = ψ ▷ Q.e ≫ M.actR := by rw [← φ.actR_assoc, h₁, Category.comp_id] }
  hom_inv_id := CondBimod.hom_ext h₁
  inv_hom_id := CondBimod.hom_ext h₂

/-- Free-variable chase for the unit, left side: if `π ≫ ι = 𝟙` and
`m = α⁻¹ ≫ A ▷ g`, then `m ≫ π = e ◁ π ≫ (e ◁ ι ≫ α⁻¹ ≫ A ▷ g ≫ π)`. -/
theorem unit_chase_left {a b d : B} {e : a ⟶ a} {f : a ⟶ b} {g : b ⟶ d} {C : a ⟶ d}
    {π : f ≫ g ⟶ C} {ι : C ⟶ f ≫ g} (hπι : π ≫ ι = 𝟙 _) {m : e ≫ f ≫ g ⟶ f ≫ g}
    {A : e ≫ f ⟶ f} (hm : m = (α_ e f g).inv ≫ A ▷ g) :
    m ≫ π = e ◁ π ≫ e ◁ ι ≫ (α_ e f g).inv ≫ A ▷ g ≫ π := by
  rw [← whiskerLeft_comp_assoc, hπι, whiskerLeft_id, Category.id_comp, hm, Category.assoc]

/-- Free-variable chase for the unit, right side: if `π ≫ ι = 𝟙` and `m = α ≫ f ◁ A`, then
`m ≫ π = π ▷ e ≫ (ι ▷ e ≫ α ≫ f ◁ A ≫ π)`. -/
theorem unit_chase_right {a b d : B} {e : d ⟶ d} {f : a ⟶ b} {g : b ⟶ d} {C : a ⟶ d}
    {π : f ≫ g ⟶ C} {ι : C ⟶ f ≫ g} (hπι : π ≫ ι = 𝟙 _) {m : (f ≫ g) ≫ e ⟶ f ≫ g}
    {A : g ≫ e ⟶ g} (hm : m = (α_ f g e).hom ≫ f ◁ A) :
    m ≫ π = π ▷ e ≫ ι ▷ e ≫ (α_ f g e).hom ≫ f ◁ A ≫ π := by
  rw [← comp_whiskerRight_assoc, hπι, id_whiskerRight, Category.id_comp, hm, Category.assoc]

/-- Free-variable chase for the counit, left side: if `π ≫ ι ≫ r = r` and
`α⁻¹ ≫ A ▷ f ≫ r = e ◁ r ≫ N`, then `(e ◁ ι ≫ α⁻¹ ≫ A ▷ f ≫ π) ≫ ι ≫ r = e ◁ (ι ≫ r) ≫ N`. -/
theorem counit_chase_left {a b : B} {e : a ⟶ a} {g : a ⟶ b} {f : b ⟶ a} {C u : a ⟶ a}
    {π : g ≫ f ⟶ C} {ι : C ⟶ g ≫ f} {r : g ≫ f ⟶ u} (key : π ≫ ι ≫ r = r)
    {A : e ≫ g ⟶ g} {N : e ≫ u ⟶ u} (hA : (α_ e g f).inv ≫ A ▷ f ≫ r = e ◁ r ≫ N) :
    (e ◁ ι ≫ (α_ e g f).inv ≫ A ▷ f ≫ π) ≫ ι ≫ r = e ◁ (ι ≫ r) ≫ N := by
  rw [Category.assoc, Category.assoc, Category.assoc, key, hA, whiskerLeft_comp, Category.assoc]

/-- Free-variable chase for the counit, right side: if `π ≫ ι ≫ r = r` and
`α ≫ g ◁ A ≫ r = r ▷ e ≫ N`, then `(ι ▷ e ≫ α ≫ g ◁ A ≫ π) ≫ ι ≫ r = (ι ≫ r) ▷ e ≫ N`. -/
theorem counit_chase_right {a b : B} {e : a ⟶ a} {g : a ⟶ b} {f : b ⟶ a} {C u : a ⟶ a}
    {π : g ≫ f ⟶ C} {ι : C ⟶ g ≫ f} {r : g ≫ f ⟶ u} (key : π ≫ ι ≫ r = r)
    {A : f ≫ e ⟶ f} {N : u ≫ e ⟶ u} (hA : (α_ g f e).hom ≫ g ◁ A ≫ r = r ▷ e ≫ N) :
    (ι ▷ e ≫ (α_ g f e).hom ≫ g ◁ A ≫ π) ≫ ι ≫ r = (ι ≫ r) ▷ e ≫ N := by
  rw [Category.assoc, Category.assoc, Category.assoc, key, hA, comp_whiskerRight,
    Category.assoc]

/-- The induced multiplication, read as the left action of `condF c` whiskered by `g`. -/
theorem condensation_mul_eq_left : c.mul = (α_ (c.f ≫ c.g) c.f c.g).inv ≫
    ((α_ c.f c.g c.f).hom ≫ c.f ◁ c.retract.r ≫ (ρ_ c.f).hom) ▷ c.g := by
  unfold Condensation.mul
  bicategory

/-- The induced multiplication, read as `f` whiskering the right action of `condG c`. -/
theorem condensation_mul_eq_right : c.mul = (α_ c.f c.g (c.f ≫ c.g)).hom ≫
    c.f ◁ ((α_ c.g c.f c.g).inv ≫ c.retract.r ▷ c.g ≫ (λ_ c.g).hom) := by
  unfold Condensation.mul
  bicategory

variable [HomSplitting B]

/-- The projection `f ≫ g ⟶ compX` as a 2-cell `𝟙 (condObj c) ⟶ condF c ≫ condG c`. -/
noncomputable def condUnitHom :
    CondBimod.regular (condObj c) ⟶ CondBimod.comp (condF c) (condG c) where
  hom := CondBimod.compπ (condF c) (condG c)
  actL := unit_chase_left (CondBimod.compπ_compι_star (condF c) (condG c))
    (condensation_mul_eq_left c)
  actR := unit_chase_right (CondBimod.compπ_compι_star (condF c) (condG c))
    (condensation_mul_eq_right c)

/-- The unit `𝟙 (condObj c) ≅ condF c ≫ condG c`: through `⋆_Y` the composite is `f ≫ g` itself
(`compStarIso`). -/
noncomputable def condUnit :
    CondBimod.regular (condObj c) ≅ CondBimod.comp (condF c) (condG c) :=
  isoOfHomInv (condUnitHom c) (CondBimod.compι (condF c) (condG c))
    (CondBimod.compπ_compι_star (condF c) (condG c))
    (CondBimod.compι_compπ _ _)

/-- The underlying isomorphism of the counit: `compX (condG c) (condF c) ≅ 𝟙 Y`, by `ι ≫ r`
with inverse `i ≫ π`, since the relative idempotent is `r ≫ i`. -/
noncomputable def condCounitX : CondBimod.compX (condG c) (condF c) ≅ 𝟙 Y :=
  retractIso (CondBimod.compπ (condG c) (condF c)) (CondBimod.compι (condG c) (condF c))
    c.retract.r c.retract.i (CondBimod.compι_compπ _ _)
    ((CondBimod.compπ_compι _ _).trans (relIdem_condG_condF c)) c.retract.retract

/-- `π ≫ ι ≫ r = r` for the composite `condG c ∘ condF c`. -/
theorem compπ_compι_r :
    CondBimod.compπ (condG c) (condF c) ≫ CondBimod.compι (condG c) (condF c) ≫
      c.retract.r = c.retract.r := by
  rw [← Category.assoc, CondBimod.compπ_compι]
  erw [relIdem_condG_condF]
  rw [Category.assoc, c.retract.retract, Category.comp_id]

/-- The counit `condG c ≫ condF c ⟶ 𝟙 ⋆_Y` as a 2-cell: `ι ≫ r`. -/
noncomputable def condCounitHom :
    CondBimod.comp (condG c) (condF c) ⟶ CondBimod.regular (star Y) where
  hom := (condCounitX c).hom
  actL := counit_chase_left (compπ_compι_r c) (N := (λ_ (𝟙 Y)).hom) (by bicategory)
  actR := counit_chase_right (compπ_compι_r c) (N := (λ_ (𝟙 Y)).hom) (by bicategory)

/-- The counit `condG c ≫ condF c ≅ 𝟙 ⋆_Y`. -/
noncomputable def condCounit : CondBimod.comp (condG c) (condF c) ≅ CondBimod.regular (star Y) :=
  isoOfHomInv (condCounitHom c) (condCounitX c).inv (condCounitX c).hom_inv_id
    (condCounitX c).inv_hom_id

/-- **Morita invariance in `Kar(𝓑)`.** The object of the condensation monad induced by a
condensation `c : X ↪ Y` is equivalent to the base point `⋆_Y`, by `condF c` and `condG c`. -/
noncomputable def condObjEquiv : condObj c ≌ star Y :=
  Equivalence.mkOfAdjointifyCounit (f := condF c) (g := condG c) (condUnit c) (condCounit c)

end Morita

open MonoidalCategory TensorProduct

/-- The `ℚ`-module `ℚ × ℚ` as an object of `ModuleCat ℚ`. -/
abbrev Q2 : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

/-- The first idempotent `e₁ = (1, 0)` of `ℚ × ℚ`. -/
def e₁ : ℚ × ℚ := (1, 0)

/-- The second idempotent `e₂ = (0, 1)` of `ℚ × ℚ`. -/
def e₂ : ℚ × ℚ := (0, 1)

/-- The multiplication `Q2 ⊗ Q2 ⟶ Q2` of the algebra `ℚ × ℚ`: `eᵢ ⊗ eⱼ ↦ δᵢⱼ eᵢ`. -/
noncomputable def mulQ : Q2 ⊗ Q2 ⟶ Q2 :=
  ModuleCat.ofHom (LinearMap.mul' ℚ (ℚ × ℚ))

/-- The multiplication is associative. -/
theorem mulQ_assoc : (α_ Q2 Q2 Q2).inv ≫ mulQ ▷ Q2 ≫ mulQ = Q2 ◁ mulQ ≫ mulQ := by
  refine ModuleCat.hom_ext (TensorProduct.ext_threefold' fun x y z => ?_)
  exact mul_assoc x y z

/-- The value of `mulQ` on `x ⊗ y` is the product `x y`. -/
theorem mulQ_tmul (x y : ℚ × ℚ) : mulQ.hom (x ⊗ₜ[ℚ] y) = x * y :=
  rfl

/-- Multiplying by `e₁` on the right keeps the first coordinate: `x e₁ = x₁ e₁`. -/
theorem mul_e₁ (x : ℚ × ℚ) : x * e₁ = x.1 • e₁ := by
  refine Prod.ext ?_ ?_ <;>
    simp only [e₁, Prod.fst_mul, Prod.snd_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      mul_zero]

/-- Multiplying by `e₂` on the right keeps the second coordinate: `x e₂ = x₂ e₂`. -/
theorem mul_e₂ (x : ℚ × ℚ) : x * e₂ = x.2 • e₂ := by
  refine Prod.ext ?_ ?_ <;>
    simp only [e₂, Prod.fst_mul, Prod.snd_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      mul_zero]

/-- Multiplying by `e₁` on the left keeps the first coordinate: `e₁ x = x₁ e₁`. -/
theorem e₁_mul (x : ℚ × ℚ) : e₁ * x = x.1 • e₁ := by
  rw [mul_comm, mul_e₁]

/-- Multiplying by `e₂` on the left keeps the second coordinate: `e₂ x = x₂ e₂`. -/
theorem e₂_mul (x : ℚ × ℚ) : e₂ * x = x.2 • e₂ := by
  rw [mul_comm, mul_e₂]

/-- The linear map `x ↦ x₁ (e₁ ⊗ e₁) + x₂ (e₂ ⊗ e₂)`, that is `eᵢ ↦ eᵢ ⊗ eᵢ`. -/
noncomputable def secLin : ℚ × ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) :=
  (LinearMap.fst ℚ ℚ ℚ).smulRight (e₁ ⊗ₜ[ℚ] e₁) + (LinearMap.snd ℚ ℚ ℚ).smulRight (e₂ ⊗ₜ[ℚ] e₂)

/-- The value of `secLin` at `x` is `x₁ (e₁ ⊗ e₁) + x₂ (e₂ ⊗ e₂)`. -/
theorem secLin_apply (x : ℚ × ℚ) : secLin x = x.1 • (e₁ ⊗ₜ[ℚ] e₁) + x.2 • (e₂ ⊗ₜ[ℚ] e₂) :=
  rfl

/-- `secLin` is a section of the multiplication of `ℚ × ℚ`. -/
theorem mul'_comp_secLin : LinearMap.mul' ℚ (ℚ × ℚ) ∘ₗ secLin = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, secLin_apply, map_add, map_smul, map_smul, LinearMap.mul'_apply,
    LinearMap.mul'_apply, mul_e₁, mul_e₂, LinearMap.id_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [e₁, e₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add]

/-- `secLin` is a map of left `ℚ × ℚ`-modules: `x ⊗ s(y)`, multiplied in the first two factors,
is `s(x y)`. -/
theorem secLin_left :
    LinearMap.rTensor (ℚ × ℚ) (LinearMap.mul' ℚ (ℚ × ℚ)) ∘ₗ
      (TensorProduct.assoc ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ)).symm.toLinearMap ∘ₗ
      LinearMap.lTensor (ℚ × ℚ) secLin = secLin ∘ₗ LinearMap.mul' ℚ (ℚ × ℚ) := by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    secLin_apply, tmul_add, tmul_smul, tmul_smul, map_add, map_smul, map_smul,
    LinearEquiv.coe_coe, assoc_symm_tmul, assoc_symm_tmul, map_add, map_smul, map_smul,
    LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply,
    LinearMap.mul'_apply, mul_e₁, mul_e₂, smul_tmul', smul_tmul', secLin_apply, Prod.fst_mul,
    Prod.snd_mul, smul_smul, smul_smul, mul_comm x.1, mul_comm x.2, smul_tmul', smul_tmul']

/-- `secLin` is a map of right `ℚ × ℚ`-modules: `s(x) ⊗ y`, multiplied in the last two factors,
is `s(x y)`. -/
theorem secLin_right :
    LinearMap.lTensor (ℚ × ℚ) (LinearMap.mul' ℚ (ℚ × ℚ)) ∘ₗ
      (TensorProduct.assoc ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ)).toLinearMap ∘ₗ
      LinearMap.rTensor (ℚ × ℚ) secLin = secLin ∘ₗ LinearMap.mul' ℚ (ℚ × ℚ) := by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    secLin_apply, add_tmul, ← smul_tmul', ← smul_tmul', map_add, map_smul, map_smul,
    LinearEquiv.coe_coe, assoc_tmul, assoc_tmul, map_add, map_smul, map_smul,
    LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply,
    LinearMap.mul'_apply, e₁_mul, e₂_mul, tmul_smul, tmul_smul, secLin_apply, Prod.fst_mul,
    Prod.snd_mul, smul_smul, smul_smul]

/-- The comultiplication `Q2 ⟶ Q2 ⊗ Q2` of `ℚ × ℚ`: `eᵢ ↦ eᵢ ⊗ eᵢ`. -/
noncomputable def comulQ : Q2 ⟶ Q2 ⊗ Q2 :=
  ModuleCat.ofHom secLin

/-- The comultiplication is a map of right modules (a Frobenius law). -/
theorem comulQ_frobenius_right :
    comulQ ▷ Q2 ≫ (α_ Q2 Q2 Q2).hom ≫ Q2 ◁ mulQ = mulQ ≫ comulQ :=
  ModuleCat.hom_ext secLin_right

/-- The comultiplication is a map of left modules (a Frobenius law). -/
theorem comulQ_frobenius_left :
    Q2 ◁ comulQ ≫ (α_ Q2 Q2 Q2).inv ≫ mulQ ▷ Q2 = mulQ ≫ comulQ :=
  ModuleCat.hom_ext secLin_left

/-- The comultiplication is a section of the multiplication. -/
theorem comulQ_mulQ : comulQ ≫ mulQ = 𝟙 Q2 :=
  ModuleCat.hom_ext mul'_comp_secLin

/-- The delooping `B Vec` of `Vec = ModuleCat ℚ`: one object, 1-morphisms the `ℚ`-modules,
composition the tensor product. -/
abbrev BVec : Type := MonoidalSingleObj (ModuleCat.{0} ℚ)

/-- The one object of `B Vec`. -/
abbrev pt : BVec := MonoidalSingleObj.star _

/-- Every hom category of `B Vec` is `ModuleCat ℚ`, which is abelian, hence idempotent
complete. -/
instance isIdempotentComplete_hom (a b : BVec) : IsIdempotentComplete (a ⟶ b) :=
  isIdempotentComplete_of_abelian (ModuleCat.{0} ℚ)

/-- The 1-morphism `ℚ × ℚ : pt ⟶ pt` of `B Vec`. -/
abbrev Ev : pt ⟶ pt := Q2

/-- The condensation monad on the 1-morphism `ℚ × ℚ : pt ⟶ pt` of `B Vec`: multiplication
`eᵢ ⊗ eⱼ ↦ δᵢⱼ eᵢ`, comultiplication `eᵢ ↦ eᵢ ⊗ eᵢ`. -/
noncomputable def ratSqMonad : CondensationMonad Ev where
  mul := mulQ
  comul := comulQ
  mul_assoc := mulQ_assoc
  frobenius_right := comulQ_frobenius_right
  frobenius_left := comulQ_frobenius_left
  comul_mul := comulQ_mulQ

/-- The object `ℚ × ℚ` of `Kar(B Vec) = Σ Vec`: the condensation monad `ratSqMonad` on the
one object of `B Vec`. -/
noncomputable def ratSq : KarObj BVec :=
  ⟨pt, Ev, ratSqMonad⟩

/-- The base point `⋆` of `Kar(B Vec)`: the unit monad on `𝟙 pt = ℚ`. -/
abbrev starV : KarObj BVec :=
  star pt

/-- The scalar of a 2-endomorphism `θ` of `𝟙 ⋆` in `Kar(B Vec)`: the value at `1` of the
underlying linear map `ℚ → ℚ`. -/
noncomputable def starVal (θ : (𝟙 starV : starV ⟶ starV) ⟶ 𝟙 starV) : ℚ :=
  (show 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) from CondBimod.Hom.hom θ).hom (1 : ℚ)

/-- A 2-endomorphism of `𝟙 ⋆` is determined by its scalar. -/
theorem starV_ext {θ θ' : (𝟙 starV : starV ⟶ starV) ⟶ 𝟙 starV}
    (h : starVal θ = starVal θ') : θ = θ' :=
  CondBimod.hom_ext (ModuleCat.hom_ext (LinearMap.ext_ring h))

/-- A `ℚ`-linear map `ℚ → ℚ` is multiplication by its value at `1`. -/
theorem scalar_apply (f : ℚ →ₗ[ℚ] ℚ) (c : ℚ) : f c = c * f 1 := by
  rw [← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]

/-- The scalar of a composite of 2-endomorphisms of `𝟙 ⋆` is the product of the scalars. -/
theorem starVal_comp (θ θ' : (𝟙 starV : starV ⟶ starV) ⟶ 𝟙 starV) :
    starVal (θ ≫ θ') = starVal θ * starVal θ' :=
  scalar_apply (show 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) from θ'.hom).hom (starVal θ)

/-- The scalar of an idempotent 2-endomorphism of `𝟙 ⋆` is `0` or `1`. -/
theorem starVal_of_idem {θ : (𝟙 starV : starV ⟶ starV) ⟶ 𝟙 starV} (h : θ ≫ θ = θ) :
    starVal θ = 0 ∨ starVal θ = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one.mp (by rw [IsIdempotentElem, ← starVal_comp, h])

/-- `𝟙 ⋆` has at most two idempotent 2-endomorphisms: of any three, two are equal. -/
theorem starV_idempotents (x y z : (𝟙 starV : starV ⟶ starV) ⟶ 𝟙 starV)
    (hx : x ≫ x = x) (hy : y ≫ y = y) (hz : z ≫ z = z) : x = y ∨ y = z ∨ x = z := by
  rcases starVal_of_idem hx with h1 | h1 <;> rcases starVal_of_idem hy with h2 | h2 <;>
    rcases starVal_of_idem hz with h3 | h3
  all_goals first
    | exact Or.inl (starV_ext (h1.trans h2.symm))
    | exact Or.inr (Or.inl (starV_ext (h2.trans h3.symm)))
    | exact Or.inr (Or.inr (starV_ext (h1.trans h3.symm)))

/-- Left multiplication by `c` commutes with the left action of `ℚ × ℚ` on itself. -/
theorem mulLeft_comp_mul' (c : ℚ × ℚ) :
    LinearMap.mulLeft ℚ c ∘ₗ LinearMap.mul' ℚ (ℚ × ℚ) =
      LinearMap.mul' ℚ (ℚ × ℚ) ∘ₗ LinearMap.lTensor (ℚ × ℚ) (LinearMap.mulLeft ℚ c) := by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    LinearMap.mul'_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_left_comm]

/-- Left multiplication by `c` commutes with the right action of `ℚ × ℚ` on itself. -/
theorem mulLeft_comp_mul'_right (c : ℚ × ℚ) :
    LinearMap.mulLeft ℚ c ∘ₗ LinearMap.mul' ℚ (ℚ × ℚ) =
      LinearMap.mul' ℚ (ℚ × ℚ) ∘ₗ LinearMap.rTensor (ℚ × ℚ) (LinearMap.mulLeft ℚ c) := by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    LinearMap.mul'_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_assoc]

/-- Multiplication by `c ∈ ℚ × ℚ` as a 2-endomorphism of the identity 1-cell `𝟙 ratSq` (the
regular bimodule) of `Kar(B Vec)`; `ℚ × ℚ` is commutative, so it commutes with both actions. -/
noncomputable def mulEnd (c : ℚ × ℚ) : (𝟙 ratSq : ratSq ⟶ ratSq) ⟶ 𝟙 ratSq where
  hom := ModuleCat.ofHom (LinearMap.mulLeft ℚ c)
  actL := ModuleCat.hom_ext (mulLeft_comp_mul' c)
  actR := ModuleCat.hom_ext (mulLeft_comp_mul'_right c)

/-- The underlying linear map of `mulEnd c` sends `x` to `c x`. -/
theorem mulEnd_apply (c x : ℚ × ℚ) :
    (show Q2 ⟶ Q2 from CondBimod.Hom.hom (mulEnd c)).hom x = c * x :=
  rfl

/-- Composing the multiplications by `c` and `d` is the multiplication by `d c`. -/
theorem mulEnd_comp (c d : ℚ × ℚ) : mulEnd c ≫ mulEnd d = mulEnd (d * c) :=
  CondBimod.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x => (mul_assoc d c x).symm))

/-- Multiplication by `1` is the identity 2-cell of `𝟙 ratSq`. -/
theorem mulEnd_one : mulEnd 1 = 𝟙 (𝟙 ratSq : ratSq ⟶ ratSq) :=
  CondBimod.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun (x : ℚ × ℚ) => one_mul x))

/-- Multiplication by an idempotent `c` is an idempotent 2-cell. -/
theorem mulEnd_idem {c : ℚ × ℚ} (hc : c * c = c) : mulEnd c ≫ mulEnd c = mulEnd c := by
  rw [mulEnd_comp, hc]

/-- `mulEnd` is injective: `mulEnd c` sends `1` to `c`. -/
theorem mulEnd_injective : Function.Injective mulEnd := fun c d h => by
  rw [← mul_one c, ← mul_one d, ← mulEnd_apply, ← mulEnd_apply, h]

/-- `e₁` is idempotent. -/
theorem e₁_mul_self : e₁ * e₁ = e₁ := by
  rw [mul_e₁]
  exact one_smul ℚ e₁

/-- `e₂` is idempotent. -/
theorem e₂_mul_self : e₂ * e₂ = e₂ := by
  rw [mul_e₂]
  exact one_smul ℚ e₂

/-- **`ratSq ≄ ⋆` in `Kar(B Vec)`.** `𝟙 ratSq` has the three distinct idempotent
2-endomorphisms `mulEnd 0`, `mulEnd e₁`, `mulEnd e₂`, while `𝟙 ⋆` has at most two (its
2-endomorphisms are the scalars `ℚ`); an equivalence would transport the three injectively. -/
theorem ratSq_not_equiv_star : IsEmpty (Bicategory.Equivalence ratSq starV) := by
  have h0 : ((0, 0) : ℚ × ℚ) * (0, 0) = (0, 0) := mul_zero _
  refine isEmpty_equivalence_of_idempotents (mulEnd (0, 0)) (mulEnd e₁) (mulEnd e₂)
    (mulEnd_idem h0) (mulEnd_idem e₁_mul_self) (mulEnd_idem e₂_mul_self) ?_ ?_ ?_
    starV_idempotents
  · exact fun h => zero_ne_one (congrArg Prod.fst (mulEnd_injective h))
  · exact fun h => one_ne_zero (congrArg Prod.fst (mulEnd_injective h))
  · exact fun h => zero_ne_one (congrArg Prod.snd (mulEnd_injective h))

/-- Multiplication by `e₁` is not the identity 2-cell of `𝟙 ratSq`. -/
theorem mulEnd_e₁_ne_id : mulEnd e₁ ≠ 𝟙 (𝟙 ratSq : ratSq ⟶ ratSq) := by
  rw [← mulEnd_one]
  exact fun h => zero_ne_one (congrArg Prod.snd (mulEnd_injective h))

/-- Multiplication by `e₁` is not the zero 2-cell `mulEnd 0`. -/
theorem mulEnd_e₁_ne_zero : mulEnd e₁ ≠ mulEnd 0 :=
  fun h => one_ne_zero (congrArg Prod.fst (mulEnd_injective h))

/-- The splitting of `x ↦ e₁ x` on `ℚ × ℚ` in `B Vec` through `ℚ`: the projection onto the
first coordinate and the inclusion as the first coordinate. -/
noncomputable def firstSplitting : IdemSplitting (mulEnd e₁).hom where
  Y := (ModuleCat.of ℚ ℚ : pt ⟶ pt)
  π := ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)
  ι := ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)
  ι_π := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  π_ι := ModuleCat.hom_ext (LinearMap.ext fun (x : ℚ × ℚ) =>
    Prod.ext (one_mul x.1).symm (zero_mul x.2).symm)

/-- The image of the idempotent `mulEnd e₁`: a 1-cell `ratSq ⟶ ratSq` of `Kar(B Vec)` whose
underlying `ℚ`-module is `ℚ` (the first coordinate), with the induced actions. -/
noncomputable def firstBimod : ratSq ⟶ ratSq :=
  CondBimod.splitBimod (mulEnd e₁) firstSplitting

/-- The inclusion `firstBimod ⟶ 𝟙 ratSq` of the image of `mulEnd e₁`. -/
noncomputable def firstIncl : firstBimod ⟶ 𝟙 ratSq :=
  CondBimod.splitIncl (mulEnd e₁) firstSplitting

/-- The projection `𝟙 ratSq ⟶ firstBimod` onto the image of `mulEnd e₁`. -/
noncomputable def firstProj : 𝟙 ratSq ⟶ firstBimod :=
  CondBimod.splitProj (mulEnd e₁) firstSplitting

/-- **The idempotent `mulEnd e₁` splits through `firstBimod`:** inclusion then projection is the
identity of `firstBimod`, projection then inclusion is `mulEnd e₁`. -/
theorem mulEnd_e₁_splits :
    firstIncl ≫ firstProj = 𝟙 firstBimod ∧ firstProj ≫ firstIncl = mulEnd e₁ :=
  ⟨CondBimod.splitIncl_splitProj _ _, CondBimod.splitProj_splitIncl _ _⟩

/-- The condensation `⋆ ↪ ratSq` of `Kar(B Vec)`: `f := fromStar ratSq`, `g := toStar ratSq`,
and `𝟙 ratSq` a retract of `g ≫ f` (`condensateRetract`, from `Canon.Models.CondensationStar`). -/
noncomputable def ratSqCondensation : CategoryTheory.Bicategory.Condensation starV ratSq where
  f := fromStar ratSq
  g := toStar ratSq
  retract := condensateRetract ratSq

/-- The underlying `ℚ`-module of the composite `f ≫ g : ⋆ ⟶ ⋆` of `ratSqCondensation` is
`ℚ × ℚ`, up to isomorphism. -/
noncomputable def condensationCompIso :
    (show ModuleCat.{0} ℚ from (ratSqCondensation.f ≫ ratSqCondensation.g).X) ≅ Q2 :=
  fromToIso ratSq

/-- **The composite on `⋆`'s side is not the identity.** `f ≫ g : ⋆ ⟶ ⋆` of the condensation
`⋆ ↪ ratSq` is not isomorphic to `𝟙 ⋆`: its underlying module `ℚ × ℚ` has dimension 2, that of
`𝟙 ⋆` is `ℚ`, of dimension 1. -/
theorem condensation_comp_not_iso_id :
    IsEmpty ((ratSqCondensation.f ≫ ratSqCondensation.g) ≅ 𝟙 starV) := by
  refine ⟨fun i => ?_⟩
  let j : Q2 ≅ 𝟙_ (ModuleCat.{0} ℚ) := condensationCompIso.symm ≪≫ isoX i
  have h := LinearEquiv.finrank_eq j.toLinearEquiv
  change Module.finrank ℚ (ℚ × ℚ) = Module.finrank ℚ ℚ at h
  rw [Module.finrank_prod, Module.finrank_self] at h
  exact absurd h (by decide)

/-- **A condensation that is not an equivalence.** `⋆ ↪ ratSq` is a condensation in
`Kar(B Vec)`, its composite on `⋆`'s side is not isomorphic to `𝟙 ⋆`, and `ratSq` is not
equivalent to `⋆` at all. -/
theorem condensation_not_equivalence :
    Nonempty (CategoryTheory.Bicategory.Condensation starV ratSq) ∧
      IsEmpty ((ratSqCondensation.f ≫ ratSqCondensation.g) ≅ 𝟙 starV) ∧
      IsEmpty (Bicategory.Equivalence ratSq starV) :=
  ⟨⟨ratSqCondensation⟩, condensation_comp_not_iso_id, ratSq_not_equiv_star⟩

/-- The pairing `(ℚ × ℚ) ⊗ (ℚ × ℚ) → ℚ`, `w ⊗ v ↦ w₁ v₁ + w₂ v₂`. -/
noncomputable def pairLin : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) +
    (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ))

/-- The value of the pairing on `w ⊗ v` is `w₁ v₁ + w₂ v₂`. -/
theorem pairLin_tmul (w v : ℚ × ℚ) : pairLin (w ⊗ₜ[ℚ] v) = w.1 * v.1 + w.2 * v.2 :=
  rfl

/-- The copairing `ℚ → (ℚ × ℚ) ⊗ (ℚ × ℚ)`, `x ↦ x (e₁ ⊗ e₁)`. -/
noncomputable def copairLin : ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) :=
  LinearMap.toSpanSingleton ℚ _ (e₁ ⊗ₜ[ℚ] e₁)

/-- The copairing is a section of the pairing: `⟨e₁, e₁⟩ = 1`. -/
theorem pairLin_comp_copairLin : pairLin ∘ₗ copairLin = LinearMap.id := by
  refine LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, copairLin, LinearMap.toSpanSingleton_apply, one_smul, pairLin_tmul,
    LinearMap.id_apply]
  show (1 : ℚ) * 1 + 0 * 0 = 1
  rw [mul_one, mul_zero, add_zero]

/-- The condensation `pt ↪ pt` of `B Vec` on `f = ℚ²` (column vectors) and `g = ℚ²` (row
vectors): the pairing `g ⊗ f → ℚ` has the section `1 ↦ e₁ ⊗ e₁`. -/
noncomputable def vecCondensation : CategoryTheory.Bicategory.Condensation pt pt where
  f := Ev
  g := Ev
  retract :=
    { i := ModuleCat.ofHom copairLin
      r := ModuleCat.ofHom pairLin
      retract := ModuleCat.hom_ext pairLin_comp_copairLin }

/-- The matrix algebra `M₂(ℚ)` as an object of `Kar(B Vec)`: the condensation monad induced by
`vecCondensation` on `ℚ² ⊗ ℚ²`, where `eᵢ ⊗ eⱼ` is the matrix unit `Eᵢⱼ` and the product
`(v ⊗ w)(v' ⊗ w') = ⟨w, v'⟩ v ⊗ w'` is matrix multiplication (`mat2_mul_tmul`). -/
noncomputable def mat2 : KarObj BVec :=
  condObj vecCondensation

/-- The multiplication of `mat2` on rank-one matrices: `(v ⊗ w)(v' ⊗ w') = ⟨w, v'⟩ v ⊗ w'`. -/
theorem mat2_mul_tmul (v w v' w' : ℚ × ℚ) :
    (show (Q2 ⊗ Q2) ⊗ (Q2 ⊗ Q2) ⟶ Q2 ⊗ Q2 from mat2.m.mul).hom
      ((v ⊗ₜ[ℚ] w) ⊗ₜ[ℚ] (v' ⊗ₜ[ℚ] w')) = v ⊗ₜ[ℚ] ((w.1 * v'.1 + w.2 * v'.2) • w') :=
  rfl

/-- **`M₂(ℚ)` is Morita equivalent to `ℚ`:** in `Kar(B Vec)`, `mat2` is equivalent to `⋆`. -/
theorem mat2_equiv_star : Nonempty (Bicategory.Equivalence mat2 starV) :=
  ⟨condObjEquiv vecCondensation⟩

end KarCondensation.SigmaVec
