/-
Objects of the two bicategories of the gauging correspondence and lines of the toric code.
-/
import Canon.TensorCat.Gauging.ContainingRep
import Canon.TensorCat.Gauging.CrossedFunctor
import Canon.TensorCat.Gauging.EquivariantBraiding
import Canon.Lemmas.TensorCat.Gauging.RepVectFunctor
import Canon.Lemmas.TensorCat.Gauging.RepRestriction
import Canon.Lemmas.TensorCat.Gauging.TwistedRepEmbedding
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.VecG.Conjugation
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Fusion
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Examples for the gauging correspondence

* `TensorCat.BraidedFusionContainingRep.repSelf`: the representations containing themselves.
* `TensorCat.BraidedFusionContainingRep.signInKlein`: the representations of the group with two
  elements in those of the Klein group.
* `TensorCat.BraidedGCrossedFusion.vecGObj`: graded vector spaces with conjugation.
* `TensorCat.Gauging.lineWith`: an equivariant line of graded vector spaces of the group with
  two elements, given by a degree and a character; `TensorCat.Gauging.monodromy_lineWith_ne_one`
  says that the lines `(-1, 1)` and `(1, sign)` have a non-trivial double braiding in every
  induced braiding.
* `TensorCat.constantAt`: the pseudofunctor constant at an object.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology
open scoped CategoryTheory.Bicategory

universe u

namespace TensorCat

namespace BraidedFusionContainingRep

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The representations of `G` containing themselves. -/
def repSelf [Finite G] [NeZero (Nat.card G : k)] :
    BraidedFusionContainingRep.{u, u, u + 1} k G where
  carrier := Rep.FinDim k G
  isFusion := Equivariant.isFusion_repFinDim k G
  embedding := 𝟭 _
  embedding_isTensorFunctor := IsTensorFunctor.id k _
  embedding_full := inferInstance
  embedding_faithful := inferInstance

open Equivariant.Twisted in
/-- The representations of the group with two elements in those of the Klein group, through the
first projection. -/
def signInKlein : BraidedFusionContainingRep.{0, 0, 1} ℚ ℤˣ where
  carrier := Rep.FinDim ℚ Klein
  isFusion := Equivariant.isFusion_repFinDim ℚ Klein
  embedding := Gauging.restriction (MonoidHom.fst ℤˣ ℤˣ)
  embedding_isTensorFunctor := Gauging.isTensorFunctor_restriction _
  embedding_full := Gauging.full_restriction _ fun g => ⟨(g, 1), rfl⟩
  embedding_faithful := Gauging.faithful_restriction _

end BraidedFusionContainingRep

namespace BraidedGCrossedFusion

open VecG

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- Graded vector spaces with conjugation: every element of the finite group is the degree of an
object. -/
def vecGObj [Finite G] : BraidedGCrossedFusion.{u, u, u, max 1 u} k G where
  carrier := VecG k (1 : mulCocycles₃ G kˣ)
  isFusion := inferInstance
  crossed :=
    { grading := gradingOfHom (MonoidHom.id G)
      action := conjAction k G
      braiding := crossedIso
      map_add := fun _ _ _ _ _ => rfl
      map_smul := fun _ _ _ _ _ => rfl
      map_component := fun g _ _ hX => deg_conjObj_eq g hX
      braiding_naturality_left := crossedIso_naturality_left
      braiding_naturality_right := crossedIso_naturality_right
      hexagon_forward := crossedIso_hexagon_forward
      hexagon_reverse := crossedIso_hexagon_reverse
      braiding_action := crossedIso_action }

end BraidedGCrossedFusion

/-- The pseudofunctor constant at an object. -/
def constantAt {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] (c : C) : B ⥤ᵖ C where
  obj _ := c
  map _ := 𝟙 c
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (Bicategory.leftUnitor (𝟙 c)).symm

namespace Gauging

open VecG

/-- Lines of equal degrees are matched by the identity of their index set. -/
theorem degPreserving_single {a b : ℤˣ} (h : a = b) :
    Obj.DegPreserving (single ℚ (1 : mulCocycles₃ ℤˣ ℚˣ) a)
      (single ℚ (1 : mulCocycles₃ ℤˣ ℚˣ) b) (Equiv.refl PUnit) := fun _ => h.symm

/-- Conjugation keeps every degree of the group with two elements. -/
theorem conj_eq (g d : ℤˣ) : g * d * g⁻¹ = d := by
  rw [mul_comm g, mul_inv_cancel_right]

/-- The line of degree `d` with the equivariant structure given by the character `χ`. -/
def lineWith (d : ℤˣ) (χ : ℤˣ →* ℚˣ) :
    Equivariant (BraidedGCrossedFusion.vecGObj ℚ ℤˣ).crossed.action where
  obj := single ℚ (1 : mulCocycles₃ ℤˣ ℚˣ) d
  u g := monoIso (X := conjObj g (single ℚ (1 : mulCocycles₃ ℤˣ ℚˣ) d))
    (Y := single ℚ (1 : mulCocycles₃ ℤˣ ℚˣ) d) (Equiv.refl PUnit)
    (degPreserving_single (conj_eq g d)) (fun _ => χ g)
  comm g h := by
    let L := single ℚ (1 : mulCocycles₃ ℤˣ ℚˣ) d
    change conjMap g (mono (X := conjObj h L) (Y := L) (Equiv.refl PUnit)
          (degPreserving_single (conj_eq h d)) (fun _ => (χ h : ℚ))) ≫
        mono (X := conjObj g L) (Y := L) (Equiv.refl PUnit)
          (degPreserving_single (conj_eq g d)) (fun _ => (χ g : ℚ)) =
      (conjCompApp g h L).hom ≫
        mono (X := conjObj (g * h) L) (Y := L) (Equiv.refl PUnit)
          (degPreserving_single (conj_eq (g * h) d)) (fun _ => (χ (g * h) : ℚ))
    erw [conjMap_mono, conjCompApp_hom]
    refine (mono_comp_mono ..).trans (Eq.trans ?_ (mono_comp_mono ..).symm)
    exact mono_congr (fun _ => rfl) (fun _ => by simp [mul_comm])

/-- The sign character of the group with two elements. -/
def signCharRat : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom

/-- In an induced braiding the lines `(-1, 1)` and `(1, sign)` have double braiding `-1`. -/
theorem monodromy_lineWith_ne_one
    (b : BraidedCategory (Equivariant (BraidedGCrossedFusion.vecGObj ℚ ℤˣ).crossed.action))
    (hb : (BraidedGCrossedFusion.vecGObj ℚ ℤˣ).crossed.IsEquivariantBraiding b) :
    (b.braiding (lineWith (-1) 1) (lineWith 1 signCharRat)).hom ≫
      (b.braiding (lineWith 1 signCharRat) (lineWith (-1) 1)).hom ≠ 𝟙 _ := by
  intro h
  let S := (BraidedGCrossedFusion.vecGObj ℚ ℤˣ).crossed
  let A := lineWith (-1) 1
  let B := lineWith 1 signCharRat
  have hA : S.grading.component (-1) A.obj := fun _ => rfl
  have hB : S.grading.component 1 B.obj := fun _ => rfl
  have e₁ := hb A B (-1) A.obj hA (𝟙 _)
  have e₂ := hb B A 1 B.obj hB (𝟙 _)
  rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    at e₁ e₂
  have e := congrArg Subtype.val h
  change (b.braiding A B).hom.1 ≫ (b.braiding B A).hom.1 = 𝟙 (A.obj ⊗ B.obj) at e
  rw [e₁, e₂] at e
  change ((crossedIso (-1) A.obj hA B.obj).hom ≫
      mono (X := conjObj (-1) B.obj) (Y := B.obj) (Equiv.refl PUnit)
        (degPreserving_single (conj_eq (-1) 1)) (fun _ => (signCharRat (-1) : ℚ)) ▷ A.obj) ≫
    (crossedIso 1 B.obj hB A.obj).hom ≫
      mono (X := conjObj 1 A.obj) (Y := A.obj) (Equiv.refl PUnit)
        (degPreserving_single (conj_eq 1 (-1))) (fun _ => (((1 : ℤˣ →* ℚˣ) 1 : ℚˣ) : ℚ)) ▷ B.obj =
    𝟙 (A.obj ⊗ B.obj) at e
  erw [crossedIso_hom, mono_whiskerRight, mono_whiskerRight, mono_comp_mono,
    mono_comp_mono, mono_comp_mono, id_eq_mono] at e
  have h' := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) e
  erw [mat_mono_apply, mat_mono_apply, if_pos rfl, if_pos rfl] at h'
  change (1 : ℚ) * (((-1 : ℤˣ) : ℤ) : ℚ) * (1 * 1) = 1 at h'
  norm_num at h'

end Gauging

end TensorCat

end
