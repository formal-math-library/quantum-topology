/-
Surgery values of braid words under ribbon functors.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.ReshetikhinTuraev.Invariant

/-!
# Surgery values of braid words under ribbon functors

A braided linear functor that preserves the twists carries the invariant of a coloured closed
braid to the invariant of the braid with the image colours.  So the value of a surgery
presentation, computed with a family of objects, equals the value computed with the image family.

## Main results

* `ReshetikhinTuraev.colouredTrace_map`: the coloured traces.
* `ReshetikhinTuraev.ofFamily_map`: the normalised values.
-/

universe w v₁ v₂ u₁ u₂

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal
open braidClosureValue (tensorPowMap)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal functor carries a tensor product of endomorphisms to that of the images, through
the comparison of tensor powers and an identification `e` of the image of the object. -/
theorem tensorPowMap_comp_map (F : C ⥤ D) [F.Monoidal] {X : C} {X' : D} (e : X' ⟶ F.obj X) :
    ∀ (n : ℕ) (p : Fin n → (X ⟶ X)) (p' : Fin n → (X' ⟶ X')),
      (∀ a, p' a ≫ e = e ≫ F.map (p a)) →
      tensorPowMap n p' ≫ BraidRep.tensorPowMap e n ≫ (BraidRep.tensorPowIso F X n).hom =
        (BraidRep.tensorPowMap e n ≫ (BraidRep.tensorPowIso F X n).hom) ≫
          F.map (tensorPowMap n p)
  | 0, p, p', _ => by
    show 𝟙 _ ≫ 𝟙 _ ≫ (Functor.Monoidal.εIso F).hom =
      (𝟙 _ ≫ (Functor.Monoidal.εIso F).hom) ≫ F.map (𝟙 (𝟙_ C))
    rw [F.map_id, Category.comp_id, Category.id_comp]
  | n + 1, p, p', h => by
    have ih := tensorPowMap_comp_map F e n (fun a => p a.succ) (fun a => p' a.succ)
      fun a => h a.succ
    show (p' 0 ⊗ₘ tensorPowMap n fun a => p' a.succ) ≫ (e ⊗ₘ BraidRep.tensorPowMap e n) ≫
        F.obj X ◁ (BraidRep.tensorPowIso F X n).hom ≫ μ F X (BraidRep.tensorPow X n) =
      ((e ⊗ₘ BraidRep.tensorPowMap e n) ≫
        F.obj X ◁ (BraidRep.tensorPowIso F X n).hom ≫ μ F X (BraidRep.tensorPow X n)) ≫
          F.map (p 0 ⊗ₘ tensorPowMap n fun a => p a.succ)
    simp only [← id_tensorHom, Category.assoc]
    rw [← μ_natural, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h 0]
    simp only [Category.comp_id, Category.assoc] at ih ⊢
    rw [ih]

variable [BraidedCategory C] [BraidedCategory D]

/-- A braided functor carries the action of a braid to its action on the tensor power of the
identified image of the object. -/
theorem rep_hom_comp_map (F : C ⥤ D) [F.Braided] {X : C} {X' : D} (e : X' ⟶ F.obj X) (n : ℕ)
    (b : Braid.BraidGroup n) :
    (BraidRep.rep X' n b).hom ≫ BraidRep.tensorPowMap e n ≫ (BraidRep.tensorPowIso F X n).hom =
      (BraidRep.tensorPowMap e n ≫ (BraidRep.tensorPowIso F X n).hom) ≫
        F.map (BraidRep.rep X n b).hom := by
  rw [BraidRep.rep_hom_comp_tensorPowMap_assoc, Category.assoc]
  congr 1
  rw [← BraidRep.mapAutTensorPow_rep F X n b, BraidRep.mapAutTensorPow_hom, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable [RightRigidCategory C] [RightRigidCategory D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Braided] [F.Additive] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- A braided functor that preserves the twists carries the invariant of a coloured closed braid
to that of the braid with the image colours. -/
theorem colouredTrace_map (h : TensorCat.PreservesTwist F θ θ') {J : Type} [Finite J]
    (V : J → C) [HasBiproduct V] [HasBiproduct fun j => F.obj (V j)] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (col : Component w → J) :
    braidClosureValue.colouredTrace θ' (fun j => F.obj (V j)) w col =
      ε F ≫ F.map (braidClosureValue.colouredTrace θ V w col) ≫ η F := by
  classical
  have : Fintype J := Fintype.ofFinite J
  let e : F.obj (⨁ V) ≅ ⨁ fun j => F.obj (V j) :=
    { hom := biproduct.lift fun j => F.map (biproduct.π V j)
      inv := biproduct.desc fun j => F.map (biproduct.ι V j)
      hom_inv_id := by
        simp only [biproduct.lift_desc, ← F.map_comp]
        rw [← F.map_sum, biproduct.total, F.map_id]
      inv_hom_id := biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id,
          ← F.map_comp]
        by_cases hij : i = j
        · subst hij; simp [F.map_id]
        · simp [biproduct.ι_π_ne _ hij] }
  let T : BraidRep.tensorPow (⨁ fun j => F.obj (V j)) n ≅ F.obj (BraidRep.tensorPow (⨁ V) n) :=
    { hom := BraidRep.tensorPowMap e.inv n ≫ (BraidRep.tensorPowIso F (⨁ V) n).hom
      inv := (BraidRep.tensorPowIso F (⨁ V) n).inv ≫ BraidRep.tensorPowMap e.hom n
      hom_inv_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← BraidRep.tensorPowMap_comp, e.inv_hom_id,
          BraidRep.tensorPowMap_id]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc (BraidRep.tensorPowMap e.hom n),
          ← BraidRep.tensorPowMap_comp, e.hom_inv_id, BraidRep.tensorPowMap_id, Category.id_comp,
          Iso.inv_hom_id] }
  set b := Braid.BraidGroup.mk n (FreeGroup.mk w)
  have hp : ∀ a : Fin n,
      (biproduct.π (fun j => F.obj (V j)) (col (Component.mk w a)) ≫
          biproduct.ι (fun j => F.obj (V j)) (col (Component.mk w a))) ≫ e.inv =
        e.inv ≫ F.map (biproduct.π V (col (Component.mk w a)) ≫
          biproduct.ι V (col (Component.mk w a))) := by
    intro a
    have hπ : e.inv ≫ F.map (biproduct.π V (col (Component.mk w a))) = biproduct.π _ _ := by
      rw [Iso.inv_comp_eq]
      exact (biproduct.lift_π (fun j => F.map (biproduct.π V j)) _).symm
    have hι : biproduct.ι (fun j => F.obj (V j)) (col (Component.mk w a)) ≫ e.inv =
        F.map (biproduct.ι V (col (Component.mk w a))) := biproduct.ι_desc _ _
    rw [Category.assoc, hι, F.map_comp, ← Category.assoc e.inv, hπ]
  rw [braidClosureValue.colouredTrace, braidClosureValue.colouredTrace,
    ← TensorCat.ribbonTrace_map F h, ← TensorCat.ribbonTrace_conj θ' T]
  refine congrArg _ ?_
  rw [Iso.inv_comp_eq, Category.assoc]
  refine (congrArg (_ ≫ ·) (rep_hom_comp_map F e.inv n b)).trans ?_
  rw [← Category.assoc, tensorPowMap_comp_map F e.inv n _ _ hp, Category.assoc, ← F.map_comp]

variable {k : Type w} [Field k] [Linear k C] [Linear k D] [F.Linear k] [F.Faithful]

/-- A faithful linear braided functor that preserves the twists keeps the value of a surgery
presentation: it is the value computed with the image family. -/
theorem ofFamily_map (h : TensorCat.PreservesTwist F θ θ') {J : Type} [Fintype J]
    (V : J → C) [HasBiproduct V] [HasBiproduct fun j => F.obj (V j)] (d : k) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    braidClosureValue.ofFamily k θ' (fun j => F.obj (V j)) d w =
      braidClosureValue.ofFamily k θ V d w := by
  have hg : braidClosureValue.gaussSumInv k θ' (fun j => F.obj (V j)) =
      braidClosureValue.gaussSumInv k θ V :=
    Finset.sum_congr rfl fun i _ => by
      rw [TensorCat.twistScalar_map k F h, TensorCat.ribbonScalarDim_map k F h]
  have hK : braidClosureValue.kirbySum k θ' (fun j => F.obj (V j)) w =
      braidClosureValue.kirbySum k θ V w := by
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [colouredTrace_map F h V w col, TensorCat.endScalar_unit_map k F]
    simp only [TensorCat.ribbonScalarDim_map k F h]
  rw [braidClosureValue.ofFamily, braidClosureValue.ofFamily, hg, hK]

end ReshetikhinTuraev
