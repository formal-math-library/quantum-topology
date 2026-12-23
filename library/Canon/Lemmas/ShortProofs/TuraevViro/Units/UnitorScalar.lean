/-
Unit cells over one associator cell are determined up to a scalar by the triangle equation.
-/
import Canon.Lemmas.DelignePseudomonoid.ObjectLaws
import Canon.Lemmas.DelignePseudomonoid.ObjectNaturality
import Canon.Lemmas.DelignePseudomonoid.Extension

/-!
# Unitors from the triangle equation

Let `l`, `r` and `l'`, `r'` be two pairs of unit cells for the same multiplication `m`, unit `e`
and associator cell `α` in `LinCat^ss_k`, both satisfying the triangle equation.  When every
endomorphism of the unit object is a scalar, the second pair is one scalar multiple of the
first.  This is Kock's observation that a unit of a semigroup category has no freedom beyond an
automorphism of the unit object.  In the comparison of a theory of extended surfaces with a
balanced category it leaves nothing to compute for the two unit generators once the associator
agrees: the scalar is absorbed in the identification of the space of the disc.

## Main results

* `ShortProofs.TuraevViroExtended.exists_smul_of_triangleLaw`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)
  {A : FinSemisimpleLinCat.{w, v, u} k} (m : V.monoidal.tensorObj A A ⟶ A)

/-- A scalar in the second factor comes out of a product of morphisms. -/
theorem mulHom_smul_right {x x' y y' : A} (a : k) (f : x ⟶ x') (g : y ⟶ y') :
    V.mulHom m f (a • g) = a • V.mulHom m f g := by
  obtain ⟨t, ht⟩ := (V.box.isDeligneProduct A A).exists_homEquiv x x' y y'
  change m.functor.map (V.box.pureHom f (a • g)) = a • m.functor.map (V.box.pureHom f g)
  rw [← Functor.map_smul]
  refine congrArg m.functor.map ((ht _ _).symm.trans ?_)
  rw [TensorProduct.tmul_smul, map_smul, ht]

/-- A scalar in the first factor comes out of a product of morphisms. -/
theorem mulHom_smul_left {x x' y y' : A} (a : k) (f : x ⟶ x') (g : y ⟶ y') :
    V.mulHom m (a • f) g = a • V.mulHom m f g := by
  refine Eq.trans ?_ (mulHom_smul_right V m a f g)
  exact congrArg m.functor.map (V.pureHom_smul_swap a f g)

variable {m} {e : V.monoidal.tensorUnit.unit ⟶ A}

/-- Two morphisms with the same product with the unit object on the right are equal. -/
theorem eq_of_mulHom_unit_right (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A)
    {x x' : A} {f g : x ⟶ x'}
    (h : V.mulHom m f (𝟙 (e.functor.obj V.unitObj)) =
      V.mulHom m g (𝟙 (e.functor.obj V.unitObj))) : f = g := by
  rw [← cancel_epi (V.rightUnitObj m e r x).hom, ← V.rightUnitObj_natural,
    ← V.rightUnitObj_natural, h]

/-- Two morphisms with the same product with the unit object on the left are equal. -/
theorem eq_of_mulHom_unit_left (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
    {x x' : A} {f g : x ⟶ x'}
    (h : V.mulHom m (𝟙 (e.functor.obj V.unitObj)) f =
      V.mulHom m (𝟙 (e.functor.obj V.unitObj)) g) : f = g := by
  rw [← cancel_epi (V.leftUnitObj m e l x).hom, ← V.leftUnitObj_natural,
    ← V.leftUnitObj_natural, h]

variable {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l l' : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r r' : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}

/-- The two pairs of unit isomorphisms on objects differ by one scalar. -/
theorem exists_smul_unitObj (h : Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l r)
    (h' : Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l' r')
    (hsimple : ∀ f : e.functor.obj V.unitObj ⟶ e.functor.obj V.unitObj,
      ∃ a : k, f = a • 𝟙 _) :
    ∃ a : k, (∀ x : A, (V.leftUnitObj m e l' x).hom = a • (V.leftUnitObj m e l x).hom) ∧
      ∀ x : A, (V.rightUnitObj m e r' x).hom = a • (V.rightUnitObj m e r x).hom := by
  obtain ⟨a, ha⟩ := hsimple ((V.leftUnitObj m e l (e.functor.obj V.unitObj)).inv ≫
    (V.leftUnitObj m e l' (e.functor.obj V.unitObj)).hom)
  rw [Iso.inv_comp_eq, Linear.comp_smul, Category.comp_id] at ha
  have t : ∀ x y : A, (V.assocObj m α x (e.functor.obj V.unitObj) y).hom ≫
      V.mulHom m (𝟙 x) (V.leftUnitObj m e l y).hom =
      V.mulHom m (V.rightUnitObj m e r x).hom (𝟙 y) := fun x y =>
    congrArg Iso.hom (V.triangle_assocObj h x y)
  have t' : ∀ x y : A, (V.assocObj m α x (e.functor.obj V.unitObj) y).hom ≫
      V.mulHom m (𝟙 x) (V.leftUnitObj m e l' y).hom =
      V.mulHom m (V.rightUnitObj m e r' x).hom (𝟙 y) := fun x y =>
    congrArg Iso.hom (V.triangle_assocObj h' x y)
  have hr : ∀ x : A, (V.rightUnitObj m e r' x).hom = a • (V.rightUnitObj m e r x).hom :=
    fun x => eq_of_mulHom_unit_right V r (by
      rw [← t', ha, mulHom_smul_right, Linear.comp_smul, t, mulHom_smul_left])
  refine ⟨a, fun y => eq_of_mulHom_unit_left V l ?_, hr⟩
  rw [← cancel_epi (V.assocObj m α (e.functor.obj V.unitObj) (e.functor.obj V.unitObj) y).hom,
    t', hr, mulHom_smul_left, ← t, mulHom_smul_right, Linear.comp_smul]

/-- An invertible 2-cell that is zero leaves every 2-cell at its target zero. -/
theorem eq_zero_of_iso_hom_eq_zero {B : FinSemisimpleLinCat.{w, v, u} k} {F G H : B ⟶ A}
    (i : F ≅ G) (hi : i.hom = 0) (z : G ⟶ H) : z = 0 := by
  rw [← Category.id_comp z, ← i.inv_hom_id, hi, Limits.comp_zero, Limits.zero_comp]

/-- **Two pairs of unit cells over one associator differ by one nonzero scalar.** -/
theorem exists_smul_of_triangleLaw (h : Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l r)
    (h' : Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l' r')
    (hsimple : ∀ f : e.functor.obj V.unitObj ⟶ e.functor.obj V.unitObj,
      ∃ a : k, f = a • 𝟙 _) :
    ∃ a : k, a ≠ 0 ∧ l'.hom = a • l.hom ∧ r'.hom = a • r.hom := by
  obtain ⟨a, hl, hr⟩ := exists_smul_unitObj V h h' hsimple
  suffices key : l'.hom = a • l.hom ∧ r'.hom = a • r.hom by
    by_cases ha : a = 0
    · subst ha
      rw [zero_smul, zero_smul] at key
      refine ⟨1, one_ne_zero, ?_, ?_⟩
      · rw [one_smul, ← Category.comp_id l.hom, ← Category.comp_id l'.hom,
          eq_zero_of_iso_hom_eq_zero l' key.1 (𝟙 _), Limits.comp_zero, Limits.comp_zero]
      · rw [one_smul, ← Category.comp_id r.hom, ← Category.comp_id r'.hom,
          eq_zero_of_iso_hom_eq_zero r' key.2 (𝟙 _), Limits.comp_zero, Limits.comp_zero]
    · exact ⟨a, ha, key⟩
  refine ⟨(V.generates_unit_pure).natTrans_ext ?_, (V.generates_pure_unit).natTrans_ext ?_⟩
  · rintro ⟨⟨⟩, x⟩
    have hx := hl x
    simp only [leftUnitObj, Iso.trans_hom, appIso] at hx
    rw [← Linear.comp_smul, ← Linear.smul_comp, cancel_epi, cancel_mono] at hx
    exact hx
  · rintro ⟨x, ⟨⟩⟩
    have hx := hr x
    simp only [rightUnitObj, Iso.trans_hom, appIso] at hx
    rw [← Linear.comp_smul, ← Linear.smul_comp, cancel_epi, cancel_mono] at hx
    exact hx

end ShortProofs.TuraevViroExtended
