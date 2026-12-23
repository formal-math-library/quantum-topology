/-
Simple, dominating and dual objects under fully faithful linear monoidal functors.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.Dominates
import Canon.TensorCat.Modular
import Canon.TensorCat.SemisimpleSpherical
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Transport along fully faithful functors

* `TensorCat.isSimpleObject_of_map_iso`: an object with image isomorphic to one with only scalar
  endomorphisms has only scalar endomorphisms.
* `TensorCat.dominates_of_fullyFaithful`: objects whose images split the target dominate the
  source.
* `TensorCat.nonempty_rightDual_iso_of_map`: duals are recognised on the images.
* `TensorCat.det_sPairing_ne_zero`: on representatives of all simple objects of a modular category
  the matrix of traces of double braidings has non-zero determinant.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v' u u' t

namespace TensorCat

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] (H : C ⥤ D) [H.Additive]
  [H.Linear k] [H.Full] [H.Faithful]

omit [H.Additive] [H.Full] in
/-- An object whose image has only scalar endomorphisms has only scalar endomorphisms. -/
theorem isSimpleObject_of_map_iso {X : C} {W : D} (e : H.obj X ≅ W)
    (h : Function.Bijective (algebraMap k (End W))) : IsSimpleObject k X := by
  have h' : ∀ (Y : D) (a : k), algebraMap k (End Y) a = (a • 𝟙 Y : Y ⟶ Y) := fun Y a =>
    algebraMap_end_apply Y a
  constructor
  · intro a b hab
    refine h.1 ?_
    rw [algebraMap_end_apply, algebraMap_end_apply] at hab
    rw [h', h']
    have := congrArg (fun f => e.inv ≫ H.map f ≫ e.hom) hab
    simpa using this
  · intro f
    obtain ⟨a, ha⟩ := h.2 (End.of (e.inv ≫ H.map f ≫ e.hom))
    rw [h'] at ha
    refine ⟨a, H.map_injective ?_⟩
    rw [algebraMap_end_apply, H.map_smul, H.map_id]
    have := congrArg (fun g : W ⟶ W => e.hom ≫ g ≫ e.inv) ha
    simpa using this

omit [Linear k D] [H.Linear k] in
/-- Objects whose images split every object of the target dominate the source. -/
theorem dominates_of_fullyFaithful {J : Type t} (V : J → C)
    (h : ∀ Z : D, ∃ (m : ℕ) (S : Fin m → J) (b : Bicone fun i => H.obj (V (S i))),
      Nonempty b.IsBilimit ∧ Nonempty (Z ≅ b.pt)) : Dominates k V := by
  intro X Y f
  obtain ⟨m, S, b, ⟨hb⟩, ⟨e⟩⟩ := h (H.obj X)
  have hf : f = ∑ i, H.preimage (e.hom ≫ b.π i) ≫ H.preimage (b.ι i ≫ e.inv ≫ H.map f) := by
    refine H.map_injective ?_
    simp only [H.map_sum, H.map_comp, H.map_preimage, Category.assoc]
    calc H.map f = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv ≫ H.map f := by
          rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id_assoc]
      _ = _ := by simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  rw [hf]
  exact sum_mem fun i _ => Submodule.subset_span ⟨S i, _, _, rfl⟩

end Linear

/-- A dual is recognised on the images under a fully faithful monoidal functor. -/
theorem nonempty_rightDual_iso_of_map {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [RightRigidCategory D] (H : C ⥤ D) [H.Monoidal] [H.Full] [H.Faithful] {X Y : C} {W : D}
    (e : H.obj X ≅ W) (h : Nonempty ((Wᘁ : D) ≅ H.obj Y)) : Nonempty ((Xᘁ : C) ≅ Y) := by
  obtain ⟨e'⟩ := h
  let p : ExactPairing (H.obj X) (H.obj (Xᘁ : C)) := Functor.Monoidal.mapExactPairing H X (Xᘁ : C)
  let p' : ExactPairing W (H.obj (Xᘁ : C)) := exactPairingCongrLeft e.symm
  exact ⟨H.preimageIso (rightDualIso p' HasRightDual.exact ≪≫ e')⟩

/-- On representatives of all simple objects of a modular category the matrix of the traces of
the double braidings has non-zero determinant. -/
theorem det_sPairing_ne_zero {k : Type w} [Field k] {D : Type u'} [Category.{v'} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
    {θ : 𝟭 D ≅ 𝟭 D} (hθ : IsModular k θ) {ι : Type t} [Fintype ι] [DecidableEq ι] (W : ι → D)
    (hW : ∀ i, Simple (W i)) (hinj : ∀ i j, Nonempty (W i ≅ W j) → i = j)
    (hsurj : ∀ X : D, Simple X → ∃ i, Nonempty (X ≅ W i)) :
    (Matrix.of fun i j => endScalar k (sPairing θ (W i) (W j))).det ≠ 0 := by
  classical
  obtain ⟨hP, _, hS⟩ := hθ
  let φ : ι → SimpleClass D := fun i => @SimpleClass.mk D _ _ (W i) (hW i)
  have hφ : Function.Bijective φ := by
    refine ⟨fun i j h => hinj i j ?_, fun a => ?_⟩
    · have := hW i
      have := hW j
      exact (SimpleClass.mk_eq_mk_iff _ _).1 h
    · obtain ⟨i, ⟨e⟩⟩ := hsurj a.out (SimpleClass.simple_out a)
      have := hW i
      exact ⟨i, ((SimpleClass.mk_eq_mk_iff _ _).2 ⟨e.symm⟩).trans (SimpleClass.mk_out a)⟩
  let Φ := Equiv.ofBijective φ hφ
  let _ : Fintype (SimpleClass D) := Fintype.ofEquiv ι Φ
  have hM : (Matrix.of fun i j => endScalar k (sPairing θ (W i) (W j))) =
      (sMatrix k θ).submatrix Φ Φ := by
    ext i j
    have := hW i
    have := hW j
    rw [Matrix.submatrix_apply, Matrix.of_apply]
    exact congrArg (endScalar k) (sPairing_congr θ
      (SimpleClass.nonempty_out_mk_iso (W i)).some.symm
      (SimpleClass.nonempty_out_mk_iso (W j)).some.symm)
  rw [hM, Matrix.det_submatrix_equiv_self]
  exact hS.det_ne_zero

end TensorCat
