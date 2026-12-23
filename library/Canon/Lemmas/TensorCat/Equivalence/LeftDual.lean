/-
The duals of the objects of a fusion category are the values of an equivalence.
-/
import Canon.Lemmas.Semisimple.FamilyEquivalence
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# An equivalence of a fusion category with itself whose values are the duals

Duals are contravariant.  In a fusion category there is nevertheless an equivalence of the category
with itself that takes each object to an object isomorphic to its dual, as it exchanges each simple
object with the dual one.

## Main result

* `TensorCat.exists_equivalence_leftDual`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusion k C]

include k in
/-- **The duals of the objects of a fusion category are the values of an equivalence** of the
category with itself. -/
theorem exists_equivalence_leftDual : ∃ D : C ≌ C, ∀ X, Nonempty (D.functor.obj X ≅ (ᘁX : C)) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasFiniteBiproducts k C
  let X : SimpleClass C → C := fun a => a.out
  let Y : SimpleClass C → C := fun a => (SimpleClass.dual k a).out
  have oX : HomOrthogonal X := SimpleClass.homOrthogonal_out
  have oY : HomOrthogonal Y :=
    (SimpleClass.homOrthogonal_out (C := C)).comp_of_injective
      (SimpleClass.dual_involutive k).injective
  have hX a : Function.Bijective (algebraMap k (End (X a))) :=
    IsLocallyFinite.bijective_algebraMap_end k a.out
  have hY a : Function.Bijective (algebraMap k (End (Y a))) := hX (SimpleClass.dual k a)
  have dX (Z : C) : Nonempty (Decomposition X Z) := nonempty_decomposition_out k Z
  have dY (Z : C) : Nonempty (Decomposition Y Z) := by
    obtain ⟨d⟩ := dX Z
    exact ⟨d.mapIso (SimpleClass.dual_involutive k).toPerm fun b =>
      eqToIso (congrArg SimpleClass.out (SimpleClass.dual_dual (k := k) b).symm)⟩
  obtain ⟨D, _, _, hD⟩ := exists_equivalence_of_families oX hX Y oY hY dX dY
  refine ⟨D, fun Z => ?_⟩
  obtain ⟨d⟩ := dY (D.functor.obj Z)
  obtain ⟨d'⟩ := dY (ᘁZ : C)
  refine d.nonempty_iso_of_finrank_hom_eq (k := k) d' oY (fun a f => ?_) (fun a => ?_) fun a => ?_
  · obtain ⟨c, hc⟩ := exists_smul_id_eq (hY a) f
    exact ⟨c, hc.symm⟩
  · exact id_ne_zero_of_bijective_algebraMap (hY a)
  have := simple_unit k (C := C)
  obtain ⟨_⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
  obtain ⟨i⟩ := hD a
  have h1 : Module.finrank k (Y a ⟶ D.functor.obj Z) = Module.finrank k (X a ⟶ Z) :=
    ((LinearEquiv.ofBijective (D.functor.mapLinearMap k (X := X a) (Y := Z))
      ⟨D.functor.map_injective, D.functor.map_surjective⟩).trans
      (Linear.homCongr k i (Iso.refl _))).finrank_eq.symm
  have h2 := finrank_hom_tensor_eq_finrank_hom_tensor_dual k (Y a) Z (ᘁZ : C) (𝟙_ C)
  have h3 := (Semisimple.tensorLeftHomLinearEquiv (k := k) Z (X a) (Y a) (𝟙_ C)).finrank_eq
  rw [h1, finrank_hom_simple_comm k Z (X a),
    ← (Linear.homCongr k (Iso.refl (Y a)) (λ_ (ᘁZ : C))).finrank_eq, ← h2,
    finrank_hom_simple_comm k (Y a ⊗ Z) (𝟙_ C), h3,
    (Linear.homCongr k (Iso.refl Z) (ρ_ (X a))).finrank_eq]

end TensorCat
