/-
Squared norms and the global dimension under linear monoidal equivalences.
-/
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.Equivalence.Trace

/-!
# The global dimension under a linear monoidal equivalence

A monoidal functor carries a two-sided dual of an object to a two-sided dual of its image, and
the traces with respect to the image pairings are the images of the traces, between the unit
comparisons of the functor (`CategoryTheory.Functor.Monoidal.rightTrace_map`,
`CategoryTheory.Functor.Monoidal.leftTrace_map`, in
`Canon/Lemmas/TensorCat/Equivalence/Trace.lean`).

Hence a linear monoidal equivalence between fusion categories over an algebraically closed
field preserves the squared norms of the simple objects (`TensorCat.squaredNorm_map`), and
the two categories have the same global dimension (`TensorCat.globalDim_eq_of_equivalence`).
The right duals of the two categories are arbitrary: the functor need not respect them.
-/

open CategoryTheory MonoidalCategory

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [RightRigidCategory D]

/-- A linear monoidal equivalence of fusion categories over an algebraically closed field
preserves the squared norms of the simple objects. -/
theorem squaredNorm_map [IsFusion k C] [IsFusion k D] (F : C ⥤ D) [F.Monoidal] [F.Additive]
    [F.Linear k] [F.IsEquivalence] (X : C) [Simple X] :
    @squaredNorm k _ D _ _ _ _ _ _ (F.obj X) (simple_obj F X) = squaredNorm k X := by
  have hFX : Simple (F.obj X) := simple_obj F X
  have h1 : SquaredNorm.IsSplit k (𝟙_ C) := isSplit_unit k
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  let : ExactPairing (Xᘁ : C) X := exactPairingCongrRight ψ
  obtain ⟨dL, hL⟩ : ∃ d : k, Pivotal.leftTrace X (Xᘁ : C) (𝟙 X) = d • 𝟙 (𝟙_ C) :=
    ⟨_, h1.eq_smul _⟩
  obtain ⟨dR, hR⟩ : ∃ d : k, Pivotal.rightTrace X (Xᘁ : C) (𝟙 X) = d • 𝟙 (𝟙_ C) :=
    ⟨_, h1.eq_smul _⟩
  let : ExactPairing (F.obj X) (F.obj (Xᘁ : C)) := Functor.Monoidal.mapExactPairing F X _
  let : ExactPairing (F.obj (Xᘁ : C)) (F.obj X) := Functor.Monoidal.mapExactPairing F _ X
  have hL' : Pivotal.leftTrace (F.obj X) (F.obj (Xᘁ : C)) (𝟙 (F.obj X)) = dL • 𝟙 (𝟙_ D) := by
    rw [← F.map_id, Functor.Monoidal.leftTrace_map, hL, F.map_smul, F.map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]
  have hR' : Pivotal.rightTrace (F.obj X) (F.obj (Xᘁ : C)) (𝟙 (F.obj X)) = dR • 𝟙 (𝟙_ D) := by
    rw [← F.map_id, Functor.Monoidal.rightTrace_map, hR, F.map_smul, F.map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]
  rw [squaredNorm_eq_mul_of_exactPairing k X (Xᘁ : C) hL hR,
    squaredNorm_eq_mul_of_exactPairing k (F.obj X) (F.obj (Xᘁ : C)) hL' hR']

/-- **The global dimension is an invariant of linear monoidal equivalence.** Fusion categories
over an algebraically closed field that are equivalent by a linear monoidal functor have the
same global dimension. -/
theorem globalDim_eq_of_equivalence [IsFusion k C] [IsFusion k D] (F : C ⥤ D) [F.Monoidal]
    [F.Additive] [F.Linear k] [F.IsEquivalence] : globalDim k D = globalDim k C := by
  rw [globalDim_eq_finsum, globalDim_eq_finsum,
    ← finsum_comp_equiv (SimpleClass.equivOfEquivalence F.asEquivalence)]
  refine finsum_congr fun a => ?_
  obtain ⟨f⟩ := SimpleClass.nonempty_out_map_iso F a
  have hFX : Simple (F.obj a.out) := simple_obj F a.out
  exact (squaredNorm_eq_of_iso k f).trans (squaredNorm_map k F a.out)

end TensorCat
