import Canon.Other.Proofs.Category.QuantumDimension
import Canon.Other.Proofs.Category.Spherical
import Canon.Other.Proofs.Lemmas.Category.Rigidity.DualBases
import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
import Canon.Other.Proofs.Lemmas.Category.Center.Semisimple

/-!
# Dimensions in spherical fusion categories

Dimensions add over splittings, and the two traces of an identity are the dimension. No braiding is
used.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon

universe w v u

section Splitting

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

theorem endScalar_catTrace_sum {α : Type*} (t : Finset α) {X : C} (f : α → (X ⟶ X)) :
    endScalar k (catTrace (∑ a ∈ t, f a)) = ∑ a ∈ t, endScalar k (catTrace (f a)) :=
  (congrArg (endScalar k) (catTrace_sum t f)).trans (endScalar_sum t _)

/-- The dimension of an object in terms of the members of a splitting family. -/
theorem IsSplittingFamily.qdim_eq_sum_finrank {ι : Type w} [Fintype ι] {s : ι → C}
    (h : IsSplittingFamily k s) (A : C) :
    qdim k A = ∑ j, (finrank k (s j ⟶ A) : k) * qdim k (s j) := by
  rw [qdim, ← catTrace_id, ← h.total A]
  simp only [endScalar_catTrace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : ∀ b, endScalar k (catTrace (h.proj A j b ≫ h.incl A j b)) = qdim k (s j) := fun b => by
    rw [catTrace_comp_comm, h.incl_proj, if_pos rfl, one_smul, catTrace_id, qdim]
  simp [hb]

end Splitting

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsFusionCategory k C]

variable [IsSpherical C]

omit [IsAlgClosed k] in
theorem rightCatTrace_id_eq_qdim (X : C) : rightCatTrace (𝟙 X) = qdim k X • 𝟙 (𝟙_ C) := by
  rw [← IsSpherical.trace_eq, catTrace_id, qdim, endScalar_smul_id]

end Canon
