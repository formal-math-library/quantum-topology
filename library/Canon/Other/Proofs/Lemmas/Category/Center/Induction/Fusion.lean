import Canon.Other.Proofs.Category.Center.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Center.Finiteness
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Trace
import Canon.Other.Proofs.Lemmas.Category.Fusion.SphericalFusion
import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
import Canon.Other.Proofs.Category.Fusion.GrothendieckRing
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# The centre of a spherical fusion category

Over an algebraically closed field every object of a spherical fusion category has an induced
object in the centre, weighted by the dimensions of the simple objects, and the dimension of an
object of the centre is that of the underlying object.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsFusionCategory k C]

variable [IsSpherical C]

omit [IsAlgClosed k] in
/-- The right trace of the inverse pivotal isomorphism is the dimension. -/
theorem rightQuantumTrace_pivotalIso_inv (X : C) :
    rightQuantumTrace (PivotalCategory.pivotalIso X).inv = qdim k X • 𝟙 (𝟙_ C) := by
  rw [← rightCatTrace_id_eq_qdim, rightCatTrace, Category.comp_id]

namespace DrinfeldCenter

/-- Every object of a spherical fusion category has an induced object in the centre. -/
theorem exists_isInduced_rep [Fintype (SimpleClass C)] :
    ∃ (u : SimpleClass C) (e : u.rep ≅ 𝟙_ C), qdim k u.rep = 1 ∧ ∀ X : C, ∃ Y i p,
      IsInduced (isSplittingFamily_simpleRep k) e (fun j => PivotalCategory.pivotalIso j.rep)
        (fun j : SimpleClass C => qdim k j.rep) X Y i p := by
  have := simple_unit k (C := C)
  obtain ⟨e⟩ := SimpleClass.rep_mk (𝟙_ C)
  have hu : qdim k (SimpleClass.mk (𝟙_ C)).rep = 1 := by
    rw [qdim, catDim_congr e, catDim_unit, endScalar_id]
  refine ⟨_, e, hu, fun X => ?_⟩
  have := CategoryTheory.Abelian.hasFiniteBiproducts (C := C)
  exact exists_isInduced (isSplittingFamily_simpleRep k) e
    (fun h => (zero_ne_one : (0 : k) ≠ 1)
      ((HasScalarEnd_o.bijective_smul_id (X := 𝟙_ C)).1 (by simp [h])))
    (fun j => rightQuantumTrace_pivotalIso_inv j.rep) (fun j => qdim_simple_ne_zero j.rep)
    (by rw [hu, one_smul]; exact (catDim_congr e).trans catDim_unit) X

omit [IsAlgClosed k] [IsSpherical C] in
/-- An object of the centre has the dimension of its underlying object. -/
theorem qdim_center [IsFusionCategory k (DrinfeldCenter C)] (X : DrinfeldCenter C) :
    qdim k X = qdim k X.1 := by
  refine (endScalar_eq_iff.2 (hom_ext ?_))
  rw [catDim_f]
  exact (endScalar_smul_id _).symm

end DrinfeldCenter

end Canon
