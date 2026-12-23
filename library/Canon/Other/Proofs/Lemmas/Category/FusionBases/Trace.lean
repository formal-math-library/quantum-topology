import Canon.Other.Proofs.Lemmas.Category.FusionBases.Braiding
import Canon.Other.Proofs.Lemmas.Category.Modular.BraidingTrace
import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
import Canon.Other.Proofs.Lemmas.Category.Modular.Transparency

/-!
# Dimensions and twists in bases of the fusion spaces

In a ribbon fusion category the twist of a label times its dimension is the trace of its
self-braiding, the sum of the braiding scalars times the dimensions.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.FusionBases

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsFusionCategory k C]
  {L : Type w} {fusion : L → L → Finset L} {unit : L} (B : FusionBases k C fusion unit)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C] in
/-- The members of the family of bases have scalar endomorphisms. -/
theorem hasScalarEnd (x : L) : HasScalarEnd_o k (B.obj x) where
  bijective_smul_id :=
    ⟨smul_left_injective k (B.isSplittingFamily.id_ne_zero x),
      fun f => ⟨_, B.isSplittingFamily.coeff_smul_id f⟩⟩

variable [BraidedCategory C] [RibbonCategory C]

variable {B} {R : L → L → L → kˣ}

/-- The twist times the dimension is the sum of the scalars of the self-braiding times the
dimensions. -/
theorem HasBraiding.twistScalar_mul_qdim (h : B.HasBraiding R) (x : L)
    [HasScalarEnd_o k (B.obj x)] :
    twistScalar k (B.obj x) * qdim k (B.obj x) =
      ∑ z ∈ fusion x x, (R x x z : k) * qdim k (B.obj z) := by
  rw [← endScalar_catTrace_braiding]
  change scalarTrace k _ _ = _
  rw [← Category.id_comp (β_ (B.obj x) (B.obj x)).hom, ← B.total x x, Preadditive.sum_comp,
    map_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Category.assoc, scalarTrace_comm, Category.assoc, h.incl_braiding_proj hz, map_smul,
    scalarTrace_id, smul_eq_mul]

end Canon.FusionBases
