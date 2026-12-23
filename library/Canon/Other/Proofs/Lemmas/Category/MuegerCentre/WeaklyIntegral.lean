import Canon.Other.Proofs.Category.MuegerCentre.Subcategory
import Canon.Other.Proofs.Category.Ribbon.Subcategory
import Canon.Other.Proofs.Lemmas.Category.Fusion.IntegerDimension.DimensionBound
import Canon.Other.Proofs.Lemmas.Category.Fusion.IntegerDimension.RationalDimensions
import Canon.Other.Proofs.Lemmas.Category.Fusion.SubcategoryFPDim
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.IntegerDimension
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Modular

/-!
# The Frobenius–Perron dimension of the Müger centre is bounded by the rank

The transparent simple objects of a ribbon fusion category have integer dimensions, so its Müger
centre is weakly integral, and the sum of the squared Frobenius–Perron dimensions of the
transparent simple objects is bounded in terms of the rank.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

section

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]

/-- A fusion subcategory of a ribbon fusion category is weakly integral if its simple objects have
rational dimensions. -/
theorem TensorSubcategory.isWeaklyIntegralFusion_of_qdim_rat (S : TensorSubcategory C)
    [IsFusionCategory k S.prop.FullSubcategory]
    (h : ∀ X : C, Simple X → S.prop X → ∃ q : ℚ, qdim k X = (q : k)) :
    IsWeaklyIntegralFusion k S.prop.FullSubcategory := by
  refine Canon.isWeaklyIntegralFusion_of_qdim_rat k fun s => ?_
  rw [qdim_fullSubcategory k S]
  exact h _ (S.simple_iff.1 inferInstance) s.rep.property

include k in
omit [IsAlgClosed k] [CharZero k] [BraidedCategory C] [RibbonCategory C] in
/-- A fusion subcategory has at most as many simple classes as the ambient category. -/
theorem TensorSubcategory.simpleRank_le (S : TensorSubcategory C) :
    simpleRank S.prop.FullSubcategory ≤ simpleRank C := by
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  exact Nat.card_le_card_of_injective _ S.ambientClass_injective

end

open scoped Classical in
/-- For each `N` there is a bound on the sum of the squared Frobenius–Perron dimensions of the
transparent simple classes of a ribbon fusion category of rank at most `N`. -/
theorem exists_bound_sum_fpDim_sq_muegerCentre (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (N : ℕ) :
    ∃ B : ℝ, ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
      [RibbonCategory C] [IsFusionCategory k C] [Fintype (SimpleClass C)],
      simpleRank C ≤ N →
      ∑ s : SimpleClass C with muegerCentre C s.rep, fpDim k s.rep ^ 2 ≤ B := by
  choose b hb using exists_bound_fpDimCategory.{w, v, u} k
  refine ⟨∑ r ∈ Finset.range (N + 1), |b r|, ?_⟩
  intro C _ _ _ _ _ _ _ _ _ _ _ hN
  let S : TensorSubcategory C := (⊤ : TensorSubcategory C).centralizer
  have := S.isFusionCategory k
  have hle : fpDimCategory k S.prop.FullSubcategory ≤ b (simpleRank S.prop.FullSubcategory) :=
    hb _ ⟨S.prop.FullSubcategory⟩ rfl (S.isWeaklyIntegralFusion_of_qdim_rat k fun X _ hX => by
      obtain ⟨n, hn⟩ := exists_qdim_eq_intCast_of_muegerCentre (k := k) hX
      exact ⟨n, by rw [hn, Rat.cast_intCast]⟩)
  rw [S.fpDimCategory_eq_sum k] at hle
  refine le_trans (le_of_eq ?_) (hle.trans ?_)
  · rfl
  · refine (le_abs_self _).trans (Finset.single_le_sum (f := fun r => |b r|)
      (fun r _ => abs_nonneg _) (Finset.mem_range.2 ?_))
    exact Nat.lt_succ_of_le ((S.simpleRank_le k).trans hN)

end Canon
