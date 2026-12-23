/-
The blocks of an operator that exchanges two idempotents, on its scale.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Fredholm
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Blocks of the operator on the scale

Let idempotents `P` and `Q` of the smooth sections be bounded in every order and satisfy
`T P = Q T` and `T Q = P T`, as the two projections of a graded bundle do for an odd operator.
Then the extension of `T` maps the image of `P` in order `m + 1` to the image of `Q` in order `m`,
it is Fredholm there, its kernel is the smooth kernel in the image of `P`, and the smooth kernel
in the image of `Q` is a complement of its range.

## Main definitions and results

* `SpectralFlow.SolvableOperator.part`: the image of an idempotent in one order.
* `SpectralFlow.SolvableOperator.blockMap`: the block.
* `SpectralFlow.SolvableOperator.isFredholm_blockMap`: it is Fredholm.
* `SpectralFlow.SolvableOperator.finrank_ker_blockMap`: the kernel.
* `SpectralFlow.SolvableOperator.index_blockMap`: the index.
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

/-- A bounded operator with closed range between Banach spaces is strict. -/
theorem isStrictMap_of_isClosed_range {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (f : X →L[ℝ] Y)
    (h : IsClosed (f.range : Set Y)) : Topology.IsStrictMap f := by
  have : CompleteSpace f.range := h.completeSpace_coe
  refine (LinearMap.isStrictMap_iff_isOpenQuotientMap_rangeRestrict (f := f.toLinearMap)).mpr ?_
  exact ⟨LinearMap.surjective_rangeRestrict _, f.rangeRestrict.continuous,
    f.rangeRestrict.isOpenMap (LinearMap.surjective_rangeRestrict _)⟩

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {P Q : S →ₗ[ℝ] S}

/-- The image in order `m` of a map bounded there. -/
def part {m : ℕ} (hP : hT.IsScaleBounded m m P) : Submodule ℝ (Completion S) :=
  (scaleMap hP).range

/-- The image of an idempotent is where its extension is the identity. -/
theorem mem_part_iff {m : ℕ} (hP : hT.IsScaleBounded m m P) (hPP : ∀ u, P (P u) = P u)
    {x : Completion S} : x ∈ part hP ↔ scaleMap hP x = x := by
  refine ⟨?_, fun h => ⟨x, h⟩⟩
  rintro ⟨y, rfl⟩
  have h : (scaleMap hP).comp (scaleMap hP) = scaleMap hP :=
    ext_embed (hT := hT) (m := m) fun u => by simp [scaleMap_embed, hPP]
  exact congrArg (fun f => f y) h

/-- The image of an idempotent is closed. -/
theorem isClosed_part {m : ℕ} (hP : hT.IsScaleBounded m m P) (hPP : ∀ u, P (P u) = P u) :
    IsClosed (part hP : Set (Completion S)) := by
  have h : (part hP : Set (Completion S)) = {x | scaleMap hP x = x} :=
    Set.ext fun x => mem_part_iff hP hPP
  rw [h]
  exact isClosed_eq (scaleMap hP).continuous continuous_id

/-- Smooth sections in the image lie in the image. -/
theorem embed_mem_part {m : ℕ} (hP : hT.IsScaleBounded m m P) {u : S} (hu : P u = u) :
    hT.embed m u ∈ part hP :=
  ⟨hT.embed m u, (scaleMap_embed hP u).trans (by rw [hu])⟩

/-- The operator carries one extension to the other. -/
theorem scaleMap_baseMap {m : ℕ} (hP : hT.IsScaleBounded (m + 1) (m + 1) P)
    (hQ : hT.IsScaleBounded m m Q) (hTP : ∀ u, T (P u) = Q (T u)) (x : Completion S) :
    scaleMap hQ (hT.baseMap x) = hT.baseMap (scaleMap hP x) := by
  have h : (scaleMap hQ).comp hT.baseMap = hT.baseMap.comp (scaleMap hP) :=
    ext_embed (hT := hT) (m := m + 1) fun u => by simp [scaleMap_embed, baseMap_embed, hTP]
  exact congrArg (fun f => f x) h

/-- The operator maps the image of `P` in order `m + 1` to that of `Q` in order `m`. -/
theorem baseMap_mem_part {m : ℕ} (hP : hT.IsScaleBounded (m + 1) (m + 1) P)
    (hQ : hT.IsScaleBounded m m Q) (hTP : ∀ u, T (P u) = Q (T u)) {x : Completion S}
    (hx : x ∈ part hP) : hT.baseMap x ∈ part hQ := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨hT.baseMap y, scaleMap_baseMap hP hQ hTP y⟩

/-- The block of the operator. -/
def blockMap {m : ℕ} (hP : hT.IsScaleBounded (m + 1) (m + 1) P)
    (hQ : hT.IsScaleBounded m m Q) (hTP : ∀ u, T (P u) = Q (T u)) : part hP →L[ℝ] part hQ :=
  hT.baseMap.restrict fun _ hx => baseMap_mem_part hP hQ hTP hx

/-- The value of the block. -/
theorem coe_blockMap {m : ℕ} (hP : hT.IsScaleBounded (m + 1) (m + 1) P)
    (hQ : hT.IsScaleBounded m m Q) (hTP : ∀ u, T (P u) = Q (T u)) (x : part hP) :
    (blockMap hP hQ hTP x : Completion S) = hT.baseMap x := rfl

variable {m : ℕ} (hP : hT.IsScaleBounded (m + 1) (m + 1) P) (hQ : hT.IsScaleBounded m m Q)
  (hPP : ∀ u, P (P u) = P u) (hQQ : ∀ u, Q (Q u) = Q u) (hTP : ∀ u, T (P u) = Q (T u))
  (hTQ : ∀ u, T (Q u) = P (T u))

include hPP in
/-- The kernel of the block is the smooth kernel in the image of `P`. -/
theorem map_ker_blockMap :
    (blockMap hP hQ hTP).ker.map (part hP).subtype =
      (LinearMap.ker T ⊓ LinearMap.range P).map (hT.embed (m + 1)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : (x : Completion S) ∈ hT.baseMap.ker :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    rw [ker_baseMap, ← hT.map_embed_ker (m + 1)] at hx0
    obtain ⟨a, ha, hax⟩ := hx0
    refine ⟨a, ⟨ha, a, hT.embed_injective (m + 1) ?_⟩, hax⟩
    rw [← scaleMap_embed hP, hax]
    exact (mem_part_iff hP hPP).mp x.2
  · rintro _ ⟨_, ⟨ha, b, rfl⟩, rfl⟩
    refine ⟨⟨hT.embed (m + 1) (P b), embed_mem_part hP (hPP b)⟩, ?_, rfl⟩
    refine Subtype.ext ?_
    show hT.baseMap (hT.embed (m + 1) (P b)) = 0
    rw [baseMap_embed, LinearMap.mem_ker.mp ha, map_zero]

include hPP in
/-- The dimension of the kernel of the block. -/
theorem finrank_ker_blockMap :
    finrank ℝ (blockMap hP hQ hTP).ker = finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range P) := by
  rw [(Submodule.equivMapOfInjective _ (part hP).injective_subtype
    (blockMap hP hQ hTP).ker).finrank_eq, map_ker_blockMap hP hQ hPP hTP]
  exact (Submodule.equivMapOfInjective _ (hT.embed_injective (m + 1)) _).finrank_eq.symm

include hPP in
/-- The kernel of the block has finite dimension. -/
theorem finiteDimensional_ker_blockMap : FiniteDimensional ℝ (blockMap hP hQ hTP).ker := by
  have h := hT.toRegularOperator.finiteDimensional_ker_sub 0
  rw [zero_smul, sub_zero] at h
  have : FiniteDimensional ℝ ↥(LinearMap.ker T ⊓ LinearMap.range P) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional ℝ ↥((blockMap hP hQ hTP).ker.map (part hP).subtype) := by
    rw [map_ker_blockMap hP hQ hPP hTP]
    infer_instance
  exact Module.Finite.equiv
    (Submodule.equivMapOfInjective _ (part hP).injective_subtype _).symm

/-- The smooth kernel in the image of `Q`, inside the image in order `m`. -/
def blockCokernel (hQ : hT.IsScaleBounded m m Q) : Submodule ℝ (part hQ) :=
  ((LinearMap.ker T ⊓ LinearMap.range Q).map (hT.embed m)).comap (part hQ).subtype

include hQQ hTQ in
/-- **The range of the block** has the smooth kernel in the image of `Q` as a complement. -/
theorem isCompl_range_blockMap :
    IsCompl (blockMap hP hQ hTP).range (blockCokernel hQ) := by
  refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr ?_), codisjoint_iff.mpr ?_⟩
  · rintro y ⟨⟨x, hx⟩, hy⟩
    obtain ⟨z, hz, hzy⟩ := hy
    refine Subtype.ext ((Submodule.mem_bot ℝ).mp
      ((Submodule.orthogonal_disjoint ((LinearMap.ker T).map (hT.embed 0))).le_bot ⟨?_, ?_⟩))
    · rw [← hT.map_embed_ker m]
      exact ⟨z, hz.1, hzy⟩
    · rw [← range_baseMap]
      exact ⟨x, congrArg Subtype.val hx⟩
  · refine Submodule.eq_top_iff'.mpr fun y => ?_
    have h0 := hT.finiteDimensional_ker_baseMap
    obtain ⟨p, hp, q, hq, hy⟩ := hT.baseMap.ker.exists_add_mem_mem_orthogonal (y : Completion S)
    rw [ker_baseMap, ← range_baseMap] at hq
    obtain ⟨x, rfl⟩ := hq
    rw [ker_baseMap, ← hT.map_embed_ker m] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    refine Submodule.mem_sup.mpr ⟨blockMap hP hQ hTP ⟨scaleMap hP x, ⟨x, rfl⟩⟩, ⟨_, rfl⟩,
      ⟨hT.embed m (Q z), embed_mem_part hQ (hQQ z)⟩, ⟨Q z, ⟨?_, ⟨z, rfl⟩⟩, rfl⟩, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, hTQ, LinearMap.mem_ker.mp hz, map_zero]
    · refine Subtype.ext ?_
      show hT.baseMap (scaleMap hP x) + hT.embed m (Q z) = y
      rw [← scaleMap_baseMap hP hQ hTP, ← scaleMap_embed hQ, ← map_add, add_comm,
        show hT.embed m z + hT.baseMap x = y from hy.symm]
      exact (mem_part_iff hQ hQQ).mp y.2

/-- The dimension of the smooth cokernel. -/
theorem finrank_blockCokernel (hQQ : ∀ u, Q (Q u) = Q u) :
    finrank ℝ (blockCokernel hQ) = finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range Q) := by
  have h : (LinearMap.ker T ⊓ LinearMap.range Q).map (hT.embed m) ≤ part hQ := by
    rintro _ ⟨_, ⟨-, b, rfl⟩, rfl⟩
    exact embed_mem_part hQ (hQQ b)
  exact (Submodule.comapSubtypeEquivOfLe h).finrank_eq.trans
    (Submodule.equivMapOfInjective _ (hT.embed_injective m) _).finrank_eq.symm

include hQQ in
/-- The smooth cokernel has finite dimension. -/
theorem finiteDimensional_blockCokernel : FiniteDimensional ℝ (blockCokernel hQ) := by
  have h := hT.toRegularOperator.finiteDimensional_ker_sub 0
  rw [zero_smul, sub_zero] at h
  have : FiniteDimensional ℝ ↥(LinearMap.ker T ⊓ LinearMap.range Q) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hle : (LinearMap.ker T ⊓ LinearMap.range Q).map (hT.embed m) ≤ part hQ := by
    rintro _ ⟨_, ⟨-, b, rfl⟩, rfl⟩
    exact embed_mem_part hQ (hQQ b)
  exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hle).symm

include hPP hQQ hTQ in
/-- **The index of the block** is the difference of the two smooth kernels. -/
theorem index_blockMap :
    (blockMap hP hQ hTP).toLinearMap.index =
      (finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range P) : ℤ) -
        finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range Q) := by
  rw [LinearMap.index, finrank_ker_blockMap hP hQ hPP hTP,
    (Submodule.quotientEquivOfIsCompl _ _
      (isCompl_range_blockMap hP hQ hQQ hTP hTQ)).finrank_eq, finrank_blockCokernel hQ hQQ]

include hPP hQQ hTQ in
/-- **The block is Fredholm.** -/
theorem isFredholm_blockMap : (blockMap hP hQ hTP).IsFredholm := by
  set f := blockMap hP hQ hTP
  have := finiteDimensional_ker_blockMap hP hQ hPP hTP
  have := finiteDimensional_blockCokernel hQ hQQ
  have hclosed : IsClosed (f.range : Set (part hQ)) := by
    have h : (f.range : Set (part hQ)) =
        Subtype.val ⁻¹' (((LinearMap.ker T).map (hT.embed 0))ᗮ : Set (Completion S)) := by
      rw [← range_baseMap]
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, hx⟩
        refine ⟨⟨scaleMap hP x, x, rfl⟩, Subtype.ext ?_⟩
        show hT.baseMap (scaleMap hP x) = y
        rw [← scaleMap_baseMap hP hQ hTP, show hT.baseMap x = y from hx]
        exact (mem_part_iff hQ hQQ).mp y.2
    rw [h]
    exact (Submodule.isClosed_orthogonal _).preimage continuous_subtype_val
  have : CompleteSpace (part hP) := (isClosed_part hP hPP).completeSpace_coe
  have : CompleteSpace (part hQ) := (isClosed_part hQ hQQ).completeSpace_coe
  exact ⟨isStrictMap_of_isClosed_range f hclosed, hclosed, ‹_›,
    (Submodule.quotientEquivOfIsCompl _ _
      (isCompl_range_blockMap hP hQ hQQ hTP hTQ)).symm.finiteDimensional,
    Submodule.ClosedComplemented.of_finiteDimensional _⟩

end SpectralFlow.SolvableOperator
