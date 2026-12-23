import Canon.Lemmas.StringNet.ExtendedCoupon
import Canon.Lemmas.StringNet.ExtendedCrossSpan
import Canon.Lemmas.StringNet.PlaquetteAlgebra

/-!
# The relations that remove a small loop around a vertex of an extended surface

In the string-net space of an extended surface a small loop around a vertex of the cell
decomposition, coloured by an object `A`, is the dimension of `A`; around the marked point of
an embedded disc the loop crosses the strand that starts there by the half-braiding. This file
defines the subspace spanned by these relations, shows that a vector and its image under the
operator `B_p` differ by such relations, and that they are among the relations that define the
string-net space of the extended surface.

## Main definitions and results

* `StringNet.extendedLoopRelations`: the relations that remove a loop around a vertex.
* `StringNet.extendedLoops_apply_sub_smul_mem`: a loop around a vertex acts as the dimension of
  its colour up to these relations.
* `StringNet.sub_extendedPlaquette_apply_mem`: a vector and its image under `B_p` differ by
  these relations.
* `StringNet.extendedLoopRelations_le_extendedCrossRelations`: a closed loop is a loop joined
  to a strand by the identity, so these relations are among the relations that let a strand
  cross a vertex.
* `StringNet.sub_extendedPlaquette_apply_mem_extendedCrossRelations`: a vector and its image
  under `B_p` have the same class in the string-net space of the extended surface.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Definition

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- The relations on the string-net space of an extended surface without the vertices of the
cell decomposition that remove a small loop around a vertex at the price of the dimension of
its colour. -/
noncomputable def extendedLoopRelations : Submodule k (extendedSpace k C M o base Y) :=
  Submodule.span k
    {x | ∃ (p : V) (A : C) (G : ExtendedGraph C M o base Y),
      x = extendedLoops k M o base Y (loopAt p A) (extendedMk k M o base Y G.1 G.2) -
        PivotalCategoryB.scalarDim k A • extendedMk k M o base Y G.1 G.2}

variable {C}

/-- A loop around a vertex `p` acts on the string-net space of an extended surface as the
dimension of its colour, up to the relations that remove a loop around a vertex. -/
theorem extendedLoops_apply_sub_smul_mem (p : V) (A : C) (x : extendedSpace k C M o base Y) :
    extendedLoops k M o base Y (loopAt p A) x - PivotalCategoryB.scalarDim k A • x ∈
      extendedLoopRelations k C M o base Y := by
  have hle : Submodule.span k (Set.range fun G : ExtendedGraph C M o base Y =>
        extendedMk k M o base Y G.1 G.2) ≤
      (extendedLoopRelations k C M o base Y).comap
        (extendedLoops k M o base Y (loopAt p A) -
          PivotalCategoryB.scalarDim k A • LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨G, rfl⟩
    refine Submodule.subset_span ⟨p, A, G, ?_⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [span_range_extendedMk] at hle
  exact hle (Submodule.mem_top (x := x))

end Definition

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- **A vector of the string-net space of an extended surface and its image under the operator
`B_p` differ by relations that remove a loop around a vertex.** -/
theorem sub_extendedPlaquette_apply_mem [CharZero k] (p : V)
    (x : extendedSpace k C M o base Y) :
    x - extendedPlaquette k M o base Y p x ∈ extendedLoopRelations k C M o base Y := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hD := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  have hsum : ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2 =
      PivotalCategoryB.categoryDim k fun a : SimpleClass C => a.out := by
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  have hP : extendedPlaquette k M o base Y p =
      (PivotalCategoryB.categoryDim k fun a : SimpleClass C => a.out)⁻¹ •
        ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out •
          extendedLoops k M o base Y (loopAt p a.out) := by
    rw [extendedPlaquette, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, hsum]
  have h : x - extendedPlaquette k M o base Y p x =
      -((PivotalCategoryB.categoryDim k fun a : SimpleClass C => a.out)⁻¹ •
        ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out •
          (extendedLoops k M o base Y (loopAt p a.out) x -
            PivotalCategoryB.scalarDim k a.out • x)) := by
    simp_rw [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, ← sq]
    rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ hD, one_smul, neg_sub, hP,
      LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  rw [h]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (extendedLoops_apply_sub_smul_mem k M o base Y p a.out x)))

omit [IsAlgClosed k] [IsFusion k C] in
/-- **The loop relations of an extended surface are crossing relations**: a closed loop around
a vertex is a loop joined to a strand by the identity, whose partial trace is the dimension of
the colour of the loop. Here the endomorphisms of the unit object are the scalars and `base f`
is a side of the face `f` for every face `f`. -/
theorem extendedLoopRelations_le_extendedCrossRelations
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hbase : ∀ f, M.face (base f) = f) :
    extendedLoopRelations k C M o base Y ≤ extendedCrossRelations k C M o base Y := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, A, G, rfl⟩
  obtain ⟨d₀, rfl⟩ := M.vert_surjective p
  have hgen : extendedCouponMk k o base Y (loopAt (M.vert d₀) A)
        (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
        (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ (𝟙 _)) -
      extendedMk k M o base Y G.1 (fun f => G.2 f ≫
        listMap (legAt o G.1 d₀ (traceLeft _ _ (𝟙 _))) (walk M (base f))) ∈
      extendedCrossRelations k C M o base Y :=
    loopContraction_mem_extendedCrossRelations k C M o base Y A G d₀ (𝟙 _)
      ((mem_walk_base_iff M hbase _ _).2 rfl)
  have h2 : extendedMk k M o base Y G.1 (fun f => G.2 f ≫
      listMap (legAt o G.1 d₀ (traceLeft (loopAt (M.vert d₀) A (M.vert d₀)) (leg M o G.1 d₀)
        (𝟙 _))) (walk M (base f))) =
      PivotalCategoryB.scalarDim k A • extendedMk k M o base Y G.1 G.2 := by
    rw [traceLeft_id_eq_smul k hunit, extendedMk_comp_listMap_legAt_smul o base Y hbase,
      legAt_id, loopAt_of_eq rfl A]
    simp only [listMap_id, Category.comp_id]
  rw [extendedCouponMk_couponAt_id, h2] at hgen
  exact hgen

/-- **A vector of the string-net space of an extended surface without the vertices and its
image under the operator `B_p` have the same class in the string-net space of the extended
surface**: they differ by relations that let a strand cross a vertex. Here `base f` is a side
of the face `f` for every face `f`. -/
theorem sub_extendedPlaquette_apply_mem_extendedCrossRelations [CharZero k]
    (hbase : ∀ f, M.face (base f) = f) (p : V) (x : extendedSpace k C M o base Y) :
    x - extendedPlaquette k M o base Y p x ∈ extendedCrossRelations k C M o base Y :=
  extendedLoopRelations_le_extendedCrossRelations k M o base Y IsFusion.unit_end hbase
    (sub_extendedPlaquette_apply_mem k M o base Y p x)

end Fusion

end StringNet
