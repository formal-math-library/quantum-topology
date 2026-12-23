/-
The null graphs around a vertex, by the relations that contract one loop.
-/
import Canon.Lemmas.StringNet.CouponSanity
import Canon.Lemmas.StringNet.LoopUnit

/-!
# The null graphs around a vertex

The submodule `StringNet.crossRelations` is spanned by the combinations of graphs that agree
outside a disc around a vertex and whose values in the disc add up to zero. Each of them is a
combination of the relations with two terms only: a loop joined to a strand by an endomorphism,
and the strand with the partial trace of that endomorphism.

## Main results

* `StringNet.exists_unit_coupon`: a loop coloured by the unit object joined to a strand is an
  endomorphism of the strand alone.
* `StringNet.couponMk_sub_mk_mem_crossRelations`: a loop joined to a strand is its partial trace
  on the strand, up to null graphs.
* `StringNet.crossRelations_eq_span_contract`: these relations span the null graphs.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The partial trace of an endomorphism of the strand alone, next to a loop coloured by the
unit object, is that endomorphism. -/
theorem traceLeft_whiskerLeft_of_eq_unit {T : C} (hT : T = 𝟙_ C) {Z : C} (χ : Z ⟶ Z) :
    traceLeft T Z ((Tᘁ : C) ◁ χ) = χ := by
  subst hT
  have h := traceLeft_whiskerLeft_comp (T := 𝟙_ C) χ (𝟙 Z) (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.comp_id] at h
  have h1 : η_ (𝟙_ C) (unitDual C) ≫ pivotalEvaluation (𝟙_ C) = 𝟙 (𝟙_ C) := by
    rw [pivotalEvaluation_unit, ← leftUnitor_naturality, ← Category.assoc,
      coevaluation_comp_unitDualIso_hom, unitors_equal, Iso.inv_hom_id]
  rw [h, traceLeft_id, h1, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

variable {V : Type t}

omit [PivotalCategoryB C] in
/-- An endomorphism of the strand alone, next to a loop, conjugated by the identification of the
colour of a single loop at its vertex, is that endomorphism next to the loop. -/
theorem loopAtIso_conj_whiskerLeft {p v : V} (h : v = p) (T : C) {Z : C} (χ : Z ⟶ Z) :
    ((loopAtIso h T).invᘁ ▷ Z) ≫ ((Tᘁ : C) ◁ χ) ≫ ((loopAtIso h T).homᘁ ▷ Z) =
      ((loopAt p T v)ᘁ : C) ◁ χ := by
  rw [← whisker_exchange_assoc, ← comp_whiskerRight, ← comp_rightAdjointMate, Iso.hom_inv_id,
    rightAdjointMate_id, id_whiskerRight, Category.comp_id]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A single loop coloured by the unit object colours every vertex by the unit object. -/
theorem loopAt_unit (p : V) : loopAt p (𝟙_ C) = fun _ => 𝟙_ C := by
  classical
  funext v
  exact ite_self _

end Unit

section Span

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- Every endomorphism `χ` of the strand of a graph across a dart is the value in the disc of a
member of the family of graphs with loops: the loop coloured by the unit object, joined to the
strand by an endomorphism with partial trace `χ`, gives the graph with `χ` on the strand. -/
theorem exists_unit_coupon (G : Graph C M o base) (d₀ : D)
    (χ : leg M o G.1 d₀ ⟶ leg M o G.1 d₀) :
    ∃ φ : ((loopAt (M.vert d₀) (𝟙_ C) (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
        ((loopAt (M.vert d₀) (𝟙_ C) (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀,
      traceLeft _ _ φ = χ ∧
        couponMk k o base (loopAt (M.vert d₀) (𝟙_ C))
            (fun d => η_ (loopAt (M.vert d₀) (𝟙_ C) (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
            (couponAt o (loopAt (M.vert d₀) (𝟙_ C)) G.1 d₀ φ) =
          mk k M o base G.1 fun f => G.2 f ≫ listMap (legAt o G.1 d₀ χ) (walk M (base f)) := by
  refine ⟨((loopAt (M.vert d₀) (𝟙_ C) (M.vert d₀))ᘁ : C) ◁ χ,
    traceLeft_whiskerLeft_of_eq_unit (loopAt_of_eq rfl _) χ, ?_⟩
  have hl : loops k (C := C) M o base (loopAt (M.vert d₀) (𝟙_ C)) = LinearMap.id := by
    rw [loopAt_unit, loops_unit]
  have h := loopCoupon_whiskerLeft k o base (rfl : M.vert d₀ = M.vert d₀) G.1 G.2 (𝟙_ C) χ
  rw [hl, LinearMap.id_apply] at h
  rw [← h]
  dsimp only [loopCoupon]
  rw [loopAtIso_conj_whiskerLeft]

/-- Up to null graphs around the vertex of the dart `d₀`, a loop coloured `A` around the vertex
that is joined to the strand across `d₀` by `φ` is the partial trace of `φ` on the strand. -/
theorem couponMk_sub_mk_mem_crossRelations (A : C) (G : Graph C M o base) (d₀ : D)
    (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
      ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀)
    (hd₀ : d₀ ∈ walk M (base (M.face d₀))) :
    couponMk k o base (loopAt (M.vert d₀) A)
          (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
          (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) -
        mk k M o base G.1 (fun f => G.2 f ≫
          listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base f))) ∈
      crossRelations k C M o base := by
  obtain ⟨φ', ht, hc⟩ := exists_unit_coupon k o base G d₀ (traceLeft _ _ φ)
  refine Submodule.subset_span ⟨G, d₀, 2, ![(1 : k), -1], ![A, 𝟙_ C],
    Fin.cons φ (Fin.cons φ' finZeroElim), hd₀, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    change (1 : k) • traceLeft _ _ φ + (-1 : k) • traceLeft _ _ φ' = 0
    rw [ht, one_smul, neg_one_smul, add_neg_cancel]
  · rw [Fin.sum_univ_two]
    have hx : couponMk k o base (loopAt (M.vert d₀) A)
          (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
          (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) -
        mk k M o base G.1 (fun f => G.2 f ≫
          listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base f))) =
      (1 : k) • couponMk k o base (loopAt (M.vert d₀) A)
          (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
          (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) +
        (-1 : k) • couponMk k o base (loopAt (M.vert d₀) (𝟙_ C))
          (fun d => η_ (loopAt (M.vert d₀) (𝟙_ C) (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
          (couponAt o (loopAt (M.vert d₀) (𝟙_ C)) G.1 d₀ φ') := by
      rw [hc, one_smul, neg_one_smul, ← sub_eq_add_neg]
    exact hx

/-- **The null graphs around the vertices are spanned by the contractions of single loops.**
Here `base f` is a side of the face `f` for every face `f`. -/
theorem crossRelations_eq_span_contract (hbase : ∀ f, M.face (base f) = f) :
    crossRelations k C M o base = Submodule.span k
      {x | ∃ (A : C) (G : Graph C M o base) (d₀ : D)
          (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
            ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀),
        d₀ ∈ walk M (base (M.face d₀)) ∧
        x = couponMk k o base (loopAt (M.vert d₀) A)
              (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
              (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) -
            mk k M o base G.1 fun f =>
              G.2 f ≫ listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base f))} := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨G, d₀, n, c, A, φ, hd₀, hsum, rfl⟩
    let L : (leg M o G.1 d₀ ⟶ leg M o G.1 d₀) →ₗ[k] space k C M o base :=
      { toFun := fun χ =>
          mk k M o base G.1 fun f => G.2 f ≫ listMap (legAt o G.1 d₀ χ) (walk M (base f))
        map_add' := fun χ χ' => by
          refine mk_add (M.face d₀) (fun f' hf' => ?_) ?_
          · have hnot : d₀ ∉ walk M (base f') := fun hmem =>
              hf' ((mem_walk_base_iff M hbase f' d₀).1 hmem).symm
            dsimp only [legAt]
            rw [listMap_update_of_notMem _ _ hnot, listMap_update_of_notMem _ _ hnot,
              listMap_update_of_notMem _ _ hnot]
            exact ⟨rfl, rfl⟩
          · dsimp only [legAt]
            rw [listMap_update_add _ _ _ _ (nodup_walk M _) hd₀, Preadditive.comp_add]
        map_smul' := fun a χ =>
          mk_comp_listMap_legAt_smul o base hbase G.1 G.2 d₀ a χ }
    have hL : ∑ i, c i • L (traceLeft _ _ (φ i)) = 0 := by
      simp only [← map_smul, ← map_sum, hsum, map_zero]
    rw [SetLike.mem_coe, ← sub_zero (∑ i, c i • _), ← hL, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← smul_sub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A i, G, d₀, φ i, hd₀, rfl⟩)
  · rintro _ ⟨A, G, d₀, φ, hd₀, rfl⟩
    exact couponMk_sub_mk_mem_crossRelations k o base A G d₀ φ hd₀

end Span

end StringNet
