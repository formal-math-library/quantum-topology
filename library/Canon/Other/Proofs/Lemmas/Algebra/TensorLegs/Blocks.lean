import Canon.Other.Proofs.Lemmas.Algebra.TensorLegs.Merge
import Canon.Other.Proofs.Lemmas.Algebra.TensorLegs.Words

/-!
# Multiplying the legs of a tensor power in blocks

A map `f` cuts the legs of a tensor power of an algebra into blocks. The legs of a block are
multiplied in their order, the product standing in the leg that `f` names; no injectivity or
monotonicity is asked of `f`.

## Main definitions

* `Canon.LegMerge.mergeBlocks`: the ordered products of the blocks.

## Main statements

* `Canon.LegMerge.mergeBlocks_mul`: products of elements whose legs are in order in each block.
* `Canon.LegMerge.mergeBlocks_legMerge`: merging neighbours of one block first changes nothing.
-/

open scoped TensorProduct
open Function PiTensorProduct

noncomputable section

namespace Canon.LegMerge

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m n : ℕ}

variable (k A) in
/-- The legs of each block of `f` multiplied in their order, into the leg named by `f`. -/
def mergeBlocks (f : Fin m → Fin n) : (⨂[k] _ : Fin m, A) →ₗ[k] ⨂[k] _ : Fin n, A :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin k m (⨂[k] _ : Fin n, A)).compLinearMap
    fun i ↦ (inLeg (k := k) (A := A) (f i)).toLinearMap)

theorem mergeBlocks_tprod (f : Fin m → Fin n) (g : Fin m → A) :
    mergeBlocks k A f (PiTensorProduct.tprod k g) =
      ((List.finRange m).map fun i ↦ inLeg (k := k) (f i) (g i)).prod := by
  simp [mergeBlocks, List.ofFn_eq_map, -PiTensorProduct.singleAlgHom_apply]

/-- An ordered product of single legs is the elementary tensor of the products over the fibres. -/
theorem prod_map_inLeg {α ι : Type*} [DecidableEq ι] (F : α → ι) (G : α → A) (L : List α) :
    (L.map fun j ↦ inLeg (k := k) (F j) (G j)).prod =
      PiTensorProduct.tprod k fun i ↦ ((L.filter (F · = i)).map G).prod := by
  induction L with
  | nil => simp [PiTensorProduct.one_def, Pi.one_def]
  | cons j L ih =>
    rw [List.map_cons, List.prod_cons, ih, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext i
    by_cases h : F j = i
    · subst h; simp
    · simp [h, Ne.symm h]

/-- The block product of an elementary tensor is the tensor of the ordered products of the
blocks. -/
theorem mergeBlocks_tprod_eq (f : Fin m → Fin n) (g : Fin m → A) :
    mergeBlocks k A f (PiTensorProduct.tprod k g) =
      PiTensorProduct.tprod k fun i ↦ (((List.finRange m).filter (f · = i)).map g).prod := by
  rw [mergeBlocks_tprod, prod_map_inLeg]

theorem mergeBlocks_one (f : Fin m → Fin n) : mergeBlocks k A f 1 = 1 := by
  rw [PiTensorProduct.one_def, mergeBlocks_tprod]
  exact List.prod_eq_one fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact map_one _

theorem mergeBlocks_inLeg (f : Fin m → Fin n) (i : Fin m) (x : A) :
    mergeBlocks k A f (inLeg i x) = inLeg (f i) x := by
  rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, mergeBlocks_tprod,
    List.prod_map_eq_pow_single i _ fun j hj _ ↦ by
      rw [Pi.mulSingle_eq_of_ne hj, map_one],
    List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange i), pow_one,
    Pi.mulSingle_eq_same]

/-- The block product of a leg between two elementary tensors is that leg, renamed, between two
elements. -/
theorem exists_mergeBlocks_sandwich (f : Fin m → Fin n) (g g' : Fin m → A) (i : Fin m) :
    ∃ u v : ⨂[k] _ : Fin n, A, ∀ x : A,
      mergeBlocks k A f (PiTensorProduct.tprod k g * inLeg i x * PiTensorProduct.tprod k g') =
        u * inLeg (f i) x * v := by
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem (List.mem_finRange i)
  have hn : (L₁ ++ i :: L₂).Nodup := hL ▸ List.nodup_finRange m
  refine ⟨(L₁.map fun j ↦ inLeg (k := k) (f j) (g j * g' j)).prod * inLeg (f i) (g i),
    inLeg (f i) (g' i) * (L₂.map fun j ↦ inLeg (k := k) (f j) (g j * g' j)).prod, fun x ↦ ?_⟩
  rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
    PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod, mergeBlocks_tprod, hL,
    List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  have e : ∀ L : List (Fin m), i ∉ L →
      (L.map fun j ↦ inLeg (k := k) (f j) ((g * Pi.mulSingle i x * g' : Fin m → A) j)) =
        L.map fun j ↦ inLeg (k := k) (f j) (g j * g' j) := fun L hi ↦
    List.map_congr_left fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [hne]
  rw [e L₁ fun hi ↦ (List.nodup_append.1 hn).2.2 i hi i List.mem_cons_self rfl,
    e L₂ (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1]
  simp [map_mul, mul_assoc, -PiTensorProduct.singleAlgHom_apply]

/-- The block product is multiplicative on elements whose legs are in order in each block. -/
theorem mergeBlocks_mul (f : Fin m → Fin n) {S T : Finset (Fin m)}
    (hST : ∀ s ∈ S, ∀ t ∈ T, f s = f t → s ≤ t) {y z : ⨂[k] _ : Fin m, A}
    (hy : y ∈ legSubalgebra k A S) (hz : z ∈ legSubalgebra k A T) :
    mergeBlocks k A f (y * z) = mergeBlocks k A f y * mergeBlocks k A f z := by
  replace hy := mem_span_of_mem hy
  replace hz := mem_span_of_mem hz
  induction hy using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [add_mul, h₁, h₂]
  | smul r _ _ h => simp [h]
  | mem y hy =>
    induction hz using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [mul_add, h₁, h₂]
    | smul r _ _ h => simp [h]
    | mem z hz =>
      obtain ⟨g, hg, rfl⟩ := hy
      obtain ⟨g', hg', rfl⟩ := hz
      rw [PiTensorProduct.tprod_mul_tprod, mergeBlocks_tprod_eq, mergeBlocks_tprod_eq,
        mergeBlocks_tprod_eq, PiTensorProduct.tprod_mul_tprod]
      congr 1
      funext i
      refine prod_map_mul_of_pairwise g g' ?_
      refine List.Pairwise.imp_of_mem ?_ ((List.pairwise_lt_finRange m).filter _)
      intro s t hs ht hst
      simp only [List.mem_filter, decide_eq_true_eq] at hs ht
      by_contra hne
      rw [not_or] at hne
      have htS : t ∈ S := by by_contra h; exact hne.2 (hg t h)
      have hsT : s ∈ T := by by_contra h; exact hne.1 (hg' s h)
      exact absurd (hST t htS s hsT (ht.2.trans hs.2.symm)) (not_le.2 hst)
where
  /-- Pointwise products multiply out when of two factors in the wrong order one is `1`. -/
  prod_map_mul_of_pairwise {α : Type _} {M : Type _} [Monoid M] (a b : α → M) {L : List α}
      (hL : L.Pairwise fun s t ↦ b s = 1 ∨ a t = 1) :
      (L.map (a * b)).prod = (L.map a).prod * (L.map b).prod := by
    induction hL with
    | nil => simp
    | @cons s L hs _ ih =>
      simp only [List.map_cons, List.prod_cons, ih, Pi.mul_apply]
      by_cases hb : b s = 1
      · simp [hb, mul_assoc]
      · have : (L.map a).prod = 1 := List.prod_eq_one fun x hx ↦ by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
          exact (hs t ht).resolve_left hb
        simp [this, mul_assoc]

/-- Merging two neighbours of one block first does not change the block product. -/
theorem mergeBlocks_legMerge (f : Fin m → Fin n) {p q : Fin m} (hq : (q : ℕ) = p + 1)
    (hf : f p = f q) (x : ⨂[k] _ : Fin m, A) :
    mergeBlocks k A f (legMerge k A p q x) = mergeBlocks k A f x := by
  have hpq : p ≠ q := fun h ↦ by simp [h] at hq
  refine linear_ext (g := mergeBlocks k A f ∘ₗ legMerge k A p q) (g' := mergeBlocks k A f)
    (fun g ↦ ?_) x
  have hL : List.finRange m = (List.finRange m).take p ++
      p :: q :: (List.finRange m).drop ((p : ℕ) + 2) := by
    conv_lhs => rw [← List.take_append_drop p (List.finRange m)]
    rw [List.drop_eq_getElem_cons (by simp),
      List.drop_eq_getElem_cons (i := (p : ℕ) + 1) (by simp [← hq])]
    simp [← hq]
    omega
  have hn := List.nodup_finRange m
  rw [hL] at hn
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hn
  rw [LinearMap.comp_apply, legMerge_tprod hpq, mergeBlocks_tprod, mergeBlocks_tprod, hL]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  have e : ∀ j, j ≠ p → j ≠ q → mergeFactors p q g j = g j := fun j h₁ h₂ ↦ by
    simp [mergeFactors_apply, h₁, h₂]
  rw [List.map_congr_left (g := fun j ↦ inLeg (k := k) (f j) (g j)) fun j hj ↦ by
      rw [e j (hn.2.2 j hj p (.inl rfl)) (hn.2.2 j hj q (.inr (.inl rfl)))],
    List.map_congr_left (l := List.drop _ _) (g := fun j ↦ inLeg (k := k) (f j) (g j))
      fun j hj ↦ by
      rw [e j (fun h ↦ hn.2.1.1.2 (h ▸ hj)) (fun h ↦ hn.2.1.2.1 (h ▸ hj))]]
  simp [mergeFactors_apply, hpq, hf, map_mul, mul_assoc, -PiTensorProduct.singleAlgHom_apply]

end Canon.LegMerge

end
