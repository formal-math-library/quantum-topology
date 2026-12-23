/-
Elements of a coset of a reflection subgroup of the Weyl group with many fixed vectors.
-/
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# Cosets of reflection subgroups

Let `w` be an element of the Weyl group of a root datum and `W'` the subgroup that the reflections
in some roots generate.  In the coset `W' w` there is an element that fixes, for each of these
roots, a function on the weights that does not vanish on it
(`StatementNotions.GenusOne.exists_mul_forall_exists_fixed`): the one that fixes the most weights.
Indeed, if no function that `w` fixes is different from zero on a root `α`, then `w` moves a weight
`v` to `v + n α` with `n > 0`, and the product with the reflection in `α` fixes `v` and all that `w`
fixes.
-/

open Module

namespace StatementNotions.GenusOne

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N} {w : M ≃ₗ[ℤ] M}

/-- The canonical form is invariant under the Weyl group. -/
theorem rootForm_apply_apply [Fintype ι] (hw : w ∈ Subgroup.closure (Set.range P.reflection))
    (x y : M) : P.RootForm (w x) (w y) = P.RootForm x y := by
  induction hw using Subgroup.closure_induction generalizing x y with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact P.rootForm_reflection_reflection_apply i x y
  | one => rfl
  | mul v w _ _ hv hw => exact (hv _ _).trans (hw x y)
  | inv w _ hw =>
    rw [← hw, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, mul_inv_cancel]
    rfl

/-- The Weyl group permutes the roots. -/
theorem exists_apply_root_eq (hw : w ∈ Subgroup.closure (Set.range P.reflection)) (i : ι) :
    ∃ j, w (P.root i) = P.root j := by
  induction hw using Subgroup.closure_induction'' generalizing i with
  | mem w hw =>
    obtain ⟨k, rfl⟩ := hw
    exact ⟨_, (P.root_reflectionPerm k i).symm⟩
  | one => exact ⟨i, rfl⟩
  | mul v w _ _ hv hw =>
    obtain ⟨j, hj⟩ := hw i
    obtain ⟨k, hk⟩ := hv j
    exact ⟨k, (congrArg v hj).trans hk⟩
  | inv_mem w hw =>
    obtain ⟨k, rfl⟩ := hw
    exact ⟨_, (P.root_reflectionPerm k i).symm⟩

/-- The Weyl group changes a weight by a combination of the roots. -/
theorem apply_sub_mem_rootSpan (hw : w ∈ Subgroup.closure (Set.range P.reflection)) (x : M) :
    w x - x ∈ P.rootSpan ℤ := by
  induction hw using Subgroup.closure_induction generalizing x with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    rw [P.reflection_apply, sub_sub_cancel_left]
    exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  | one => simp
  | mul v w _ _ hv hw =>
    rw [← sub_add_sub_cancel]
    exact add_mem (hv (w x)) (hw x)
  | inv w _ hw =>
    rw [← neg_mem_iff, neg_sub]
    convert hw (w⁻¹ x)
    exact (w.apply_symm_apply x).symm

/-- An element of the Weyl group that fixes the roots is trivial. -/
theorem eq_one_of_forall_apply_root_eq [Finite ι]
    (hw : w ∈ Subgroup.closure (Set.range P.reflection)) (h : ∀ i, w (P.root i) = P.root i) :
    w = 1 := by
  have := Fintype.ofFinite ι
  refine LinearEquiv.ext fun x => ?_
  have hs := apply_sub_mem_rootSpan hw x
  by_contra h0
  refine (P.rootForm_pos_of_ne_zero hs (sub_ne_zero.2 h0)).ne' ?_
  suffices hB : ∀ y ∈ P.rootSpan ℤ, P.RootForm (w x - x) y = 0 from hB _ hs
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    nth_rewrite 1 [← h i]
    exact rootForm_apply_apply hw _ _
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

/-- The Weyl group is finite. -/
theorem finite_closure_reflection [Finite ι] :
    Finite (Subgroup.closure (Set.range P.reflection)) := by
  choose σ hσ using fun w : Subgroup.closure (Set.range P.reflection) => exists_apply_root_eq w.2
  refine Finite.of_injective σ fun v w h => inv_mul_eq_one.1 (Subtype.ext
    (eq_one_of_forall_apply_root_eq (v⁻¹ * w).2 fun i => v.1.injective ?_))
  refine (v.1.apply_symm_apply (w.1 (P.root i))).trans ?_
  rw [hσ, hσ, h]

/-- Elements of the Weyl group have finite order. -/
theorem isOfFinOrder_of_mem_closure [Finite ι]
    (hw : w ∈ Subgroup.closure (Set.range P.reflection)) : IsOfFinOrder w :=
  have := finite_closure_reflection (P := P)
  Submonoid.isOfFinOrder_coe.2 (isOfFinOrder_of_finite (⟨w, hw⟩ : Subgroup.closure _))

/-- The sum over the powers of an element of finite order is fixed. -/
theorem apply_sum_range_pow {w : M ≃ₗ[ℤ] M} {n : ℕ} (hn : w ^ n = 1) (x : M) :
    w (∑ k ∈ Finset.range n, (w ^ k) x) = ∑ k ∈ Finset.range n, (w ^ k) x := by
  have h := (Finset.sum_range_succ' (fun j ↦ (w ^ j) x) n).symm.trans
      (Finset.sum_range_succ (fun j ↦ (w ^ j) x) n)
  rw [hn, pow_zero, add_left_inj] at h
  rw [map_sum, ← h]
  exact Finset.sum_congr rfl fun k _ => by rw [pow_succ', LinearEquiv.mul_apply]

/-- The sum over the powers of an element is fixed. -/
theorem apply_sum_pow (w : M ≃ₗ[ℤ] M) (x : M) :
    w (∑ k ∈ Finset.range (orderOf w), (w ^ k) x) = ∑ k ∈ Finset.range (orderOf w), (w ^ k) x :=
  apply_sum_range_pow (pow_orderOf_eq_one w) x

/-- A coroot is a multiple of the product with its root. -/
theorem rootForm_self_mul_coroot' [Fintype ι] (i : ι) (x : M) :
    P.RootForm (P.root i) (P.root i) * P.coroot' i x = 2 * P.RootForm (P.root i) x := by
  have h := congrArg (P.toLinearMap x) (P.rootForm_self_smul_coroot i)
  rw [map_smul, map_nsmul, smul_eq_mul, P.toLinearMap_apply_apply_Polarization] at h
  simpa using h

/-- The sum over the powers of an element of the Weyl group at a root is zero or not orthogonal to
the root. -/
theorem coroot'_sum_range_pow_ne_zero [Finite ι]
    (hw : w ∈ Subgroup.closure (Set.range P.reflection)) {n : ℕ} (hn : w ^ n = 1) {i : ι}
    (h : ∑ k ∈ Finset.range n, (w ^ k) (P.root i) ≠ 0) :
    P.coroot' i (∑ k ∈ Finset.range n, (w ^ k) (P.root i)) ≠ 0 := fun h₀ => by
  have := Fintype.ofFinite ι
  have hws := apply_sum_range_pow hn (P.root i)
  set s := ∑ k ∈ Finset.range n, (w ^ k) (P.root i)
  have hs : s ∈ P.rootSpan ℤ := sum_mem fun k _ => by
    obtain ⟨j, hj⟩ := exists_apply_root_eq (pow_mem hw k) i
    exact hj ▸ Submodule.subset_span ⟨j, rfl⟩
  have hvs (k : ℕ) : (w ^ k) s = s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, LinearEquiv.mul_apply, hws, ih]
  have h1 := rootForm_self_mul_coroot' (P := P) i s
  rw [h₀, mul_zero, eq_comm] at h1
  refine (P.rootForm_pos_of_ne_zero hs h).ne' ((map_sum (P.RootForm s) _ _).trans
    (Finset.sum_eq_zero fun k _ => ?_))
  have h2 := rootForm_apply_apply (pow_mem hw k) s (P.root i)
  rw [hvs] at h2
  exact h2.trans ((P.rootForm_symmetric.eq _ _).trans ((mul_eq_zero.1 h1).resolve_left two_ne_zero))

/-- The rank of the weights that an element of the Weyl group fixes. -/
noncomputable def fixedRank (w : M ≃ₗ[ℤ] M) : ℕ :=
  finrank ℤ (LinearMap.eqLocus w.toLinearMap LinearMap.id)

/-- If the sum over the powers of an element of the Weyl group kills a root, the product with the
reflection in this root fixes more weights. -/
theorem fixedRank_lt_reflection_mul [Finite ι] [Free ℤ M] [Module.Finite ℤ M]
    (hw : w ∈ Subgroup.closure (Set.range P.reflection)) {i : ι}
    (hi : ∑ k ∈ Finset.range (orderOf w), (w ^ k) (P.root i) = 0) :
    fixedRank w < fixedRank (P.reflection i * w) := by
  have := Fintype.ofFinite ι
  set n := orderOf w
  have hn : 0 < n := (isOfFinOrder_of_mem_closure hw).orderOf_pos
  set v := ∑ k ∈ Finset.range n, k • (w ^ k) (P.root i)
  have hv : w v = v + n • P.root i := by
    have h := (Finset.sum_range_succ' (fun k ↦ k • (w ^ k) (P.root i)) n).symm.trans
      (Finset.sum_range_succ _ n)
    simp only [zero_smul, add_zero, add_smul, one_smul, Finset.sum_add_distrib, pow_succ',
      LinearEquiv.mul_apply] at h
    rw [pow_orderOf_eq_one, ← map_sum, hi, map_zero, add_zero] at h
    refine Eq.trans ?_ h
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_nsmul _ _ _
  have hB := P.rootForm_pos_of_ne_zero (Submodule.subset_span ⟨i, rfl⟩) (P.ne_zero i)
  have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : P.coroot' i v = -n := by
    have h := rootForm_apply_apply hw v v
    rw [hv] at h
    simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul] at h
    have h' : P.RootForm v (P.root i) = P.RootForm (P.root i) v := P.rootForm_symmetric.eq _ _
    refine mul_left_cancel₀ hB.ne' (mul_left_cancel₀ hn' ?_)
    rw [rootForm_self_mul_coroot']
    linear_combination h - n * h'
  have h2 {x : M} (hx : w x = x) : P.coroot' i x = 0 := by
    have h := rootForm_apply_apply hw v x
    rw [hv, hx, map_add, LinearMap.add_apply, add_eq_left, map_nsmul, LinearMap.smul_apply,
      nsmul_eq_mul] at h
    refine mul_left_cancel₀ hB.ne' ?_
    rw [rootForm_self_mul_coroot', (mul_eq_zero.1 h).resolve_left hn', mul_zero, mul_zero]
  let b := finBasis ℤ (LinearMap.eqLocus w.toLinearMap LinearMap.id)
  have h3 : P.reflection i (w v) = v := by
    rw [P.reflection_apply, hv, map_add, map_nsmul, h1, P.root_coroot'_eq_pairing, P.pairing_same,
      nsmul_eq_mul, mul_two, neg_add_cancel_left, Nat.cast_smul_eq_nsmul, add_sub_cancel_right]
  have h4 (x : M) (hx : w x = x) : P.reflection i (w x) = x := by
    rw [P.reflection_apply, hx, h2 hx, zero_smul, sub_zero]
  have hf : LinearIndependent ℤ (Fin.cons v fun j => (b j : M) : Fin _ → M) := by
    refine .finCons' _ _ (b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _))
      fun c y hy hcy => ?_
    have hy' : w y = y := (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (b j).2) hy :
      y ∈ LinearMap.eqLocus w.toLinearMap LinearMap.id)
    have h := congrArg w hcy
    rw [map_add, map_smul, hv, hy', smul_add, add_right_comm, hcy, zero_add, map_zero,
      smul_eq_zero] at h
    exact h.resolve_right fun h0 =>
      P.ne_zero i ((smul_eq_zero.1 ((natCast_zsmul _ n).trans h0)).resolve_left hn')
  have h5 : ∀ j, (Fin.cons v fun j => (b j : M) : Fin _ → M) j ∈
      LinearMap.eqLocus (P.reflection i * w).toLinearMap LinearMap.id :=
    Fin.cases h3 fun j => h4 _ (b j).2
  exact Nat.lt_of_succ_le ((Fintype.card_fin _).ge.trans (LinearIndependent.of_comp
    (Submodule.subtype _) (v := fun j => ⟨_, h5 j⟩) hf).fintype_card_le_finrank)

/-- In the coset of a reflection subgroup there is an element that fixes, for each of the roots that
generate the subgroup, a function that does not vanish on it. -/
theorem exists_mul_forall_exists_fixed [Finite ι] [Free ℤ M] [Module.Finite ℤ M]
    (hw : w ∈ Subgroup.closure (Set.range P.reflection)) (S : Set ι) :
    ∃ u ∈ Subgroup.closure (P.reflection '' S), ∀ i ∈ S, ∃ h : M →+ ℤ,
      (∀ x, h (u (w x)) = h x) ∧ h (P.root i) ≠ 0 := by
  let W := Subgroup.closure (P.reflection '' S)
  have hW : W ≤ Subgroup.closure (Set.range P.reflection) :=
    Subgroup.closure_mono (Set.image_subset_range _ _)
  obtain ⟨u, hu, hmin⟩ : ∃ u ∈ W, ∀ u' ∈ W, finrank ℤ M - fixedRank (u * w) ≤
      finrank ℤ M - fixedRank (u' * w) := by
    obtain ⟨u, hu, h⟩ := WellFounded.has_min (measure fun u => finrank ℤ M - fixedRank (u * w)).wf W
      ⟨1, one_mem _⟩
    exact ⟨u, hu, fun u' hu' => not_lt.1 (h u' hu')⟩
  refine ⟨u, hu, fun i hi => ?_⟩
  have huw := mul_mem (hW hu) hw
  have h0 : ∑ k ∈ Finset.range (orderOf (u * w)), ((u * w) ^ k) (P.root i) ≠ 0 := fun h0 => by
    have h := fixedRank_lt_reflection_mul huw h0
    have h1 := hmin _ (mul_mem (Subgroup.subset_closure ⟨i, hi, rfl⟩) hu)
    have h2 : fixedRank (P.reflection i * (u * w)) ≤ finrank ℤ M := Submodule.finrank_le _
    rw [mul_assoc] at h1
    omega
  set v := u * w
  set n := orderOf v
  refine ⟨AddMonoidHom.mk' (fun x => P.coroot' i (∑ k ∈ Finset.range n, (v ^ k) x)) fun x y => by
    simp only [map_add, Finset.sum_add_distrib], fun x => congrArg (P.coroot' i) ?_,
    coroot'_sum_range_pow_ne_zero huw (pow_orderOf_eq_one v) h0⟩
  rw [← apply_sum_pow v x, map_sum]
  exact Finset.sum_congr rfl fun k _ => LinearEquiv.congr_fun ((Commute.refl v).pow_left k).eq x

/-- Finitely many elements on which some function of a group of integral functions does not vanish
have a common such function. -/
theorem exists_mem_forall_apply_ne_zero {ι M : Type*} [Finite ι] [AddCommGroup M]
    (V : AddSubgroup (M →+ ℤ)) (a : ι → M) (h : ∀ i, ∃ f ∈ V, f (a i) ≠ 0) :
    ∃ f ∈ V, ∀ i, f (a i) ≠ 0 := by
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ f ∈ V, ∀ i ∈ s, f (a i) ≠ 0 by simpa using H Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, V.zero_mem, by simp⟩
  | cons i s _ hs =>
    obtain ⟨f, hf, hfs⟩ := hs
    obtain ⟨g, hg, hgi⟩ := h i
    obtain ⟨n, hn⟩ := ((Finset.cons i s ‹_›).image fun j => -(f (a j) / g (a j))).exists_notMem
    refine ⟨f + n • g, V.add_mem hf (V.zsmul_mem hg n), fun j hj h0 => ?_⟩
    have h1 : f (a j) + n * g (a j) = 0 := by simpa using h0
    have hj0 : g (a j) ≠ 0 := fun hj0 => by
      rw [hj0, mul_zero, add_zero] at h1
      obtain rfl | hj := Finset.mem_cons.1 hj
      exacts [hgi hj0, hfs j hj h1]
    refine hn (Finset.mem_image.2 ⟨j, hj, ?_⟩)
    rw [eq_neg_of_add_eq_zero_left h1, Int.neg_ediv_of_dvd (Dvd.intro_left _ rfl),
      Int.mul_ediv_cancel _ hj0, neg_neg]

end StatementNotions.GenusOne
