/-
The grading of Bott–Samelson bimodules.
-/
import Canon.Lemmas.RepresentationTheory.Soergel.BottSamelsonTensor

/-!
# The grading of Bott–Samelson bimodules

## Main results

* `CoxeterMatrix.Realization.isInternal_bottSamelsonGrading`: the pieces of `B_w` form a direct sum.
* `CoxeterMatrix.Realization.bottSamelsonGrading_append`: `B_v ⊗_R B_w ≅ B_{vw}` adds degrees.
-/

open Module TensorProduct Polynomial

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

section Polynomials

variable (k h) in
/-- The ring map `R → R[X]` that multiplies a polynomial of degree `n` by `X ^ n`. -/
noncomputable def polyScale :
    SymmetricAlgebra k (Dual k h) →ₐ[k] (SymmetricAlgebra k (Dual k h))[X] :=
  SymmetricAlgebra.lift (LinearMap.mulLeft k X ∘ₗ CAlgHom.toLinearMap ∘ₗ SymmetricAlgebra.ι k _)

omit [Module.Free k h] [Module.Finite k h] in
theorem polyScale_ι (v : Dual k h) :
    polyScale k h (SymmetricAlgebra.ι k _ v) = C (SymmetricAlgebra.ι k _ v) * X := by
  rw [polyScale, SymmetricAlgebra.lift_ι_apply]
  exact X_mul

omit [Module.Free k h] [Module.Finite k h] in
theorem polyScale_of_mem {n : ℕ} {f : SymmetricAlgebra k (Dual k h)}
    (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n) :
    polyScale k h f = C f * X ^ n := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgHom.commutes, pow_zero, mul_one, Polynomial.algebraMap_apply]
  | add x y i hx hy ihx ihy => rw [map_add, ihx, ihy, map_add, add_mul]
  | mem_mul m hm i x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, ih, polyScale_ι, map_mul, pow_succ]
    ring

theorem polyScale_polyAction (w : W) (f : SymmetricAlgebra k (Dual k h)) :
    polyScale k h (P.polyAction cs w f) =
      (polyScale k h f).map (P.polyAction cs w).toRingHom := by
  have h : (polyScale k h).comp (P.polyAction cs w) =
      (mapAlgHom (P.polyAction cs w)).comp (polyScale k h) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun v ↦ by
      simp [polyAction, polyScale_ι])
  exact DFunLike.congr_fun h f

theorem coeff_polyScale_mem {s : B} {f : SymmetricAlgebra k (Dual k h)}
    (hf : f ∈ P.invariantSubalgebra cs s) (n : ℕ) :
    (polyScale k h f).coeff n ∈ P.invariantSubalgebra cs s := by
  refine (AlgHom.mem_equalizer _ _ _).mpr ?_
  have h := congrArg (coeff · n) (P.polyScale_polyAction cs (cs.simple s) f)
  rw [(AlgHom.mem_equalizer _ _ _).mp hf, AlgHom.id_apply] at h
  exact (h.trans (coeff_map _ _)).symm

end Polynomials

/-- The ring map that multiplies the elements of `B_w` of polynomial degree `n` by `X ^ n`. -/
theorem exists_bottSamelson_scale (w : List B) :
    ∃ c : P.BottSamelson cs w →+* (P.BottSamelson cs w)[X], ∀ i n f,
      f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n →
        c (P.bottSamelsonSingle cs w i f) = C (P.bottSamelsonSingle cs w i f) * X ^ n := by
  obtain ⟨c, hc⟩ := P.exists_bottSamelson_ringHom cs (w := w)
    (fun i ↦ (mapRingHom (P.bottSamelsonHom cs w i)).comp (polyScale k h).toRingHom)
    (fun i r ↦ by
      have hr : ∀ i, mapRingHom (P.bottSamelsonHom cs w i) (polyScale k h (algebraMap k _ r)) =
          C (P.bottSamelsonHom cs w 0 (algebraMap k _ r)) := fun i ↦ by
        rw [AlgHom.commutes, Polynomial.algebraMap_apply, coe_mapRingHom, map_C,
          P.bottSamelsonHom_algebraMap]
      exact (hr i).trans (hr 0).symm)
    fun i f hf ↦ Polynomial.ext fun n ↦ (coeff_map _ _).trans
      ((P.bottSamelsonHom_eq cs i (P.coeff_polyScale_mem cs hf n)).trans (coeff_map _ _).symm)
  refine ⟨c, fun i n f hf ↦ (hc i f).trans ?_⟩
  refine (congrArg (Polynomial.map (P.bottSamelsonHom cs w i)) (polyScale_of_mem hf)).trans ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  rfl

/-- A pure tensor is the product of its factors. -/
theorem mk_tprod_eq_prod (w : List B) (f : Fin (w.length + 1) → SymmetricAlgebra k (Dual k h)) :
    Ideal.Quotient.mk (P.bottSamelsonIdeal cs w) (PiTensorProduct.tprod k f) =
      ∏ i, P.bottSamelsonSingle cs w i (f i) := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle f, PiTensorProduct.tprod_prod, map_prod]
  rfl

/-- The coefficients of the scaling are the projections to the pieces. -/
theorem coeff_scale_of_mem {w : List B} {c : P.BottSamelson cs w →+* (P.BottSamelson cs w)[X]}
    (hc : ∀ i n f, f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n →
      c (P.bottSamelsonSingle cs w i f) = C (P.bottSamelsonSingle cs w i f) * X ^ n)
    {m : ℤ} {x : P.BottSamelson cs w} (hx : x ∈ P.bottSamelsonGrading cs w m) (N : ℕ) :
    (c x).coeff N = if 2 * (N : ℤ) - w.length = m then x else 0 := by
  induction hx using AddSubgroup.closure_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, coeff_add, hx, hy]; split_ifs <;> simp
  | neg x _ hx => rw [map_neg, coeff_neg, hx]; split_ifs <;> simp
  | mem x hx =>
    obtain ⟨f, n, hf, rfl, rfl⟩ := hx
    rw [mk_tprod_eq_prod, map_prod, Finset.prod_congr rfl fun i _ ↦ hc i (n i) (f i) (hf i),
      Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, coeff_C_mul_X_pow]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
    · rw [h, Nat.cast_sum]
    · have : (N : ℤ) = ((∑ i, n i : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this

/-- The product of two elements of `B_w`. -/
theorem mul_mem_bottSamelsonGrading {w : List B} {a b : ℤ} {x y : P.BottSamelson cs w}
    (hx : x ∈ P.bottSamelsonGrading cs w a) (hy : y ∈ P.bottSamelsonGrading cs w b) :
    x * y ∈ P.bottSamelsonGrading cs w (a + b + w.length) := by
  induction hx using AddSubgroup.closure_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx
  | mem x hx =>
    induction hy using AddSubgroup.closure_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
    | mem y hy =>
      obtain ⟨f, n, hf, rfl, rfl⟩ := hx
      obtain ⟨g, m, hg, rfl, rfl⟩ := hy
      refine AddSubgroup.subset_closure ⟨f * g, n + m, fun j ↦ ?_, ?_, ?_⟩
      · rw [Pi.add_apply, pow_add]
        exact Submodule.mul_mem_mul (hf j) (hg j)
      · simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
        ring
      · exact (map_mul (Ideal.Quotient.mk _) _ _).symm.trans
          (congrArg _ (PiTensorProduct.tprod_mul_tprod _ _))

/-- A polynomial of degree `n` in one factor. -/
theorem bottSamelsonSingle_mem_grading (w : List B) (i : Fin (w.length + 1)) {n : ℕ}
    {f : SymmetricAlgebra k (Dual k h)}
    (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n) :
    P.bottSamelsonSingle cs w i f ∈ P.bottSamelsonGrading cs w (2 * n - w.length) := by
  refine AddSubgroup.subset_closure ⟨Pi.mulSingle i f, Pi.single i n, fun j ↦ ?_, ?_, rfl⟩
  · obtain rfl | hj := eq_or_ne j i
    · rwa [Pi.mulSingle_eq_same, Pi.single_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hj, Pi.single_eq_of_ne hj, pow_zero]
      exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  · rw [← Nat.cast_sum, Finset.sum_pi_single', if_pos (Finset.mem_univ i)]

/-- The sums of homogeneous elements are a subring. -/
theorem exists_subring_homogeneous (w : List B) : ∃ S : Subring (P.BottSamelson cs w),
    (∀ m, ∀ x ∈ P.bottSamelsonGrading cs w m, x ∈ S) ∧
      ∀ x ∈ S, x ∈ (DirectSum.coeAddMonoidHom (P.bottSamelsonGrading cs w)).range := by
  have hle : ∀ m, ∀ x ∈ P.bottSamelsonGrading cs w m,
      x ∈ (DirectSum.coeAddMonoidHom (P.bottSamelsonGrading cs w)).range := fun m x hx ↦
    ⟨DirectSum.of (fun i ↦ P.bottSamelsonGrading cs w i) m ⟨x, hx⟩,
      DirectSum.coeAddMonoidHom_of _ _ _⟩
  have h1 : P.bottSamelsonSingle cs w 0 1 = 1 := map_one (P.bottSamelsonHom cs w 0)
  have hmul : ∀ x y, DirectSum.coeAddMonoidHom (P.bottSamelsonGrading cs w) x *
      DirectSum.coeAddMonoidHom (P.bottSamelsonGrading cs w) y ∈
        (DirectSum.coeAddMonoidHom (P.bottSamelsonGrading cs w)).range := fun x y ↦ by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add x x' hx hx' => rw [map_add, add_mul]; exact add_mem hx hx'
    | of i x =>
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero, mul_zero]; exact zero_mem _
      | add y y' hy hy' => rw [map_add, mul_add]; exact add_mem hy hy'
      | of j y =>
        rw [DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        exact hle _ _ (P.mul_mem_bottSamelsonGrading cs x.2 y.2)
  exact ⟨{ (DirectSum.coeAddMonoidHom (P.bottSamelsonGrading cs w)).range with
    one_mem' := h1 ▸ hle _ _ (P.bottSamelsonSingle_mem_grading cs w 0 (n := 0)
      (Submodule.mem_one.mpr ⟨1, map_one _⟩))
    mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact hmul x y }, hle, fun _ ↦ id⟩

/-- The graded pieces of `B_w` form a direct sum. -/
theorem isInternal_bottSamelsonGrading (w : List B) :
    DirectSum.IsInternal (P.bottSamelsonGrading cs w) := by
  obtain ⟨c, hc⟩ := P.exists_bottSamelson_scale cs w
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun m ↦ Subtype.ext ?_,
    fun b ↦ ?_⟩
  · by_cases h : ∃ N : ℕ, 2 * (N : ℤ) - w.length = m
    · obtain ⟨N, rfl⟩ := h
      have key : ∀ x, (c (DirectSum.coeAddMonoidHom (P.bottSamelsonGrading cs w) x)).coeff N =
          x (2 * (N : ℤ) - w.length) := fun x ↦ by
        induction x using DirectSum.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, coeff_add, hx, hy]; rfl
        | of i y =>
          rw [DirectSum.coeAddMonoidHom_of, P.coeff_scale_of_mem cs hc y.2, DirectSum.of_apply]
          split_ifs with h₁ h₂ h₂
          · subst h₂; rfl
          · exact absurd h₁.symm h₂
          · exact absurd h₂.symm h₁
          · rfl
      rw [← key, hx, map_zero, coeff_zero]
      rfl
    · have hbot : P.bottSamelsonGrading cs w m = ⊥ := by
        rw [bottSamelsonGrading, AddSubgroup.closure_eq_bot_iff]
        rintro b ⟨f, n, -, hn, -⟩
        exact absurd ⟨∑ j, n j, by rw [Nat.cast_sum]; exact hn⟩ h
      exact AddSubgroup.mem_bot.mp (hbot ▸ (x m).2)
  · obtain ⟨S, hS, hS'⟩ := P.exists_subring_homogeneous cs w
    have hs : ∀ i f, P.bottSamelsonHom cs w i f ∈ S := fun i f ↦ by
      induction f using SymmetricAlgebra.induction with
      | algebraMap r => exact hS _ _ (P.bottSamelsonSingle_mem_grading cs w i (n := 0)
          (Submodule.mem_one.mpr ⟨r, rfl⟩))
      | ι v => exact hS _ _ (P.bottSamelsonSingle_mem_grading cs w i (n := 1)
          (by rw [pow_one]; exact LinearMap.mem_range_self _ v))
      | mul f g hf hg => rw [map_mul]; exact mul_mem hf hg
      | add f g hf hg => rw [map_add]; exact add_mem hf hg
    refine hS' b ?_
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      have hr : Ideal.Quotient.mk (P.bottSamelsonIdeal cs w) (algebraMap k _ r) =
          P.bottSamelsonHom cs w 0 (algebraMap k _ r) :=
        congrArg (Ideal.Quotient.mk _) (AlgHom.commutes _ r).symm
      have h : Ideal.Quotient.mk (P.bottSamelsonIdeal cs w) (r • PiTensorProduct.tprod k f) =
          (P.bottSamelsonHom cs w 0 (algebraMap k _ r) * ∏ i, P.bottSamelsonSingle cs w i (f i) :
            P.BottSamelson cs w) :=
        (congrArg (Ideal.Quotient.mk _) (Algebra.smul_def r _)).trans ((map_mul _ _ _).trans
          (congrArg₂ (fun x y : P.BottSamelson cs w ↦ x * y) hr (P.mk_tprod_eq_prod cs w f)))
      exact h ▸ mul_mem (hs 0 _) (prod_mem fun i _ ↦ hs i (f i))
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The factors of `vw` are those of `v` and all but the first of `w`. -/
theorem exists_append_equiv (v w : List B) :
    ∃ e : Fin (v.length + 1) ⊕ Fin w.length ≃ Fin ((v ++ w).length + 1),
      (∀ i, e (.inl i) = appendLeft w i) ∧ ∀ j, e (.inr j) = appendRight v j.succ := by
  have hlen : (v.length + 1) + w.length = (v ++ w).length + 1 := by
    rw [List.length_append]; omega
  refine ⟨finSumFinEquiv.trans (finCongr hlen), fun i ↦ rfl, fun j ↦ Fin.ext ?_⟩
  simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
    Fin.val_natAdd, appendRight, Fin.val_succ]
  omega

/-- A product of homogeneous polynomials in factors of `B_w`. -/
theorem prod_single_mem_grading {w : List B} {ι : Type*} (s : Finset ι)
    (i : ι → Fin (w.length + 1)) {f : ι → SymmetricAlgebra k (Dual k h)} {n : ι → ℕ}
    (hf : ∀ a, f a ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n a) :
    ∏ a ∈ s, P.bottSamelsonSingle cs w (i a) (f a) ∈
      P.bottSamelsonGrading cs w (2 * ∑ a ∈ s, (n a : ℤ) - w.length) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := P.bottSamelsonSingle_mem_grading cs w 0 (n := 0) (f := 1)
      (Submodule.mem_one.mpr ⟨1, map_one _⟩)
    rw [show P.bottSamelsonSingle cs w 0 1 = 1 from map_one (P.bottSamelsonHom cs w 0)] at this
    simpa using this
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      show 2 * (n a + ∑ a ∈ s, (n a : ℤ)) - w.length =
        2 * n a - w.length + (2 * ∑ a ∈ s, (n a : ℤ) - w.length) + w.length by ring]
    exact P.mul_mem_bottSamelsonGrading cs (P.bottSamelsonSingle_mem_grading cs w (i a) (hf a)) ih

/-- The isomorphism `B_v ⊗_R B_w ≅ B_{vw}` adds degrees: the piece of degree `n` of `B_{vw}` is
spanned by the images of the `x ⊗ y` whose degrees have the sum `n`. -/
theorem bottSamelsonGrading_append (v w : List B) :
    let _ : Algebra (SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs v) :=
      (P.bottSamelsonHom cs v (Fin.last _)).toAlgebra
    let _ : Algebra (SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs w) :=
      (P.bottSamelsonHom cs w 0).toAlgebra
    ∀ e : P.BottSamelson cs v ⊗[SymmetricAlgebra k (Dual k h)] P.BottSamelson cs w ≃+*
        P.BottSamelson cs (v ++ w),
      (∀ i f, e (P.bottSamelsonSingle cs v i f ⊗ₜ 1) =
        P.bottSamelsonSingle cs (v ++ w) (appendLeft w i) f) →
      (∀ j f, e (1 ⊗ₜ P.bottSamelsonSingle cs w j f) =
        P.bottSamelsonSingle cs (v ++ w) (appendRight v j) f) →
      ∀ n, P.bottSamelsonGrading cs (v ++ w) n = AddSubgroup.closure {z | ∃ a b x y, a + b = n ∧
        x ∈ P.bottSamelsonGrading cs v a ∧ y ∈ P.bottSamelsonGrading cs w b ∧ z = e (x ⊗ₜ y)} := by
  intro _ _ e hl hr n
  let el : P.BottSamelson cs v →+* P.BottSamelson cs (v ++ w) :=
    e.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom
  let er : P.BottSamelson cs w →+* P.BottSamelson cs (v ++ w) := e.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := SymmetricAlgebra k (Dual k h))).toRingHom
  have he : ∀ x y, e (x ⊗ₜ y) = el x * er y := fun x y ↦ by
    refine Eq.trans ?_ (map_mul e _ _)
    exact congrArg e ((Algebra.TensorProduct.tmul_mul_tmul x 1 1 y).trans
      (by rw [mul_one, one_mul])).symm
  have hel : ∀ i f, el (P.bottSamelsonSingle cs v i f) =
      P.bottSamelsonSingle cs (v ++ w) (appendLeft w i) f := hl
  have her : ∀ j f, er (P.bottSamelsonSingle cs w j f) =
      P.bottSamelsonSingle cs (v ++ w) (appendRight v j) f := hr
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ((AddSubgroup.closure_le _).mpr ?_)
  · rintro _ ⟨f, m, hf, rfl, rfl⟩
    obtain ⟨ε, h₁, h₂⟩ := exists_append_equiv v w
    refine AddSubgroup.subset_closure ⟨_, _, ∏ i, P.bottSamelsonSingle cs v i (f (appendLeft w i)),
      ∏ j : Fin w.length, P.bottSamelsonSingle cs w j.succ (f (appendRight v j.succ)), ?_,
      P.prod_single_mem_grading cs _ _ fun i ↦ hf (appendLeft w i),
      P.prod_single_mem_grading cs _ _ fun j : Fin w.length ↦ hf (appendRight v j.succ), ?_⟩
    · rw [← ε.sum_comp, Fintype.sum_sum_type]
      simp only [h₁, h₂, List.length_append, Nat.cast_add]
      ring
    · rw [mk_tprod_eq_prod, he, map_prod, map_prod, ← ε.prod_comp, Fintype.prod_sum_type]
      simp only [hel, her, h₁, h₂]
  · rintro _ ⟨a, b, x, y, rfl, hx, hy, rfl⟩
    induction hx using AddSubgroup.closure_induction with
    | zero => rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _
    | add x x' _ _ hx hx' => rw [TensorProduct.add_tmul, map_add]; exact add_mem hx hx'
    | neg x _ hx => rw [TensorProduct.neg_tmul, map_neg]; exact neg_mem hx
    | mem x hx =>
      induction hy using AddSubgroup.closure_induction with
      | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _
      | add y y' _ _ hy hy' => rw [TensorProduct.tmul_add, map_add]; exact add_mem hy hy'
      | neg y _ hy => rw [TensorProduct.tmul_neg, map_neg]; exact neg_mem hy
      | mem y hy =>
        obtain ⟨f, m, hf, rfl, rfl⟩ := hx
        obtain ⟨g, m', hg, rfl, rfl⟩ := hy
        have hx := P.prod_single_mem_grading cs Finset.univ (appendLeft w) hf
        have hy := P.prod_single_mem_grading cs Finset.univ (appendRight v) hg
        have hdeg : 2 * ∑ i, (m i : ℤ) - v.length + (2 * ∑ j, (m' j : ℤ) - w.length) =
            2 * ∑ i, (m i : ℤ) - (v ++ w).length + (2 * ∑ j, (m' j : ℤ) - (v ++ w).length) +
              (v ++ w).length := by
          rw [List.length_append]
          push_cast
          ring
        rw [mk_tprod_eq_prod, mk_tprod_eq_prod, he, map_prod, map_prod, hdeg]
        simp only [hel, her]
        exact P.mul_mem_bottSamelsonGrading cs hx hy

end CoxeterMatrix.Realization
