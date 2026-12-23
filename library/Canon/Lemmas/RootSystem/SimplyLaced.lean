/-
Simply laced Cartan data of finite type: the Dynkin diagram is a forest, Cartan integers `0`, `-1`.
-/
import Canon.Lemmas.RootSystem.RootNorm

/-!
# Simply laced Cartan data of finite type

Two indices `i ≠ j` of a Cartan datum are *joined* when the Cartan integer `a i j` is not zero.

* `QuantumGroup.CartanDatum.IsFiniteType.exists_forall_eq_of_cartan_ne_zero`: in finite type
  every nonempty set of indices has a member joined to at most one other member, so the Dynkin
  diagram is a forest.
* `QuantumGroup.CartanDatum.IsFiniteType.exists_forall_eq_mul`: hence a multiplicative cocycle
  on the joined pairs is a coboundary.
* `QuantumGroup.CartanDatum.IsFiniteType.cartan_eq_neg_one`: in a symmetric datum of finite type
  the Cartan integers of joined indices are `-1`.
* `QuantumGroup.CartanDatum.rootNorm_smul_single_add_smul_single`: the square length of a
  combination of two simple roots.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- In a Cartan datum of finite type every nonempty finite set of indices has a member that is
joined to at most one other member: otherwise the sum of the simple roots of the set would have
square length at most zero. -/
theorem IsFiniteType.exists_forall_eq_of_cartan_ne_zero (hC : C.IsFiniteType) {S : Finset I}
    (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ v → w₂ ≠ v → C.cartan v w₁ ≠ 0 → C.cartan v w₂ ≠ 0 →
      w₁ = w₂ := by
  classical
  by_contra hcon
  push Not at hcon
  -- the sum of the simple roots of `S`
  set β : I → ℤ := fun i => if i ∈ S then 1 else 0 with hβ
  have hβ0 : β ≠ 0 := by
    obtain ⟨v, hv⟩ := hS
    intro h
    have := congrFun h v
    simp [hβ, hv] at this
  have hrow : ∀ v ∈ S, C.toWeight β v ≤ 0 := by
    intro v hv
    obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2, h3, h4, h12⟩ := hcon v hv
    have hsum : C.toWeight β v = ∑ j ∈ S, C.cartan v j := by
      rw [toWeight_apply, ← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun j hj => by simp [hβ, hj]
      · intro j _ hj
        simp [hβ, hj]
    have hw₁' : w₁ ∈ S.erase v := Finset.mem_erase.2 ⟨h1, hw₁⟩
    have hw₂' : w₂ ∈ (S.erase v).erase w₁ :=
      Finset.mem_erase.2 ⟨fun h => h12 h.symm, Finset.mem_erase.2 ⟨h2, hw₂⟩⟩
    rw [hsum, ← Finset.add_sum_erase S _ hv, ← Finset.add_sum_erase _ _ hw₁',
      ← Finset.add_sum_erase _ _ hw₂', C.cartan_diag]
    have e1 : C.cartan v w₁ ≤ -1 := by
      have := C.cartan_nonpos v w₁ (Ne.symm h1)
      omega
    have e2 : C.cartan v w₂ ≤ -1 := by
      have := C.cartan_nonpos v w₂ (Ne.symm h2)
      omega
    have e3 : ∑ j ∈ ((S.erase v).erase w₁).erase w₂, C.cartan v j ≤ 0 :=
      Finset.sum_nonpos fun j hj => C.cartan_nonpos v j fun h => by
        subst h
        simp at hj
    omega
  have hnorm : C.rootNorm β ≤ 0 := by
    rw [rootNorm, form]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : i ∈ S
    · have h1 := hrow i hi
      have h2 : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
      simp only [hβ, hi, if_true, one_mul]
      exact mul_nonpos_of_nonneg_of_nonpos h2.le h1
    · simp [hβ, hi]
  exact absurd (hC β hβ0) (not_lt.2 hnorm)

/-- In a Cartan datum of finite type the Dynkin diagram is a forest, so a multiplicative
cocycle on its edges is a coboundary: if `c i j * c j i = 1` for all joined `i ≠ j`, there are
`t i` with `t j = c j i * t i` for all joined `i ≠ j`. -/
theorem IsFiniteType.exists_forall_eq_mul (hC : C.IsFiniteType) {G : Type*} [CommGroup G]
    (c : I → I → G) (hc : ∀ i j, i ≠ j → C.cartan i j ≠ 0 → c i j * c j i = 1) :
    ∃ t : I → G, ∀ i j, i ≠ j → C.cartan i j ≠ 0 → t j = c j i * t i := by
  classical
  suffices h : ∀ S : Finset I, ∃ t : I → G, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → C.cartan i j ≠ 0 →
      t j = c j i * t i by
    obtain ⟨t, ht⟩ := h Finset.univ
    exact ⟨t, fun i j => ht i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => 1, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    obtain ⟨v, hv, hleaf⟩ := hC.exists_forall_eq_of_cartan_ne_zero hS
    obtain ⟨t', ht'⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
    by_cases hw : ∃ w ∈ S.erase v, C.cartan v w ≠ 0
    · obtain ⟨w, hwS, hvw⟩ := hw
      have hwv : w ≠ v := (Finset.mem_erase.1 hwS).1
      have hwS' : w ∈ S := (Finset.mem_erase.1 hwS).2
      have hwv0 : C.cartan w v ≠ 0 := fun h => hvw ((C.cartan_eq_zero_iff w v).1 h)
      refine ⟨Function.update t' v (c v w * t' w), fun i hi j hj hij h0 => ?_⟩
      by_cases hiv : i = v
      · subst hiv
        have hjw : j = w := hleaf j hj w hwS' (Ne.symm hij) hwv h0 hvw
        subst hjw
        rw [Function.update_self, Function.update_of_ne hwv, ← mul_assoc, hc j i hwv hwv0,
          one_mul]
      · by_cases hjv : j = v
        · subst hjv
          have hji0 : C.cartan j i ≠ 0 := fun h => h0 ((C.cartan_eq_zero_iff i j).2 h)
          have hiw : i = w := hleaf i hi w hwS' hiv hwv hji0 hvw
          subst hiw
          rw [Function.update_self, Function.update_of_ne hiv]
        · rw [Function.update_of_ne hiv, Function.update_of_ne hjv]
          exact ht' i (Finset.mem_erase.2 ⟨hiv, hi⟩) j (Finset.mem_erase.2 ⟨hjv, hj⟩) hij h0
    · push Not at hw
      refine ⟨t', fun i hi j hj hij h0 => ?_⟩
      by_cases hiv : i = v
      · subst hiv
        exact absurd (hw j (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩)) h0
      · by_cases hjv : j = v
        · subst hjv
          have := hw i (Finset.mem_erase.2 ⟨hiv, hi⟩)
          exact absurd ((C.cartan_eq_zero_iff i j).2 this) h0
        · exact ht' i (Finset.mem_erase.2 ⟨hiv, hi⟩) j (Finset.mem_erase.2 ⟨hjv, hj⟩) hij h0

variable [DecidableEq I]

/-- The square length of a combination of two simple roots. -/
theorem rootNorm_smul_single_add_smul_single (a b : ℤ) (i j : I) :
    C.rootNorm (a • (Pi.single i 1 : I → ℤ) + b • (Pi.single j 1 : I → ℤ)) =
      2 * a ^ 2 * C.d i + 2 * a * b * (C.d i * C.cartan i j) + 2 * b ^ 2 * C.d j := by
  rw [rootNorm_add, rootNorm_smul, rootNorm_smul, rootNorm_single, rootNorm_single, toWeight_smul,
    form_smul_left, form_smul_right, form_single_left, toWeight_single, simpleRoot]
  ring

/-- The weight of a combination of two simple roots. -/
theorem toWeight_smul_single_add_smul_single (a b : ℤ) (i j : I) :
    C.toWeight (a • (Pi.single i 1 : I → ℤ) + b • (Pi.single j 1 : I → ℤ)) =
      a • C.simpleRoot i + b • C.simpleRoot j := by
  rw [toWeight_add, toWeight_smul, toWeight_smul, toWeight_single, toWeight_single]

/-- A symmetric datum of finite type is simply laced: the Cartan integers of two joined indices
are `-1`. -/
theorem IsFiniteType.cartan_eq_neg_one (hC : C.IsFiniteType) (hd : C.IsSymmetric) {i j : I}
    (hij : i ≠ j) (h : C.cartan i j ≠ 0) : C.cartan i j = -1 := by
  have h0 : (1 : ℤ) • (Pi.single i 1 : I → ℤ) + (1 : ℤ) • (Pi.single j 1 : I → ℤ) ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [hij] at this
  have h1 := hC _ h0
  rw [rootNorm_smul_single_add_smul_single, hd i, hd j] at h1
  have h2 := C.cartan_nonpos i j hij
  norm_num at h1
  omega

end CartanDatum

end QuantumGroup
