/-
The positive systems at the special vertices of the alcove.
-/
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.RootSystem.RootNorm
import Canon.Lemmas.RootSystem.RootSum
import Canon.Lemmas.RootSystem.LevelWeights
import Mathlib.Data.Real.Basic

/-!
# The special vertices of the alcove

Let `θ` be the highest root of a simple Cartan datum.  A point of the alcove near the vertex of
an index `j` with `θ j = 1` gives, after the translation to the origin, a functional on the roots
whose positive system has the simple roots `α l`, `l ≠ j`, and `-θ`.  An element of the Weyl
group carries the standard positive system to this one, so the product of the absolute values of
the functional over the positive roots is the product at the origin in permuted coordinates.

## Main results

* `WittenVolume.exists_positive_map`: some product of simple reflections makes a regular
  functional positive on the positive roots.
* `WittenVolume.exists_perm_prod_abs_rootValue`: the products at a special vertex.
-/

open QuantumGroup Finset

namespace WittenVolume

variable {I : Type*} [Fintype I]

/-- The value at an element of the root lattice of the functional with values `u` on the simple
roots. -/
def rootValue (u : I → ℝ) (β : I → ℤ) : ℝ :=
  ∑ i, (β i : ℝ) * u i

/-- The values are additive. -/
theorem rootValue_add (u : I → ℝ) (β γ : I → ℤ) :
    rootValue u (β + γ) = rootValue u β + rootValue u γ := by
  simp [rootValue, add_mul, sum_add_distrib]

/-- The values of opposite elements are opposite. -/
theorem rootValue_neg (u : I → ℝ) (β : I → ℤ) : rootValue u (-β) = -rootValue u β := by
  simp [rootValue]

/-- The value at a simple root. -/
theorem rootValue_single [DecidableEq I] (u : I → ℝ) (i : I) :
    rootValue u (Pi.single i 1) = u i := by
  simp [rootValue, Pi.single_apply]

/-- The value at a combination is the combination of the values. -/
theorem rootValue_sum_smul (u : I → ℝ) (c : I → ℤ) (δ : I → I → ℤ) :
    rootValue u (∑ l, c l • δ l) = ∑ l, (c l : ℝ) * rootValue u (δ l) := by
  simp only [rootValue, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring

/-- An element of the root lattice is the combination of the simple roots by its
coordinates. -/
theorem eq_sum_smul_single [DecidableEq I] (β : I → ℤ) :
    β = ∑ i, β i • (Pi.single i 1 : I → ℤ) := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- The value through an additive map. -/
theorem rootValue_comp [DecidableEq I] (u : I → ℝ) (w : (I → ℤ) →+ (I → ℤ)) (β : I → ℤ) :
    rootValue (fun i => rootValue u (w (Pi.single i 1))) β = rootValue u (w β) := by
  conv_rhs => rw [eq_sum_smul_single β, map_sum, sum_congr rfl fun i _ => map_zsmul w (β i) _,
    rootValue_sum_smul]
  rfl

variable [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)

include hC in
/-- The product of the absolute values over the positive roots is unchanged by a simple
reflection. -/
theorem prod_abs_rootValue_rootReflection (i : I) (u : I → ℝ) :
    ∏ β ∈ hC.finite_positiveRoots.toFinset, |rootValue u (C.rootReflection i β)| =
      ∏ β ∈ hC.finite_positiveRoots.toFinset, |rootValue u β| := by
  have hi : Pi.single i 1 ∈ hC.finite_positiveRoots.toFinset :=
    hC.finite_positiveRoots.mem_toFinset.2
      ⟨C.single_mem_roots i, Pi.single_nonneg.2 (zero_le_one (α := ℤ))⟩
  have hmem : ∀ β ∈ hC.finite_positiveRoots.toFinset.erase (Pi.single i 1),
      C.rootReflection i β ∈ hC.finite_positiveRoots.toFinset.erase (Pi.single i 1) := by
    intro β hβ
    rw [mem_erase, Set.Finite.mem_toFinset] at hβ ⊢
    refine ⟨fun h => ?_, hC.rootReflection_mem_positiveRoots hβ.2 hβ.1⟩
    have h1 : β = -Pi.single i 1 := by
      rw [← C.rootReflection_rootReflection i β, h, CartanDatum.rootReflection_single]
    have h2 := hβ.2.2 i
    rw [h1] at h2
    simp at h2
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ (fun β => |rootValue u β|) hi,
    CartanDatum.rootReflection_single, rootValue_neg, abs_neg]
  exact congrArg _ (prod_nbij' (C.rootReflection i) (C.rootReflection i) hmem hmem
    (fun β _ => C.rootReflection_rootReflection i β)
    (fun β _ => C.rootReflection_rootReflection i β) fun _ _ => rfl)

include hC in
/-- **Positive systems are conjugate.**  For a functional that vanishes at no positive root some
product `w` of simple reflections makes it positive at the images of all positive roots; `w`
keeps the roots and their lengths, and the products of the absolute values of any functional. -/
theorem exists_positive_map (u : I → ℝ)
    (hu : ∀ β ∈ C.positiveRoots, rootValue u β ≠ 0) :
    ∃ w : (I → ℤ) ≃+ (I → ℤ),
      (∀ β ∈ C.roots, w β ∈ C.roots ∧ w.symm β ∈ C.roots ∧ C.rootNorm (w β) = C.rootNorm β) ∧
      (∀ β ∈ C.positiveRoots, 0 < rootValue u (w β)) ∧
      ∀ u' : I → ℝ, ∏ β ∈ hC.finite_positiveRoots.toFinset, |rootValue u' (w β)| =
        ∏ β ∈ hC.finite_positiveRoots.toFinset, |rootValue u' β| := by
  classical
  induction h : (hC.finite_positiveRoots.toFinset.filter fun β => rootValue u β < 0).card
    using Nat.strong_induction_on generalizing u with
  | _ N ih =>
    by_cases hall : ∀ i, 0 ≤ u i
    · refine ⟨AddEquiv.refl _, fun β hβ => ⟨hβ, hβ, rfl⟩, fun β hβ => ?_, fun _ => rfl⟩
      refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_nonneg ?_ (hall i)) (hu β hβ).symm
      exact_mod_cast hβ.2 i
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    let r : (I → ℤ) ≃+ (I → ℤ) :=
      { toFun := C.rootReflection i
        invFun := C.rootReflection i
        left_inv := C.rootReflection_rootReflection i
        right_inv := C.rootReflection_rootReflection i
        map_add' := C.rootReflection_add i }
    let u' : I → ℝ := fun k => rootValue u (r (Pi.single k 1))
    have hu'v : ∀ β, rootValue u' β = rootValue u (C.rootReflection i β) := fun β =>
      rootValue_comp u r.toAddMonoidHom β
    have hnonzero : ∀ β ∈ C.positiveRoots, rootValue u' β ≠ 0 := by
      intro β hβ
      rw [hu'v]
      by_cases hb : β = Pi.single i 1
      · subst hb
        rw [CartanDatum.rootReflection_single, rootValue_neg, rootValue_single, neg_ne_zero]
        exact hi.ne
      · exact hu _ (hC.rootReflection_mem_positiveRoots hβ hb)
    have hlt : (hC.finite_positiveRoots.toFinset.filter fun β => rootValue u' β < 0).card < N := by
      rw [← h]
      have hi' : Pi.single i 1 ∈
          hC.finite_positiveRoots.toFinset.filter fun β => rootValue u β < 0 := by
        simp only [mem_filter, Set.Finite.mem_toFinset, rootValue_single]
        exact ⟨⟨C.single_mem_roots i, Pi.single_nonneg.2 (zero_le_one (α := ℤ))⟩, hi⟩
      refine lt_of_le_of_lt (card_le_card_of_injOn (C.rootReflection i) (fun β hβ => ?_)
        fun a _ b _ hab => r.injective hab) (card_erase_lt_of_mem hi')
      simp only [coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hu'v] at hβ
      have hne : β ≠ Pi.single i 1 := by
        rintro rfl
        rw [CartanDatum.rootReflection_single, rootValue_neg, rootValue_single] at hβ
        linarith [hβ.2]
      refine mem_coe.2 (mem_erase.2 ⟨fun hh => ?_, ?_⟩)
      · have h1 : β = -Pi.single i 1 := by
          rw [← C.rootReflection_rootReflection i β, hh, CartanDatum.rootReflection_single]
        have h2 := hβ.1.2 i
        rw [h1] at h2
        simp at h2
      · simp only [mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hC.rootReflection_mem_positiveRoots hβ.1 hne, hβ.2⟩
    obtain ⟨w, hw, hwpos, hwprod⟩ := ih _ hlt u' hnonzero rfl
    refine ⟨w.trans r, fun β hβ => ⟨C.rootReflection_mem_roots i (hw β hβ).1, ?_, ?_⟩,
      fun β hβ => (hu'v _) ▸ hwpos β hβ, fun v => ?_⟩
    · exact (hw _ (C.rootReflection_mem_roots i hβ)).2.1
    · exact (C.rootNorm_rootReflection i (w β)).trans (hw β hβ).2.2
    · have h1 := hwprod fun k => rootValue v (r (Pi.single k 1))
      simp only [← AddEquiv.coe_toAddMonoidHom, rootValue_comp] at h1
      exact h1.trans (prod_abs_rootValue_rootReflection hC i v)

/-- The ratio of the square length of the simple root `α i` to that of the highest root. -/
noncomputable def rootScale (C : CartanDatum I) (i : I) : ℝ :=
  2 * (C.d i : ℝ) / (C.rootNorm C.highestRoot : ℝ)

/-- The values on the simple roots of the point `n + ρ`, in the form in which the highest root
has square length `2`. -/
noncomputable def shiftedPoint (C : CartanDatum I) (n : I → ℕ) : I → ℝ :=
  fun i => rootScale C i * ((n i : ℝ) + 1)

/-- The functional of the point with free coordinates `n` near the vertex `j`, translated to the
origin: the value at `α i` is that of `n + ρ` for `i ≠ j`, and the value at `-θ` is `n j + 1`
(`rootValue_vertexPoint_neg_highestRoot`). -/
noncomputable def vertexPoint (C : CartanDatum I) (j : I) (n : I → ℕ) : I → ℝ :=
  Function.update (shiftedPoint C n) j
    ((-((n j : ℝ) + 1) - ∑ i ∈ univ.erase j, (C.highestRoot i : ℝ) * shiftedPoint C n i) /
      C.highestRoot j)

section Vertex

variable (hI : C.IsIndecomposable)

omit [DecidableEq I] in
include hC hI in
/-- The length ratios are positive. -/
theorem rootScale_pos (i : I) : 0 < rootScale C i :=
  div_pos (mul_pos two_pos (Nat.cast_pos.2 (C.d_pos i)))
    (Int.cast_pos.2 (C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1))

include hC hI in
/-- Every coefficient of the highest root is at least `1`. -/
theorem one_le_highestRoot (i : I) : 1 ≤ C.highestRoot i := by
  simpa using (hC.isGreatest_highestRoot hI).2 (C.single_mem_roots i) i

omit [DecidableEq I] in
include hC hI in
/-- The positive points are positive at every positive root. -/
theorem rootValue_shiftedPoint_pos (n : I → ℕ) {β : I → ℤ} (hβ : β ∈ C.positiveRoots) :
    0 < rootValue (shiftedPoint C n) β := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (CartanDatum.ne_zero_of_mem_roots hβ.1)
  have hi0 : 0 < β i := lt_of_le_of_ne (hβ.2 i) (Ne.symm hi)
  refine sum_pos' (fun k _ => mul_nonneg (Int.cast_nonneg (hβ.2 k))
    (mul_nonneg (rootScale_pos hC hI k).le (by positivity))) ⟨i, mem_univ i, ?_⟩
  exact mul_pos (Int.cast_pos.2 hi0) (mul_pos (rootScale_pos hC hI i) (by positivity))

variable (C) in
/-- The value at `β` near the vertex `j`, split at the coordinate `j`. -/
theorem rootValue_vertexPoint_eq_add (j : I) (n : I → ℕ) (β : I → ℤ) :
    rootValue (vertexPoint C j n) β =
      (β j : ℝ) * ((-((n j : ℝ) + 1) - ∑ i ∈ univ.erase j,
        (C.highestRoot i : ℝ) * shiftedPoint C n i) / C.highestRoot j) +
        ∑ i ∈ univ.erase j, (β i : ℝ) * shiftedPoint C n i := by
  have h : ∀ i ∈ univ.erase j, (β i : ℝ) * vertexPoint C j n i = (β i : ℝ) * shiftedPoint C n i :=
    fun i hi => by rw [vertexPoint, Function.update_of_ne (ne_of_mem_erase hi)]
  rw [rootValue, ← add_sum_erase _ _ (mem_univ j), sum_congr rfl h, vertexPoint,
    Function.update_self]

/-- The value of the vertex functional at `-θ`. -/
theorem rootValue_vertexPoint_neg_highestRoot {j : I} (hj : C.highestRoot j ≠ 0) (n : I → ℕ) :
    rootValue (vertexPoint C j n) (-C.highestRoot) = n j + 1 := by
  rw [rootValue_neg, rootValue_vertexPoint_eq_add C j, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hj)]
  ring

/-- The value at `β` near a vertex with `θ j = 1`. -/
theorem rootValue_vertexPoint {j : I} (hj : C.highestRoot j = 1) (n : I → ℕ) (β : I → ℤ) :
    rootValue (vertexPoint C j n) β =
      -(β j : ℝ) * ((n j : ℝ) + 1) +
        ∑ i ∈ univ.erase j, ((β i : ℝ) - β j * C.highestRoot i) * shiftedPoint C n i := by
  rw [rootValue_vertexPoint_eq_add C j, hj]
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  ring

include hC hI in
/-- At a vertex with `θ j = 1` a positive root has a positive value if its coordinate at `j` is
`0` and a negative one otherwise. -/
theorem rootValue_vertexPoint_sign {j : I} (hj : C.highestRoot j = 1) (n : I → ℕ) {β : I → ℤ}
    (hβ : β ∈ C.positiveRoots) :
    (β j = 0 ∧ 0 < rootValue (vertexPoint C j n) β) ∨
      (β j = 1 ∧ rootValue (vertexPoint C j n) β < 0) := by
  have hle := (hC.isGreatest_highestRoot hI).2 hβ.1
  have h0 : 0 ≤ β j := hβ.2 j
  have h1 : β j ≤ C.highestRoot j := hle j
  rcases (show β j = 0 ∨ β j = 1 by omega) with h | h
  · refine Or.inl ⟨h, ?_⟩
    have hp := rootValue_shiftedPoint_pos hC hI n hβ
    rw [rootValue, ← add_sum_erase _ _ (mem_univ j), h] at hp
    simpa [rootValue_vertexPoint hj n β, h] using hp
  · refine Or.inr ⟨h, ?_⟩
    rw [rootValue_vertexPoint hj n β, h, Int.cast_one, neg_one_mul, neg_add_lt_iff_lt_add,
      add_zero]
    refine lt_of_le_of_lt (sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg ?_
      (mul_nonneg (rootScale_pos hC hI i).le (by positivity))) (by positivity)
    rw [one_mul, sub_nonpos]
    exact_mod_cast hle i

/-- The simple roots of the positive system at the vertex `j`: `α l` for `l ≠ j`, and `-θ`. -/
noncomputable def vertexBasis (C : CartanDatum I) (j : I) (l : I) : I → ℤ :=
  if l = j then -C.highestRoot else Pi.single l 1

variable (C) in
/-- The coordinates of a combination of the simple roots at the vertex `j`. -/
theorem sum_smul_vertexBasis_apply (j : I) (c : I → ℤ) (i : I) :
    (∑ l, c l • vertexBasis C j l) i =
      (if i = j then 0 else c i) - c j * C.highestRoot i := by
  rw [← add_sum_erase _ _ (mem_univ j), Pi.add_apply, Finset.sum_apply,
    sum_congr rfl (g := fun l => if i = l then c l else 0) fun l hl => by
      simp [vertexBasis, ne_of_mem_erase hl, Pi.single_apply], sum_ite_eq]
  by_cases h : i = j <;> simp [vertexBasis, h]
  ring

/-- The simple roots at a vertex with `θ j = 1` are linearly independent. -/
theorem vertexBasis_injective_sum {j : I} (hj : C.highestRoot j = 1) {c c' : I → ℤ}
    (h : ∑ l, c l • vertexBasis C j l = ∑ l, c' l • vertexBasis C j l) : c = c' := by
  have hjc : c j = c' j := by
    have := congrFun h j
    rw [sum_smul_vertexBasis_apply C j, sum_smul_vertexBasis_apply C j] at this
    simpa [hj] using this
  funext i
  by_cases hi : i = j
  · subst hi; exact hjc
  · have := congrFun h i
    rw [sum_smul_vertexBasis_apply C j, sum_smul_vertexBasis_apply C j] at this
    simpa [hi, hjc] using this

include hC hI in
/-- A root that is positive at the vertex `j` is a combination of the simple roots there with
coefficients that are not negative. -/
theorem exists_nonneg_combination {j : I} (hj : C.highestRoot j = 1) {n : I → ℕ} {γ : I → ℤ}
    (hγ : γ ∈ C.roots) (hpos : 0 < rootValue (vertexPoint C j n) γ) :
    ∃ c : I → ℤ, 0 ≤ c ∧ γ = ∑ l, c l • vertexBasis C j l := by
  rcases hC.nonneg_or_nonpos_of_mem_roots hγ with h0 | h0
  · rcases rootValue_vertexPoint_sign hC hI hj n (β := γ) ⟨hγ, h0⟩ with h | h
    · refine ⟨γ, h0, funext fun i => ?_⟩
      rw [sum_smul_vertexBasis_apply C j, h.1]
      by_cases hi : i = j <;> simp [hi, h.1]
    · linarith [h.2]
  · have hn : -γ ∈ C.positiveRoots := ⟨C.neg_mem_roots hγ, neg_nonneg.2 h0⟩
    rcases rootValue_vertexPoint_sign hC hI hj n hn with h | h
    · rw [rootValue_neg] at h
      linarith [h.2]
    · have hle := (hC.isGreatest_highestRoot hI).2 hn.1
      have hγj : γ j = -1 := by simpa [neg_eq_iff_eq_neg] using h.1
      refine ⟨fun l => if l = j then 1 else C.highestRoot l + γ l, fun l => ?_,
        funext fun i => ?_⟩
      · have : -γ l ≤ C.highestRoot l := hle l
        show (0 : ℤ) ≤ if l = j then 1 else C.highestRoot l + γ l
        split_ifs <;> omega
      · rw [sum_smul_vertexBasis_apply C j]
        by_cases hi : i = j <;> simp [hi, hj, hγj]

include hC hI in
/-- The value of the vertex functional at a simple root of the vertex. -/
theorem rootValue_vertexBasis {j : I} (hj : C.highestRoot j = 1) (n : I → ℕ) (l : I) :
    rootValue (vertexPoint C j n) (vertexBasis C j l) =
      (C.rootNorm (vertexBasis C j l) : ℝ) / (C.rootNorm C.highestRoot : ℝ) *
        ((n l : ℝ) + 1) := by
  by_cases h : l = j
  · subst h
    rw [vertexBasis, if_pos rfl, C.rootNorm_neg, div_self (Int.cast_ne_zero.2
      (C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1).ne'),
      rootValue_vertexPoint_neg_highestRoot (by simp [hj]), one_mul]
  · rw [vertexBasis, if_neg h, rootValue_single, vertexPoint, Function.update_of_ne h,
      C.rootNorm_single]
    simp [shiftedPoint, rootScale]

include hC hI in
/-- The simple roots at a vertex with `θ j = 1` are roots and have positive values. -/
theorem vertexBasis_mem {j : I} (hj : C.highestRoot j = 1) (n : I → ℕ) (l : I) :
    vertexBasis C j l ∈ C.roots ∧ 0 < rootValue (vertexPoint C j n) (vertexBasis C j l) := by
  have hmem : vertexBasis C j l ∈ C.roots := by
    unfold vertexBasis
    split_ifs
    · exact C.neg_mem_roots (hC.isGreatest_highestRoot hI).1
    · exact C.single_mem_roots l
  refine ⟨hmem, rootValue_vertexBasis hC hI hj n l ▸ mul_pos (div_pos ?_ ?_) (by positivity)⟩
  · exact Int.cast_pos.2 (C.rootNorm_pos_of_mem_roots hmem)
  · exact Int.cast_pos.2 (C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1)

include hC hI in
/-- **The special vertices look like the origin.**  At a vertex with `θ j = 1` the product of
the absolute values over the positive roots is the product at the origin of the permuted
coordinates. -/
theorem exists_perm_prod_abs_rootValue {j : I} (hj : C.highestRoot j = 1) :
    ∃ π : Equiv.Perm I, ∀ n : I → ℕ,
      ∏ β ∈ hC.finite_positiveRoots.toFinset, |rootValue (vertexPoint C j n) β| =
        ∏ β ∈ hC.finite_positiveRoots.toFinset, rootValue (shiftedPoint C (n ∘ π)) β := by
  obtain ⟨w, hw, hwpos, hwprod⟩ := exists_positive_map hC (vertexPoint C j 0) fun β hβ => by
    rcases rootValue_vertexPoint_sign hC hI hj 0 hβ with h | h
    exacts [h.2.ne', h.2.ne]
  have hsingle : ∀ i, Pi.single i 1 ∈ C.positiveRoots := fun i =>
    ⟨C.single_mem_roots i, Pi.single_nonneg.2 (zero_le_one (α := ℤ))⟩
  choose A hA0 hA using fun i : I =>
    exists_nonneg_combination hC hI hj (hw _ (C.single_mem_roots i)).1 (hwpos _ (hsingle i))
  have hB0 : ∀ l, 0 ≤ w.symm (vertexBasis C j l) := by
    intro l
    obtain ⟨hroot, hpos⟩ := vertexBasis_mem hC hI hj 0 l
    rcases hC.nonneg_or_nonpos_of_mem_roots (hw _ hroot).2.1 with h | h
    · exact h
    · exfalso
      have := hwpos _ ⟨C.neg_mem_roots (hw _ hroot).2.1, neg_nonneg.2 h⟩
      rw [map_neg, w.apply_symm_apply, rootValue_neg] at this
      linarith
  have hBA : ∀ l, (fun m => ∑ i, w.symm (vertexBasis C j l) i * A i m) =
      Pi.single l (1 : ℤ) := by
    intro l
    apply vertexBasis_injective_sum hj
    calc ∑ m, (∑ i, w.symm (vertexBasis C j l) i * A i m) • vertexBasis C j m
        = ∑ i, w.symm (vertexBasis C j l) i • ∑ m, A i m • vertexBasis C j m := by
          simp only [sum_smul, smul_sum, smul_smul]
          exact sum_comm
      _ = ∑ i, w.symm (vertexBasis C j l) i • w (Pi.single i 1) := by simp only [← hA]
      _ = vertexBasis C j l := by
          simp only [← map_zsmul, ← map_sum, ← eq_sum_smul_single, AddEquiv.apply_symm_apply]
      _ = ∑ m, (Pi.single l 1 : I → ℤ) m • vertexBasis C j m := by simp [Pi.single_apply]
  have hτ : ∀ l, ∃ i, w (Pi.single i 1) = vertexBasis C j l := by
    intro l
    have h1 := congrFun (hBA l) l
    simp only [Pi.single_eq_same] at h1
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    obtain ⟨hBi, hAi⟩ := mul_ne_zero_iff.1 hi
    have hA' : ∀ m, m ≠ l → A i m = 0 := by
      intro m hm
      have h2 := congrFun (hBA l) m
      simp only [Pi.single_eq_of_ne hm] at h2
      exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hB0 l k) (hA0 k m)).1 h2 i (mem_univ i))).resolve_left hBi
    have hwi : w (Pi.single i 1) = A i l • vertexBasis C j l := by
      rw [hA i, sum_eq_single l (fun m _ hm => by rw [hA' m hm, zero_smul])
        (fun h => absurd (mem_univ l) h)]
    have h3 := congrArg (fun x => w.symm x i) hwi
    simp only [AddEquiv.symm_apply_apply, Pi.single_eq_same, map_zsmul, Pi.smul_apply,
      smul_eq_mul] at h3
    refine ⟨i, ?_⟩
    rw [hwi, Int.eq_one_of_mul_eq_one_right (hA0 i l) h3.symm, one_smul]
  choose τ hτ using hτ
  have hτinj : Function.Injective τ := by
    intro a b hab
    have h : vertexBasis C j a = vertexBasis C j b := by rw [← hτ a, ← hτ b, hab]
    have h' := vertexBasis_injective_sum hj (c := Pi.single a 1) (c' := Pi.single b 1)
      (by simpa [Pi.single_apply] using h)
    by_contra hne
    simpa [Pi.single_eq_of_ne hne] using congrFun h' a
  refine ⟨(Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτinj)).symm, fun n => ?_⟩
  set π := (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτinj)).symm
  have hval : ∀ i, rootValue (vertexPoint C j n) (w (Pi.single i 1)) =
      shiftedPoint C (n ∘ π) i := by
    intro i
    have hi : τ (π i) = i := Equiv.ofBijective_apply_symm_apply τ _ i
    conv_lhs => rw [← hi, hτ (π i), rootValue_vertexBasis hC hI hj n (π i), ← hτ (π i), hi,
      (hw _ (C.single_mem_roots i)).2.2, C.rootNorm_single]
    simp [shiftedPoint, rootScale]
  rw [← hwprod (vertexPoint C j n)]
  refine prod_congr rfl fun β hβ => ?_
  have hβ' := hC.finite_positiveRoots.mem_toFinset.1 hβ
  rw [← AddEquiv.coe_toAddMonoidHom, ← rootValue_comp, ← abs_of_pos
    (rootValue_shiftedPoint_pos hC hI (n ∘ π) hβ')]
  exact congrArg (fun u => |rootValue u β|) (funext hval)

end Vertex

end WittenVolume
