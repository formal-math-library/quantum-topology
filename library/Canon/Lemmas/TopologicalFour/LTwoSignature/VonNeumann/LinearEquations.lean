/-
Linear equations over a group algebra, solved in the von Neumann algebra.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Closed.HermitianPairing
import Canon.Lemmas.TopologicalFour.LTwoSignature.VonNeumann.GroupAlgebra

/-!
# Linear equations over a group algebra

Let `Γ` have Følner sets.  Rows over the group algebra that are independent stay so over the von
Neumann algebra of `Γ`: a relation gives a vector of `ℓ²(Γ)ⁿ` that the product of the rows with
their conjugates kills.  So if the group algebra has no divisors of zero, the solutions of linear
equations over the von Neumann algebra come from those over the group algebra, up to factors that
are no divisors of zero.

## Main results

* `TopologicalFour.LTwo.eq_zero_of_sum_mul_groupInclusion_eq_zero`: independent rows.
* `TopologicalFour.LTwo.exists_mul_eq_sum_of_sum_mul_eq_zero`: linear equations.
-/

open scoped nonZeroDivisors
open GroupVonNeumann Published2.GroupVonNeumann GroupRing TopologicalFour.InfiniteRank

noncomputable section

namespace TopologicalFour.LTwo

variable {Γ : Type} [Group Γ]

/-- Rows that are independent over the group algebra stay independent over the von Neumann
algebra. -/
theorem eq_zero_of_sum_mul_groupInclusion_eq_zero (hΓ : HasFolnerSets Γ) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (D : Matrix ι κ (MonoidAlgebra ℂ Γ)) (hD : ∀ x, Matrix.vecMul x D = 0 → x = 0)
    {w : ι → (algebra Γ).toStarSubalgebra} (h : ∀ k, ∑ i, w i * groupInclusion Γ (D i k) = 0) :
    w = 0 := by
  classical
  let e := Fintype.equivFin ι
  let E : Matrix κ (Fin (Fintype.card ι)) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun k j => adjointElement (D (e.symm j) k)
  let M := D.submatrix e.symm id * E
  have hM : ∀ x, Matrix.vecMul x M = 0 → x = 0 := fun x hx => by
    have h0 : Matrix.vecMul x (D.submatrix e.symm id) = 0 := by
      refine FarTopology.Rho.eq_zero_of_sum_mul_adjointElement_eq_zero ?_
      have h1 : (fun k => adjointElement (Matrix.vecMul x (D.submatrix e.symm id) k)) =
          E.mulVec fun j => adjointElement (x j) := funext fun k => by
        refine (map_sum adjointAddHom _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
        exact adjointElement_mul _ _
      refine (congrArg (fun z => dotProduct _ z) h1).trans ?_
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hx, zero_dotProduct]
    have h2 : x ∘ e = 0 := hD _ (funext fun k => ((Fintype.sum_equiv e.symm _ _ fun i => by
      simp).symm.trans (congrFun h0 k)))
    exact funext fun i => (congrArg x (e.apply_symm_apply i)).symm.trans (congrFun h2 (e.symm i))
  let ξ : GroupL2 (Γ × Fin (Fintype.card ι)) :=
    ⟨fun p => (w (e.symm p.2) : GroupL2 Γ →L[ℂ] GroupL2 Γ) (delta 1) p.1, memℓp_gen <|
      (summable_prod_of_nonneg fun _ => by positivity).2
        ⟨fun _ => (hasSum_fintype _).summable, by
          simp only [tsum_fintype]
          exact summable_sum fun i _ => (lp.memℓp _).summable (by norm_num)⟩⟩
  have hξ : ∀ g i, ξ (g, i) = (w (e.symm i) : GroupL2 Γ →L[ℂ] GroupL2 Γ) (delta 1) g :=
    fun _ _ => rfl
  have h0 : ξ = 0 := regularOperator_injective hΓ M hM (lp.ext (funext fun ⟨k, j⟩ => by
    rw [regularOperator_apply, map_zero]
    simp only [hξ, ← mul_groupInclusion_delta]
    let ev : (algebra Γ).toStarSubalgebra →+ ℂ :=
      AddMonoidHom.mk' (fun x => (x : GroupL2 Γ →L[ℂ] GroupL2 Γ) (delta 1) k) fun _ _ => rfl
    have h2 : ∑ i, w (e.symm i) * groupInclusion Γ (M i j) = 0 := by
      simp only [M, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.sum_mul]
      refine (congrArg (· * _) ((Fintype.sum_equiv e.symm _ _ fun i => rfl).trans (h l))).trans
        (zero_mul _)
    exact (map_sum ev _ _).symm.trans ((congrArg ev h2).trans (map_zero ev))))
  refine funext fun i => Subtype.ext ((isTracialVector_delta Γ).eq_zero _ (w i).2
    (lp.ext (funext fun g => ?_)))
  have := hξ g (e i)
  rw [h0, e.symm_apply_apply] at this
  exact this.symm

/-- Nonzero elements of the group algebra are no divisors of zero in the von Neumann algebra. -/
theorem groupInclusion_mem_nonZeroDivisors (hΓ : HasFolnerSets Γ)
    [NoZeroDivisors (MonoidAlgebra ℂ Γ)] {r : MonoidAlgebra ℂ Γ} (hr : r ≠ 0) :
    groupInclusion Γ r ∈ (algebra Γ).toStarSubalgebra⁰ := by
  have key : ∀ r : MonoidAlgebra ℂ Γ, r ≠ 0 → ∀ x, x * groupInclusion Γ r = 0 → x = 0 :=
    fun r hr x hx => congrFun (eq_zero_of_sum_mul_groupInclusion_eq_zero hΓ (ι := Unit) (κ := Unit)
      (Matrix.of fun _ _ => r) (fun y hy => funext fun i => by
        have := congrFun hy ()
        simpa [Matrix.vecMul, dotProduct, hr] using this) (w := fun _ => x) fun k => by simpa) ()
  refine ⟨fun x hx => star_eq_zero.1 (key (adjointElement r) (mt adjointElement_eq_zero.1 hr) _ ?_),
    key r hr⟩
  rw [groupInclusion_adjointElement, ← star_mul, hx, star_zero]

/-- **Solutions over the von Neumann algebra** of linear equations over the group algebra are, up to
a factor that is no divisor of zero, combinations of solutions over the group algebra. -/
theorem exists_mul_eq_sum_of_sum_mul_eq_zero (hΓ : HasFolnerSets Γ)
    [NoZeroDivisors (MonoidAlgebra ℂ Γ)] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : Matrix ι κ (MonoidAlgebra ℂ Γ)) {v : ι → (algebra Γ).toStarSubalgebra}
    (hv : ∀ k, ∑ i, v i * groupInclusion Γ (D i k) = 0) :
    ∃ u ∈ (algebra Γ).toStarSubalgebra⁰, ∃ (m : ι → (algebra Γ).toStarSubalgebra)
      (b : ι → ι → MonoidAlgebra ℂ Γ), (∀ j, Matrix.vecMul (b j) D = 0) ∧
        ∀ i, u * v i = ∑ j, m j * groupInclusion Γ (b j i) := by
  classical
  -- a maximal independent set of rows
  let P : Finset ι → Prop := fun I => ∀ x, (∀ i ∉ I, x i = 0) → Matrix.vecMul x D = 0 → x = 0
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx _ => funext fun i => hx i (by simp)⟩⟩
  replace hI : P I := (Finset.mem_filter.1 hI).2
  have hb : ∀ j, ∃ b, Matrix.vecMul b D = 0 ∧ (j ∈ I → b = 0) ∧
      (j ∉ I → b j ≠ 0 ∧ ∀ i ∉ insert j I, b i = 0) := fun j => by
    by_cases hj : j ∈ I
    · exact ⟨0, by simp, fun _ => rfl, fun h => absurd hj h⟩
    have hP : ¬P (insert j I) := fun h => by
      have := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
    simp only [P, not_forall] at hP
    obtain ⟨b, hb0, hbD, hb⟩ := hP
    refine ⟨b, hbD, fun h => absurd h hj, fun _ => ⟨fun h0 => hb (hI b (fun i hi => ?_) hbD), hb0⟩⟩
    rcases eq_or_ne i j with rfl | hij
    · exact h0
    · exact hb0 i (by simp [hij, hi])
  choose b hbD hbI hb using hb
  obtain ⟨u, hu, m, hm⟩ := (isTracialVector_delta Γ).exists_mul_eq_mul v
    (fun j => if j ∈ I then 1 else groupInclusion Γ (b j j)) fun j => by
      split_ifs with hj
      · exact one_mem _
      · exact groupInclusion_mem_nonZeroDivisors hΓ (hb j hj).1
  refine ⟨u, hu, m, b, hbD, fun i => sub_eq_zero.1 ?_⟩
  set w : ι → (algebra Γ).toStarSubalgebra := fun i =>
    u * v i - ∑ j, m j * groupInclusion Γ (b j i) with hw
  have hwI : ∀ i ∉ I, w i = 0 := fun i hi => by
    rw [hw]
    simp only
    rw [Finset.sum_eq_single i, hm, if_neg hi, sub_self]
    · intro j _ hj
      by_cases hjI : j ∈ I
      · simp [hbI j hjI]
      · rw [(hb j hjI).2 i (by simp [hj.symm, hi]), map_zero, mul_zero]
    · simp
  have hwD : ∀ k, ∑ i, w i * groupInclusion Γ (D i k) = 0 := fun k => by
    simp only [hw, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hv, mul_zero,
      Finset.sum_mul, zero_sub, neg_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum]
    refine (congrArg (m j * ·) ?_).trans (mul_zero _)
    simp only [← map_mul, ← map_sum]
    exact (congrArg _ (congrFun (hbD j) k)).trans (map_zero _)
  by_cases hi : i ∈ I
  · refine congrFun (eq_zero_of_sum_mul_groupInclusion_eq_zero hΓ (ι := I)
      (D.submatrix Subtype.val id) (fun x hx => ?_) (w := fun i => w i) fun k => ?_) ⟨i, hi⟩
    · have := hI (fun i => if h : i ∈ I then x ⟨i, h⟩ else 0) (fun i hi => dif_neg hi)
        (funext fun k => ?_)
      · exact funext fun i => (dif_pos i.2).symm.trans (congrFun this i)
      · refine Eq.trans ?_ (congrFun hx k)
        refine ((Finset.sum_coe_sort I _).trans (Finset.sum_subset (Finset.subset_univ I)
          fun i _ hi => ?_)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
        · exact (congrArg (· * D i k) (dif_neg hi)).trans (zero_mul _)
        · exact congrArg (· * D i k) (dif_pos i.2)
    · refine Eq.trans ?_ (hwD k)
      exact (Finset.sum_coe_sort I fun i => w i * groupInclusion Γ (D i k)).trans
        (Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [hwI i hi, zero_mul])
  · exact hwI i hi

end TopologicalFour.LTwo

end
