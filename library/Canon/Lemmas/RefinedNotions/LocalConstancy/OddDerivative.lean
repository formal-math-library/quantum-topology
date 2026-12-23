/-
The derivative with respect to an odd variable, as an operator on fields.
-/
import Canon.Lemmas.FieldTheory.BV.CESquare
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Canon.Lemmas.FieldTheory.LocalConstancy.CELeading
import Canon.Lemmas.RefinedNotions.LocalConstancy.Partial
import Canon.Lemmas.RefinedNotions.LocalConstancy.SuperArray
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Relations

/-!
# The derivative with respect to an odd variable

On fields with values in `Λ[θ]` the derivative `∂/∂θ` is an operator with one argument.  It graded
commutes with the operators that are linear over `Λ[θ]`, and its commutator with `P + θ R` is `R`.

## Main definitions

* `BVTheory.oddDerivative`: the derivative, as a family of operators.

## Main results

* `BVTheory.compositeFamily_oddDerivative`: the commutator with `P + θ R`.
-/

open scoped Manifold ContDiff Topology
open Function Finset

noncomputable section

namespace BVTheory

attribute [-simp] Fin.natAdd_eq_addNat

section OneArgument

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {A P : (k : ℕ) → MultiOp E k}

/-- An operator with one argument after a family of operators. -/
theorem compositeFamily_oneArgument_left (hA : ∀ k, k ≠ 1 → A k = 0) (Q : (k : ℕ) → MultiOp E k)
    (q : ℕ) (s : Kernel E q) :
    compositeFamily A Q q s = A 1 (applyFirst (l := 0) (Q q) s) := by
  rw [compositeFamily, sum_eq_single ⟨(q, 0), mem_antidiagonal.2 (Nat.add_zero q)⟩
    (fun p _ hp => ?_) fun h => absurd (mem_univ _) h]
  · rw [FurtherNotions.ClassicalObservables.shuffles_right_zero, sum_singleton, reindex_one]
    rfl
  · obtain ⟨⟨a, b⟩, hab⟩ := p
    have hb : b ≠ 0 := fun hb => hp (Subtype.ext (Prod.ext (by
      have := mem_antidiagonal.1 hab
      simp only at this
      change a = q
      omega) hb))
    exact sum_eq_zero fun π _ => by
      change A (1 + b) _ = 0
      rw [hA (1 + b) (by omega)]
      rfl

/-- Composites on arrays with one place, without an inner operator that has no arguments. -/
theorem compositeFamily_one {Q : (k : ℕ) → MultiOp E k} (hQ : Q 0 = 0) (hP : P 2 0 = 0)
    (s : Kernel E 1) : compositeFamily P Q 1 s = P 1 (applyFirst (l := 0) (Q 1) s) := by
  rw [compositeFamily, sum_eq_single ⟨(1, 0), mem_antidiagonal.2 rfl⟩
    (fun p _ hp => ?_) fun h => absurd (mem_univ _) h]
  · rw [FurtherNotions.ClassicalObservables.shuffles_right_zero, sum_singleton, reindex_one]
    rfl
  · obtain ⟨⟨a, b⟩, hab⟩ := p
    have hab' := mem_antidiagonal.1 hab
    simp only at hab'
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by
      have ha : a ≠ 1 := fun ha => hp (Subtype.ext (Prod.ext ha (by
        change b = 0
        omega)))
      omega
    exact sum_eq_zero fun π _ => by
      change P (1 + 1) (applyFirst (Q 0) _) = 0
      rw [hQ]
      exact hP

/-- An operator on all places of an array. -/
theorem applyFirst_zero_apply {q : ℕ} (B : MultiOp E q) (s : Kernel E q) (y : Fin 1 → M)
    (γ : Fin 1 → Fin E.size) : applyFirst (l := 0) B s y γ = B s (y 0) (γ 0) := by
  refine congrFun (congrFun (congrArg B (funext fun x => funext fun α => ?_)) _) _
  exact congrArg₂ s (Fin.append_right_nil x (y ∘ Fin.natAdd 1) rfl)
    (Fin.append_right_nil α (γ ∘ Fin.natAdd 1) rfl)

/-- A family of operators after an operator with one argument. -/
theorem compositeFamily_oneArgument_right (hA : ∀ k, k ≠ 1 → A k = 0) (hP : ∀ k, P k 0 = 0)
    (l : ℕ) (s : Kernel E (1 + l)) :
    compositeFamily P A (1 + l) s =
      ∑ π ∈ shuffles 1 l, P (1 + l) (applyFirst (A 1) (reindex π s)) := by
  rw [compositeFamily, sum_eq_single ⟨(1, l), mem_antidiagonal.2 rfl⟩
    (fun p _ hp => ?_) fun h => absurd (mem_univ _) h]
  · rfl
  · obtain ⟨⟨a, b⟩, hab⟩ := p
    have ha : a ≠ 1 := fun ha => hp (Subtype.ext (Prod.ext ha (by
      have := mem_antidiagonal.1 hab
      simp only at this
      change b = l
      omega)))
    exact sum_eq_zero fun π _ => by
      change P (1 + b) (applyFirst (A a) _) = 0
      rw [hA a ha]
      exact hP _

/-- A family of operators after an operator with one argument, on an array without places. -/
theorem compositeFamily_oneArgument_zero (hA : ∀ k, k ≠ 1 → A k = 0) (hP : ∀ k, P k 0 = 0)
    (s : Kernel E 0) : compositeFamily P A 0 s = 0 :=
  sum_eq_zero fun p _ => sum_eq_zero fun π _ => by
    have ha : p.1.1 ≠ 1 := by
      have := mem_antidiagonal.1 p.2
      omega
    rw [hA _ ha]
    exact hP _

end OneArgument

open FurtherTheory.BVExamples (euclideanBundle)

variable {n N k l : ℕ} {deg : Fin N → ℤ} {d : ℤ}

/-- The derivative with respect to the odd variable, as a family of operators of which only the one
with one argument is not zero. -/
def oddDerivative : (k : ℕ) → MultiOp (euclideanBundle n (superDegree deg d)) k
  | 1 => fun s x => Fin.append (fun a => s (fun _ => x) fun _ => Fin.natAdd N a) 0
  | _ => 0

/-- The other operators of the family vanish. -/
theorem oddDerivative_of_ne (hk : k ≠ 1) :
    (oddDerivative k : MultiOp (euclideanBundle n (superDegree deg d)) k) = 0 := by
  rcases k with _ | _ | k
  exacts [rfl, absurd rfl hk, rfl]

/-- The derivative with respect to the odd variable in one place of an array. -/
def oddDerivativeAt (j : Fin k) (s : Kernel (euclideanBundle n (superDegree deg d)) k) :
    Kernel (euclideanBundle n (superDegree deg d)) k :=
  fun x β => (-1 : ℝ) ^ (∑ i ∈ univ.filter (· < j), superDegree deg d (β i)) *
    Fin.append (fun a => s x (update β j (Fin.natAdd N a))) 0 (β j)

/-- The coefficient of the variable through the derivatives in the places. -/
theorem thetaCoeff_eq_sum (s : Kernel (euclideanBundle n (superDegree deg d)) k) :
    thetaCoeff s = ∑ j, constCoeff (oddDerivativeAt j s) := by
  funext x α
  rw [Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun j _ => by simp [constCoeff, oddDerivativeAt, thetaWord]

/-- The derivative in the first place. -/
theorem applyFirst_oddDerivative (s : Kernel (euclideanBundle n (superDegree deg d)) (1 + l)) :
    applyFirst (oddDerivative 1) s = oddDerivativeAt (Fin.castAdd l 0) s := by
  funext y γ
  have hy : Fin.append (fun _ : Fin 1 => y (Fin.castAdd l 0)) (y ∘ Fin.natAdd 1) = y :=
    funext fun i => Fin.addCases (fun i => by rw [Fin.append_left, Subsingleton.elim i 0])
      (fun i => by rw [Fin.append_right, comp_apply]) i
  have hγ : ∀ a, Fin.append (fun _ : Fin 1 => Fin.natAdd N a) (γ ∘ Fin.natAdd 1) =
      update γ (Fin.castAdd l 0) (Fin.natAdd N a) := fun a => funext fun i => Fin.addCases
    (fun i => by rw [Fin.append_left, Subsingleton.elim i 0, update_self])
    (fun i => by
      rw [Fin.append_right, comp_apply, update_of_ne (by simp [Fin.ext_iff])]) i
  have h0 : univ.filter (· < Fin.castAdd l (0 : Fin 1)) = ∅ :=
    filter_eq_empty_iff.2 fun i _ hi => by simp [Fin.lt_def] at hi
  rw [applyFirst_eq, oddDerivativeAt, h0, sum_empty, zpow_zero, one_mul]
  simp only [oddDerivative, firstSlice, hy, hγ]

/-- A letter without or with the variable. -/
theorem exists_castAdd_or_natAdd (c : Fin (N + N)) :
    (∃ a, c = Fin.castAdd N a) ∨ ∃ a, c = Fin.natAdd N a :=
  Fin.addCases (fun a => .inl ⟨a, rfl⟩) (fun a => .inr ⟨a, rfl⟩) c

/-- The derivative in one place of an array with its places permuted. -/
theorem oddDerivativeAt_reindex (hd : d = 1 ∨ d = -1) (π : Equiv.Perm (Fin k)) (j : Fin k)
    (s : Kernel (euclideanBundle n (superDegree deg d)) k) :
    oddDerivativeAt j (reindex π s) = reindex π (oddDerivativeAt (π.symm j) s) := by
  funext x β
  obtain ⟨i, rfl⟩ := π.surjective j
  simp only [oddDerivativeAt, reindex, comp_apply, Equiv.symm_apply_apply]
  rcases exists_castAdd_or_natAdd (β (π i)) with ⟨a, ha⟩ | ⟨a, ha⟩
  · have h := koszulSign_update_of_odd (E := euclideanBundle n (superDegree deg d)) hd π (π i) β
      (Fin.natAdd N a) (by simp [ha])
    rw [Equiv.symm_apply_apply] at h
    rw [ha, Fin.append_left, Fin.append_left, ← mul_assoc, ← mul_assoc, h]
    refine congrArg _ (congrArg _ (funext fun j => ?_))
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [update_of_ne hj, update_of_ne (π.injective.ne hj)]
  · simp [ha]

/-- **The derivative squares to zero**, in the sum over the places. -/
theorem sum_thetaCoeff_oddDerivativeAt (hd : d = 1 ∨ d = -1)
    (s : Kernel (euclideanBundle n (superDegree deg d)) k) :
    ∑ j, thetaCoeff (oddDerivativeAt j s) = 0 := by
  funext x α
  let f : Fin k → Fin k → ℝ := fun j i =>
    (-1 : ℝ) ^ (∑ l ∈ univ.filter (· < i), deg (α l)) * oddDerivativeAt j s x (thetaWord α i)
  have hword : ∀ i l, superDegree deg d (thetaWord α i l) = deg (α l) + if l = i then d else 0 :=
    fun i l => by
      rcases eq_or_ne l i with rfl | hl
      · simp [thetaWord]
      · simp [thetaWord, hl]
  have hf' : ∀ i j, i ≠ j → f j i = (-1 : ℝ) ^ (∑ l ∈ univ.filter (· < i), deg (α l) +
      ∑ l ∈ univ.filter (· < j), deg (α l) + if i < j then d else 0) *
        s x (update (thetaWord α i) j (Fin.natAdd N (α j))) := fun i j hij => by
    simp only [f, oddDerivativeAt]
    rw [show thetaWord α i j = Fin.castAdd N (α j) by simp [thetaWord, hij.symm], Fin.append_left,
      ← mul_assoc, neg_one_zpow_mul, sum_congr rfl fun l _ => hword i l, sum_add_distrib,
      ← add_assoc, sum_ite_eq' _ i]
    simp
  have hf : ∀ i j, f j i = -f i j := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · have h0 : f i i = 0 := by
        simp [f, oddDerivativeAt, thetaWord]
      rw [h0, neg_zero]
    · have hodd : (-1 : ℝ) ^ d = -1 := by rcases hd with rfl | rfl <;> norm_num
      have hW : update (thetaWord α i) j (Fin.natAdd N (α j)) =
          update (thetaWord α j) i (Fin.natAdd N (α i)) := update_comm hij _ _ _
      rw [hf' i j hij, hf' j i hij.symm, hW, add_comm (∑ l ∈ univ.filter (· < j), deg (α l))]
      rcases lt_or_gt_of_ne hij with h | h
      · rw [if_pos h, if_neg h.not_gt, ← neg_one_zpow_mul, hodd, add_zero]
        ring
      · rw [if_pos h, if_neg h.not_gt, add_zero, ← neg_one_zpow_mul _ d, hodd]
        ring
  have h : ∑ j, ∑ i, f j i = -∑ j, ∑ i, f j i := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hf i j
  rw [Finset.sum_apply, Finset.sum_apply]
  exact self_eq_neg.1 h

/-- The derivative in one place keeps smoothness. -/
theorem IsSmoothKernel.oddDerivativeAt {s : Kernel (euclideanBundle n (superDegree deg d)) k}
    (hs : IsSmoothKernel s) (j : Fin k) : IsSmoothKernel (oddDerivativeAt j s) :=
  contMDiff_pi_space.2 fun β => by
    refine contMDiff_const.mul ?_
    rcases exists_castAdd_or_natAdd (β j) with ⟨a, ha⟩ | ⟨a, ha⟩
    · simp only [ha, Fin.append_left]
      exact contMDiff_pi_space.1 hs _
    · simp only [ha, Fin.append_right]
      exact contMDiff_const

variable {e r : ℤ} {P R : (k : ℕ) → MultiOp (euclideanBundle n deg) k}

/-- **Symmetric operators after the derivative** take the sum of the derivatives in the places. -/
theorem compositeFamily_oddDerivative_right (hd : d = 1 ∨ d = -1)
    {X : (k : ℕ) → MultiOp (euclideanBundle n (superDegree deg d)) k} (h0 : ∀ k, X k 0 = 0)
    (hX : ∀ k (π : Equiv.Perm (Fin k)) s, IsSmoothKernel s → X k (reindex π s) = X k s) (q : ℕ)
    {s : Kernel (euclideanBundle n (superDegree deg d)) q} (hs : IsSmoothKernel s) :
    compositeFamily X oddDerivative q s = ∑ j, X q (oddDerivativeAt j s) := by
  have hA := fun k => oddDerivative_of_ne (n := n) (deg := deg) (d := d) (k := k)
  obtain rfl | ⟨l, rfl⟩ : q = 0 ∨ ∃ l, q = 1 + l := by
    rcases q with _ | l
    exacts [.inl rfl, .inr ⟨l, Nat.add_comm l 1⟩]
  · rw [compositeFamily_oneArgument_zero hA h0, univ_eq_empty, sum_empty]
  · rw [compositeFamily_oneArgument_right hA h0]
    funext x c
    simp only [Finset.sum_apply, applyFirst_oddDerivative, oddDerivativeAt_reindex hd,
      hX _ _ _ (hs.oddDerivativeAt _)]
    exact sum_shuffles_symm_apply fun j => X (1 + l) (oddDerivativeAt j s) x c

/-- **The commutator of the derivative with `P + θ R`** is `R`, for `P` of odd degree. -/
theorem compositeFamily_oddDerivative (hd : d = 1 ∨ d = -1) (he : Odd e)
    (hP : ∀ k, IsInsertion e (P k)) (hR : ∀ k, IsInsertion r (R k)) (q : ℕ)
    {s : Kernel (euclideanBundle n (superDegree deg d)) q} (hs : IsSmoothKernel s) :
    compositeFamily (fun k => superOp e (P k) (R k)) oddDerivative q s +
      compositeFamily oddDerivative (fun k => superOp e (P k) (R k)) q s =
        superOp 0 (R q) 0 s := by
  have he' : (-1 : ℝ) ^ e = -1 := he.neg_one_zpow
  have h0 : ∀ {f : ℤ} {Q : (k : ℕ) → MultiOp (euclideanBundle n deg) k},
      (∀ k, IsInsertion f (Q k)) → ∀ k, Q k 0 = 0 := fun hQ k => by
    simpa using (hQ k).map_smul 0 (s := 0) contMDiff_const
  have hX0 : ∀ k, superOp (d := d) e (P k) (R k) 0 = 0 := fun k => by
    funext x c
    have h1 : constCoeff (0 : Kernel (euclideanBundle n (superDegree deg d)) k) = 0 := rfl
    have h2 : thetaCoeff (0 : Kernel (euclideanBundle n (superDegree deg d)) k) = 0 :=
      funext fun y => funext fun α => by simp [thetaCoeff]
    rcases exists_castAdd_or_natAdd c with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp [h1, h0 hP]
    · simp [h1, h2, h0 hP, h0 hR]
  rw [compositeFamily_oddDerivative_right hd hX0 (fun k π s hs => superOp_reindex hd
    (hP k).apply_reindex (hR k).apply_reindex π hs) q hs,
    compositeFamily_oneArgument_left fun k => oddDerivative_of_ne]
  funext x c
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  rcases exists_castAdd_or_natAdd c with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · simp only [superOp_castAdd, oddDerivative, Fin.append_left, applyFirst_zero_apply,
      superOp_natAdd, he']
    rw [thetaCoeff_eq_sum, (hP q).map_sum _ fun j _ => (hs.oddDerivativeAt j).constCoeff,
      Finset.sum_apply, Finset.sum_apply]
    ring
  · simp only [superOp_natAdd, oddDerivative, Fin.append_right]
    rw [sum_add_distrib, ← mul_sum, ← Finset.sum_apply, ← Finset.sum_apply,
      ← (hP q).map_sum _ fun j _ => (hs.oddDerivativeAt j).thetaCoeff,
      sum_thetaCoeff_oddDerivativeAt hd, h0 hP, thetaCoeff_eq_sum,
      (hR q).map_sum _ fun j _ => (hs.oddDerivativeAt j).constCoeff]
    simp

/-- The derivative squares to zero. -/
theorem compositeFamily_oddDerivative_self (q : ℕ)
    (s : Kernel (euclideanBundle n (superDegree deg d)) q) :
    compositeFamily oddDerivative oddDerivative q s = 0 := by
  rw [compositeFamily_oneArgument_left fun k => oddDerivative_of_ne]
  funext x c
  rcases exists_castAdd_or_natAdd c with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · refine (Fin.append_left _ _ a).trans ((applyFirst_zero_apply _ _ _ _).trans ?_)
    rcases eq_or_ne q 1 with rfl | hq
    · exact Fin.append_right _ _ a
    · rw [oddDerivative_of_ne hq]
      rfl
  · exact Fin.append_right _ _ a

/-- The derivative is polydifferential. -/
theorem isPolyDifferentialOperator_oddDerivative (k : ℕ) :
    IsPolyDifferentialOperator
      (oddDerivative k : MultiOp (euclideanBundle n (superDegree deg d)) k) := by
  rcases eq_or_ne k 1 with rfl | hk
  · let L : ((Fin 1 → Fin (N + N)) → ℝ) →ₗ[ℝ] Fin (N + N) → ℝ :=
      { toFun := fun w => Fin.append (fun a => w fun _ => Fin.natAdd N a) 0
        map_add' := fun v w => funext fun c =>
          Fin.addCases (fun c => by simp) (fun c => by simp) c
        map_smul' := fun r w => funext fun c =>
          Fin.addCases (fun c => by simp) (fun c => by simp) c }
    exact FurtherNotions.PolyDifferential.isPolyDifferentialOperator_of_linear
      (D := fun s : Kernel (euclideanBundle n (superDegree deg d)) 1 => s)
        (isDiffOpOfOrder_clm (ContinuousLinearMap.id ℝ _)) L
  · rw [oddDerivative_of_ne hk]
    exact isPolyDifferentialOperator_zero

/-- **The derivative has the degree of the variable**, with the other sign. -/
theorem isInsertion_oddDerivative (k : ℕ) :
    IsInsertion (-d) (oddDerivative k : MultiOp (euclideanBundle n (superDegree deg d)) k) := by
  rcases eq_or_ne k 1 with rfl | hk
  · refine (isPolyDifferentialOperator_oddDerivative 1).isInsertion
      (fun s _ => by rw [projectKernel_of_proj_eq_one fun _ => rfl]) (fun s _ x c h0 => ?_)
      (fun s _ => projectField_of_proj_eq_one (fun _ => rfl) _) fun π s _ => by
        rw [Subsingleton.elim π 1, reindex_one]
    rcases exists_castAdd_or_natAdd c with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (Fin.append_left _ _ a).trans (h0 _ _ (by simp [FieldBundle.wordDegree]))
    · exact Fin.append_right _ _ a
  · rw [oddDerivative_of_ne hk]
    exact isInsertion_zero _ k

end BVTheory
