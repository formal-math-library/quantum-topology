import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MarkedDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Degree
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Potential and degrees of the rows of a marked diagram

The powers at the marks inside an edge cancel along its arcs, so the products of the two columns
sum to the boundary potential; and the two entries of a row have degrees `n + 1 ∓` its shift.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

section Degree

variable {ι τ σ : Type}

/-- Every monomial has total degree `d`, a variable of either kind having degree `2`. -/
def HasTotalDegree (p : MvPolynomial ι (MvPolynomial σ ℚ)) (d : ℤ) : Prop :=
  ∀ a b, (p.coeff a).coeff b ≠ 0 → 2 * ((a.degree : ℤ) + (b.degree : ℤ)) = d

lemma HasTotalDegree.congr {p : MvPolynomial ι (MvPolynomial σ ℚ)} {d e : ℤ}
    (hp : HasTotalDegree p d) (h : d = e) : HasTotalDegree p e :=
  h ▸ hp

lemma hasTotalDegree_zero (d : ℤ) : HasTotalDegree (0 : MvPolynomial ι (MvPolynomial σ ℚ)) d :=
  fun a b h => absurd (by simp) h

lemma HasTotalDegree.add {p q : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ}
    (hp : HasTotalDegree p d) (hq : HasTotalDegree q d) : HasTotalDegree (p + q) d :=
  fun a b h => by
  by_cases h' : (p.coeff a).coeff b = 0
  · exact hq a b (by simpa [h'] using h)
  · exact hp a b h'

lemma HasTotalDegree.mul {p q : MvPolynomial ι (MvPolynomial σ ℚ)} {d e : ℤ}
    (hp : HasTotalDegree p d) (hq : HasTotalDegree q e) : HasTotalDegree (p * q) (d + e) :=
  fun a b h => by
  classical
  rw [coeff_mul, coeff_sum] at h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at hne
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [← Finset.mem_antidiagonal.1 hx, ← Finset.mem_antidiagonal.1 hy, map_add, map_add,
    Nat.cast_add, Nat.cast_add, ← hp _ _ (left_ne_zero_of_mul hne),
    ← hq _ _ (right_ne_zero_of_mul hne)]
  ring

lemma hasTotalDegree_C (c : ℚ) :
    HasTotalDegree (C (C c) : MvPolynomial ι (MvPolynomial σ ℚ)) 0 := fun a b h => by
  classical
  rw [coeff_C] at h
  split at h
  · next ha =>
    rw [coeff_C] at h
    split at h
    · next hb => simp [← ha, ← hb]
    · exact absurd rfl h
  · exact absurd (coeff_zero b) h

lemma hasTotalDegree_one : HasTotalDegree (1 : MvPolynomial ι (MvPolynomial σ ℚ)) 0 := by
  simpa using hasTotalDegree_C (ι := ι) (σ := σ) 1

lemma HasTotalDegree.neg {p : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ}
    (hp : HasTotalDegree p d) : HasTotalDegree (-p) d := by
  have h := ((hasTotalDegree_C (ι := ι) (σ := σ) (-1)).mul hp).congr (zero_add d)
  rw [map_neg, map_neg, map_one, map_one] at h
  exact (show -1 * p = -p by ring) ▸ h

lemma HasTotalDegree.sub {p q : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ}
    (hp : HasTotalDegree p d) (hq : HasTotalDegree q d) : HasTotalDegree (p - q) d := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

lemma hasTotalDegree_X (i : ι) :
    HasTotalDegree (X i : MvPolynomial ι (MvPolynomial σ ℚ)) 2 := fun a b h => by
  classical
  rw [coeff_X] at h
  split at h
  · next ha =>
    rw [coeff_one] at h
    split at h
    · next hb => simp [← ha, ← hb]
    · exact absurd rfl h
  · exact absurd (coeff_zero b) h

lemma hasTotalDegree_C_X (i : σ) :
    HasTotalDegree (C (X i) : MvPolynomial ι (MvPolynomial σ ℚ)) 2 := fun a b h => by
  classical
  rw [coeff_C] at h
  split at h
  · next ha =>
    rw [coeff_X] at h
    split at h
    · next hb => simp [← ha, ← hb]
    · exact absurd rfl h
  · exact absurd (coeff_zero b) h

lemma HasTotalDegree.pow {p : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ}
    (hp : HasTotalDegree p d) : ∀ k : ℕ, HasTotalDegree (p ^ k) (k * d)
  | 0 => by simpa using hasTotalDegree_one
  | k + 1 => by
    rw [pow_succ]
    exact ((hp.pow k).mul hp).congr (by push_cast; ring)

lemma HasTotalDegree.sum {α : Type*} (t : Finset α)
    {f : α → MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ}
    (h : ∀ i ∈ t, HasTotalDegree (f i) d) : HasTotalDegree (∑ i ∈ t, f i) d :=
  Finset.sum_induction f (HasTotalDegree · d) (fun _ _ => HasTotalDegree.add)
    (hasTotalDegree_zero d) h

/-- Substituting quantities of degree `2` for the variables keeps the degree. -/
lemma hasTotalDegree_aeval {q : MvPolynomial τ ℚ} {d : ℤ} (hq : HasDegree q d)
    {f : τ → MvPolynomial ι (MvPolynomial σ ℚ)} (hf : ∀ i, HasTotalDegree (f i) 2) :
    HasTotalDegree (aeval f q) d := by
  classical
  rw [aeval_def, eval₂_eq]
  refine HasTotalDegree.sum _ fun m hm => ?_
  have hprod : HasTotalDegree (∏ i ∈ m.support, f i ^ m i) (2 * (m.degree : ℤ)) := by
    rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
    refine Finset.induction_on m.support ?_ ?_
    · simpa using hasTotalDegree_one
    · intro i s hi ih
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact (((hf i).pow (m i)).congr (by ring)).mul ih
  refine (((hasTotalDegree_C (q.coeff m)).mul hprod).congr ?_)
  rw [zero_add]
  exact hq m (mem_support_iff.1 hm)

end Degree

section CornerDegree

variable {ι σ : Type} {x : Fin 4 → MvPolynomial ι (MvPolynomial σ ℚ)}
  (h : ∀ k, HasTotalDegree (x k) 2) (n : ℕ)

include h

lemma hasTotalDegree_arcPolynomial (i j : Fin 4) :
    HasTotalDegree (arcPolynomial n (x i) (x j)) (2 * n) := by
  have := hasTotalDegree_aeval
    (hasDegree_arcPolynomial (HasDegree.var (σ := Fin 4) i) (HasDegree.var j) n) h
  simpa [map_arcPolynomial] using this

lemma hasTotalDegree_wideEdgeFirst :
    HasTotalDegree (wideEdgeFirst n (x 0) (x 1) (x 2) (x 3)) (2 * n) := by
  have := hasTotalDegree_aeval ((hasDegree_powerSumDiffSum
    ((HasDegree.var (σ := Fin 4) 0).add (HasDegree.var 1))
    ((HasDegree.var 2).add (HasDegree.var 3))
    (((HasDegree.var 0).mul (HasDegree.var 1)).congr rfl) (n + 1)).congr
      (e := 2 * n) (by push_cast; ring)) h
  simpa [wideEdgeFirst, map_powerSumDiffSum] using this

lemma hasTotalDegree_wideEdgeSecond :
    HasTotalDegree (wideEdgeSecond n (x 0) (x 1) (x 2) (x 3)) (2 * n - 2) := by
  have := hasTotalDegree_aeval ((hasDegree_powerSumDiffProd
    ((HasDegree.var (σ := Fin 4) 2).add (HasDegree.var 3))
    (((HasDegree.var 0).mul (HasDegree.var 1)).congr rfl)
    (((HasDegree.var 2).mul (HasDegree.var 3)).congr rfl) (n + 1)).congr
      (e := 2 * n - 2) (by push_cast; ring)) h
  simpa [wideEdgeSecond, map_powerSumDiffProd] using this

lemma hasTotalDegree_crossCoeff :
    HasTotalDegree (crossCoeff (x 0) (x 1) (x 2) (x 3) (n + 1)) (2 * n - 2) := by
  have := hasTotalDegree_aeval ((hasDegree_crossCoeff (HasDegree.var (σ := Fin 4) 0)
    (HasDegree.var 1) (HasDegree.var 2) (HasDegree.var 3) (n + 1)).congr
      (e := 2 * n - 2) (by push_cast; ring)) h
  simpa [map_crossCoeff] using this

end CornerDegree

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ)

lemma hasTotalDegree_of_mem_edgePoints {x : DiagramEdge D} {p : μ.Ring}
    (hp : p ∈ μ.edgePoints x) : HasTotalDegree p 2 := by
  have hend : ∀ z, ∀ q ∈ μ.endPoint z, HasTotalDegree q 2 := by
    rintro (y | i) q hq
    · simp [endPoint] at hq
    · simp only [endPoint, Sum.elim_inr, List.mem_singleton] at hq
      exact hq ▸ hasTotalDegree_C_X i
  simp only [edgePoints, List.mem_append, List.mem_ofFn] at hp
  rcases hp with (hp | ⟨k, rfl⟩) | hp
  · exact hend _ _ hp
  · exact hasTotalDegree_X _
  · exact hend _ _ hp

lemma hasTotalDegree_slotVariable (y : Fin D.numCrossings × Fin 4) :
    HasTotalDegree (μ.slotVariable y) 2 := by
  unfold slotVariable
  split
  · exact μ.hasTotalDegree_of_mem_edgePoints (List.head_mem _)
  · exact μ.hasTotalDegree_of_mem_edgePoints (List.getLast_mem _)

lemma hasTotalDegree_cornerVariable (c : Fin D.numCrossings) (k : Fin 4) :
    HasTotalDegree (μ.cornerVariable c k) 2 :=
  μ.hasTotalDegree_slotVariable _

lemma hasTotalDegree_of_mem_arcs {q : μ.Ring × μ.Ring} (hq : q ∈ μ.arcs) :
    HasTotalDegree q.1 2 ∧ HasTotalDegree q.2 2 := by
  simp only [arcs, List.mem_append, List.mem_flatMap] at hq
  rcases hq with ⟨x, -, hx⟩ | ⟨f, -, hf⟩
  · obtain ⟨h₁, h₂⟩ := List.of_mem_zip hx
    exact ⟨μ.hasTotalDegree_of_mem_edgePoints (List.mem_of_mem_tail h₁),
      μ.hasTotalDegree_of_mem_edgePoints h₂⟩
  · obtain ⟨h₁, h₂⟩ := List.of_mem_zip hf
    simp only [circlePoints, List.mem_rotate, List.mem_ofFn] at h₁ h₂
    obtain ⟨i, hi⟩ := h₁
    obtain ⟨j, hj⟩ := h₂
    exact ⟨hi ▸ hasTotalDegree_X _, hj ▸ hasTotalDegree_X _⟩

lemma hasTotalDegree_rows (s : Finset (Fin D.numCrossings)) (r : Fin μ.numRows) :
    HasTotalDegree (μ.first n s r) (n + 1 - μ.rowDegree n s r) ∧
      HasTotalDegree (μ.second s r) (n + 1 + μ.rowDegree n s r) := by
  induction r using Fin.addCases with
  | right r =>
    simp only [first, second, rowDegree, Fin.append_right]
    obtain ⟨h₁, h₂⟩ := μ.hasTotalDegree_of_mem_arcs (List.get_mem μ.arcs r)
    refine ⟨(HasTotalDegree.sum _ fun k hk => ((h₁.pow k).mul (h₂.pow (n - k))).congr ?_),
      (h₁.sub h₂).congr (by ring)⟩
    have := Finset.mem_range.1 hk
    omega
  | left r =>
    simp only [first, second, rowDegree, Fin.append_left]
    set c := (finProdFinEquiv.symm r).1
    set u := (finProdFinEquiv.symm r).2
    have H := μ.hasTotalDegree_cornerVariable c
    by_cases hc : c ∈ s
    · obtain hu | hu : u = 0 ∨ u = 1 := by omega
      all_goals simp [hc, hu]
      · exact ⟨(hasTotalDegree_wideEdgeFirst H n).congr (by ring),
          (((H 0).add (H 1)).sub (H 2) |>.sub (H 3)).congr (by ring)⟩
      · exact ⟨(hasTotalDegree_wideEdgeSecond H n).congr (by ring),
          (((H 0).mul (H 1)).sub ((H 2).mul (H 3))).congr (by ring)⟩
    · obtain hu | hu : u = 0 ∨ u = 1 := by omega
      all_goals simp [hc, hu]
      · exact ⟨(hasTotalDegree_arcPolynomial H n 0 3).congr (by ring),
          ((H 0).sub (H 3)).congr (by ring)⟩
      · exact ⟨(hasTotalDegree_arcPolynomial H n 1 2).congr (by ring),
          ((H 1).sub (H 2)).congr (by ring)⟩

/-! ### The potential -/

/-- Consecutive differences of powers along a list telescope. -/
lemma sum_zip_tail_pow {R : Type*} [CommRing R] (N : ℕ) : ∀ (l : List R) (hl : l ≠ []),
    ((l.tail.zip l).map fun q => q.1 ^ N - q.2 ^ N).sum = l.getLast hl ^ N - l.head hl ^ N
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: l, _ => by
    have ih := sum_zip_tail_pow N (b :: l) (List.cons_ne_nil _ _)
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
      List.head_cons] at ih ⊢
    rw [List.getLast_cons (List.cons_ne_nil b l), ih]
    ring

lemma sum_zip_rotate_pow {R : Type*} [CommRing R] (N : ℕ) (l : List R) :
    (((l.rotate 1).zip l).map fun q => q.1 ^ N - q.2 ^ N).sum = 0 := by
  have h : ∀ (a c : List R), a.length = c.length →
      ((a.zip c).map fun q => q.1 ^ N - q.2 ^ N).sum =
        (a.map (· ^ N)).sum - (c.map (· ^ N)).sum := by
    intro a
    induction a with
    | nil => intro c hc; simp [List.length_eq_zero_iff.1 hc.symm]
    | cons x a ih =>
      rintro (_ | ⟨y, c⟩) hc
      · simp at hc
      · simp only [List.zip_cons_cons, List.map_cons, List.sum_cons,
          ih c (by simpa using hc)]
        ring
  rw [h _ _ (List.length_rotate l 1), ((List.rotate_perm l 1).map _).sum_eq, sub_self]

lemma mem_edgeList (x : DiagramEdge D) : x ∈ edgeList D := by
  simp only [edgeList, List.mem_filterMap]
  refine ⟨x.1, ?_, by rw [dif_pos x.2]⟩
  rcases x.1 with ⟨c, k⟩ | i <;> simp

lemma nodup_edgeList : (edgeList D).Nodup := by
  have hnd : (((List.finRange D.numCrossings).flatMap fun c =>
      (List.finRange 4).map fun k => Sum.inl (c, k)) ++
        (List.finRange b).map (Sum.inr : Fin b → (Fin D.numCrossings × Fin 4) ⊕ Fin b)).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, (List.nodup_finRange b).map Sum.inr_injective, ?_⟩
    · have : ((List.finRange D.numCrossings).flatMap fun c =>
          (List.finRange 4).map fun k => (c, k)).Nodup :=
        (List.nodup_finRange _).product (List.nodup_finRange _)
      simpa [List.map_flatMap, Function.comp_def] using
        this.map (Sum.inl_injective (β := Fin b))
    · intro y hy z hz
      simp only [List.mem_flatMap, List.mem_map] at hy hz
      obtain ⟨c, -, k, -, rfl⟩ := hy
      obtain ⟨i, -, rfl⟩ := hz
      exact Sum.inl_ne_inr
  refine hnd.filterMap fun y z e hy hz => ?_
  simp only [Option.mem_def] at hy hz
  split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hy
  split at hz <;> simp only [Option.some.injEq, reduceCtorEq] at hz
  exact congrArg Subtype.val (hy.trans hz.symm)

/-- The value at a place of a quantity that is read at the two ends of each edge: what leaves
counts `+` and what arrives `-`. -/
def placeTerm {R : Type*} [Neg R] (g h : DiagramEdge D → R)
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) : R :=
  if hx : isSource D x = true then g ⟨x, hx⟩
  else -h ⟨D.edge x, by rw [isSource_edge]; simpa using hx⟩

lemma sum_placeTerm {R : Type*} [AddCommGroup R] (g h : DiagramEdge D → R) :
    ∑ x, placeTerm g h x = ∑ x, (g x - h x) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => isSource D x = true),
    Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_bij' (fun x hx => ⟨x, (Finset.mem_filter.1 hx).2⟩) (fun x _ => x.1)
      (fun _ _ => Finset.mem_univ _) (fun x _ => by simp [x.2]) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun x hx => by simp [placeTerm, (Finset.mem_filter.1 hx).2])
  · refine Finset.sum_bij' (fun x hx => ⟨D.edge x, by
        rw [isSource_edge]; simpa using (Finset.mem_filter.1 hx).2⟩) (fun x _ => D.edge x.1)
      (fun _ _ => Finset.mem_univ _) (fun x _ => by simp [isSource_edge, x.2])
      (fun x _ => D.edge_edge x) (fun x _ => Subtype.ext (D.edge_edge x.1))
      (fun x hx => by simp [placeTerm, (Finset.mem_filter.1 hx).2])

lemma sum_first_mul_second (s : Finset (Fin D.numCrossings)) :
    ∑ r, μ.first n s r * μ.second s r = MvPolynomial.C (boundaryPotential n D.isInward) := by
  classical
  let g : DiagramEdge D → μ.Ring := fun x =>
    (μ.edgePoints x).head (μ.edgePoints_ne_nil x) ^ (n + 1)
  let h : DiagramEdge D → μ.Ring := fun x =>
    (μ.edgePoints x).getLast (μ.edgePoints_ne_nil x) ^ (n + 1)
  have hcross : ∀ c, μ.cornerVariable c 0 ^ (n + 1) + μ.cornerVariable c 1 ^ (n + 1) -
      μ.cornerVariable c 2 ^ (n + 1) - μ.cornerVariable c 3 ^ (n + 1) =
      ∑ k, placeTerm g h (Sum.inl (c, k)) := by
    intro c
    rw [Fin.sum_univ_four]
    simp only [placeTerm, cornerVariable, slotVariable, isSource, Sum.elim_inl, g, h]
    by_cases hp : D.isPositive c = true <;> simp [hp] <;> ring
  have hbdry : ∀ i, placeTerm g h (Sum.inr i) = -(MvPolynomial.C
      ((if D.isInward i then -1 else 1) * MvPolynomial.X i ^ (n + 1)) : μ.Ring) := by
    intro i
    by_cases hi : D.isInward i = true
    · simp [placeTerm, isSource, hi, g, edgePoints, endPoint]
    · simp [placeTerm, isSource, hi, h, edgePoints, endPoint, D.edge_edge]
  have hpairs : ∀ c, ∑ t, μ.first n s (Fin.castAdd _ (finProdFinEquiv (c, t))) *
      μ.second s (Fin.castAdd _ (finProdFinEquiv (c, t))) =
      ∑ k, placeTerm g h (Sum.inl (c, k)) := by
    intro c
    rw [← hcross, Fin.sum_univ_two]
    simp only [first, second, Fin.append_left, Equiv.symm_apply_apply]
    by_cases hc : c ∈ s
    · simpa [hc] using wideEdge_potential n (μ.cornerVariable c 0) (μ.cornerVariable c 1)
        (μ.cornerVariable c 2) (μ.cornerVariable c 3)
    · simpa [hc] using arcPolynomial_potential n (μ.cornerVariable c 0) (μ.cornerVariable c 1)
        (μ.cornerVariable c 2) (μ.cornerVariable c 3)
  have harcs : ∑ r : Fin μ.arcs.length, μ.first n s (Fin.natAdd _ r) * μ.second s (Fin.natAdd _ r) =
      ∑ x, (h x - g x) := by
    simp only [first, second, Fin.append_right, List.get_eq_getElem]
    refine (Fin.sum_univ_fun_getElem μ.arcs
      fun q => arcPolynomial n q.1 q.2 * (q.1 - q.2)).trans ?_
    simp only [mul_comm _ (_ - _), sub_mul_arcPolynomial, arcs, List.map_append,
      List.sum_append, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
      Function.comp_def]
    have he : (((List.finRange D.numFreeCircles).map fun f =>
        ((μ.circleArcs f).map fun q => q.1 ^ (n + 1) - q.2 ^ (n + 1)).sum).sum : μ.Ring) = 0 := by
      simp only [circleArcs, sum_zip_rotate_pow, List.map_const', List.sum_replicate, smul_zero]
    rw [he, add_zero, ← List.sum_toFinset _ nodup_edgeList]
    refine (Finset.sum_congr rfl fun x _ => sum_zip_tail_pow _ _ (μ.edgePoints_ne_nil x)).trans ?_
    refine Finset.sum_congr ?_ fun x _ => rfl
    exact Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (mem_edgeList x)
  have hall := sum_placeTerm g h
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hall
  rw [Fin.sum_univ_add, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun c _ => hpairs c, harcs, boundaryPotential, map_sum]
  rw [Finset.sum_congr rfl fun i _ => hbdry i, Finset.sum_neg_distrib] at hall
  have hswap : ∑ x, (h x - g x) = -∑ x, (g x - h x) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hswap, ← hall]
  ring

end Marking

end Canon.LinkHomology.KhovanovRozansky
