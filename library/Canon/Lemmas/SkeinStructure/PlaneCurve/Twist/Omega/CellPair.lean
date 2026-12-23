/-
The pair of an operator and a covector on a finite set of cells.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair

/-!
# Pairs on finite sets of cells

A cell has a bar and a content.  On the space of a finite set of cells the operator takes a cell
to the one of content one less in its bar, or to zero, and the covector is one at content zero.
A subspace is graded when it holds the parts of each content of its vectors.  The bars of two
families of lengths `A`, `b` have the contents `-b k, …, A k - 1`.

## Main definitions

* `SkeinStructure.PlaneCurve.shiftOp`, `SkeinStructure.PlaneCurve.markDual`.
* `SkeinStructure.PlaneCurve.contentProj`, `SkeinStructure.PlaneCurve.gradedCuts`.
* `SkeinStructure.PlaneCurve.topCells`, `SkeinStructure.PlaneCurve.bottomCells`.
* `SkeinStructure.PlaneCurve.restrictCells`, `SkeinStructure.PlaneCurve.extendCells`.
* `SkeinStructure.PlaneCurve.barCells`, `SkeinStructure.PlaneCurve.barsOmega`.
-/

open Set Module

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {β : Type} [DecidableEq β] (K : Finset (β × ℤ))

/-- The operator: a cell goes to the next lower one of its bar. -/
def shiftOp : End ℂ (K → ℂ) :=
  LinearMap.pi fun q =>
    if h : (q.1.1, q.1.2 + 1) ∈ K then LinearMap.proj (⟨_, h⟩ : K) else 0

/-- The covector: the sum of the coordinates of content zero. -/
def markDual : Dual ℂ (K → ℂ) :=
  ∑ q : K, if q.1.2 = 0 then LinearMap.proj q else 0

/-- The part of content `c`. -/
def contentProj (c : ℤ) : End ℂ (K → ℂ) :=
  LinearMap.pi fun q => if q.1.2 = c then LinearMap.proj q else 0

/-- The stable graded subspaces killed by the covector. -/
def gradedCuts : Set (Submodule ℂ (K → ℂ)) :=
  {U | U ≤ U.comap (shiftOp K) ∧ U ≤ LinearMap.ker (markDual K) ∧
    ∀ c, U ≤ U.comap (contentProj K c)}

/-- The upper ends of the bars. -/
def topCells : Finset (β × ℤ) :=
  K.filter fun q => (q.1, q.2 + 1) ∉ K

/-- The lower ends of the bars. -/
def bottomCells : Finset (β × ℤ) :=
  K.filter fun q => (q.1, q.2 - 1) ∉ K

/-- The lower ends killed by the covector. -/
def freeBottoms : Finset (β × ℤ) :=
  (bottomCells K).filter fun q => q.2 ≠ 0

/-- The bars with `A k` cells of content at least zero and `b k` cells below. -/
def barCells {d : ℕ} (A b : Fin d → ℕ) : Finset (Fin d × ℤ) :=
  Finset.univ.biUnion fun k => ({k} : Finset (Fin d)) ×ˢ Finset.Ico (-(b k : ℤ)) (A k : ℤ)

/-- The symmetric function of the bars. -/
def barsOmega {d : ℕ} (A b : Fin d → ℕ) : MvPolynomial ℕ ℤ :=
  omega (shiftOp (barCells A b)) (markDual (barCells A b))

variable {K} {K' : Finset (β × ℤ)} (hK : K' ⊆ K)

/-- The coordinates of a smaller set of cells. -/
def restrictCells : (K → ℂ) →ₗ[ℂ] K' → ℂ :=
  LinearMap.funLeft ℂ ℂ fun q => ⟨q.1, hK q.2⟩

/-- Extension by zero from a smaller set of cells. -/
def extendCells : (K' → ℂ) →ₗ[ℂ] K → ℂ :=
  LinearMap.pi fun q => if h : q.1 ∈ K' then LinearMap.proj (⟨q.1, h⟩ : K') else 0

variable (K)

/-- The shift operator on a vector. -/
theorem shiftOp_apply (v : K → ℂ) (q : K) :
    shiftOp K v q = if h : (q.1.1, q.1.2 + 1) ∈ K then v ⟨_, h⟩ else 0 := by
  rw [shiftOp, LinearMap.pi_apply]
  split_ifs <;> rfl

omit [DecidableEq β] in
/-- The covector of the marked cells on a vector. -/
theorem markDual_apply (v : K → ℂ) : markDual K v = ∑ q : K, if q.1.2 = 0 then v q else 0 := by
  rw [markDual, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun q _ => by split_ifs <;> rfl

omit [DecidableEq β] in
/-- The projection to one content on a vector. -/
theorem contentProj_apply (c : ℤ) (v : K → ℂ) (q : K) :
    contentProj K c v q = if q.1.2 = c then v q else 0 := by
  rw [contentProj, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Membership of the cells of the bars. -/
theorem mem_barCells {d : ℕ} {A b : Fin d → ℕ} {q : Fin d × ℤ} :
    q ∈ barCells A b ↔ -(b q.1 : ℤ) ≤ q.2 ∧ q.2 < A q.1 := by
  obtain ⟨k, c⟩ := q
  simp [barCells]

/-- The operator lowers the content by one. -/
theorem contentProj_shiftOp (c : ℤ) (v : K → ℂ) :
    contentProj K c (shiftOp K v) = shiftOp K (contentProj K (c + 1) v) := by
  funext q
  simp only [contentProj_apply, shiftOp_apply]
  by_cases h : (q.1.1, q.1.2 + 1) ∈ K <;> by_cases hc : q.1.2 = c <;> simp [h, hc]

/-- The operator is nilpotent. -/
theorem isNilpotent_shiftOp : IsNilpotent (shiftOp K) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p ∈ K, ∀ q ∈ K, q.2 - p.2 < (N : ℤ) := by
    refine ⟨((K ×ˢ K).sup fun r => (r.2.2 - r.1.2).toNat) + 1, fun p hp q hq => ?_⟩
    have h := Finset.le_sup (f := fun r : (β × ℤ) × β × ℤ => (r.2.2 - r.1.2).toNat)
      (Finset.mk_mem_product hp hq)
    simp only at h
    omega
  have key : ∀ (j : ℕ) (v : K → ℂ) (q : K),
      (∀ h : (q.1.1, q.1.2 + j) ∈ K, v ⟨_, h⟩ = 0) → (shiftOp K ^ j) v q = 0 := by
    intro j
    induction j with
    | zero => intro v q h; simpa using h (by simp)
    | succ j ih =>
      intro v q h
      rw [pow_succ, End.mul_apply]
      refine ih _ q fun hj => ?_
      rw [shiftOp_apply]
      split_ifs with h'
      · have e : q.1.2 + ((j + 1 : ℕ) : ℤ) = q.1.2 + j + 1 := by push_cast; ring
        have hmem : (q.1.1, q.1.2 + ((j + 1 : ℕ) : ℤ)) ∈ K := by rw [e]; exact h'
        refine Eq.trans (congrArg v ?_) (h hmem)
        exact Subtype.ext (Prod.ext rfl e.symm)
      · rfl
  refine ⟨N, LinearMap.ext fun v => funext fun q => ?_⟩
  refine key N v q fun h => ?_
  have := hN _ q.2 _ h
  simp only at this
  omega

/-- The operator on a basis vector. -/
theorem shiftOp_single (q : K) :
    shiftOp K (Pi.single q 1) =
      if h : (q.1.1, q.1.2 - 1) ∈ K then Pi.single ⟨_, h⟩ 1 else 0 := by
  funext r
  rw [shiftOp_apply]
  obtain ⟨⟨i, c⟩, hq⟩ := q
  obtain ⟨⟨j, e⟩, hr⟩ := r
  by_cases h : (j = i ∧ e = c - 1)
  · obtain ⟨rfl, rfl⟩ := h
    simp [hr, hq]
  · have h' : ¬(j = i ∧ e + 1 = c) := fun h' => h ⟨h'.1, by omega⟩
    split_ifs <;> simp [Prod.ext_iff, h, h']

/-- The covector on a basis vector. -/
theorem markDual_single (q : K) :
    markDual K (Pi.single q 1) = if q.1.2 = 0 then 1 else 0 := by
  rw [markDual_apply, Finset.sum_eq_single q]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

end SkeinStructure.PlaneCurve

end
