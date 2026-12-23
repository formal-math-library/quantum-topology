import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ChiRows
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedCube

/-!
# The four resolutions of an antiparallel bigon

A bigon whose strands run in opposite directions, between a right-handed crossing `0` and a
left-handed crossing `1`, in normal variables: `u`, `v` on the two sides and the four ends. The
outer strands are at the corners `x₁, x₄` of both crossings, or both at `x₂, x₃`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

/-- The polynomials in the marks on the two sides over those in the four ends. -/
abbrev Ring := MvPolynomial (Fin 2) (MvPolynomial (Fin 4) ℚ)

variable (ρ : Bool)

/-- The directions at the four ends; `ρ` says that the outer strands are at `x₂, x₃`. -/
def inward : Fin 4 → Bool := ![ρ, !ρ, ρ, !ρ]

/-- The four ends, as `a`, `d` at the first crossing and `b`, `c` at the second, `a` and `b`
leaving. -/
def ends : Fin 4 → Fin 4 := if ρ then ![1, 0, 3, 2] else ![0, 1, 2, 3]

/-- The variable of one of `a`, `d`, `b`, `c`. -/
def endVariable (i : Fin 4) : Ring := C (X (ends ρ i))

/-- The variable of one of the two sides. -/
def side (i : Fin 2) : Ring := X i

/-- The four corners of each crossing. -/
def corners (c : Fin 2) : Fin 4 → Ring :=
  if ρ then
    ![![side 0, endVariable ρ 0, endVariable ρ 1, side 1],
      ![side 1, endVariable ρ 2, endVariable ρ 3, side 0]] c
  else
    ![![endVariable ρ 0, side 0, side 1, endVariable ρ 1],
      ![endVariable ρ 2, side 1, side 0, endVariable ρ 3]] c

lemma hasTotalDegree_corners (c : Fin 2) (k : Fin 4) : HasTotalDegree (corners ρ c k) 2 := by
  have hC : ∀ i : Fin 4, HasTotalDegree (endVariable ρ i) 2 := fun i a b hab => by
    classical
    rw [endVariable, coeff_C] at hab
    split at hab
    · next ha => simpa [← ha] using HasDegree.var (σ := Fin 4) (ends ρ i) b hab
    · exact absurd (MvPolynomial.coeff_zero b) hab
  have hX : ∀ i : Fin 2, HasTotalDegree (side i) 2 := fun i => hasTotalDegree_X i
  cases ρ <;> fin_cases c <;> fin_cases k <;> simp [corners, hC, hX]

variable (n : ℕ) (s : Finset (Fin 2))

/-- The first column of the resolution with wide edges at the crossings in `s`. -/
def first : Fin (2 * 2 + 0) → Ring :=
  Fin.append
    (fun r =>
      let c := (finProdFinEquiv.symm r).1
      let x := corners ρ c
      (if c ∈ s then ![wideEdgeFirst n (x 0) (x 1) (x 2) (x 3),
          wideEdgeSecond n (x 0) (x 1) (x 2) (x 3)]
        else ![arcPolynomial n (x 0) (x 3), arcPolynomial n (x 1) (x 2)])
        (finProdFinEquiv.symm r).2)
    Fin.elim0

/-- The second column. -/
def second : Fin (2 * 2 + 0) → Ring :=
  Fin.append
    (fun r =>
      let c := (finProdFinEquiv.symm r).1
      let x := corners ρ c
      (if c ∈ s then ![x 0 + x 1 - x 2 - x 3, x 0 * x 1 - x 2 * x 3]
        else ![x 0 - x 3, x 1 - x 2]) (finProdFinEquiv.symm r).2)
    Fin.elim0

/-- The degree that a row adds. -/
def rowDegree : Fin (2 * 2 + 0) → ℤ :=
  Fin.append
    (fun r => if (finProdFinEquiv.symm r).1 ∈ s ∧ (finProdFinEquiv.symm r).2 = 1
      then 3 - (n : ℤ) else 1 - (n : ℤ))
    Fin.elim0

lemma first_row (c t : Fin 2) :
    first ρ n s (PairMap.row c t) =
      (if c ∈ s then ![wideEdgeFirst n (corners ρ c 0) (corners ρ c 1) (corners ρ c 2)
          (corners ρ c 3),
          wideEdgeSecond n (corners ρ c 0) (corners ρ c 1) (corners ρ c 2) (corners ρ c 3)]
        else ![arcPolynomial n (corners ρ c 0) (corners ρ c 3),
          arcPolynomial n (corners ρ c 1) (corners ρ c 2)]) t := by
  simp only [first, PairMap.row, Fin.append_left, Equiv.symm_apply_apply]

lemma second_row (c t : Fin 2) :
    second ρ s (PairMap.row c t) =
      (if c ∈ s then ![corners ρ c 0 + corners ρ c 1 - corners ρ c 2 - corners ρ c 3,
          corners ρ c 0 * corners ρ c 1 - corners ρ c 2 * corners ρ c 3]
        else ![corners ρ c 0 - corners ρ c 3, corners ρ c 1 - corners ρ c 2]) t := by
  simp only [second, PairMap.row, Fin.append_left, Equiv.symm_apply_apply]

lemma rowDegree_row (c t : Fin 2) :
    rowDegree n s (PairMap.row c t) = if c ∈ s ∧ t = 1 then 3 - (n : ℤ) else 1 - n := by
  simp only [rowDegree, PairMap.row, Fin.append_left, Equiv.symm_apply_apply]

lemma exists_row (r : Fin (2 * 2 + 0)) : ∃ c t, r = PairMap.row c t := by
  induction r using Fin.addCases with
  | left q => exact ⟨_, _, congrArg (Fin.castAdd 0) (finProdFinEquiv.apply_symm_apply q).symm⟩
  | right q => exact q.elim0

lemma hasTotalDegree_rows (r : Fin (2 * 2 + 0)) :
    HasTotalDegree (first ρ n s r) (n + 1 - rowDegree n s r) ∧
      HasTotalDegree (second ρ s r) (n + 1 + rowDegree n s r) := by
  obtain ⟨c, t, rfl⟩ := exists_row r
  have H : ∀ i, HasTotalDegree (corners ρ c i) 2 := hasTotalDegree_corners ρ c
  rw [first_row, second_row, rowDegree_row]
  by_cases hs : c ∈ s <;> simp only [hs, true_and, if_true, if_false, false_and] <;>
    fin_cases t <;> simp
  · exact ⟨(hasTotalDegree_wideEdgeFirst H n).congr (by ring),
      ((((H 0).add (H 1)).sub (H 2)).sub (H 3)).congr (by ring)⟩
  · exact ⟨(hasTotalDegree_wideEdgeSecond H n).congr (by ring),
      (((H 0).mul (H 1)).sub ((H 2).mul (H 3))).congr (by ring)⟩
  · exact ⟨(hasTotalDegree_arcPolynomial H n 0 3).congr (by ring),
      ((H 0).sub (H 3)).congr (by ring)⟩
  · exact ⟨(hasTotalDegree_arcPolynomial H n 1 2).congr (by ring),
      ((H 1).sub (H 2)).congr (by ring)⟩

lemma sum_first_mul_second :
    ∑ r, first ρ n s r * second ρ s r = C (boundaryPotential n (inward ρ)) := by
  have hsum : ∀ c : Fin 2, ∑ t, first ρ n s (PairMap.row c t) * second ρ s (PairMap.row c t) =
      corners ρ c 0 ^ (n + 1) + corners ρ c 1 ^ (n + 1) - corners ρ c 2 ^ (n + 1) -
        corners ρ c 3 ^ (n + 1) := fun c => by
    rw [Fin.sum_univ_two]
    simp only [first_row, second_row]
    split <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exacts [wideEdge_potential n _ _ _ _, arcPolynomial_potential n _ _ _ _]
  have hrows : ∑ r, first ρ n s r * second ρ s r =
      ∑ c, ∑ t, first ρ n s (PairMap.row c t) * second ρ s (PairMap.row c t) := by
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_bijective (fun p : Fin 2 × Fin 2 =>
      (PairMap.row p.1 p.2 : Fin (2 * 2 + 0))) ?_ _ _ fun p => rfl).symm
    exact ⟨fun p q h => Prod.ext (PairMap.row_inj.1 h).1 (PairMap.row_inj.1 h).2,
      fun r => by obtain ⟨c, t, rfl⟩ := exists_row r; exact ⟨(c, t), rfl⟩⟩
  rw [hrows, Fin.sum_univ_two, hsum, hsum]
  cases ρ <;>
    simp [corners, boundaryPotential, inward, endVariable, ends, side, Fin.sum_univ_four,
      map_pow] <;>
    ring

/-- The degree of the resolution: minus its wide edges, `{n}` or `{n - 1}` at the right-handed
crossing and `{-n}` or `{1 - n}` at the left-handed one. -/
def offset : ℤ :=
  -(s.card : ℤ) + ((if (0 : Fin 2) ∈ s then (n : ℤ) else n - 1) +
    if (1 : Fin 2) ∈ s then -(n : ℤ) else 1 - n)

/-- The factorization of a resolution. -/
def state : MatrixFactorization n (boundaryPotential n (inward ρ)) :=
  koszulFactorization (first ρ n s) (second ρ s) (rowDegree n s) (offset n s)
    (sum_first_mul_second ρ n s) (fun r => (hasTotalDegree_rows ρ n s r).1)
    fun r => (hasTotalDegree_rows ρ n s r).2

/-- The map at the crossing `c` into the resolution `s`. -/
def edge (c : Fin 2) :
    (Finset (Fin (2 * 2 + 0)) → Ring) →ₗ[Ring] (Finset (Fin (2 * 2 + 0)) → Ring) :=
  PairMap.map c <|
    if c ∈ s then chiZero n (corners ρ c 0) (corners ρ c 1) (corners ρ c 2) (corners ρ c 3)
    else chiOne n (corners ρ c 0) (corners ρ c 1) (corners ρ c 2) (corners ρ c 3)

/-- The maps at a crossing commute with the differentials, in both directions. -/
lemma edge_koszulDifferential (c : Fin 2) (f : Finset (Fin (2 * 2 + 0)) → Ring) :
    koszulDifferential (first ρ n s) (second ρ s) (edge ρ n s c f) =
      edge ρ n s c
        (koszulDifferential (first ρ n (symmDiff s {c})) (second ρ (symmDiff s {c})) f) := by
  have hc : c ∈ symmDiff s {c} ↔ c ∉ s := by simp [Finset.mem_symmDiff]
  have hne : ∀ d : Fin 2, d ≠ c → (d ∈ symmDiff s {c} ↔ d ∈ s) := fun d hd => by
    simp [Finset.mem_symmDiff, hd]
  refine PairMap.koszulDifferential_map_chi n c (corners ρ c) (P := c ∈ s) (fun t => ?_)
    (fun t => ?_) (fun t => first_row ρ n s c t) (fun t => second_row ρ s c t) (fun i hi => ?_) f
  · rw [first_row]
    by_cases h : c ∈ s <;> simp [hc, h]
  · rw [second_row]
    by_cases h : c ∈ s <;> simp [hc, h]
  · obtain ⟨d, t, rfl⟩ := exists_row i
    have hd : d ≠ c := fun e => hi t (by rw [e])
    simp only [first_row, second_row, hne d hd, and_self]

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
