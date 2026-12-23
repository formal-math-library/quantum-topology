import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Arcs
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowSymmetries

/-!
# The loop of an antiparallel bigon as generators

In the resolution of two pairs of arcs the sum of the two odd generators at the loop rows, times a
power of `v`, carries the arcs at the crossings, moved by `⟨1⟩`, into the resolution. Its images
under `χ₀` generate the other resolutions. The sets of rows are written as pairs of sets of rows
at the two crossings.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

variable (ρ : Bool) (n : ℕ)

/-- The row of a crossing that belongs to the loop. -/
def loopSlot : Fin 2 := if ρ then 0 else 1

/-- The row of a crossing that belongs to the outer strand. -/
def outerSlot : Fin 2 := if ρ then 1 else 0

/-- The set of rows with the given parts at the two crossings. -/
def rowSet (L R : Finset (Fin 2)) : Finset (Fin (2 * 2 + 0)) :=
  L.image (PairMap.row 0) ∪ R.image (PairMap.row 1)

/-- A set of two rows from its bits. -/
def pairSet (x y : Prop) [Decidable x] [Decidable y] : Finset (Fin 2) :=
  if x then (if y then Finset.univ else {0}) else if y then {1} else ∅

lemma localSet_rowSet : ∀ L R, PairMap.localSet (0 : Fin 2) (rowSet L R) = L ∧
    PairMap.localSet (1 : Fin 2) (rowSet L R) = R := by
  decide +kernel

lemma replaceSet_rowSet : ∀ L R T, PairMap.replaceSet (0 : Fin 2) (rowSet L R) T = rowSet T R ∧
    PairMap.replaceSet (1 : Fin 2) (rowSet L R) T = rowSet L T := by
  decide +kernel

lemma symmDiff_rowSet : ∀ L R t,
    symmDiff (rowSet L R) {PairMap.row 0 t} = rowSet (symmDiff L {t}) R ∧
      symmDiff (rowSet L R) {PairMap.row 1 t} = rowSet L (symmDiff R {t}) := by
  decide +kernel

lemma mem_rowSet : ∀ L R t, (PairMap.row (0 : Fin 2) t ∈ rowSet L R ↔ t ∈ L) ∧
    (PairMap.row (1 : Fin 2) t ∈ rowSet L R ↔ t ∈ R) := by
  decide +kernel

lemma card_filter_rowSet : ∀ L R t,
    ((rowSet L R).filter (PairMap.row (0 : Fin 2) t < ·)).card =
        (L.filter (t < ·)).card + R.card ∧
      ((rowSet L R).filter (PairMap.row (1 : Fin 2) t < ·)).card = (R.filter (t < ·)).card := by
  decide +kernel

lemma card_two : ∀ L : Finset (Fin 2),
    L.card = (if 0 ∈ L then 1 else 0) + if 1 ∈ L then 1 else 0 := by
  decide +kernel

lemma exists_rowSet : ∀ S, ∃ L R, rowSet L R = S := by
  decide +kernel

/-- The polynomials in the ends inside those in both kinds of variables. -/
def inEnds : EndRing →ₐ[MvPolynomial (Fin 4) ℚ] Ring := rename PEmpty.elim

lemma inEnds_endPoint (i : Fin 4) : inEnds (endPoint ρ i) = endVariable ρ i := by
  simp [inEnds, endPoint, endVariable]

/-- A vector of the arcs at the crossings, at the sets without loop rows. -/
def spread : (Finset (Fin 2) → EndRing) →ₗ[MvPolynomial (Fin 4) ℚ]
    (Finset (Fin (2 * 2 + 0)) → Ring) :=
  LinearMap.pi fun S =>
    if loopSlot ρ ∈ PairMap.localSet (0 : Fin 2) S ∨ loopSlot ρ ∈ PairMap.localSet (1 : Fin 2) S
    then 0
    else inEnds.toLinearMap ∘ₗ LinearMap.proj
      (pairSet (outerSlot ρ ∈ PairMap.localSet (0 : Fin 2) S)
        (outerSlot ρ ∈ PairMap.localSet (1 : Fin 2) S))

lemma spread_rowSet (v : Finset (Fin 2) → EndRing) (L R : Finset (Fin 2)) :
    spread ρ v (rowSet L R) = if loopSlot ρ ∈ L ∨ loopSlot ρ ∈ R then 0
      else inEnds (v (pairSet (outerSlot ρ ∈ L) (outerSlot ρ ∈ R))) := by
  simp only [spread, LinearMap.pi_apply, localSet_rowSet]
  split <;> rfl

/-- The loop: the sum of the odd generators at the two loop rows. -/
def withLoop : (Finset (Fin 2) → EndRing) →ₗ[MvPolynomial (Fin 4) ℚ]
    (Finset (Fin (2 * 2 + 0)) → Ring) :=
  (rowGenerator (1 : Ring) 0 (PairMap.row 0 (loopSlot ρ)) +
      rowGenerator (1 : Ring) 0 (PairMap.row 1 (loopSlot ρ))).restrictScalars
    (MvPolynomial (Fin 4) ℚ) ∘ₗ spread ρ

lemma withLoop_rowSet (v : Finset (Fin 2) → EndRing) (L R : Finset (Fin 2)) :
    withLoop ρ v (rowSet L R) =
      (if loopSlot ρ ∈ L then
        (-1) ^ ((L.filter (loopSlot ρ < ·)).card + R.card) *
          spread ρ v (rowSet (symmDiff L {loopSlot ρ}) R) else 0) +
      (if loopSlot ρ ∈ R then
        (-1) ^ (R.filter (loopSlot ρ < ·)).card *
          spread ρ v (rowSet L (symmDiff R {loopSlot ρ})) else 0) := by
  have h : withLoop ρ v (rowSet L R) =
      rowGenerator (1 : Ring) 0 (PairMap.row 0 (loopSlot ρ)) (spread ρ v) (rowSet L R) +
        rowGenerator (1 : Ring) 0 (PairMap.row 1 (loopSlot ρ)) (spread ρ v) (rowSet L R) := rfl
  rw [h]
  simp only [rowGenerator, koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, koszulSign,
    (card_filter_rowSet L R _).1, (card_filter_rowSet L R _).2, mem_rowSet,
    (symmDiff_rowSet L R _).1, (symmDiff_rowSet L R _).2, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]

/-- A value of a Koszul differential with four rows, by the rows at the two crossings. -/
lemma koszulDifferential_rowSet (a b : Fin (2 * 2 + 0) → Ring)
    (f : Finset (Fin (2 * 2 + 0)) → Ring) (L R : Finset (Fin 2)) :
    koszulDifferential a b f (rowSet L R) = ∑ t : Fin 2,
      ((-1) ^ ((L.filter (t < ·)).card + R.card) *
          (if t ∈ L then a (PairMap.row 0 t) else b (PairMap.row 0 t)) *
          f (rowSet (symmDiff L {t}) R) +
        (-1) ^ (R.filter (t < ·)).card *
          (if t ∈ R then a (PairMap.row 1 t) else b (PairMap.row 1 t)) *
          f (rowSet L (symmDiff R {t}))) := by
  have hb : Function.Bijective (fun p : Fin 2 × Fin 2 =>
      (PairMap.row p.1 p.2 : Fin (2 * 2 + 0))) := by
    decide +kernel
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply, ← hb.sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, koszulSign,
    (card_filter_rowSet L R t).1, (card_filter_rowSet L R t).2, mem_rowSet,
    (symmDiff_rowSet L R t).1, (symmDiff_rowSet L R t).2]

/-- The differential of the arcs at the crossings, on vectors of that type. -/
def arcDifferential : (Finset (Fin 2) → EndRing) →ₗ[MvPolynomial (Fin 4) ℚ]
    (Finset (Fin 2) → EndRing) :=
  (arcs ρ n false).differential

/-- The loop anticommutes with the differentials. -/
lemma koszulDifferential_withLoop (v : Finset (Fin 2) → EndRing) :
    koszulDifferential (first ρ n ∅) (second ρ ∅) (withLoop ρ v) =
      -withLoop ρ (arcDifferential ρ n v) := by
  funext S
  obtain ⟨L, R, rfl⟩ := exists_rowSet S
  obtain ⟨d1, d2, d3, d4⟩ := koszulDifferential_two
    (fun r : Fin 2 => arcPolynomial n (endPoint ρ (heads r)) (endPoint ρ (tails false r)))
    (fun r => endPoint ρ (heads r) - endPoint ρ (tails false r)) v
  have hd : arcDifferential ρ n v = koszulDifferential
    (fun r : Fin 2 => arcPolynomial n (endPoint ρ (heads r)) (endPoint ρ (tails false r)))
    (fun r => endPoint ρ (heads r) - endPoint ρ (tails false r)) v := rfl
  have hsym : arcPolynomial n (side 1) (side 0) = arcPolynomial n (side 0) (side 1) :=
    arcPolynomial_comm n _ _
  rw [hd, Pi.neg_apply, koszulDifferential_rowSet]
  simp only [Fin.sum_univ_two, withLoop_rowSet, spread_rowSet, first_row, second_row,
    card_two, Finset.notMem_empty, if_false]
  cases ρ <;> fin_cases L <;> fin_cases R <;>
    simp (decide := true) [pairSet, corners, d1, d2, d3, d4, hsym] <;>
    (try simp [inEnds_endPoint, map_arcPolynomial, heads, tails]) <;>
    ring

/-- Tuples of vectors of the arcs at the crossings into the resolution of arcs: the loop times
the powers of `v`. -/
def powerLoop (d : ℕ) : (Fin d → Finset (Fin 2) → EndRing) →ₗ[MvPolynomial (Fin 4) ℚ]
    (Finset (Fin (2 * 2 + 0)) → Ring) :=
  ∑ j : Fin d, (LinearMap.lsmul Ring (Finset (Fin (2 * 2 + 0)) → Ring)
    (side 1 ^ (j : ℕ))).restrictScalars (MvPolynomial (Fin 4) ℚ) ∘ₗ withLoop ρ ∘ₗ LinearMap.proj j

lemma powerLoop_apply {d : ℕ} (u : Fin d → Finset (Fin 2) → EndRing) :
    powerLoop ρ d u = ∑ j : Fin d, side 1 ^ (j : ℕ) • withLoop ρ (u j) := by
  simp [powerLoop, LinearMap.sum_apply]

lemma koszulDifferential_powerLoop {d : ℕ} (u : Fin d → Finset (Fin 2) → EndRing) :
    koszulDifferential (first ρ n ∅) (second ρ ∅) (powerLoop ρ d u) =
      powerLoop ρ d fun j => -arcDifferential ρ n (u j) := by
  rw [powerLoop_apply, powerLoop_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, koszulDifferential_withLoop, map_neg]

/-- The value of the map at the first crossing. -/
lemma edge_zero_rowSet (s : Finset (Fin 2)) (f : Finset (Fin (2 * 2 + 0)) → Ring)
    (L R : Finset (Fin 2)) :
    edge ρ n s 0 f (rowSet L R) = localMap (if (0 : Fin 2) ∈ s then
        chiZero n (corners ρ 0 0) (corners ρ 0 1) (corners ρ 0 2) (corners ρ 0 3)
      else chiOne n (corners ρ 0 0) (corners ρ 0 1) (corners ρ 0 2) (corners ρ 0 3))
      (fun T => f (rowSet T R)) L := by
  simp only [edge, PairMap.map_apply, (localSet_rowSet L R).1, (replaceSet_rowSet L R _).1,
    localMap]

/-- The value of the map at the second crossing. -/
lemma edge_one_rowSet (s : Finset (Fin 2)) (f : Finset (Fin (2 * 2 + 0)) → Ring)
    (L R : Finset (Fin 2)) :
    edge ρ n s 1 f (rowSet L R) = localMap (if (1 : Fin 2) ∈ s then
        chiZero n (corners ρ 1 0) (corners ρ 1 1) (corners ρ 1 2) (corners ρ 1 3)
      else chiOne n (corners ρ 1 0) (corners ρ 1 1) (corners ρ 1 2) (corners ρ 1 3))
      (fun T => f (rowSet L T)) R := by
  simp only [edge, PairMap.map_apply, (localSet_rowSet L R).2, (replaceSet_rowSet L R _).2,
    localMap]

/-- The two maps at one crossing compose to multiplication by `x₁ - x₃`. -/
lemma edge_edge (s : Finset (Fin 2)) (c : Fin 2) (f : Finset (Fin (2 * 2 + 0)) → Ring) :
    edge ρ n s c (edge ρ n (symmDiff s {c}) c f) =
      (corners ρ c 0 - corners ρ c 2) • f := by
  funext S
  obtain ⟨L, R, rfl⟩ := exists_rowSet S
  have hc : c ∈ symmDiff s {c} ↔ c ∉ s := by simp [Finset.mem_symmDiff]
  have key : ∀ (g : Finset (Fin 2) → Ring) (A : Finset (Fin 2)),
      localMap (if c ∈ s then
          chiZero n (corners ρ c 0) (corners ρ c 1) (corners ρ c 2) (corners ρ c 3)
        else chiOne n (corners ρ c 0) (corners ρ c 1) (corners ρ c 2) (corners ρ c 3))
        (localMap (if c ∈ symmDiff s {c} then
            chiZero n (corners ρ c 0) (corners ρ c 1) (corners ρ c 2) (corners ρ c 3)
          else chiOne n (corners ρ c 0) (corners ρ c 1) (corners ρ c 2) (corners ρ c 3)) g) A =
        (corners ρ c 0 - corners ρ c 2) * g A := by
    intro g A
    have hA : A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = Finset.univ := by revert A; decide
    by_cases hs : c ∈ s <;> simp only [hc, hs, not_true, not_false_iff, if_true, if_false] <;>
      rcases hA with rfl | rfl | rfl | rfl <;>
      simp only [(localMap_eq _ _).1, (localMap_eq _ _).2.1, (localMap_eq _ _).2.2.1,
        (localMap_eq _ _).2.2.2, chiZero, chiOne] <;>
      simp <;> ring
  fin_cases c
  · simp only [Fin.zero_eta, edge_zero_rowSet, Pi.smul_apply, smul_eq_mul]
    exact key (fun T => f (rowSet T R)) L
  · simp only [Fin.mk_one, edge_one_rowSet, Pi.smul_apply, smul_eq_mul]
    exact key (fun T => f (rowSet L T)) R

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
