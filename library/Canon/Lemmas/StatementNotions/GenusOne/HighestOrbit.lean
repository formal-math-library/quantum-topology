/-
The orbit of the highest vector of a representation of a split reductive group.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.RootMoves
import Canon.Lemmas.StatementNotions.GenusOne.FibreDimension
import Canon.Lemmas.StatementNotions.GenusOne.FlagPoint
import Canon.Lemmas.StatementNotions.GenusOne.HighestLine
import Canon.Lemmas.StatementNotions.GenusOne.ParabolicCharacter
import Canon.Lemmas.StatementNotions.GenusOne.RootVector

/-!
# The orbit of the highest vector

Lemmas only.  The lower root vectors whose roots are not orthogonal to the highest weight move the
highest vector, and one coordinate for each of them determines the other coordinates of a vector in
the orbit of the lower unipotent group.

## Main results

* `HopfAlgebra.CellDatum.exists_x_mul_of_mem_rootSubgroup`: a root of lowest height splits off.
* `StatementNotions.GenusOne.exists_coeff_root_ne_zero`: lower root vectors move the highest vector.
* `StatementNotions.GenusOne.apply_eq_of_lowerPt`: the coordinates on the orbit.
* `StatementNotions.GenusOne.eq_zero_of_lowerPt`: the lower points that fix the highest vector.
-/

noncomputable section

open HopfAlgebra
open Multiplicative (ofAdd)
open scoped Matrix

universe u

/-- A lower root of lowest height splits off on the left. -/
theorem HopfAlgebra.CellDatum.exists_x_mul_of_mem_rootSubgroup {k : Type u} [Field k] [Infinite k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : CellDatum k H ι X Y) [D.P.IsReduced] {R : Type u} [CommRing R] [Algebra k R] {r : Y}
    {T : Set ι} {i : ι} (hi : D.P.root' i r < 0) (hT : ∀ j ∈ T, D.P.root' j r < 0)
    (hT' : ∀ l, D.P.root' l r < D.P.root' i r → l ∈ T) {g : Points k H R}
    (hg : g ∈ D.rootSubgroup (insert i T)) :
    ∃ q, ∃ m ∈ D.rootSubgroup T, g = D.x i q * m := by
  let U : Subgroup (Points k H R) := D.rootSubgroup T
  suffices h : ∀ q : R, ∀ m ∈ U, ∃ q', ∃ m' ∈ U, g * (D.x i q * m) = D.x i q' * m' by
    simpa [D.x_zero] using h 0 1 (one_mem _)
  have gen : ∀ j ∈ insert i T, ∀ p q : R, ∀ m ∈ U, ∃ q', ∃ m' ∈ U,
      D.x j p * (D.x i q * m) = D.x i q' * m' := by
    rintro j (rfl | hj) p q m hm
    · exact ⟨p + q, m, hm, by rw [D.x_add, mul_assoc]⟩
    · have hopp : j ≠ D.opp i := fun h => by
        have h1 := hT j hj
        rw [h, D.root'_opp_apply] at h1
        omega
      have h1 : D.x i (-q) * D.x j p * (D.x i (-q))⁻¹ * (D.x j p)⁻¹ ∈ U := by
        refine (Subgroup.closure_le _).2 ?_
          (D.exists_commutator D.exists_addMonoidHom_ne_zero hopp (-q) p)
        rintro _ ⟨l, a, b, e, ha, hb, hl, rfl⟩
        refine D.x_mem_rootSubgroup (hT' l ?_) _
        have h2 : D.P.root' l r = a * D.P.root' i r + b * D.P.root' j r := by
          simp [RootPairing.root', hl]
        have h3 := hT j hj
        have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
        have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
        nlinarith
      refine ⟨q, _, mul_mem h1 (mul_mem (D.x_mem_rootSubgroup hj p) hm), ?_⟩
      rw [← D.x_inv i q]
      group
  induction hg using Subgroup.closure_induction'' with
  | mem g h => obtain ⟨j, hj, p, rfl⟩ := h; exact gen j hj p
  | inv_mem g h => obtain ⟨j, hj, p, rfl⟩ := h; rw [D.x_inv]; exact gen j hj _
  | one => exact fun q m hm => ⟨q, m, hm, one_mul _⟩
  | mul g g' _ _ hg hg' =>
    intro q m hm
    obtain ⟨q', m', hm', h⟩ := hg' q m hm
    rw [mul_assoc, h]
    exact hg q' m' hm'

namespace StatementNotions.GenusOne

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum k H ι X Y) {N : ℕ} {c : Fin N → Fin N → H}

/-- The entries of a root point are polynomials. -/
private theorem repMatrix_x {R : Type u} [CommRing R] [Algebra k R] (i : ι) (q : R) (l m : Fin N) :
    repMatrix c (D.x i q) l m = Polynomial.aeval q (D.root i (c l m)) :=
  rfl

variable [CharZero k] [Algebra.FiniteType k H]
  (hc : FDComod.IsComatrix (k := k) c) {χ : Fin N → X}
  (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)

include hc hχ

/-- The weights of the entries of a root point. -/
theorem eq_add_of_coeff_root_ne_zero {i : ι} {l m : Fin N} {p : ℕ}
    (h : (D.root i (c l m)).coeff p ≠ 0) : χ l = χ m + p • D.P.root i := by
  obtain ⟨n, V, σ, -, -, hVc, hVχ, -⟩ := exists_weightRep_of_comatrix hc hχ
  obtain ⟨P, hP, hP', -⟩ := V.exists_mat_x i (σ l) (σ m)
  have h1 : P = D.root i (c l m) := by
    have h2 := hP (Polynomial k) Polynomial.X
    rw [Polynomial.aeval_X_left_apply, V.mat_apply, hVc] at h2
    exact h2.symm.trans (Polynomial.aeval_X_left_apply _)
  have h3 := hP' p (h1 ▸ h)
  rw [hVχ, hVχ, sub_eq_iff_eq_add', natCast_zsmul] at h3
  exact h3

/-- An entry of a root point is constant if no higher monomial has its weight. -/
theorem repMatrix_x_eq {R : Type u} [CommRing R] [Algebra k R] {i : ι} {l m : Fin N}
    (h : ∀ p ≠ 0, χ l ≠ χ m + p • D.P.root i) (q : R) :
    repMatrix c (D.x i q) l m = if l = m then 1 else 0 := by
  have h1 : D.root i (c l m) = Polynomial.C (if l = m then 1 else 0) := by
    ext p
    obtain rfl | hp := eq_or_ne p 0
    · rw [(D.isRootHom i).coeff_zero, hc.2, Polynomial.coeff_C_zero]
    · rw [Polynomial.coeff_C_of_ne_zero hp]
      exact not_not.1 fun h0 => h p hp (eq_add_of_coeff_root_ne_zero D hc hχ h0)
  rw [repMatrix_x, h1, Polynomial.aeval_C]
  split_ifs
  exacts [map_one _, map_zero _]

omit [CharZero k] [Algebra.FiniteType k H] hc hχ in
/-- The heights of the weights of the entries of a root point. -/
private theorem height_eq {r : Y} {i : ι} {x y : X} {p : ℕ} (h : x = y + p • D.P.root i) :
    D.P.toLinearMap x r = D.P.toLinearMap y r + p * D.P.root' i r := by
  rw [h, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]

/-- The matrix of a lower root point is triangular. -/
private theorem repMatrix_x_of_le {R : Type u} [CommRing R] [Algebra k R] {r : Y} {i : ι}
    (hi : D.P.root' i r < 0) {l m : Fin N}
    (h : D.P.toLinearMap (χ m) r ≤ D.P.toLinearMap (χ l) r) (q : R) :
    repMatrix c (D.x i q) l m = if l = m then 1 else 0 := by
  refine repMatrix_x_eq D hc hχ (fun p hp h' => ?_) q
  have h1 := height_eq D (r := r) h'
  have h2 : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  nlinarith

variable {r : Y} {i₀ : Fin N} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)

include hi₀

/-- The upper root points fix the highest vector. -/
private theorem repMatrix_x_upper {R : Type u} [CommRing R] [Algebra k R] {i : ι}
    (hi : 0 < D.P.root' i r) (q : R) (m : Fin N) :
    repMatrix c (D.x i q) m i₀ = if m = i₀ then 1 else 0 := by
  refine repMatrix_x_eq D hc hχ (fun p hp h' => ?_) q
  have h1 := height_eq D (r := r) h'
  have h2 : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have h3 : D.P.toLinearMap (χ m) r ≤ D.P.toLinearMap (χ i₀) r := by
    obtain rfl | hm := eq_or_ne m i₀
    exacts [le_rfl, (hi₀ m hm).le]
  nlinarith

/-- The lower root points that are orthogonal to the highest weight fix the highest vector. -/
private theorem repMatrix_x_orthogonal {R : Type u} [CommRing R] [Algebra k R] {i : ι}
    (hi : D.P.root' i r < 0) (hi' : D.P.coroot' i (χ i₀) = 0) (q : R) (m : Fin N) :
    repMatrix c (D.x i q) m i₀ = if m = i₀ then 1 else 0 := by
  have h := D.apply_mul_x_eq (d := c m i₀) hi' (fun {A} _ _ g => ?_) 1 q
  · rw [one_mul] at h
    exact h.trans (congrFun₂ (repMatrix_one hc) m i₀)
  · have hmul (p : Points k H A) : (g * p).toAlgHom (c m i₀) =
        ∑ l, repMatrix c g m l * repMatrix c p l i₀ := congrFun₂ (repMatrix_mul hc g p) m i₀
    refine ⟨fun t => ?_, fun q => ?_⟩
    · rw [hmul, repMatrix_tor hχ, ← Matrix.mul_apply, Matrix.mul_diagonal]
      rfl
    · have hopp : 0 < D.P.root' (D.opp i) r := by
        rw [D.root'_opp_apply]
        omega
      rw [hmul, Finset.sum_eq_single i₀ (fun l _ hl => by
        rw [repMatrix_x_upper D hc hχ hi₀ hopp, if_neg hl, mul_zero]) (by simp),
        repMatrix_x_upper D hc hχ hi₀ hopp, if_pos rfl, mul_one]
      rfl

omit hc hχ hi₀ [CharZero k] [Algebra.FiniteType k H] in
variable (χ r i₀) in
/-- A vector that agrees with the highest one down to the height of a root. -/
private def IsNear {R : Type u} [CommRing R] (i : ι) (u : Fin N → R) : Prop :=
  ∀ m, D.P.toLinearMap (χ i₀) r + D.P.root' i r < D.P.toLinearMap (χ m) r →
    u m = if m = i₀ then 1 else 0

omit hi₀ in
/-- The first entries of a root point below the highest vector. -/
private theorem repMatrix_x_of_eq_add {R : Type u} [CommRing R] [Algebra k R] [D.P.IsReduced]
    [DecidableEq ι] {i j : ι} {m : Fin N} (hm : χ m = χ i₀ + D.P.root i) (q : R) :
    repMatrix c (D.x j q) m i₀ = if j = i then (D.root i (c m i₀)).coeff 1 • q else 0 := by
  have hp {p : ℕ} (h : (D.root j (c m i₀)).coeff p ≠ 0) : p = 1 ∧ i = j :=
    D.eq_of_root_eq_nsmul (add_left_cancel
      (hm.symm.trans (eq_add_of_coeff_root_ne_zero D hc hχ h)))
  rw [repMatrix_x]
  split_ifs with hij
  · subst hij
    have h : D.root j (c m i₀) = Polynomial.monomial 1 ((D.root j (c m i₀)).coeff 1) := by
      ext p
      rw [Polynomial.coeff_monomial]
      split_ifs with h1
      exacts [h1 ▸ rfl, not_not.1 fun h0 => h1 (hp h0).1.symm]
    rw [h, Polynomial.aeval_monomial, pow_one, Polynomial.coeff_monomial, if_pos rfl,
      Algebra.smul_def]
  · have h : D.root j (c m i₀) = 0 := by
      ext p
      exact not_not.1 fun h0 => hij (hp h0).2.symm
    rw [h, map_zero]

/-- Lower root points move vectors near the highest one. -/
private theorem IsNear.mulVec {R : Type u} [CommRing R] [Algebra k R] [D.P.IsReduced]
    [DecidableEq ι] {i j : ι} (hj : D.P.root' j r < 0)
    (hij : D.P.coroot' j (χ i₀) = 0 ∨ D.P.root' j r ≤ D.P.root' i r) {u : Fin N → R}
    (hu : IsNear D χ r i₀ i u) (q : R) : IsNear D χ r i₀ i (repMatrix c (D.x j q) *ᵥ u) ∧
      ∀ m, χ m = χ i₀ + D.P.root i → (repMatrix c (D.x j q) *ᵥ u) m =
        u m + if j = i then (D.root i (c m i₀)).coeff 1 • q else 0 := by
  have hA {m : Fin N} (hm : D.P.toLinearMap (χ i₀) r + D.P.root' i r ≤ D.P.toLinearMap (χ m) r) :
      (repMatrix c (D.x j q) *ᵥ u) m =
        repMatrix c (D.x j q) m i₀ + (u m - if m = i₀ then 1 else 0) := by
    have h1 : u = Pi.single i₀ 1 + (u - Pi.single i₀ 1) := by abel
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_single_one, Pi.add_apply, Matrix.col_apply, ← h1,
      Matrix.mulVec, dotProduct, Finset.sum_eq_single m (fun l _ hl => ?_) (by simp),
      repMatrix_x_of_le D hc hχ hj le_rfl, if_pos rfl, one_mul, Pi.sub_apply, Pi.single_apply]
    by_cases h : D.P.toLinearMap (χ i₀) r + D.P.root' i r < D.P.toLinearMap (χ l) r
    · rw [Pi.sub_apply, hu l h, Pi.single_apply, sub_self, mul_zero]
    · rw [repMatrix_x_of_le D hc hχ hj (by omega), if_neg hl.symm, zero_mul]
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [hA hm.le, hu m hm, sub_self, add_zero]
    obtain hij | hij := hij
    · exact repMatrix_x_orthogonal D hc hχ hi₀ hj hij q m
    · refine repMatrix_x_eq D hc hχ (fun p hp h' => ?_) q
      have h1 := height_eq D (r := r) h'
      have h2 : (1 : ℤ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
      nlinarith
  · have h1 : m ≠ i₀ := by
      rintro rfl
      exact D.P.ne_zero i (by simpa using hm)
    have h2 := height_eq D (r := r) (p := 1) (hm.trans (congrArg _ (one_smul ℕ _).symm))
    rw [hA (by simpa using h2.ge), if_neg h1, sub_zero, add_comm,
      repMatrix_x_of_eq_add D hc hχ hm]

/-- **A lower root vector moves the highest vector** if its root is not orthogonal to the highest
weight. -/
theorem exists_coeff_root_ne_zero {i : ι} (hi : D.P.root' i r < 0)
    (hi' : D.P.coroot' i (χ i₀) ≠ 0) :
    ∃ m, χ m = χ i₀ + D.P.root i ∧ (D.root i (c m i₀)).coeff 1 ≠ 0 := by
  suffices h : ∃ m, (D.root i (c m i₀)).coeff 1 ≠ 0 by
    obtain ⟨m, hm⟩ := h
    exact ⟨m, by simpa using eq_add_of_coeff_root_ne_zero D hc hχ hm, hm⟩
  by_contra! h
  obtain ⟨⟨n, hn⟩, he⟩ := D.mat_x_eq_exp hc i 1
  have h1 (m : Fin N) : repMatrix c (D.x i (1 : k)) m i₀ = if m = i₀ then 1 else 0 := by
    refine (congrFun₂ he m i₀).trans ?_
    rw [one_smul, IsNilpotent.exp_eq_sum (k := n + 1) (by rw [pow_succ, hn, zero_mul]),
      Matrix.sum_apply, Finset.sum_eq_single 0 (fun p _ hp => ?_) (by simp)]
    · simp [Matrix.one_apply]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
      rw [Matrix.smul_apply, pow_succ, Matrix.mul_apply, Finset.sum_eq_zero fun l _ => ?_,
        smul_zero]
      rw [Matrix.of_apply, D.toForm_rootDerivation, h, mul_zero]
  have h2 : D.opp (D.opp i) = i := D.P.root.injective (by
    rw [CellDatum.opp, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg])
  have hopp : 0 < D.P.root' (D.opp i) r := by
    rw [D.root'_opp_apply]
    omega
  have h3 := congrArg (fun g => repMatrix c g i₀ i₀)
    (D.x_swap (D.opp i) (1 : k) 1 (by norm_num))
  simp only [h2, repMatrix_mul hc, Matrix.mul_apply (N := repMatrix c (D.x i (1 : k))), h1,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
  rw [repMatrix_x_upper D hc hχ hi₀ hopp, if_pos rfl, Matrix.mul_apply, Finset.sum_eq_single i₀
    (fun l _ hl => by rw [repMatrix_x_upper D hc hχ hi₀ hopp, if_neg hl, mul_zero]) (by simp),
    repMatrix_x_upper D hc hχ hi₀ hopp, if_pos rfl, mul_one, CellDatum.cotor, repMatrix_tor hχ,
    Matrix.mul_diagonal, repMatrix_x_of_le D hc hχ hi le_rfl, if_pos rfl, one_mul] at h3
  have h4 : ((2 : ℚ) ^ D.P.coroot' (D.opp i) (χ i₀) : ℚ) = 1 := by
    refine Rat.cast_injective (α := k) ?_
    rw [Rat.cast_zpow, Rat.cast_one, h3]
    simp [cocharacterPoint, one_add_one_eq_two]
  rw [zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at h4
  exact hi' (by simpa [CellDatum.opp] using h4)

omit [CharZero k] [Algebra.FiniteType k H] hχ hi₀ in
/-- A set of vectors that some root subgroups preserve is preserved by the products. -/
private theorem mulVec_mem {R : Type u} [CommRing R] [Algebra k R] {T : Set ι}
    {U : Set (Fin N → R)} (h : ∀ j ∈ T, ∀ q, ∀ u ∈ U, repMatrix c (D.x j q) *ᵥ u ∈ U)
    {g : Points k H R} (hg : g ∈ D.rootSubgroup T) {u : Fin N → R} (hu : u ∈ U) :
    repMatrix c g *ᵥ u ∈ U := by
  induction hg using Subgroup.closure_induction'' generalizing u with
  | mem g h' => obtain ⟨j, hj, q, rfl⟩ := h'; exact h j hj q u hu
  | inv_mem g h' => obtain ⟨j, hj, q, rfl⟩ := h'; rw [D.x_inv]; exact h j hj _ u hu
  | one => rwa [repMatrix_one hc, Matrix.one_mulVec]
  | mul g g' _ _ hg hg' =>
    rw [repMatrix_mul hc, ← Matrix.mulVec_mulVec]
    exact hg (hg' hu)

/-- A lower point keeps the highest coordinate of the highest vector. -/
theorem lowerPt_apply_highest (hl : ∀ i ∈ D.lneg, D.P.root' i r < 0) {R : Type u} [CommRing R]
    [Algebra k R] (a : ι → R) : (D.lowerPt a).toAlgHom (c i₀ i₀) = 1 := by
  have h := mulVec_mem D hc (T := {i | i ∈ D.lneg}) (U := {u : Fin N → R | u i₀ = 1})
    (fun j hj q u hu => ?_) (list_prod_mem fun g hg => ?_) (Pi.single_eq_same i₀ 1)
    (g := D.lowerPt a)
  · rw [Matrix.mulVec_single_one] at h
    exact h
  · rw [Set.mem_ofPred_eq, Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀ (fun l _ hl' => ?_)
      (by simp), repMatrix_x_of_le D hc hχ (hl j hj) le_rfl, if_pos rfl, one_mul]
    · exact hu
    · rw [repMatrix_x_of_le D hc hχ (hl j hj) (hi₀ l hl').le, if_neg hl'.symm, zero_mul]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    exact D.x_mem_rootSubgroup hi _

/-- **The orbit of the highest vector** under the lower root points: one coordinate for each lower
root that is not orthogonal to the highest weight determines the others. -/
theorem apply_eq_of_lowerPt [Finite ι] [D.P.IsReduced] (hl : ∀ i ∈ D.lneg, D.P.root' i r < 0)
    {μ : ι → Fin N} (hμ : ∀ i, D.P.root' i r < 0 → D.P.coroot' i (χ i₀) ≠ 0 →
      χ (μ i) = χ i₀ + D.P.root i ∧ (D.root i (c (μ i) i₀)).coeff 1 ≠ 0)
    {O L A : Type u} [CommRing O] [Algebra k O] [CommRing L] [Algebra k L] [Algebra O L]
    [IsScalarTower k O L] [FaithfulSMul O L] [CommRing A] [Algebra k A] {a : ι → L} {v : Fin N → O}
    (hv : ∀ m, algebraMap O L (v m) = (D.lowerPt a).toAlgHom (c m i₀)) (f : O →ₐ[k] A)
    (hf : ∀ i, D.P.root' i r < 0 → D.P.coroot' i (χ i₀) ≠ 0 → f (v (μ i)) = 0) (m : Fin N) :
    f (v m) = if m = i₀ then 1 else 0 := by
  classical
  have := Fintype.ofFinite ι
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  let T (Q : Finset ι) : Set ι := {l | D.P.root' l r < 0 ∧ (D.P.coroot' l (χ i₀) = 0 ∨ l ∈ Q)}
  suffices key : ∀ Q : Finset ι, (∀ i ∈ Q, D.P.root' i r < 0 ∧ D.P.coroot' i (χ i₀) ≠ 0) →
      (∀ i ∈ Q, ∀ l, D.P.root' l r < D.P.root' i r → D.P.coroot' l (χ i₀) ≠ 0 → l ∈ Q) →
      ∀ g ∈ (D.rootSubgroup (T Q) : Subgroup (Points k H L)), ∀ v : Fin N → O,
        (∀ m, algebraMap O L (v m) = repMatrix c g m i₀) → (∀ i ∈ Q, f (v (μ i)) = 0) →
        ∀ m, f (v m) = if m = i₀ then 1 else 0 by
    have hS {i : ι} : i ∈ Finset.univ.filter (fun i => D.P.root' i r < 0 ∧
        D.P.coroot' i (χ i₀) ≠ 0) ↔ D.P.root' i r < 0 ∧ D.P.coroot' i (χ i₀) ≠ 0 :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
    refine key _ (fun i hi => hS.1 hi) (fun i hi l h h' => hS.2 ⟨h.trans (hS.1 hi).1, h'⟩)
      (D.lowerPt a) (list_prod_mem fun g hg => ?_) v hv (fun i hi => hf i (hS.1 hi).1 (hS.1 hi).2) m
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    have h : i ∈ T _ := ⟨hl i hi, or_iff_not_imp_left.2 fun h => hS.2 ⟨hl i hi, h⟩⟩
    exact D.x_mem_rootSubgroup h _
  have hinj := FaithfulSMul.algebraMap_injective O L
  intro Q
  induction Q using Finset.induction_on_max_value (fun i => D.P.root' i r) with
  | empty =>
    intro _ _ g hg v hv _ m
    have h := mulVec_mem D hc (U := {Pi.single i₀ (1 : L)}) (fun j hj q u hu => ?_) hg rfl
    · rw [Set.mem_singleton_iff, Matrix.mulVec_single_one] at h
      have h1 : algebraMap O L (v m) = algebraMap O L (if m = i₀ then 1 else 0) := by
        refine (hv m).trans ((congrFun h m).trans ?_)
        rw [Pi.single_apply]
        split_ifs
        exacts [(map_one _).symm, (map_zero _).symm]
      rw [hinj h1]
      split_ifs
      exacts [map_one f, map_zero f]
    · rw [hu, Matrix.mulVec_single_one]
      ext m
      rw [Matrix.col_apply, Pi.single_apply]
      exact repMatrix_x_orthogonal D hc hχ hi₀ hj.1 (by simpa using hj.2) q m
  | insert i Q hi hQ ih =>
    intro hS hcl g hg v hv hf m
    obtain ⟨hi1, hi2⟩ := hS i (Finset.mem_insert_self i Q)
    obtain ⟨hμ1, hμ2⟩ := hμ i hi1 hi2
    have hT : T (insert i Q) ⊆ insert i (T Q) := by
      rintro l ⟨hl, hl' | hl'⟩
      · exact .inr ⟨hl, .inl hl'⟩
      · exact (Finset.mem_insert.1 hl').imp id fun h => ⟨hl, .inr h⟩
    obtain ⟨q, w, hw, rfl⟩ := D.exists_x_mul_of_mem_rootSubgroup (T := T Q) hi1 (fun j hj => hj.1)
      (fun l hl => ⟨hl.trans hi1, or_iff_not_imp_left.2 fun h => (Finset.mem_insert.1
        (hcl i (Finset.mem_insert_self i Q) l hl h)).resolve_left (by rintro rfl; exact hl.ne rfl)⟩)
      (D.rootSubgroup_mono hT hg)
    -- the factor `w` does not change the coordinate of the root
    let U : Set (Fin N → L) :=
      {u | IsNear D χ r i₀ i u ∧ ∀ m, χ m = χ i₀ + D.P.root i → u m = 0}
    have hm {m : Fin N} (h : χ m = χ i₀ + D.P.root i) : m ≠ i₀ := by
      rintro rfl
      exact D.P.ne_zero i (by simpa using h)
    have hwU : repMatrix c w *ᵥ Pi.single i₀ 1 ∈ U := by
      refine mulVec_mem D hc (fun j hj q u hu => ?_) hw
        ⟨fun m _ => Pi.single_apply i₀ 1 m, fun m h => Pi.single_eq_of_ne (hm h) 1⟩
      obtain ⟨h1, h2⟩ := IsNear.mulVec D hc hχ hi₀ hj.1 (hj.2.imp id (hQ j)) hu.1 q
      refine ⟨h1, fun m h => ?_⟩
      rw [h2 m h, hu.2 m h, if_neg (by rintro rfl; exact hj.2.elim hi2 hi), add_zero]
    let κ : k := (D.root i (c (μ i) i₀)).coeff 1
    have hq : algebraMap O L (κ⁻¹ • v (μ i)) = q := by
      have h := (IsNear.mulVec D hc hχ hi₀ hi1 (.inr le_rfl) hwU.1 q).2 (μ i) hμ1
      rw [hwU.2 _ hμ1, zero_add, if_pos rfl, Matrix.mulVec_mulVec, ← repMatrix_mul hc,
        Matrix.mulVec_single_one] at h
      refine (map_smul (IsScalarTower.toAlgHom k O L) κ⁻¹ _).trans ?_
      rw [show IsScalarTower.toAlgHom k O L (v (μ i)) = _ from (hv _).trans h, inv_smul_smul₀ hμ2]
    have hmap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
        (p : A) (u : Fin N → A) (m : Fin N) : f ((repMatrix c (D.x i p) *ᵥ u) m) =
          (repMatrix c (D.x i (f p)) *ᵥ (f ∘ u)) m := by
      rw [← D.map_x]
      exact RingHom.map_mulVec f.toRingHom _ _ _
    let v' : Fin N → O := repMatrix c (D.x i (-(κ⁻¹ • v (μ i)))) *ᵥ v
    have hf' (m : Fin N) : f (v' m) = f (v m) := by
      rw [hmap, map_neg, map_smul, hf i (Finset.mem_insert_self i Q), smul_zero, neg_zero, D.x_zero,
        repMatrix_one hc, Matrix.one_mulVec]
      rfl
    rw [← hf']
    refine ih (fun j hj => hS j (Finset.mem_insert_of_mem hj)) (fun j hj l hl hl' => ?_) w hw v'
      (fun m => ?_) (fun j hj => (hf' _).trans (hf j (Finset.mem_insert_of_mem hj))) m
    · refine (Finset.mem_insert.1 (hcl j (Finset.mem_insert_of_mem hj) l hl hl')).resolve_left ?_
      rintro rfl
      exact (hQ j hj).not_gt hl
    · have h := hmap (IsScalarTower.toAlgHom k O L) (-(κ⁻¹ • v (μ i))) v m
      have h1 : IsScalarTower.toAlgHom k O L ∘ v =
          repMatrix c (D.x i q * w) *ᵥ Pi.single i₀ 1 := by
        rw [Matrix.mulVec_single_one]
        exact funext hv
      rw [map_neg, show IsScalarTower.toAlgHom k O L _ = q from hq, h1, Matrix.mulVec_mulVec,
        ← repMatrix_mul hc, ← D.x_inv i q, inv_mul_cancel_left, Matrix.mulVec_single_one] at h
      exact h

/-- A lower point that fixes the highest vector has no coordinates at the roots that are not
orthogonal to the highest weight. -/
theorem eq_zero_of_lowerPt [Finite ι] [D.P.IsReduced] (hl : ∀ i ∈ D.lneg, D.P.root' i r < 0)
    {R : Type u} [CommRing R] [Algebra k R] {a : ι → R}
    (ha : ∀ m, (D.lowerPt a).toAlgHom (c m i₀) = if m = i₀ then 1 else 0) {i : ι}
    (hi : i ∈ D.lneg) (hi' : D.P.coroot' i (χ i₀) ≠ 0) : a i = 0 := by
  classical
  by_contra h0
  obtain ⟨i, ⟨hi, hi', h0⟩, hmax⟩ := Set.exists_max_image
    {i | i ∈ D.lneg ∧ D.P.coroot' i (χ i₀) ≠ 0 ∧ a i ≠ 0} (fun i => D.P.root' i r)
    (Set.toFinite _) ⟨i, hi, hi', h0⟩
  obtain ⟨m, hm, hκ⟩ := exists_coeff_root_ne_zero D hc hχ hi₀ (hl i hi) hi'
  have hm0 : m ≠ i₀ := by
    rintro rfl
    exact D.P.ne_zero i (by simpa using hm)
  have key (l : List ι) (hl' : ∀ j ∈ l, j ∈ D.lneg) (hnd : l.Nodup) :
      IsNear D χ r i₀ i (repMatrix c (l.map fun j => D.x j (a j)).prod *ᵥ Pi.single i₀ 1) ∧
        (repMatrix c (l.map fun j => D.x j (a j)).prod *ᵥ Pi.single i₀ 1) m =
          if i ∈ l then (D.root i (c m i₀)).coeff 1 • a i else 0 := by
    induction l with
    | nil =>
      rw [List.map_nil, List.prod_nil, repMatrix_one hc, Matrix.one_mulVec]
      exact ⟨fun m _ => Pi.single_apply i₀ 1 m, by simp [hm0]⟩
    | cons j l ih =>
      obtain ⟨hj, hl'⟩ := List.forall_mem_cons.1 hl'
      obtain ⟨hjl, hnd⟩ := List.nodup_cons.1 hnd
      obtain ⟨h1, h2⟩ := ih hl' hnd
      rw [List.map_cons, List.prod_cons, repMatrix_mul hc, ← Matrix.mulVec_mulVec]
      by_cases haj : a j = 0
      · rw [haj, D.x_zero, repMatrix_one hc, Matrix.one_mulVec, h2]
        have hij : i ≠ j := by
          rintro rfl
          exact h0 haj
        exact ⟨h1, by simp [hij]⟩
      · have hij : D.P.coroot' j (χ i₀) = 0 ∨ D.P.root' j r ≤ D.P.root' i r :=
          or_iff_not_imp_left.2 fun h => hmax j ⟨hj, h, haj⟩
        obtain ⟨h3, h4⟩ := IsNear.mulVec D hc hχ hi₀ (hl j hj) hij h1 (a j)
        refine ⟨h3, ?_⟩
        rw [h4 m hm, h2]
        obtain rfl | hij := eq_or_ne i j
        · simp [hjl]
        · simp [hij, hij.symm]
  have h1 := (key D.lneg (fun _ h => h) D.lneg_nodup).2
  rw [Matrix.mulVec_single_one, if_pos hi] at h1
  have h2 := (ha m).symm.trans h1
  rw [if_neg hm0] at h2
  exact h0 (by rw [← inv_smul_smul₀ hκ (a i), ← h2, smul_zero])

end StatementNotions.GenusOne

end
