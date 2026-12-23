/-
The locality theorem for signatures of controlled matrices.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.LocalCommute
import Canon.Lemmas.TopologicalFour.LTwoSignature.Reduction

/-!
# The locality theorem

Let `A` be a hermitian matrix over a star ring whose inverse is, like itself, local for a small
radius, and let the space be covered by finitely many sets on each of which some involution,
diagonal in the positions, anticommutes with `A`; the involutions commute.  Then every signature
functional vanishes on `A`.

One set at a time is removed: the reduction by the half of the involution near the set has a
pseudo-inverse and vanishes on the set, and the dilation of the pair is again invertible on the
remaining points, with twice the signature.

## Main results

* `TopologicalFour.LTwo.SignatureFunctional.sig_eq_zero_of_cover`: the locality theorem.
-/

open Matrix

namespace TopologicalFour.LTwo

open IsotropicProjection

variable {X : Type*} [PseudoMetricSpace X] {R : Type*} [Ring R] [StarRing R] [Algebra ℚ R]

/-- `A` and `B` are hermitian, `r`-local and inverse to one another on the points in `W`. -/
structure IsLocalPair {J : Type} [Fintype J] [DecidableEq J] (p : J → X) (W : Set X) (r : ℝ)
    (A B : Matrix J J R) : Prop where
  /-- `A` is hermitian. -/
  star_A : star A = A
  /-- `B` is hermitian. -/
  star_B : star B = B
  /-- `A * B` is the projection on `W`. -/
  mul_AB : A * B = locus p W
  /-- `B * A` is the projection on `W`. -/
  mul_BA : B * A = locus p W
  /-- `A` lives on `W`. -/
  mul_AQ : A * locus p W = A
  /-- `B` lives on `W`. -/
  mul_BQ : B * locus p W = B
  /-- `A` is local. -/
  local_A : IsLocal p p r A
  /-- `B` is local. -/
  local_B : IsLocal p p r B

/-- `T` is a self-adjoint involution that is diagonal in the positions. -/
structure IsInvolutionAt {J : Type} [Fintype J] [DecidableEq J] (p : J → X)
    (T : Matrix J J R) : Prop where
  /-- `T` is self-adjoint. -/
  star_T : star T = T
  /-- `T` is an involution. -/
  sq_T : T * T = 1
  /-- `T` is diagonal in the positions. -/
  diag_T : ∀ i j, T i j ≠ 0 → p i = p j

namespace IsInvolutionAt

variable {J : Type} [Fintype J] [DecidableEq J] {p : J → X} {T : Matrix J J R}

omit [Algebra ℚ R] in
/-- An involution diagonal in the positions is local of radius zero. -/
theorem isLocal (h : IsInvolutionAt p T) : IsLocal p p 0 T :=
  fun i j hij => (h.diag_T i j hij) ▸ (dist_self _).le

end IsInvolutionAt

namespace IsLocalPair

variable {J : Type} [Fintype J] [DecidableEq J] {p : J → X} {W : Set X} {r : ℝ}
  {A B : Matrix J J R}

omit [Algebra ℚ R] in
/-- Anticommutation of `A` passes to its local inverse. -/
theorem signCommOn_B (h : IsLocalPair p W r A B) {T : Matrix J J R} (hT : IsInvolutionAt p T)
    {U V : Set X} (hA : SignCommOn p V (-1) T A)
    (hUV : ∀ x ∈ U, ∀ y, dist x y ≤ r → y ∈ V) : SignCommOn p U (-1) T B := by
  have hQ : Commute (locus p W) T := commute_locus hT.diag_T W
  have hQB : locus p W * B = B := by rw [← h.mul_BA, mul_assoc, h.mul_AB, h.mul_BQ]
  have e : T * B + B * T = B * (A * T + T * A) * B := by
    have e1 : B * (A * T) * B = T * B := by
      rw [← mul_assoc, h.mul_BA, hQ.eq, mul_assoc, hQB]
    have e2 : B * (T * A) * B = B * T := by
      rw [mul_assoc B, mul_assoc T A, h.mul_AB, ← hQ.eq, ← mul_assoc, h.mul_BQ]
    rw [mul_add, add_mul, e1, e2]
  have hV : locus p V * (A * T + T * A) = 0 := by
    rw [mul_add, hA, neg_one_smul, add_neg_cancel]
  have : locus p U * (T * B + B * T) = 0 := by
    rw [e, ← mul_assoc, ← mul_assoc, h.local_B.locus_mul_eq hUV, mul_assoc (_ * B), hV, mul_zero,
      zero_mul]
  rw [SignCommOn, neg_one_smul, eq_neg_iff_add_eq_zero, ← mul_add, this]

end IsLocalPair

section Step

variable {J : Type} [Fintype J] [DecidableEq J] {p : J → X} {W C : Set X} {r ρ : ℝ}
  {A B T : Matrix J J R}

/-- The isotropic projection of the involution `T` near `C`. -/
noncomputable def halfNear (p : J → X) (W C : Set X) (r : ℝ) (T : Matrix J J R) :
    Matrix J J R :=
  locus p (nbhd C r ∩ W) * ((1 / 2 : ℚ) • (1 + T))

variable (h : IsLocalPair p W r A B) (hT : IsInvolutionAt p T) (hr : 0 ≤ r)
  (hA : SignCommOn p (nbhd C ρ) (-1) T A) (hρ : r ≤ ρ)

include hT in
omit [PseudoMetricSpace X] in
/-- Half of one plus an involution is idempotent and self-adjoint. -/
theorem half_props :
    ((1 / 2 : ℚ) • (1 + T)) * ((1 / 2 : ℚ) • (1 + T)) = (1 / 2 : ℚ) • (1 + T) ∧
      star ((1 / 2 : ℚ) • (1 + T)) = (1 / 2 : ℚ) • (1 + T) := by
  constructor
  · simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hT.sq_T]
    module
  · rw [← starAddEquiv_apply, map_rat_smul, starAddEquiv_apply, star_add, star_one, hT.star_T]

include hT in
omit [PseudoMetricSpace X] in
/-- The projection near `C` commutes with the half of the involution. -/
theorem commute_locus_half (U : Set X) :
    Commute (locus p U) ((1 / 2 : ℚ) • (1 + T)) :=
  ((Commute.one_right _).add_right (commute_locus hT.diag_T U)).smul_right _

include h hT hA hρ in
/-- The half of the involution near `C` is an isotropic projection. -/
theorem isotropicProjection_halfNear :
    IsotropicProjection A B (locus p W) (halfNear p W C r T) := by
  obtain ⟨hPP, hPs⟩ := half_props hT
  set P := (1 / 2 : ℚ) • (1 + T) with hP
  set D := (locus p (nbhd C r ∩ W) : Matrix J J R) with hD
  have hDP : Commute D P := commute_locus_half hT _
  have hanti : D * (T * A) = (-1 : ℤ) • (D * (A * T)) :=
    hA.mono (Set.inter_subset_left.trans (nbhd_mono C hρ))
  have hTAT : D * (T * (A * T)) = -(D * A) := by
    calc D * (T * (A * T)) = D * (T * A) * T := by simp only [mul_assoc]
      _ = -(D * A) := by
        rw [hanti, neg_one_smul, neg_mul, mul_assoc, mul_assoc, hT.sq_T, mul_one]
  have hPAP : D * (P * A * P) = 0 := by
    rw [hP]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, mul_assoc,
      smul_add, hanti, hTAT, neg_one_smul]
    module
  have hDs : star D = D := conjTranspose_locus _
  exact
    { star_A := h.star_A
      star_B := h.star_B
      star_E := by
        change star (D * P) = D * P
        rw [star_mul, hPs, hDs, hDP.eq]
      mul_AB := h.mul_AB
      mul_BA := h.mul_BA
      mul_AQ := h.mul_AQ
      mul_BQ := h.mul_BQ
      mul_EE := by
        change D * P * (D * P) = D * P
        rw [mul_assoc D P, ← mul_assoc P D, ← hDP.eq, mul_assoc D P P, hPP, ← mul_assoc,
          locus_mul_locus, Set.inter_self]
      mul_QE := by
        change locus p W * (D * P) = D * P
        rw [← mul_assoc, locus_mul_locus, Set.inter_comm, Set.inter_assoc, Set.inter_self]
      mul_EAE := by
        change D * P * A * (D * P) = 0
        nth_rw 2 [hDP.eq]
        rw [show D * P * A * (P * D) = D * (P * A * P) * D by simp only [mul_assoc], hPAP,
          zero_mul] }

include h hT hA hρ hr in
/-- The projection on the two ranges fixes the columns of `W` in `C`. -/
theorem split_halfNear_mul_locus :
    split A B (halfNear p W C r T) * locus p (C ∩ W) = locus p (C ∩ W) := by
  have hiso := isotropicProjection_halfNear h hT hA hρ
  obtain ⟨hPP, hPs⟩ := half_props hT
  set E := halfNear p W C r T with hE
  set P := (1 / 2 : ℚ) • (1 + T) with hP
  set D := (locus p (nbhd C r ∩ W) : Matrix J J R) with hD
  set D' := (locus p (C ∩ W) : Matrix J J R) with hD'
  set Q := (locus p W : Matrix J J R) with hQ
  have hEdef : E = D * P := rfl
  have hDD' : D * D' = D' := by
    rw [hD, hD', locus_mul_locus]
    congr 1
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨⟨subset_nbhd C hr hx.1, hx.2⟩, hx⟩⟩
  have hPD' : Commute D' P := commute_locus_half hT _
  have hQD' : Q * D' = D' := by
    rw [hQ, hD', locus_mul_locus, Set.inter_comm, Set.inter_assoc, Set.inter_self]
  have hAD' : A * D' = D * A * D' := by
    have hloc := h.local_A.locus_mul_eq (U := C ∩ W) (V := nbhd C r)
      fun x hx y hd => ⟨x, hx.1, dist_comm x y ▸ hd⟩
    have hQA : Q * A = A := by
      have := congrArg star h.mul_AQ
      rwa [star_mul, h.star_A, star_eq_conjTranspose, conjTranspose_locus] at this
    have hloc' := congrArg star hloc
    simp only [star_mul, h.star_A, star_eq_conjTranspose (M := locus p (C ∩ W)),
      star_eq_conjTranspose (M := locus p (nbhd C r)), conjTranspose_locus] at hloc'
    calc A * D' = locus p (nbhd C r) * (A * D') := hloc'
      _ = locus p (nbhd C r) * (Q * A * D') := by rw [hQA]
      _ = D * A * D' := by
        rw [mul_assoc Q, ← mul_assoc (locus p (nbhd C r)), hQ, locus_mul_locus, ← mul_assoc]
  have hanti : D * (T * A) = (-1 : ℤ) • (D * (A * T)) :=
    hA.mono (Set.inter_subset_left.trans (nbhd_mono C hρ))
  have hPA : D * (P * A) = D * (A * (1 - P)) := by
    rw [hP]
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, add_mul, mul_add, one_mul, mul_one,
      smul_add, hanti, neg_one_smul]
    module
  set w := (1 - P) * D' with hw
  have hQw : Q * w = w := by
    rw [hw, ← mul_assoc, ((Commute.one_right Q).sub_right (commute_locus_half hT W)).eq,
      mul_assoc, hQD']
  have hP1 : (1 - P) * (1 - P) = 1 - P := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hPP, sub_self, sub_zero]
  have hEAw : E * A * w = A * w := by
    have hc : Commute D' (1 - P) := (Commute.one_right _).sub_right hPD'
    calc E * A * w = D * (P * A) * (1 - P) * D' := by rw [hEdef, hw]; simp only [mul_assoc]
      _ = D * A * ((1 - P) * (1 - P)) * D' := by rw [hPA]; simp only [mul_assoc]
      _ = D * A * D' * (1 - P) := by rw [hP1, mul_assoc, ← hc.eq, ← mul_assoc]
      _ = A * w := by rw [← hAD', mul_assoc, hc.eq, hw]
  have hEw : E * w = 0 := by
    rw [hEdef, hw, mul_assoc, ← mul_assoc P, mul_sub, mul_one, hPP, sub_self, zero_mul, mul_zero]
  have hEBEAw : E * B * E * A * w = 0 := by
    calc E * B * E * A * w = E * B * (E * A * w) := by simp only [mul_assoc]
      _ = E * (B * A) * w := by rw [hEAw]; simp only [mul_assoc]
      _ = 0 := by rw [h.mul_BA, mul_assoc, hQw, hEw]
  have hsw : split A B E * w = w := by
    have h1 : E * star (dual B E) = star (dual B E) := by
      calc E * star (dual B E) = star E * star (dual B E) := by rw [hiso.star_E]
        _ = _ := by rw [← star_mul, hiso.dual_mul_E]
    have h2 : E * B * A * w = 0 := by rw [mul_assoc E, h.mul_BA, mul_assoc, hQw, hEw]
    have h3 : B * E * A * w = w := by
      calc B * E * A * w = B * (E * A * w) := by simp only [mul_assoc]
        _ = w := by rw [hEAw, ← mul_assoc, h.mul_BA, hQw]
    rw [split, add_mul, h1, hiso.star_dual, hiso.dual_mul_E, dual]
    simp only [sub_mul, smul_mul_assoc, h2, h3, hEBEAw, smul_zero, sub_zero, zero_add]
  have hsE : split A B E * E = E := by
    rw [split, add_mul, mul_assoc (E * _), mul_assoc E, ← mul_assoc (star _), hiso.star_dual_A_E,
      hiso.mul_EE, mul_assoc (dual B E * E), mul_assoc (dual B E), ← mul_assoc E, hiso.mul_EAE,
      mul_zero, add_zero]
  calc split A B E * D' = split A B E * (E * D' + w) := by
        congr 1
        rw [hEdef, mul_assoc, ← hPD'.eq, ← mul_assoc, hDD', hw, sub_mul, one_mul, hPD'.eq]
        abel
    _ = E * D' + w := by rw [mul_add, ← mul_assoc, hsE, hsw]
    _ = D' := by
      rw [hEdef, mul_assoc, ← hPD'.eq, ← mul_assoc, hDD', hw, sub_mul, one_mul, hPD'.eq]
      abel

end Step

omit [PseudoMetricSpace X] [StarRing R] [Algebra ℚ R] in
/-- The diagonal projection of a doubled index set. -/
theorem locus_sum {J : Type} [Fintype J] [DecidableEq J] (p : J → X) (U : Set X) :
    (locus (Sum.elim p p) U : Matrix (J ⊕ J) (J ⊕ J) R) =
      Matrix.fromBlocks (locus p U) 0 0 (locus p U) := by
  classical
  rw [locus, locus, fromBlocks_diagonal]
  congr 1
  funext i
  cases i <;> rfl

omit [StarRing R] [Algebra ℚ R] in
/-- A block matrix with local blocks is local. -/
theorem isLocal_fromBlocks {J : Type} {p : J → X} {r : ℝ} {a b c d : Matrix J J R}
    (ha : IsLocal p p r a) (hb : IsLocal p p r b) (hc : IsLocal p p r c) (hd : IsLocal p p r d) :
    IsLocal (Sum.elim p p) (Sum.elim p p) r (Matrix.fromBlocks a b c d) := by
  rintro (i | i) (j | j) hij
  exacts [ha i j hij, hb i j hij, hc i j hij, hd i j hij]

omit [PseudoMetricSpace X] [StarRing R] [Algebra ℚ R] in
/-- Commutation of block matrices on a region. -/
theorem signCommOn_fromBlocks {J : Type} [Fintype J] [DecidableEq J] {p : J → X} {U : Set X}
    {T a b c d : Matrix J J R} (ha : SignCommOn p U (-1) T a) (hb : SignCommOn p U 1 T b)
    (hc : SignCommOn p U 1 T c) (hd : SignCommOn p U (-1) T d) :
    SignCommOn (Sum.elim p p) U (-1) (Matrix.fromBlocks T 0 0 (-T))
      (Matrix.fromBlocks a b c d) := by
  simp only [SignCommOn, neg_one_smul, one_smul] at ha hb hc hd ⊢
  simp only [locus_sum, fromBlocks_multiply, fromBlocks_neg, zero_mul, mul_zero, add_zero,
    zero_add, neg_mul, mul_neg, ha, hb, hc, hd, neg_neg, neg_zero]

namespace SignatureFunctional

variable (F : SignatureFunctional R) {J : Type} [Fintype J] [DecidableEq J]

omit [Algebra ℚ R] in
/-- The dilation of a pseudo-inverse pair has twice the signature. -/
theorem sig_dilation {A B Q : Matrix J J R} (hA : star A = A) (hB : star B = B)
    (hQ : star Q = Q) (h1 : A * B * A = A) (h2 : B * A * B = B) (hAQ : A * Q = A)
    (hBQ : B * Q = B) :
    F.sig (Matrix.fromBlocks A (Q - A * B) (Q - B * A) B) = 2 * F.sig A := by
  have hQA : Q * A = A := by
    have := congrArg star hAQ
    rwa [star_mul, hA, hQ] at this
  have hQB : Q * B = B := by
    have := congrArg star hBQ
    rwa [star_mul, hB, hQ] at this
  have hA' : A.IsHermitian := hA
  have hB' : B.IsHermitian := hB
  have hAs : Aᴴ = A := hA
  have hBs : Bᴴ = B := hB
  have hQs : Qᴴ = Q := hQ
  have hAB : (Q - A * B)ᴴ = Q - B * A := by
    rw [conjTranspose_sub, conjTranspose_mul, hAs, hBs, hQs]
  set M := Matrix.fromBlocks A (Q - A * B) (Q - B * A) B with hM
  have hMh : M.IsHermitian := Matrix.IsHermitian.fromBlocks hA' hAB hB'
  set P := Matrix.fromBlocks (B * A) 0 0 (A * B) with hP
  have hPP : P * P = P := by
    simp only [hP, fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add]
    rw [← mul_assoc, h2, ← mul_assoc, h1]
  have e1 : (Q - A * B) * (A * B) = 0 := by
    rw [sub_mul, ← mul_assoc, hQA, ← mul_assoc, h1, sub_self]
  have e2 : (Q - B * A) * (B * A) = 0 := by
    rw [sub_mul, ← mul_assoc, hQB, ← mul_assoc, h2, sub_self]
  have hMP : M * P = Matrix.fromBlocks A 0 0 B := by
    simp only [hM, hP, fromBlocks_multiply, mul_zero, add_zero, zero_add, e1, e2]
    rw [← mul_assoc, h1, ← mul_assoc, h2]
  have hPM : Pᴴ * M = M * P := by
    have h := congrArg conjTranspose hMP
    rwa [conjTranspose_mul, hMh.eq,
      (hA'.fromBlocks conjTranspose_zero hB' : (Matrix.fromBlocks A 0 0 B).IsHermitian).eq,
      ← hMP] at h
  have hrest : M * (1 - P) = Matrix.fromBlocks 0 (Q - A * B) (Q - B * A) 0 := by
    rw [mul_sub, mul_one, hMP, hM, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp
  have hneg : F.sig (M * (1 - P)) = 0 := by
    rw [hrest]
    let G : Matrix (J ⊕ J) (J ⊕ J) R := Matrix.fromBlocks 1 0 0 (-1)
    have hG : G * G = 1 := by simp [G, fromBlocks_multiply]
    refine F.sig_eq_zero_of_congr_neg (Matrix.isHermitian_zero.fromBlocks hAB
      Matrix.isHermitian_zero) (G := G) ⟨⟨G, G, hG, hG⟩, rfl⟩ ?_
    simp [G, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_neg]
  have hBA : F.sig B = F.sig A := by
    let G : Matrix (J ⊕ J) (J ⊕ J) R := Matrix.fromBlocks (1 - B * A) B A (1 - A * B)
    have hG : G * G = 1 := by
      have f1 : (1 - B * A) * (1 - B * A) + B * A = 1 := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, h2]
        abel
      have f2 : (1 - B * A) * B + B * (1 - A * B) = 0 := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, h2]
        abel
      have f3 : A * (1 - B * A) + (1 - A * B) * A = 0 := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, h1]
        abel
      have f4 : A * B + (1 - A * B) * (1 - A * B) = 1 := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, h1]
        abel
      simp only [G, fromBlocks_multiply, f1, f2, f3, f4, fromBlocks_one]
    have h := F.congr (Matrix.fromBlocks A 0 0 (0 : Matrix J J R)) G
      (hA'.fromBlocks conjTranspose_zero Matrix.isHermitian_zero) ⟨⟨G, G, hG, hG⟩, rfl⟩
    have key : Gᴴ * Matrix.fromBlocks A 0 0 0 * G = Matrix.fromBlocks 0 0 0 B := by
      have g1 : (1 - A * B) * A = 0 := by rw [sub_mul, one_mul, h1, sub_self]
      simp only [G, fromBlocks_conjTranspose, conjTranspose_sub, conjTranspose_one,
        conjTranspose_mul, hAs, hBs, fromBlocks_multiply, mul_zero, add_zero, zero_mul, g1, h2]
      congr 1
      rw [mul_assoc, mul_sub, mul_one, ← mul_assoc A, h1, sub_self, mul_zero]
    rw [key, F.fromBlocks _ _ Matrix.isHermitian_zero hB',
      F.fromBlocks _ _ hA' Matrix.isHermitian_zero, F.sig_zero] at h
    simpa using h
  rw [F.sig_eq_add_of_idempotent hMh hPP hPM, hneg, hMP, F.fromBlocks _ _ hA' hB', hBA]
  ring

/-- **The locality theorem.**  A hermitian matrix, local with a local inverse on the points in
`W`, such that `W` is covered by finitely many sets near which commuting involutions diagonal in
the positions anticommute with it, has signature zero. -/
theorem sig_eq_zero_of_cover :
    ∀ (k : ℕ) {J : Type} [Fintype J] [DecidableEq J] (p : J → X) (W : Set X) (C : Fin k → Set X)
      (T : Fin k → Matrix J J R) (A B : Matrix J J R) (r ρ : ℝ),
      IsLocalPair p W r A B → (∀ i, IsInvolutionAt p (T i)) →
      (∀ i j, Commute (T i) (T j)) → (∀ i, SignCommOn p (nbhd (C i) ρ) (-1) (T i) A) →
      (∀ x ∈ W, ∃ i, x ∈ C i) → 0 ≤ r → 8 ^ k * r ≤ ρ → F.sig A = 0 := by
  intro k
  induction k with
  | zero =>
    intro J _ _ p W C T A B r ρ h _ _ _ hcov _ _
    have hW : W = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => (hcov x hx).elim fun i _ =>
      i.elim0
    have : A = 0 := by
      rw [← h.mul_AQ, hW]
      simp [locus]
    rw [this, F.sig_zero]
  | succ k ih =>
    intro J _ _ p W C T A B r ρ h hT hTT hA hcov hr hρ
    have h8 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
    have h8r : r ≤ 8 ^ k * r := le_mul_of_one_le_left hr h8
    have hρ4 : 8 ^ k * (4 * r) + 4 * r ≤ ρ := by
      have : (8 : ℝ) ^ (k + 1) * r = 8 * (8 ^ k * r) := by ring
      nlinarith
    have hρr : r ≤ ρ := by nlinarith
    have hiso := isotropicProjection_halfNear (C := C 0) h (hT 0) (hA 0) hρr
    have hfix := split_halfNear_mul_locus (C := C 0) h (hT 0) hr (hA 0) hρr
    set E := halfNear p W (C 0) r (T 0) with hE
    set W' := W \ C 0 with hW'
    set Q := (locus p W : Matrix J J R) with hQ
    set Q' := (locus p W' : Matrix J J R) with hQ'
    set A' := A * (1 - split A B E) with hA'
    set B₁ := (1 - split A B E) * B with hB₁
    set B' := Q' * B₁ * Q' with hB'
    have hQs : star Q = Q := conjTranspose_locus _
    have hQ's : star Q' = Q' := conjTranspose_locus _
    have hQQ' : Q' = Q - locus p (C 0 ∩ W) := by
      classical
      rw [hQ, hQ', hW', locus, locus, locus, diagonal_sub]
      congr 1
      funext i
      by_cases h1 : p i ∈ W <;> by_cases h2 : p i ∈ C 0 <;> simp [h1, h2]
    have hA's : star A' = A' := by
      rw [hA', mul_sub, mul_one, star_sub, star_mul, h.star_A, hiso.star_split_mul]
    have hA'Q : A' * Q' = A' := by
      rw [hQQ', mul_sub, hA', mul_assoc, sub_mul, one_mul, hiso.split_mul_Q, mul_assoc,
        sub_mul 1, one_mul, hfix, sub_self, mul_zero, sub_zero, mul_sub A Q, h.mul_AQ, mul_sub,
        mul_one]
    have hQA' : Q' * A' = A' := by
      have := congrArg star hA'Q
      rwa [star_mul, hA's, hQ's] at this
    have hsB : split A B E * B = E * star (dual B E) + dual B E * E := by
      have e1 : star (dual B E) * Q = star (dual B E) := by
        rw [← hQs, ← star_mul, hiso.Q_mul_dual]
      simp only [split, add_mul, mul_assoc, h.mul_AB]
      rw [← hQ, e1, hiso.mul_EQ]
    have hB₁s : star B₁ = B₁ := by
      rw [hB₁, sub_mul, one_mul, hsB]
      simp only [star_sub, star_add, star_mul, star_star, h.star_B, hiso.star_E]
      abel
    have hB's : star B' = B' := by
      simp only [hB', star_mul, hQ's, hB₁s, mul_assoc]
    have hQ'Q' : Q' * Q' = Q' := by rw [hQ', locus_mul_locus, Set.inter_self]
    have hB'Q : B' * Q' = B' := by rw [hB', mul_assoc, hQ'Q']
    have hQB' : Q' * B' = B' := by rw [hB', ← mul_assoc, ← mul_assoc, hQ'Q']
    obtain ⟨hred1, hred2⟩ := hiso.reduced_mul_mul_reduced
    rw [← hA', ← hB₁] at hred1 hred2
    have hABA : A' * B' * A' = A' := by
      calc A' * B' * A' = (A' * Q') * B₁ * (Q' * A') := by simp only [hB', mul_assoc]
        _ = A' := by rw [hA'Q, hQA', hred1]
    have hBAB : B' * A' * B' = B' := by
      calc B' * A' * B' = Q' * (B₁ * (Q' * A' * Q') * B₁) * Q' := by simp only [hB', mul_assoc]
        _ = B' := by rw [hQA', hA'Q, hred2]
    -- the signature is halved
    have hsig : F.sig A = F.sig A' := by
      have h0 : F.sig (A * split A B E) = 0 := by
        obtain ⟨g, hg, hgA⟩ := hiso.exists_sq_one_star_mul_mul
        refine F.sig_eq_zero_of_congr_neg (G := g) ?_ ⟨⟨g, g, hg, hg⟩, rfl⟩ hgA
        rw [Matrix.IsHermitian, conjTranspose_mul, ← star_eq_conjTranspose,
          ← star_eq_conjTranspose, h.star_A, hiso.star_split_mul]
      rw [F.sig_eq_add_of_idempotent h.star_A hiso.split_mul_split hiso.star_split_mul, h0,
        zero_add]
    rw [hsig]
    clear_value A' B' B₁ Q'
    -- the dilation
    set K := Q' - B' * A' with hK
    set K' := Q' - A' * B' with hK'
    have hdil := F.sig_dilation hA's hB's hQ's hABA hBAB hA'Q hB'Q
    suffices hz : F.sig (Matrix.fromBlocks A' K' K B') = 0 by rw [hdil] at hz; linarith
    -- radii
    have hone : IsLocal p p 0 (1 : Matrix J J R) :=
      locus_univ (R := R) (p := p) ▸ isLocal_locus (R := R) (p := p) Set.univ
    have hEloc : IsLocal p p 0 E := by
      rw [hE, halfNear]
      exact ((isLocal_locus _).mul ((hone.add (hT 0).isLocal).smul (1 / 2 : ℚ))).mono
        (le_of_eq (zero_add 0))
    have hSloc : IsLocal p p r (dual B E) :=
      ((h.local_B.mul hEloc).mono (by linarith)).sub
        ((((hEloc.mul h.local_B).mul hEloc).mono (by linarith)).smul _)
    have hSsloc : IsLocal p p r (star (dual B E)) := hSloc.conjTranspose
    have hA'loc : IsLocal p p (3 * r) A' := by
      rw [hA', mul_sub, mul_one, split, mul_add]
      exact (h.local_A.mono (by linarith)).sub
        (((h.local_A.mul ((hEloc.mul hSsloc).mul h.local_A)).mono (by linarith)).add
          ((h.local_A.mul ((hSloc.mul hEloc).mul h.local_A)).mono (by linarith)))
    have hQ'loc : IsLocal p p 0 Q' := hQ' ▸ isLocal_locus _
    have hB'loc : IsLocal p p r B' := by
      have hB₁loc : IsLocal p p r B₁ := by
        rw [hB₁, sub_mul, one_mul, hsB]
        exact h.local_B.sub (((hEloc.mul hSsloc).mono (by linarith)).add
          ((hSloc.mul hEloc).mono (by linarith)))
      rw [hB']
      exact ((hQ'loc.mul hB₁loc).mul hQ'loc).mono (by linarith)
    have hKloc : IsLocal p p (4 * r) K :=
      (hQ'loc.mono (by linarith)).sub ((hB'loc.mul hA'loc).mono (by linarith))
    have hK'loc : IsLocal p p (4 * r) K' :=
      (hQ'loc.mono (by linarith)).sub ((hA'loc.mul hB'loc).mono (by linarith))
    refine ih (Sum.elim p p) W' (fun i => C i.succ)
      (fun i => Matrix.fromBlocks (T i.succ) 0 0 (-T i.succ)) _
      (Matrix.fromBlocks B' K K' A') (4 * r) (ρ - 4 * r) ?_ ?_ ?_ ?_ ?_ (by linarith) (by linarith)
    · -- the dilation is invertible on the remaining points
      have e1 : A' * K + K' * A' = 0 := by
        rw [hK, hK', mul_sub, sub_mul, hA'Q, hQA', ← mul_assoc, hABA]
        abel
      have e2 : K * B' + B' * K' = 0 := by
        rw [hK, hK', mul_sub, sub_mul, hB'Q, hQB', ← mul_assoc, hBAB]
        abel
      have e1' : K' * A' + A' * K = 0 := add_comm (A' * K) _ ▸ e1
      have e2' : B' * K' + K * B' = 0 := add_comm (K * B') _ ▸ e2
      have e3 : K' * K' = Q' - A' * B' := by
        rw [hK', sub_mul, mul_sub, mul_sub, hQ'Q', ← mul_assoc Q', hQA', mul_assoc A', hB'Q,
          ← mul_assoc (A' * B'), hABA]
        abel
      have e4 : K * K = Q' - B' * A' := by
        rw [hK, sub_mul, mul_sub, mul_sub, hQ'Q', ← mul_assoc Q', hQB', mul_assoc B', hA'Q,
          ← mul_assoc (B' * A'), hBAB]
        abel
      have hKK' : star K = K' := by
        rw [hK, hK', star_sub, star_mul, hQ's, hA's, hB's]
      have hKQ : K * Q' = K := by rw [hK, sub_mul, hQ'Q', mul_assoc, hA'Q]
      have hK'Q : K' * Q' = K' := by rw [hK', sub_mul, hQ'Q', mul_assoc, hB'Q]
      refine
        { star_A := ?_
          star_B := ?_
          mul_AB := ?_
          mul_BA := ?_
          mul_AQ := ?_
          mul_BQ := ?_
          local_A := isLocal_fromBlocks (hA'loc.mono (by linarith)) hK'loc hKloc
            (hB'loc.mono (by linarith))
          local_B := isLocal_fromBlocks (hB'loc.mono (by linarith)) hKloc hK'loc
            (hA'loc.mono (by linarith)) }
      · rw [star_eq_conjTranspose, fromBlocks_conjTranspose]
        simp only [← star_eq_conjTranspose, hA's, hB's, hKK']
        rw [← hKK', star_star]
      · rw [star_eq_conjTranspose, fromBlocks_conjTranspose]
        simp only [← star_eq_conjTranspose, hA's, hB's, hKK']
        rw [← hKK', star_star]
      · rw [locus_sum, fromBlocks_multiply, ← hQ']
        simp only [e1, e2, e3, e4, add_sub_cancel, sub_add_cancel]
      · rw [locus_sum, fromBlocks_multiply, ← hQ']
        simp only [e1', e2', e3, e4, add_sub_cancel, sub_add_cancel]
      · rw [locus_sum, fromBlocks_multiply, ← hQ']
        simp only [mul_zero, add_zero, zero_add, hA'Q, hB'Q, hKQ, hK'Q]
      · rw [locus_sum, fromBlocks_multiply, ← hQ']
        simp only [mul_zero, add_zero, zero_add, hA'Q, hB'Q, hKQ, hK'Q]
    · intro i
      refine ⟨?_, ?_, ?_⟩
      · rw [star_eq_conjTranspose, fromBlocks_conjTranspose]
        simp only [← star_eq_conjTranspose, star_zero, star_neg, (hT i.succ).star_T]
      · simp only [fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg,
          neg_neg, neg_zero, (hT i.succ).sq_T, fromBlocks_one]
      · rintro (a | a) (b | b) hab
        · exact (hT i.succ).diag_T a b hab
        · exact absurd rfl hab
        · exact absurd rfl hab
        · exact (hT i.succ).diag_T a b fun h0 => hab (by simp [h0])
    · intro i j
      simp only [Commute, SemiconjBy, fromBlocks_multiply, mul_zero, zero_mul, add_zero,
        zero_add, neg_mul, mul_neg, (hTT i.succ j.succ).eq]
    · -- anticommutation
      intro i
      set U := nbhd (C i.succ) (ρ - 4 * r) with hU
      have hT' := hT i.succ
      have hEc : Commute (T i.succ) E := by
        rw [hE, halfNear]
        exact (commute_locus hT'.diag_T _).symm.mul_right
          (((Commute.one_right _).add_right (hTT i.succ 0)).smul_right _)
      have hQ'c : ∀ V, SignCommOn p V 1 (T i.succ) Q' := fun V => by
        rw [hQ']
        exact .of_commute (commute_locus hT'.diag_T _).symm
      have hEV : ∀ V, SignCommOn p V 1 (T i.succ) E := fun V => .of_commute hEc
      have hAi := hA i.succ
      have hB : SignCommOn p (nbhd (C i.succ) (ρ - r)) (-1) (T i.succ) B :=
        h.signCommOn_B hT' hAi fun x hx y hd => by
          simpa using mem_nbhd_of_dist hx hd
      have hS : SignCommOn p (nbhd (C i.succ) (ρ - r)) (-1) (T i.succ) (dual B E) := by
        have h1 := hB.mul_nbhd (t := ρ) h.local_B (by linarith) (hEV _)
        have h2 := ((hEV (nbhd (C i.succ) (ρ - r))).mul_nbhd (t := ρ - r) hEloc (by linarith)
          hB).mul_nbhd (t := ρ) ((hEloc.mul h.local_B).mono (le_of_eq (zero_add r)))
          (by linarith) (hEV _)
        exact (h1.sign (by norm_num)).sub ((h2.sign (by norm_num)).smul _)
      have hSs : SignCommOn p (nbhd (C i.succ) (ρ - r)) (-1) (T i.succ) (star (dual B E)) := by
        rw [hiso.star_dual]
        have h1 := (hEV (nbhd (C i.succ) (ρ - r))).mul_nbhd (t := ρ - r) hEloc (by linarith) hB
        have h2 := ((hEV (nbhd (C i.succ) (ρ - r))).mul_nbhd (t := ρ - r) hEloc (by linarith)
          hB).mul_nbhd (t := ρ) ((hEloc.mul h.local_B).mono (le_of_eq (zero_add r)))
          (by linarith) (hEV _)
        exact (h1.sign (by norm_num)).sub ((h2.sign (by norm_num)).smul _)
      have hA'c : SignCommOn p (nbhd (C i.succ) (ρ - 3 * r)) (-1) (T i.succ) A' := by
        have hm : nbhd (C i.succ) (ρ - 3 * r) ⊆ nbhd (C i.succ) ρ := nbhd_mono _ (by linarith)
        have u1 : SignCommOn p (nbhd (C i.succ) (ρ - 2 * r)) 1 (T i.succ)
            (E * star (dual B E) * A) :=
          SignCommOn.sign (((hEV _).mul_nbhd (t := ρ - r) hEloc (by linarith) hSs).mul_nbhd
            (t := ρ) ((hEloc.mul hSsloc).mono (le_of_eq (zero_add r))) (by linarith) hAi)
            (by norm_num)
        have u2 : SignCommOn p (nbhd (C i.succ) (ρ - 2 * r)) 1 (T i.succ)
            (dual B E * E * A) :=
          SignCommOn.sign (((hS.mono (nbhd_mono _ (show ρ - 2 * r ≤ ρ - r by linarith))).mul_nbhd
            (t := ρ) hSloc (by linarith) (hEV _)).mul_nbhd (t := ρ)
            ((hSloc.mul hEloc).mono (le_of_eq (add_zero r))) (by linarith) hAi) (by norm_num)
        rw [hA', mul_sub, mul_one]
        exact (hAi.mono hm).sub
          (SignCommOn.sign ((hAi.mono hm).mul_nbhd h.local_A (by linarith) (u1.add u2)) (by norm_num))
      have hB'c : SignCommOn p (nbhd (C i.succ) (ρ - r)) (-1) (T i.succ) B' := by
        have hB₁c : SignCommOn p (nbhd (C i.succ) (ρ - r)) (-1) (T i.succ) B₁ := by
          rw [hB₁, sub_mul, one_mul, hsB]
          have v1 := (hEV (nbhd (C i.succ) (ρ - r))).mul_nbhd (t := ρ - r) hEloc (by linarith) hSs
          have v2 := hS.mul_nbhd (t := ρ) hSloc (by linarith) (hEV _)
          exact hB.sub ((v1.sign (by norm_num)).add (v2.sign (by norm_num)))
        have hB₁loc : IsLocal p p r B₁ := by
          rw [hB₁, sub_mul, one_mul, hsB]
          exact h.local_B.sub (((hEloc.mul hSsloc).mono (by linarith)).add
            ((hSloc.mul hEloc).mono (by linarith)))
        rw [hB']
        have v1 := (hQ'c (nbhd (C i.succ) (ρ - r))).mul_nbhd hQ'loc (by linarith) hB₁c
        have v2 := v1.mul_nbhd (t := ρ)
          ((hQ'loc.mul hB₁loc).mono (le_of_eq (zero_add r))) (by linarith) (hQ'c _)
        exact v2.sign (by norm_num)
      have hU3 : U ⊆ nbhd (C i.succ) (ρ - 3 * r) := nbhd_mono _ (by linarith)
      have hU1 : U ⊆ nbhd (C i.succ) (ρ - r) := nbhd_mono _ (by linarith)
      have hKc : SignCommOn p U 1 (T i.succ) K :=
        (hQ'c _).sub (SignCommOn.sign ((hB'c.mono hU1).mul_nbhd hB'loc (by linarith) hA'c)
          (by norm_num))
      have hK'c : SignCommOn p U 1 (T i.succ) K' :=
        (hQ'c _).sub (SignCommOn.sign ((hA'c.mono hU3).mul_nbhd hA'loc (by linarith) hB'c)
          (by norm_num))
      exact signCommOn_fromBlocks (hA'c.mono hU3) hK'c hKc (hB'c.mono hU1)
    · intro x hx
      obtain ⟨i, hi⟩ := hcov x hx.1
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact absurd hi hx.2
      · exact ⟨j, hi⟩

end SignatureFunctional

end TopologicalFour.LTwo
