import Canon.Lemmas.NgDGA.Twist

/-!
# Swap twists and scaling twists

The twist of a crossing of two neighbouring strands `p`, `q` (Ng's formulas for a braid
generator) and the twist that rescales the strands. Both are valid for suitable weights.
-/

namespace NgDGA

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {S T : Type*} [Ring S] [Ring T]

/-- The matrix of the transposition of `p` and `q` less `x` at the place `(p, p)`. -/
def swapMat (p q : ι) (x : S) : Matrix ι ι S := fun i j =>
  (if j = Equiv.swap p q i then 1 else 0) - if i = p ∧ j = p then x else 0

/-- Ring maps carry a swap matrix to a swap matrix. -/
theorem swapMat_map {F : Type*} [FunLike F S T] [RingHomClass F S T] (f : F) (p q : ι) (x : S) :
    (swapMat p q x).map f = swapMat p q (f x) := by
  ext i j
  simp [swapMat, apply_ite f]

variable [Fintype ι]

/-- A swap matrix on the left. -/
theorem swapMat_mul_apply (p q : ι) (x : S) {κ : Type*} (M : Matrix ι κ S) (i : ι) (j : κ) :
    (swapMat p q x * M) i j =
      M (Equiv.swap p q i) j - if i = p then x * M p j else 0 := by
  simp only [Matrix.mul_apply, swapMat, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : i = p <;> simp [h]

/-- A swap matrix on the right. -/
theorem mul_swapMat_apply (p q : ι) (x : S) {κ : Type*} (M : Matrix κ ι S) (i : κ) (j : ι) :
    (M * swapMat p q x) i j =
      M i (Equiv.swap p q j) - if j = p then M i p * x else 0 := by
  have h : ∀ l, (j = Equiv.swap p q l) ↔ (l = Equiv.swap p q j) := fun l => by
    constructor <;> rintro rfl <;> simp
  simp only [Matrix.mul_apply, swapMat, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : j = p <;> simp [h]

/-- The image of a cord under the twist of a crossing. -/
noncomputable def swapVal (R : Type*) [CommRing R] {p q : ι} (hpq : p ≠ q) (x : OffDiag ι) :
    CordAlg R ι :=
  if (x.1.1 = p ∧ x.1.2 = q) ∨ (x.1.1 = q ∧ x.1.2 = p) then
    -FreeAlgebra.ι R (⟨(x.1.2, x.1.1), x.2.symm⟩ : OffDiag ι)
  else
    FreeAlgebra.ι R (⟨(Equiv.swap p q x.1.1, Equiv.swap p q x.1.2),
        (Equiv.swap p q).injective.ne x.2⟩ : OffDiag ι) -
      if h : x.1.1 = p then
        FreeAlgebra.ι R (⟨(q, p), hpq.symm⟩ : OffDiag ι) *
          FreeAlgebra.ι R (⟨(p, x.1.2), h ▸ x.2⟩ : OffDiag ι)
      else if h' : x.1.2 = p then
        FreeAlgebra.ι R (⟨(x.1.1, p), h' ▸ x.2⟩ : OffDiag ι) *
          FreeAlgebra.ι R (⟨(p, q), hpq⟩ : OffDiag ι)
      else 0

/-- The twist of a crossing of the strands `p` and `q`. -/
noncomputable def swapTwist (R : Type*) [CommRing R] {p q : ι} (hpq : p ≠ q) : Twist R ι where
  φ := FreeAlgebra.lift R (swapVal R hpq)
  L := swapMat p q (FreeAlgebra.ι R (⟨(q, p), hpq.symm⟩ : OffDiag ι))
  R' := swapMat p q (FreeAlgebra.ι R (⟨(p, q), hpq⟩ : OffDiag ι))

/-- The conditions on one weight for the twist of a crossing to respect it. -/
def SwapCompatible (α : ι → ι → R) (δ : R) (p q : ι) : Prop :=
  α p q + α q p = δ ∧ ∀ i j, i ≠ j → ¬(i = p ∧ j = q) → ¬(i = q ∧ j = p) →
    α (Equiv.swap p q i) (Equiv.swap p q j) = α i j

/-- The twist of a crossing respects a compatible weighted matrix. -/
theorem swapTwist_map {α : ι → ι → R} {δ : R} {p q : ι} (hpq : p ≠ q)
    (h : SwapCompatible α δ p q) :
    (weighted α δ (FreeAlgebra.ι R)).map (swapTwist R hpq).φ =
      (swapTwist R hpq).L * weighted α δ (FreeAlgebra.ι R) * (swapTwist R hpq).R' := by
  obtain ⟨hsum, hsw⟩ := h
  ext i j
  simp only [swapTwist, mul_swapMat_apply, swapMat_mul_apply, Matrix.map_apply]
  have hδ : algebraMap R (CordAlg R ι) δ = α p q • (1 : CordAlg R ι) + α q p • 1 := by
    rw [← add_smul, hsum, Algebra.algebraMap_eq_smul_one]
  by_cases hip : i = p
  · subst hip
    by_cases hjp : j = i
    · subst hjp
      simp only [weighted, hpq, hpq.symm, ↓reduceDIte, if_true, Equiv.swap_apply_left,
        hδ, map_add, map_smul, map_one, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        mul_one]
      abel
    · by_cases hjq : j = q
      · subst hjq
        simp only [weighted, hpq, hpq.symm, ↓reduceDIte, if_false, if_true,
          Equiv.swap_apply_left, Equiv.swap_apply_right, map_smul, FreeAlgebra.lift_ι_apply,
          swapVal, and_self, true_or, if_true, hδ, mul_add, mul_smul_comm, mul_one, smul_neg]
        abel
      · have hs := hsw i j (Ne.symm hjp) (by simp [hjq]) (by simp [hjp])
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hjp hjq] at hs
        simp [weighted, Ne.symm hjp, Ne.symm hjq, swapVal, hjp, hjq, hpq, smul_sub, hs,
          Equiv.swap_apply_of_ne_of_ne hjp hjq]
  · by_cases hiq : i = q
    · subst hiq
      by_cases hjp : j = p
      · subst hjp
        simp only [weighted, hpq, hpq.symm, ↓reduceDIte, if_false, if_true,
          Equiv.swap_apply_left, Equiv.swap_apply_right, map_smul, FreeAlgebra.lift_ι_apply,
          swapVal, and_self, or_true, if_true, hδ, add_mul, smul_mul_assoc, one_mul, smul_neg,
          sub_zero]
        abel
      · by_cases hjq : j = i
        · subst hjq
          simp [weighted, hjp]
        · have hs := hsw i j (Ne.symm hjq) (by simp [hpq.symm]) (by simp [hjp])
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hjp hjq] at hs
          simp [weighted, Ne.symm hjp, Ne.symm hjq, swapVal, hjp, hjq, hpq.symm, hs,
            Equiv.swap_apply_of_ne_of_ne hjp hjq]
    · by_cases hjp : j = p
      · subst hjp
        have hs := hsw i j hip (by simp [hip]) (by simp [hiq])
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hip hiq] at hs
        simp [weighted, hip, hiq, swapVal, hs, smul_sub,
          Equiv.swap_apply_of_ne_of_ne hip hiq]
      · by_cases hjq : j = q
        · subst hjq
          have hs := hsw i j hiq (by simp [hip]) (by simp [hiq])
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hip hiq] at hs
          simp [weighted, hip, hiq, swapVal, hjp, hs, Equiv.swap_apply_of_ne_of_ne hip hiq]
        · by_cases hij : i = j
          · subst hij
            simp [weighted, hip, Equiv.swap_apply_of_ne_of_ne hip hiq]
          · simp [weighted, hip, hiq, hjp, hjq, hij, swapVal,
              Equiv.swap_apply_of_ne_of_ne hip hiq, Equiv.swap_apply_of_ne_of_ne hjp hjq]

/-- The twist of a crossing is valid for a compatible weight. -/
theorem swapTwist_isValid {w : Weight R ι} {p q : ι} (hpq : p ≠ q)
    (hα : SwapCompatible w.α w.δ p q) (hβ : SwapCompatible w.β w.γ p q) :
    (swapTwist R hpq).IsValid w :=
  ⟨swapTwist_map hpq hα, swapTwist_map hpq hβ⟩

/-- The twist that rescales the strands by units. -/
noncomputable def scaleTwist (v : ι → Rˣ) : Twist R ι where
  φ := FreeAlgebra.lift R fun x =>
    (((v x.1.1 * (v x.1.2)⁻¹ : Rˣ) : R)) • FreeAlgebra.ι R x
  L := Matrix.diagonal fun i => algebraMap R _ (v i : R)
  R' := Matrix.diagonal fun i => algebraMap R _ (((v i)⁻¹ : Rˣ) : R)

/-- A rescaling is valid for every weight. -/
theorem scaleTwist_isValid (w : Weight R ι) (v : ι → Rˣ) : (scaleTwist v).IsValid w := by
  have key : ∀ (α : ι → ι → R) (δ : R),
      (weighted α δ (FreeAlgebra.ι R)).map (scaleTwist v).φ =
        (scaleTwist v).L * weighted α δ (FreeAlgebra.ι R) * (scaleTwist v).R' := by
    intro α δ
    ext i j
    simp only [scaleTwist, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
    by_cases h : i = j
    · subst h
      simp only [weighted_self, AlgHom.commutes, ← map_mul]
      congr 1
      rw [mul_comm (v i : R) δ, mul_assoc, Units.mul_inv, mul_one]
    · simp [weighted_ne _ _ _ h, Algebra.algebraMap_eq_smul_one, smul_smul]
      congr 1
      ring
  exact ⟨key _ _, key _ _⟩

/-- Rescalings multiply pointwise. -/
theorem scaleTwist_mul (v v' : ι → Rˣ) :
    scaleTwist v * scaleTwist v' = scaleTwist (R := R) (v * v') := by
  refine Twist.ext ?_ ?_ ?_
  · ext x
    simp [scaleTwist, smul_smul]
    congr 1
    ring
  · simp only [Twist.mul_L, scaleTwist, Matrix.diagonal_map (map_zero _), AlgHom.commutes,
      Matrix.diagonal_mul_diagonal, ← map_mul, Pi.mul_apply, Units.val_mul, mul_comm]
  · simp only [Twist.mul_R', scaleTwist, Matrix.diagonal_map (map_zero _), AlgHom.commutes,
      Matrix.diagonal_mul_diagonal, ← map_mul, Pi.mul_apply, mul_inv, Units.val_mul]

end NgDGA
