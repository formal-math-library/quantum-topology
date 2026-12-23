/-
The edge series in coordinates.
-/
import Canon.Lemmas.StableMappingClass.CohFT.RMatrix
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Action
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.PairSum

/-!
# The edge series in coordinates

For a symmetric pairing the symplectic condition makes `E(z', z'')` symmetric and gives
`η⁻¹ - (z' + z'')E(z', z'') = (R⁻¹(z') ⊗ R⁻¹(z''))η⁻¹` coefficient by coefficient.  Hence a
contraction with `η⁻¹`, less the normal class times one with `E`, is a contraction with the
matrix of `R⁻¹ ⊗ R⁻¹`.

## Main definitions

* `StableMappingClass.Recon.pairingMatrix`, `StableMappingClass.Recon.legPairMatrix`: the matrices
  of `η⁻¹` and of `(R⁻¹(z') ⊗ R⁻¹(z''))η⁻¹`.

## Main results

* `StableMappingClass.Recon.pairing_invCoeff_apply`: the adjoint of `R⁻¹(z)` is `R(-z)`.
* `StableMappingClass.Recon.edgeMatrix_symm`: the edge series is symmetric.
* `StableMappingClass.Recon.pairSum_sub_excess_mul`: the contraction identity.
-/

open Finset TensorProduct

noncomputable section

namespace StableMappingClass.Recon

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} (hη : η.Nondegenerate) (R : RMatrix η)
  {r : ℕ} (b : Module.Basis (Fin r) ℂ V)

/-- The matrix of the defect `η⁻¹ - (R⁻¹ ⊗ R⁻¹)η⁻¹`. -/
def defectMatrix (a c : ℕ) (i j : Fin r) : ℂ :=
  (b.tensorProduct b).repr (R.defectCoeff hη a c) (i, j)

/-- The matrix of `η⁻¹`, in degree zero. -/
def pairingMatrix (x y : ℕ × Fin r) : ℂ :=
  if x.1 = 0 ∧ y.1 = 0 then (b.tensorProduct b).repr (η.copairing hη) (x.2, y.2) else 0

/-- The matrix of `(R⁻¹(z') ⊗ R⁻¹(z''))η⁻¹`. -/
def legPairMatrix (x y : ℕ × Fin r) : ℂ :=
  (b.tensorProduct b).repr
    (TensorProduct.map (R.invCoeff x.1) (R.invCoeff y.1) (η.copairing hη)) (x.2, y.2)

omit [FiniteDimensional ℂ V] in
/-- **The adjoint of `R⁻¹(z)` is `R(-z)`.** -/
theorem pairing_invCoeff_apply (k : ℕ) (u w : V) :
    η (R.invCoeff k u) w = (-1 : ℂ) ^ k * η u (PowerSeries.coeff k R.series w) := by
  classical
  -- the symplectic condition at `R⁻¹(z) u` and `w`
  have h1 : ∑ p ∈ antidiagonal k, ∑ q ∈ antidiagonal p.1, (-1 : ℂ) ^ q.2 *
      η (PowerSeries.coeff q.1 R.series (R.invCoeff p.2 u)) (PowerSeries.coeff q.2 R.series w) =
      η (R.invCoeff k u) w := by
    rw [Finset.sum_congr rfl fun p _ => R.symplectic p.1 (R.invCoeff p.2 u) w,
      Finset.sum_eq_single (0, k)]
    · simp
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      exact if_neg fun h0 => hne (Prod.ext h0 (by simp only; omega))
    · simp
  rw [← h1, Finset.sum_sigma']
  calc _ = ∑ x ∈ (antidiagonal k).sigma fun p => antidiagonal p.1,
        (-1 : ℂ) ^ x.1.2 * η (PowerSeries.coeff x.2.1 R.series (R.invCoeff x.2.2 u))
          (PowerSeries.coeff x.1.2 R.series w) := by
        refine Finset.sum_bij' (fun x _ => ⟨(x.2.1 + x.1.2, x.2.2), (x.2.1, x.1.2)⟩)
          (fun x _ => ⟨(x.2.1 + x.1.2, x.2.2), (x.2.1, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_
        all_goals
          rintro ⟨⟨p, q⟩, ⟨a, c⟩⟩ hx
          simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
        · exact ⟨by omega, trivial⟩
        · exact ⟨by omega, trivial⟩
        all_goals
          obtain ⟨h2, h3⟩ := hx
          subst h3
          rfl
    _ = _ := by
        rw [Finset.sum_sigma, Finset.sum_eq_single (0, k)]
        · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_series, invCoeff_zero]
          simp
        · intro p hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          have h2 : ∑ q ∈ antidiagonal p.1, PowerSeries.coeff q.1 R.series (R.invCoeff q.2 u) =
              0 := by
            have h3 := LinearMap.congr_fun (sum_coeff_mul_invCoeff R p.1) u
            rw [if_neg fun h0 => hne (Prod.ext h0 (by simp only; omega)), LinearMap.zero_apply,
              LinearMap.sum_apply] at h3
            simpa [Module.End.mul_apply] using h3
          dsimp only
          rw [← Finset.mul_sum, ← LinearMap.sum_apply, ← map_sum, h2]
          simp
        · simp

/-- A bilinear expression summed over a basis and its dual basis. -/
theorem repr_map_copairing (A B : Module.End ℂ V) (i j : Fin r) :
    (b.tensorProduct b).repr (TensorProduct.map A B (η.copairing hη)) (i, j) =
      ∑ a, b.repr (A (η.dualBasis hη b a)) i * b.repr (B (b a)) j := by
  have h : (dualTensorHomEquiv ℂ V V).symm LinearMap.id =
      ∑ a, b.dualBasis a ⊗ₜ[ℂ] b a := by
    rw [LinearEquiv.symm_apply_eq, map_sum]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    refine (b.sum_repr x).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
    show _ = dualTensorHom ℂ V V (b.dualBasis a ⊗ₜ[ℂ] b a) x
    rw [dualTensorHom_apply, Module.Basis.coe_dualBasis, Module.Basis.coord_apply]
  rw [LinearMap.BilinForm.copairing, h, map_sum, map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
    LinearMap.id_apply, smul_eq_mul, mul_comm]
  refine congrArg (fun t => b.repr (A t) i * _) ?_
  rw [LinearMap.BilinForm.dualBasis, Module.Basis.map_apply]
  rfl

/-- The matrix of `(R⁻¹ ⊗ R⁻¹)η⁻¹` in any basis. -/
theorem legPairMatrix_eq_sum {r' : ℕ} (b' : Module.Basis (Fin r') ℂ V) (hsymm : η.IsSymm)
    (x y : ℕ × Fin r) :
    legPairMatrix hη R b x y = ∑ i, b.repr (R.invCoeff x.1 (b' i)) x.2 *
      b.repr (R.invCoeff y.1 (η.dualBasis hη b' i)) y.2 := by
  have hswap : ∀ φ : V →ₗ[ℂ] V →ₗ[ℂ] ℂ, ∑ a, φ (η.dualBasis hη b a) (b a) =
      ∑ i, φ (b' i) (η.dualBasis hη b' i) := fun φ => by
    have e₁ : ∀ a, η.dualBasis hη b a = ∑ i, η (η.dualBasis hη b a) (η.dualBasis hη b' i) • b' i :=
      fun a => by
        conv_lhs => rw [← b'.sum_repr (η.dualBasis hη b a)]
        refine Finset.sum_congr rfl fun i _ => congrArg (· • b' i) ?_
        rw [hsymm.eq]
        conv_rhs => rw [← b'.sum_repr (η.dualBasis hη b a), map_sum]
        simp only [map_smul, smul_eq_mul, LinearMap.BilinForm.apply_dualBasis_left, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e₂ : ∀ i, η.dualBasis hη b' i = ∑ a, η (η.dualBasis hη b a) (η.dualBasis hη b' i) • b a :=
      fun i => by
        conv_lhs => rw [← b.sum_repr (η.dualBasis hη b' i)]
        refine Finset.sum_congr rfl fun a _ => congrArg (· • b a) ?_
        conv_rhs => rw [← b.sum_repr (η.dualBasis hη b' i), map_sum]
        simp only [map_smul, smul_eq_mul, LinearMap.BilinForm.apply_dualBasis_left, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    conv_lhs => enter [2, a]; rw [e₁ a, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [e₂ i, map_sum]
    simp only [map_smul, LinearMap.smul_apply]
  rw [legPairMatrix, repr_map_copairing]
  exact hswap (LinearMap.mk₂ ℂ (fun u w => b.repr (R.invCoeff x.1 u) x.2 *
    b.repr (R.invCoeff y.1 w) y.2) (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp [mul_assoc]) (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp [mul_left_comm]))

/-- The matrix of `η⁻¹` is that of the legs of degree zero. -/
theorem pairingMatrix_eq (x y : ℕ × Fin r) :
    pairingMatrix hη b x y = defectMatrix hη R b x.1 y.1 x.2 y.2 + legPairMatrix hη R b x y := by
  rw [defectMatrix, legPairMatrix, RMatrix.defectCoeff, pairingMatrix, map_sub, Finsupp.sub_apply,
    sub_add_cancel]
  split_ifs <;> simp

/-- The defect is symmetric. -/
theorem defectMatrix_symm (hsymm : η.IsSymm) (a c : ℕ) (i j : Fin r) :
    defectMatrix hη R b c a j i = defectMatrix hη R b a c i j := by
  have hleg : ∀ (S : RMatrix η) (x y : ℕ × Fin r), legPairMatrix hη S b x y =
      legPairMatrix hη S b y x := fun S x y => by
    rw [legPairMatrix_eq_sum hη S b b hsymm, legPairMatrix, repr_map_copairing]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcop : (b.tensorProduct b).repr (η.copairing hη) (i, j) =
      (b.tensorProduct b).repr (η.copairing hη) (j, i) := by
    have h := hleg R (0, i) (0, j)
    simpa [legPairMatrix, invCoeff_zero, Module.End.one_eq_id] using h
  have e := hleg R (c, j) (a, i)
  simp only [legPairMatrix] at e
  rw [defectMatrix, defectMatrix, RMatrix.defectCoeff, RMatrix.defectCoeff, map_sub, map_sub,
    Finsupp.sub_apply, Finsupp.sub_apply, e]
  refine congrArg (· - _) ?_
  simp only [and_comm (a := c = 0)]
  split_ifs
  · exact hcop.symm
  · simp

/-- **The numerator vanishes at `z' = -z''`.** -/
theorem sum_neg_one_pow_mul_defectMatrix (hsymm : η.IsSymm) (k : ℕ) (i j : Fin r) :
    ∑ p ∈ antidiagonal k, (-1 : ℂ) ^ p.1 * defectMatrix hη R b p.1 p.2 i j = 0 := by
  classical
  have hmap : ∀ p q, (b.tensorProduct b).repr
      (TensorProduct.map (R.invCoeff p) (R.invCoeff q) (η.copairing hη)) (i, j) =
      (-1 : ℂ) ^ q * b.repr (R.invCoeff p (PowerSeries.coeff q R.series (η.dualBasis hη b j))) i :=
    fun p q => by
    have hrepr : ∀ x : V, b.repr x j = η (η.dualBasis hη b j) x := fun x => by
      conv_rhs => rw [← b.sum_repr x, map_sum]
      simp only [map_smul, smul_eq_mul, LinearMap.BilinForm.apply_dualBasis_left, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hsum : ∀ y, y = ∑ a, η (b a) y • η.dualBasis hη b a := fun y => by
      conv_lhs => rw [← (η.dualBasis hη b).sum_repr y]
      refine Finset.sum_congr rfl fun a _ => congrArg (· • _) ?_
      rw [LinearMap.BilinForm.dualBasis_repr_apply, hsymm.eq]
    rw [repr_map_copairing]
    conv_rhs => rw [hsum (PowerSeries.coeff q R.series (η.dualBasis hη b j)), map_sum, map_sum,
      Finsupp.finsetSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, hrepr, hsymm.eq,
      pairing_invCoeff_apply R q]
    ring
  have hS : ∑ p ∈ antidiagonal k, (-1 : ℂ) ^ p.1 * (b.tensorProduct b).repr
      (TensorProduct.map (R.invCoeff p.1) (R.invCoeff p.2) (η.copairing hη)) (i, j) =
      if k = 0 then b.repr (η.dualBasis hη b j) i else 0 := by
    have h := congrArg (fun f : Module.End ℂ V => (-1 : ℂ) ^ k * b.repr (f (η.dualBasis hη b j)) i)
      (sum_invCoeff_mul_coeff R k)
    simp only [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply, Module.End.mul_apply,
      Finset.mul_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) (h.trans ?_)
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [hmap, ← mul_assoc, ← pow_add, hp]
    · split_ifs with hk <;> simp [hk]
  simp only [defectMatrix, RMatrix.defectCoeff, map_sub, Finsupp.sub_apply, mul_sub,
    Finset.sum_sub_distrib, hS]
  rw [sub_eq_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, if_pos rfl, pow_zero, one_mul,
      if_pos ⟨rfl, rfl⟩]
    have h := hmap 0 0
    simpa [invCoeff_zero, coeff_zero_series, Module.End.one_eq_id] using h
  · rw [if_neg hk.ne', Finset.sum_eq_zero]
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [if_neg (by omega), map_zero, Finsupp.zero_apply, mul_zero]

/-- The edge series lowers a power on the first side. -/
theorem edgeMatrix_left (a c : ℕ) (i j : Fin r) :
    edgeMatrix hη R b (a, i) (c + 1, j) =
      defectMatrix hη R b (a + 1) (c + 1) i j - edgeMatrix hη R b (a + 1, i) (c, j) := by
  simp only [edgeMatrix, RMatrix.edgeCoeff, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, defectMatrix]
  rw [Finset.sum_range_succ', add_comm]
  simp only [pow_zero, one_mul, Nat.add_zero, Nat.sub_zero, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun p hp => ?_)
  rw [pow_succ, show a + 1 + (p + 1) = a + 1 + 1 + p by omega,
    show c + 1 - (p + 1) = c - p by omega]
  ring

/-- Without a power on the second side. -/
theorem edgeMatrix_zero_right (a : ℕ) (i j : Fin r) :
    edgeMatrix hη R b (a, i) (0, j) = defectMatrix hη R b (a + 1) 0 i j := by
  simp [edgeMatrix, RMatrix.edgeCoeff, defectMatrix]

/-- Without a power on the first side. -/
theorem edgeMatrix_zero_left (hsymm : η.IsSymm) (c : ℕ) (i j : Fin r) :
    edgeMatrix hη R b (0, i) (c, j) = defectMatrix hη R b 0 (c + 1) i j := by
  have h := sum_neg_one_pow_mul_defectMatrix hη R b hsymm (c + 1) i j
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h
  simp only [pow_zero, one_mul, Nat.sub_zero] at h
  simp only [edgeMatrix, RMatrix.edgeCoeff, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, defectMatrix]
  simp only [defectMatrix] at h
  rw [eq_comm, ← sub_eq_zero, ← h, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun p _ => ?_)
  rw [pow_succ, show 0 + 1 + p = p + 1 by omega, show c + 1 - (p + 1) = c - p by omega]
  ring

/-- **The edge series is symmetric.** -/
theorem edgeMatrix_symm (hsymm : η.IsSymm) (x y : ℕ × Fin r) :
    edgeMatrix hη R b x y = edgeMatrix hη R b y x := by
  obtain ⟨a, i⟩ := x
  obtain ⟨c, j⟩ := y
  induction c generalizing a with
  | zero =>
    rw [edgeMatrix_zero_right, edgeMatrix_zero_left hη R b hsymm, defectMatrix_symm hη R b hsymm]
  | succ c ih =>
    rcases a with _ | a
    · rw [edgeMatrix_zero_left hη R b hsymm, edgeMatrix_zero_right,
        defectMatrix_symm hη R b hsymm]
    · rw [edgeMatrix_left, ih, edgeMatrix_left, defectMatrix_symm hη R b hsymm, sub_sub_cancel]

/-- **The contraction identity**: `η⁻¹` less the normal class times the edge series is
`R⁻¹ ⊗ R⁻¹`, on terms vanishing at large powers on which the normal class raises a power on one
side. -/
theorem pairSum_sub_excess_mul (hsymm : η.IsSymm) {A : Type*} [Ring A] [Algebra ℂ A] (K : ℕ)
    (Ψ : A) (φ : ℕ × Fin r → ℕ × Fin r → A)
    (hφ : ∀ x y, K ≤ x.1 ∨ K ≤ y.1 → φ x y = 0)
    (hΨ : ∀ x y, Ψ * φ x y = φ (x.1 + 1, x.2) y + φ x (y.1 + 1, y.2)) :
    pairSum K (pairingMatrix hη b) φ - Ψ * pairSum K (edgeMatrix hη R b) φ =
      pairSum K (legPairMatrix hη R b) φ := by
  classical
  let E : ℕ → ℕ → Fin r → Fin r → ℂ := fun a c i j => edgeMatrix hη R b (a, i) (c, j)
  have hD : ∀ a c i j, defectMatrix hη R b a c i j =
      (if a = 0 then 0 else E (a - 1) c i j) + (if c = 0 then 0 else E a (c - 1) i j) := by
    intro a c i j
    rcases a with _ | a <;> rcases c with _ | c <;>
      simp only [E, if_true, if_false, Nat.add_one_sub_one, Nat.succ_ne_zero, zero_add, add_zero]
    · simpa using sum_neg_one_pow_mul_defectMatrix hη R b hsymm 0 i j
    · exact (edgeMatrix_zero_left hη R b hsymm c i j).symm
    · exact (edgeMatrix_zero_right hη R b a i j).symm
    · rw [edgeMatrix_left]
      exact (sub_add_cancel _ _).symm
  have hshift : ∀ (G : ℕ → ℂ) (h : ℕ → A), h K = 0 →
      ∑ a ∈ range K, G a • h (a + 1) =
        ∑ a ∈ range K, (if a = 0 then 0 else G (a - 1)) • h a := by
    intro G h hK
    have h1 := Finset.sum_range_succ' (fun a => (if a = 0 then 0 else G (a - 1)) • h a) K
    rw [Finset.sum_range_succ, hK, smul_zero, add_zero] at h1
    rw [h1]
    simp
  have hexp : ∀ (T : ℕ × Fin r → ℕ × Fin r → ℂ) (ψ : ℕ × Fin r → ℕ × Fin r → A),
      pairSum K T ψ = ∑ i, ∑ j, ∑ a ∈ range K, ∑ c ∈ range K, T (a, i) (c, j) • ψ (a, i) (c, j) :=
    fun T ψ => by
      unfold pairSum
      simp only [Finset.sum_product]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm (s := (univ : Finset (Fin r)))]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [← LinearMap.mulLeft_apply ℂ Ψ, map_pairSum]
  simp only [LinearMap.mulLeft_apply, hΨ]
  rw [pairSum_add, hexp, hexp, hexp, hexp, sub_eq_iff_eq_add]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [pairingMatrix_eq hη R b, hD, add_smul, Finset.sum_add_distrib]
  rw [add_comm, Finset.sum_comm (f := fun a c => edgeMatrix hη R b (a, i) (c, j) •
      φ (a + 1, i) (c, j)),
    Finset.sum_congr rfl fun c _ => hshift (fun a => E a c i j) (fun a => φ (a, i) (c, j))
      (hφ _ _ (Or.inl le_rfl)),
    Finset.sum_congr rfl fun a _ => hshift (fun c => E a c i j) (fun c => φ (a, i) (c, j))
      (hφ _ _ (Or.inr le_rfl))]
  rw [Finset.sum_comm (f := fun c a => (if a = 0 then 0 else E (a - 1) c i j) • φ (a, i) (c, j))]

end StableMappingClass.Recon
