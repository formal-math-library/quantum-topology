/-
The partial trace over the second factor of an endomorphism of the tensor square of a module of a
quantum group, twisted by `K_{-2ρ}`.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumInvariant.WeightProj
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant

/-!
# The twisted partial trace of an endomorphism of the tensor square

Let `ρ` be a module of the quantum group of a Cartan datum of finite type, in matrix form, and
let `M` be an endomorphism of its tensor square.  The partial trace over the second factor of
`(1 ⊗ K_{-2ρ}) M` has the entries `∑ x y, K_{-2ρ} y x * M (a, x) (b, y)`.

* `QuantumGroup.twistedTrace_mul_comm`: linear algebra.  If `M` commutes with `A ⊗ B + 1 ⊗ A'`,
  then the partial trace twisted by `G` commutes with `A`, as soon as `B` is invertible and
  commutes with `G`, and `B⁻¹ G` commutes with `A'`.
* `QuantumGroup.twistedTrace_mul_map`: if `M` commutes with the action of the quantum group on
  the tensor square, the twisted partial trace commutes with its action on the module.
* `QuantumGroup.twistedTrace_mulVec_of_isWeightVector`: the value of the twisted partial trace
  on a weight vector `z` with `M (z ⊗ y) = f ν • y ⊗ z` for all `y` of weight `ν`.
* `QuantumGroup.twistedTrace_eq_smul_one`: on an irreducible highest weight module the twisted
  partial trace of such an `M` is a scalar, read off on `z`.
-/

namespace QuantumGroup

open QuantumInvariant
open scoped Kronecker

section LinearAlgebra

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entries of `(A ⊗ 1) * M`. -/
theorem kronecker_one_mul_apply (A : Matrix ι ι K) (M : Matrix (ι × ι) (ι × ι) K) (a x : ι)
    (p : ι × ι) : (A ⊗ₖ (1 : Matrix ι ι K) * M) (a, x) p = ∑ a', A a a' * M (a', x) p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single x (fun x' _ hx' => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx'.symm, mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ x) h), Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
    mul_one]

/-- The entries of `(1 ⊗ B) * M`. -/
theorem one_kronecker_mul_apply (B : Matrix ι ι K) (M : Matrix (ι × ι) (ι × ι) K) (a x : ι)
    (p : ι × ι) : ((1 : Matrix ι ι K) ⊗ₖ B * M) (a, x) p = ∑ x', B x x' * M (a, x') p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun x' _ => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha'.symm, zero_mul, zero_mul])
    (fun h => absurd (Finset.mem_univ a) h)]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]

/-- The entries of `M * (A ⊗ 1)`. -/
theorem mul_kronecker_one_apply (A : Matrix ι ι K) (M : Matrix (ι × ι) (ι × ι) K) (p : ι × ι)
    (b y : ι) : (M * A ⊗ₖ (1 : Matrix ι ι K)) p (b, y) = ∑ b', M p (b', y) * A b' b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single y (fun y' _ hy' => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hy', mul_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ y) h), Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
    mul_one]

/-- The entries of `M * (1 ⊗ B)`. -/
theorem mul_one_kronecker_apply (B : Matrix ι ι K) (M : Matrix (ι × ι) (ι × ι) K) (p : ι × ι)
    (b y : ι) : (M * (1 : Matrix ι ι K) ⊗ₖ B) p (b, y) = ∑ y', M p (b, y') * B y' y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun y' _ => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hb', zero_mul, mul_zero])
    (fun h => absurd (Finset.mem_univ b) h)]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]

/-- The partial trace over the second factor of `(1 ⊗ G) * M`, for an endomorphism `M` of the
tensor square and an endomorphism `G` of the second factor. -/
def twistedTrace (G : Matrix ι ι K) (M : Matrix (ι × ι) (ι × ι) K) : Matrix ι ι K :=
  Matrix.of fun a b => ∑ x, ∑ y, G y x * M (a, x) (b, y)

omit [DecidableEq ι] in
/-- The entries of the twisted partial trace. -/
theorem twistedTrace_apply (G : Matrix ι ι K) (M : Matrix (ι × ι) (ι × ι) K) (a b : ι) :
    twistedTrace G M a b = ∑ x, ∑ y, G y x * M (a, x) (b, y) :=
  rfl

omit [DecidableEq ι] in
/-- The twisted partial trace is additive. -/
theorem twistedTrace_add (G : Matrix ι ι K) (M N : Matrix (ι × ι) (ι × ι) K) :
    twistedTrace G (M + N) = twistedTrace G M + twistedTrace G N := by
  ext a b
  simp only [twistedTrace_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] in
/-- The twisted partial trace of a difference. -/
theorem twistedTrace_sub (G : Matrix ι ι K) (M N : Matrix (ι × ι) (ι × ι) K) :
    twistedTrace G (M - N) = twistedTrace G M - twistedTrace G N := by
  ext a b
  simp only [twistedTrace_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- An endomorphism of the first factor comes out of the partial trace on the left. -/
theorem twistedTrace_kronecker_one_mul (G A : Matrix ι ι K) (M : Matrix (ι × ι) (ι × ι) K) :
    twistedTrace G (A ⊗ₖ (1 : Matrix ι ι K) * M) = A * twistedTrace G M := by
  ext a b
  simp only [twistedTrace_apply, kronecker_one_mul_apply]
  simp only [Matrix.mul_apply, twistedTrace_apply, Finset.mul_sum]
  calc ∑ x, ∑ y, ∑ j, G y x * (A a j * M (j, x) (b, y))
      = ∑ x, ∑ j, ∑ y, G y x * (A a j * M (j, x) (b, y)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ y, G y x * (A a j * M (j, x) (b, y)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring

/-- An endomorphism of the first factor comes out of the partial trace on the right. -/
theorem twistedTrace_mul_kronecker_one (G A : Matrix ι ι K) (M : Matrix (ι × ι) (ι × ι) K) :
    twistedTrace G (M * A ⊗ₖ (1 : Matrix ι ι K)) = twistedTrace G M * A := by
  ext a b
  simp only [twistedTrace_apply, mul_kronecker_one_apply]
  simp only [Matrix.mul_apply, twistedTrace_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ x, ∑ y, ∑ j, G y x * (M (a, x) (j, y) * A j b)
      = ∑ x, ∑ j, ∑ y, G y x * (M (a, x) (j, y) * A j b) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ y, G y x * (M (a, x) (j, y) * A j b) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring

/-- An endomorphism of the second factor on the left of `M` is absorbed by the twist. -/
theorem twistedTrace_one_kronecker_mul (G B : Matrix ι ι K) (M : Matrix (ι × ι) (ι × ι) K) :
    twistedTrace G ((1 : Matrix ι ι K) ⊗ₖ B * M) = twistedTrace (G * B) M := by
  ext a b
  simp only [twistedTrace_apply, one_kronecker_mul_apply]
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ x, ∑ y, ∑ j, G y x * (B x j * M (a, j) (b, y))
      = ∑ x, ∑ j, ∑ y, G y x * (B x j * M (a, j) (b, y)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ y, G y x * (B x j * M (a, j) (b, y)) := Finset.sum_comm
    _ = ∑ j, ∑ y, ∑ x, G y x * (B x j * M (a, j) (b, y)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring

/-- An endomorphism of the second factor on the right of `M` moves around the partial trace. -/
theorem twistedTrace_mul_one_kronecker (G B : Matrix ι ι K) (M : Matrix (ι × ι) (ι × ι) K) :
    twistedTrace G (M * (1 : Matrix ι ι K) ⊗ₖ B) = twistedTrace (B * G) M := by
  ext a b
  simp only [twistedTrace_apply, mul_one_kronecker_apply]
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ x, ∑ y, ∑ j, G y x * (M (a, x) (b, j) * B j y)
      = ∑ x, ∑ j, ∑ y, G y x * (M (a, x) (b, j) * B j y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring

/-- The partial trace of `M`, twisted by `G`, commutes with `A` when `M` commutes with
`A ⊗ B + 1 ⊗ A'`, `B` is invertible and commutes with `G`, and `B⁻¹ G` commutes with `A'`. -/
theorem twistedTrace_mul_comm {G A A' B B' : Matrix ι ι K} {M : Matrix (ι × ι) (ι × ι) K}
    (hBB' : B * B' = 1) (hGB : B' * G * B = G) (hGA : B' * G * A' = A' * B' * G)
    (hM : M * (A ⊗ₖ B + (1 : Matrix ι ι K) ⊗ₖ A') = (A ⊗ₖ B + (1 : Matrix ι ι K) ⊗ₖ A') * M) :
    twistedTrace G M * A = A * twistedTrace G M := by
  have h1 : A ⊗ₖ (1 : Matrix ι ι K) = A ⊗ₖ B * (1 : Matrix ι ι K) ⊗ₖ B' := by
    rw [← Matrix.mul_kronecker_mul, mul_one, hBB']
  have h2 : A ⊗ₖ B = A ⊗ₖ (1 : Matrix ι ι K) * (1 : Matrix ι ι K) ⊗ₖ B := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have h3 : M * A ⊗ₖ (1 : Matrix ι ι K) =
      A ⊗ₖ (1 : Matrix ι ι K) * ((1 : Matrix ι ι K) ⊗ₖ B * M) * (1 : Matrix ι ι K) ⊗ₖ B' +
        (1 : Matrix ι ι K) ⊗ₖ A' * M * (1 : Matrix ι ι K) ⊗ₖ B' -
          M * (1 : Matrix ι ι K) ⊗ₖ (A' * B') := by
    have h4 : (1 : Matrix ι ι K) ⊗ₖ (A' * B') =
        (1 : Matrix ι ι K) ⊗ₖ A' * (1 : Matrix ι ι K) ⊗ₖ B' := by
      rw [← Matrix.mul_kronecker_mul, mul_one]
    rw [h4, ← mul_assoc (A ⊗ₖ (1 : Matrix ι ι K)), ← h2, ← add_mul, ← add_mul, ← hM, h1]
    noncomm_ring
  rw [← twistedTrace_mul_kronecker_one, h3, twistedTrace_sub, twistedTrace_add,
    twistedTrace_mul_one_kronecker, twistedTrace_mul_one_kronecker,
    twistedTrace_mul_one_kronecker, twistedTrace_kronecker_one_mul,
    twistedTrace_one_kronecker_mul, twistedTrace_one_kronecker_mul, hGB, hGA, mul_assoc,
    add_sub_cancel_right]

/-- The partial trace on a vector `z` such that `M (z ⊗ y) = Λ y ⊗ z` for all `y`. -/
theorem twistedTrace_mulVec_of_forall {G Λ : Matrix ι ι K} {M : Matrix (ι × ι) (ι × ι) K}
    {z : ι → K}
    (h : ∀ y : ι → K, M.mulVec (fun p => z p.1 * y p.2) = fun p => Λ.mulVec y p.1 * z p.2) :
    (twistedTrace G M).mulVec z = Λ.mulVec (G.mulVec z) := by
  have hentry : ∀ a x y, ∑ b, M (a, x) (b, y) * z b = Λ a y * z x := by
    intro a x y
    have h1 := congrFun (h (Pi.single y 1)) (a, x)
    rw [Matrix.mulVec_single_one] at h1
    rw [← show Λ.col y a * z x = Λ a y * z x from rfl, ← h1, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single y (fun y' _ hy' => by
      rw [Pi.single_eq_of_ne hy', mul_zero, mul_zero]) (fun h => absurd (Finset.mem_univ y) h),
      Pi.single_eq_same, mul_one]
  funext a
  simp only [Matrix.mulVec, dotProduct, twistedTrace_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ b, ∑ x, ∑ y, G y x * M (a, x) (b, y) * z b
      = ∑ x, ∑ b, ∑ y, G y x * M (a, x) (b, y) * z b := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ b, G y x * M (a, x) (b, y) * z b :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, G y x * (Λ a y * z x) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← hentry a x y, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ y, ∑ x, G y x * (Λ a y * z x) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

end LinearAlgebra

section Module

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

omit [DecidableEq I] in
/-- In finite type the pairing of `α_i - 2ρ` with the simple root `α_i` vanishes. -/
theorem pairing_single_sub_twoRho (hC : C.IsFiniteType) (i : I) :
    (RootDatum.rootLattice C).pairing i (Finsupp.single i 1 - C.twoRho) = 0 := by
  classical
  have h1 := hC.form_twoRho_simpleRoot i
  rw [LatticeDatum.rootLattice_pairing, map_sub, CartanDatum.weight_single,
    CartanDatum.weight_apply, Finsupp.sum_fintype _ _ (fun j => by simp)]
  unfold CartanDatum.form at h1
  rw [h1]
  have h2 : C.simpleRoot i i = 2 := C.cartan_diag i
  rw [h2]
  ring

/-- In finite type `K_{α_i - 2ρ}` commutes with `E_i`. -/
theorem K_single_sub_twoRho_mul_E (hC : C.IsFiniteType) (i : I) :
    Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1 - C.twoRho) *
        Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i =
      Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i *
        Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1 - C.twoRho) := by
  rw [Uq.K_mul_E, pairing_single_sub_twoRho C hC, zpow_zero, Units.val_one, one_smul]

/-- In finite type `K_{α_i - 2ρ}` commutes with `F_i`. -/
theorem K_single_sub_twoRho_mul_F (hC : C.IsFiniteType) (i : I) :
    Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1 - C.twoRho) *
        Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i =
      Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i *
        Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1 - C.twoRho) := by
  rw [Uq.K_mul_F, pairing_single_sub_twoRho C hC, neg_zero, zpow_zero, Units.val_one, one_smul]

variable {C s ρ}

/-- The twisted partial trace of a matrix that commutes with the `K_γ ⊗ K_γ` commutes with the
`K_γ`. -/
theorem twistedTrace_mul_K {M : Matrix (ι × ι) (ι × ι) K}
    (hK : ∀ γ, M * tensorK C s ρ γ = tensorK C s ρ γ * M) (γ : I →₀ ℤ) :
    twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M *
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) =
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) *
        twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M := by
  refine twistedTrace_mul_comm (A' := 0)
    (B := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ))
    (B' := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-γ))) ?_ ?_ ?_ ?_
  · rw [← map_mul, Uq.K_mul_K_neg, map_one]
  · rw [← map_mul, ← map_mul, Uq.K_mul_K, Uq.K_mul_K]
    congr 2
    abel
  · rw [mul_zero, zero_mul, zero_mul]
  · rw [Matrix.kronecker_zero, add_zero]
    exact hK γ

/-- The twisted partial trace of a matrix that commutes with the action of the `F_i` on the
tensor square commutes with the `F_i`. -/
theorem twistedTrace_mul_F (hC : C.IsFiniteType) {M : Matrix (ι × ι) (ι × ι) K}
    (hF : ∀ i, M * tensorF C s ρ i = tensorF C s ρ i * M) (i : I) :
    twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M *
        ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) =
      ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) *
        twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M := by
  refine twistedTrace_mul_comm
    (A' := ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i))
    (B := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)))
    (B' := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))) ?_ ?_ ?_ ?_
  · rw [← map_mul, Uq.K_neg_mul_K, map_one]
  · rw [← map_mul, ← map_mul, Uq.K_mul_K, Uq.K_mul_K]
    congr 2
    abel
  · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, Uq.K_mul_K, mul_assoc, Uq.K_mul_K,
      ← sub_eq_add_neg, K_single_sub_twoRho_mul_F C s hC]
  · exact hF i

/-- The twisted partial trace of a matrix that commutes with the action of the `E_i` and of the
`K_γ` on the tensor square commutes with the `E_i`. -/
theorem twistedTrace_mul_E (hC : C.IsFiniteType) {M : Matrix (ι × ι) (ι × ι) K}
    (hE : ∀ i, M * tensorE C s ρ i = tensorE C s ρ i * M)
    (hK : ∀ γ, M * tensorK C s ρ γ = tensorK C s ρ γ * M) (i : I) :
    twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M *
        ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) =
      ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) *
        twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M := by
  have key : twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M *
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
        Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) =
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
        Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) *
      twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M := by
    refine twistedTrace_mul_comm
      (A' := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
        Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i))
      (B := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)))
      (B' := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)))
      ?_ ?_ ?_ ?_
    · rw [← map_mul, Uq.K_neg_mul_K, map_one]
    · rw [← map_mul, ← map_mul, Uq.K_mul_K, Uq.K_mul_K]
      congr 2
      abel
    · have hU : Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1) *
          Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho) *
          (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
            Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) =
          Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
            Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i *
            Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1) *
            Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho) := by
        calc _ = Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
                (Finsupp.single i 1 + -C.twoRho + -Finsupp.single i 1) *
              Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i := by
              rw [← mul_assoc, Uq.K_mul_K, Uq.K_mul_K]
          _ = Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
                (-Finsupp.single i 1 + (Finsupp.single i 1 - C.twoRho)) *
              Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i := by
              congr 2
              abel
          _ = Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
              (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i *
                Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
                  (Finsupp.single i 1 - C.twoRho)) := by
              rw [← Uq.K_mul_K, mul_assoc, K_single_sub_twoRho_mul_E C s hC]
          _ = _ := by
              rw [sub_eq_add_neg, ← Uq.K_mul_K]
              simp only [mul_assoc]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hU]
    · have hprod : ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
            Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι ι K) ⊗ₖ
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
              Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) =
          tensorK C s ρ (-Finsupp.single i 1) * tensorE C s ρ i := by
        unfold tensorK tensorE
        rw [mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
          ← map_mul, ← map_mul, Uq.K_neg_mul_K, map_one]
      rw [hprod, ← mul_assoc, hK, mul_assoc, hE, mul_assoc]
  have hE' : Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i =
      Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1) *
        (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
          Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) := by
    rw [← mul_assoc, Uq.K_mul_K_neg, one_mul]
  calc twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M *
        ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)
      = twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
            Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) := by
        rw [mul_assoc, ← map_mul, ← hE']
    _ = ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) *
          (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
            Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) *
          twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M) := by
        rw [twistedTrace_mul_K hK, mul_assoc, key]
    _ = _ := by rw [← mul_assoc, ← map_mul, ← hE']

/-- The twisted partial trace of a matrix that commutes with the action of the quantum group on
the tensor square commutes with the action of the quantum group. -/
theorem twistedTrace_mul_map (hC : C.IsFiniteType) {M : Matrix (ι × ι) (ι × ι) K}
    (hE : ∀ i, M * tensorE C s ρ i = tensorE C s ρ i * M)
    (hF : ∀ i, M * tensorF C s ρ i = tensorF C s ρ i * M)
    (hK : ∀ γ, M * tensorK C s ρ γ = tensorK C s ρ γ * M)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M * ρ u =
      ρ u * twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) M := by
  induction u using Uq.induction_on with
  | algebraMap r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, one_mul]
  | E i => exact twistedTrace_mul_E hC hE hK i
  | F i => exact twistedTrace_mul_F hC hF i
  | K μ => exact twistedTrace_mul_K hK μ
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  | mul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]

/-- If `M (z ⊗ y) = f ν • y ⊗ z` for every vector `y` of weight `ν`, in a module that is the sum
of its weight spaces, then `M (z ⊗ y) = Λ y ⊗ z` for all `y`, for a matrix `Λ` that acts on the
vectors of weight `ν` by the scalar `f ν`. -/
theorem exists_matrix_mulVec_tensor (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {M : Matrix (ι × ι) (ι × ι) K} {z : ι → K} (hz0 : z ≠ 0) (f : (I → ℤ) → K)
    (hM : ∀ (ν : I → ℤ) (y : ι → K), IsWeightVector C s ρ ν y →
      M.mulVec (fun p => z p.1 * y p.2) = f ν • fun p : ι × ι => y p.1 * z p.2) :
    ∃ Λ : Matrix ι ι K,
      (∀ y : ι → K, M.mulVec (fun p => z p.1 * y p.2) = fun p => Λ.mulVec y p.1 * z p.2) ∧
        ∀ (ν : I → ℤ) (y : ι → K), IsWeightVector C s ρ ν y → Λ.mulVec y = f ν • y := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, z x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hz0 (funext h)
  set Λ : Matrix ι ι K := Matrix.of fun a y => (∑ b, M (a, x₀) (b, y) * z b) / z x₀ with hΛdef
  have hΛ : ∀ (y : ι → K) (a : ι),
      Λ.mulVec y a = M.mulVec (fun p => z p.1 * y p.2) (a, x₀) / z x₀ := by
    intro y a
    simp only [Matrix.mulVec, dotProduct, hΛdef, Matrix.of_apply, Fintype.sum_prod_type,
      Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y' _ => by ring
  have hwt : ∀ (ν : I → ℤ) (y : ι → K), IsWeightVector C s ρ ν y → Λ.mulVec y = f ν • y := by
    intro ν y hy
    funext a
    rw [hΛ, hM ν y hy, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_assoc,
      mul_div_assoc, div_self hx₀, mul_one]
  refine ⟨Λ, fun y => ?_, hwt⟩
  have hy : y ∈ ⨆ μ, weightVectors C s ρ μ := by
    rw [hW]
    exact Submodule.mem_top
  induction hy using Submodule.iSup_induction' with
  | mem ν y hy =>
    rw [hM ν y hy, hwt ν y hy]
    funext p
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  | zero =>
    have h0 : (fun p : ι × ι => z p.1 * (0 : ι → K) p.2) = 0 := by
      funext p
      simp
    rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero]
    funext p
    simp
  | add y y' _ _ h h' =>
    have h0 : (fun p : ι × ι => z p.1 * (y + y') p.2) =
        (fun p : ι × ι => z p.1 * y p.2) + fun p : ι × ι => z p.1 * y' p.2 := by
      funext p
      simp [mul_add]
    rw [h0, Matrix.mulVec_add, h, h', Matrix.mulVec_add]
    funext p
    simp [add_mul]

/-- The twisted partial trace on a weight vector `z` with `M (z ⊗ y) = f ν • y ⊗ z` for every
vector `y` of weight `ν`. -/
theorem twistedTrace_mulVec_of_isWeightVector (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {G : Matrix ι ι K} {M : Matrix (ι × ι) (ι × ι) K} {z : ι → K} (f : (I → ℤ) → K) {κ : I → ℤ}
    (hz : IsWeightVector C s ρ κ z) {g : K} (hG : G.mulVec z = g • z)
    (hM : ∀ (ν : I → ℤ) (y : ι → K), IsWeightVector C s ρ ν y →
      M.mulVec (fun p => z p.1 * y p.2) = f ν • fun p : ι × ι => y p.1 * z p.2) :
    (twistedTrace G M).mulVec z = (f κ * g) • z := by
  by_cases hz0 : z = 0
  · rw [hz0, Matrix.mulVec_zero, smul_zero]
  obtain ⟨Λ, hΛ, hΛwt⟩ := exists_matrix_mulVec_tensor hW hz0 f hM
  rw [twistedTrace_mulVec_of_forall hΛ, hG, Matrix.mulVec_smul, hΛwt κ z hz, smul_smul, mul_comm]

/-- An endomorphism of an irreducible highest weight module that has an eigenvector is a
scalar. -/
theorem eq_smul_one_of_mul_map {wt : I → ℤ}
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt) {X : Matrix ι ι K}
    (hX : ∀ u, X * ρ u = ρ u * X) {z : ι → K} (hz0 : z ≠ 0) {c : K}
    (hXz : X.mulVec z = c • z) : X = c • (1 : Matrix ι ι K) := by
  obtain ⟨a, -⟩ : ∃ a, z a ≠ 0 := by
    by_contra h
    push Not at h
    exact hz0 (funext h)
  refine matrix_ext_of_mulVec fun t => ?_
  obtain ⟨u, rfl⟩ := (hρ.2 a).2 z hz0 (fun b hb => absurd rfl hb) t (fun b hb => absurd rfl hb)
  rw [Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec, hXz, Matrix.mulVec_smul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **The twisted partial trace is a scalar.**  Let `M` be an endomorphism of the tensor square
of an irreducible highest weight module that commutes with the action of the quantum group, and
let `z` be a vector of weight `κ`, not zero, such that `M (z ⊗ y) = f ν • y ⊗ z` for every
vector `y` of weight `ν`.  Then the partial trace over the second factor of `(1 ⊗ K_{-2ρ}) M`
is the scalar `f κ * v ^ (-(2ρ, κ))`. -/
theorem twistedTrace_eq_smul_one (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {wt : I → ℤ}
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt) (hC : C.IsFiniteType)
    {M : Matrix (ι × ι) (ι × ι) K}
    (hE : ∀ i, M * tensorE C s ρ i = tensorE C s ρ i * M)
    (hF : ∀ i, M * tensorF C s ρ i = tensorF C s ρ i * M)
    (hK : ∀ γ, M * tensorK C s ρ γ = tensorK C s ρ γ * M)
    (f : (I → ℤ) → K) {κ : I → ℤ} {z : ι → K} (hz0 : z ≠ 0) (hz : IsWeightVector C s ρ κ z)
    (hM : ∀ (ν : I → ℤ) (y : ι → K), IsWeightVector C s ρ ν y →
      M.mulVec (fun p => z p.1 * y p.2) = f ν • fun p : ι × ι => y p.1 * z p.2) (a b : ι) :
    ∑ x, ∑ y, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) y x *
        M (a, x) (b, y) =
      f κ * ((s ^ (-(C.index * C.form C.twoRho κ)) : Kˣ) : K) * (1 : Matrix ι ι K) a b := by
  have hG : (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))).mulVec z =
      ((s ^ (-(C.index * C.form C.twoRho κ)) : Kˣ) : K) • z := by
    rw [K_mulVec_of_mem_weightVectors hz, ← zpow_mul]
    congr 3
    unfold CartanDatum.form
    simp only [Finsupp.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
  have h1 := twistedTrace_mulVec_of_isWeightVector (hρ.iSup_weightVectors_eq_top hq) f hz hG hM
  have h2 := eq_smul_one_of_mul_map hρ (twistedTrace_mul_map hC hE hF hK) hz0 h1
  have h3 := congrFun (congrFun h2 a) b
  rw [twistedTrace_apply] at h3
  rw [h3, Matrix.smul_apply, smul_eq_mul]

end Module

end QuantumGroup
