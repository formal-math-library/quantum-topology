/-
The tensor product of two Koszul factorizations given by matrices.
-/
import Canon.Models.FurtherNotions.MatrixFactorization.KoszulCohomology

/-!
# Tensor products of Koszul factorizations

The tensor product of factorizations given by matrices is associative up to the renumbering
`(i, (j, l)) ↦ ((i, j), l)` of the basis, with no sign. So the tensor product of two Koszul
factorizations is the Koszul factorization of the joined sequences, up to a renumbering of the
basis.

## Main definitions

* `FreeFactorization.IsReindexed`: two factorizations that differ by a renumbering of the basis.

## Main results

* `FreeFactorization.IsReindexed.nonempty_cohomologyEquiv`: such factorizations have the same
  cohomology.
* `FreeFactorization.isReindexed_koszul_tensor_koszul`: the tensor product of two Koszul
  factorizations.
-/

open Matrix

namespace FreeFactorization

universe u

variable {R : Type u} [CommRing R] {w w₁ w₂ w₃ w₄ : R}

/-- The factorization `N` is `M` with its basis renumbered: a bijection of the bases keeps the
parities, the degrees and the entries of the differential. The potentials are not compared. -/
def IsReindexed (M : FreeFactorization R w₁) (N : FreeFactorization R w₂) : Prop :=
  ∃ φ : M.ι ≃ N.ι, (∀ x, N.parity (φ x) = M.parity x) ∧ (∀ x, N.deg (φ x) = M.deg x) ∧
    ∀ x y, N.d (φ x) (φ y) = M.d x y

/-- Renumberings compose. -/
theorem IsReindexed.trans {M : FreeFactorization R w₁} {N : FreeFactorization R w₂}
    {P : FreeFactorization R w₃} (h : IsReindexed M N) (h' : IsReindexed N P) :
    IsReindexed M P := by
  obtain ⟨φ, hp, hg, hd⟩ := h
  obtain ⟨ψ, hp', hg', hd'⟩ := h'
  exact ⟨φ.trans ψ, fun x => (hp' _).trans (hp x), fun x => (hg' _).trans (hg x),
    fun x y => (hd' _ _).trans (hd x y)⟩

/-- A renumbering of the basis does not change the cohomology. -/
theorem IsReindexed.nonempty_cohomologyEquiv {M : FreeFactorization R w₁}
    {N : FreeFactorization R w₂} (h : IsReindexed M N) :
    Nonempty (M.Cohomology ≃ₗ[R] N.Cohomology) := by
  obtain ⟨φ, -, -, hd⟩ := h
  let e : (M.ι → R) ≃ₗ[R] (N.ι → R) := LinearEquiv.funCongrLeft R R φ.symm
  have he (v : M.ι → R) : N.d *ᵥ e v = e (M.d *ᵥ v) := by
    funext x
    obtain ⟨x, rfl⟩ := φ.surjective x
    change ∑ y, N.d (φ x) y * v (φ.symm y) = (M.d *ᵥ v) (φ.symm (φ x))
    rw [φ.symm_apply_apply, ← φ.sum_comp]
    exact Finset.sum_congr rfl fun y _ => by rw [hd, φ.symm_apply_apply]
  have hk : (LinearMap.ker M.d.mulVecLin).map e.toLinearMap = LinearMap.ker N.d.mulVecLin := by
    ext z
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply,
      mulVecLin_apply, ← e.map_eq_zero_iff, ← he, e.apply_symm_apply]
  refine ⟨Submodule.Quotient.equiv _ _ (e.ofSubmodules _ _ hk) (Submodule.ext fun z => ?_)⟩
  rw [Submodule.mem_map_equiv]
  change (∃ y, M.d *ᵥ y = e.symm z.1) ↔ ∃ y, N.d *ᵥ y = z.1
  exact ⟨fun ⟨y, hy⟩ => ⟨e y, by rw [he, hy, e.apply_symm_apply]⟩,
    fun ⟨y, hy⟩ => ⟨e.symm y, e.injective (by
      rw [← he, e.apply_symm_apply, hy, e.apply_symm_apply])⟩⟩

/-- The entries of the differential of a tensor product. -/
theorem tensor_d_apply (M : FreeFactorization R w₁) (N : FreeFactorization R w₂)
    (x y : M.ι × N.ι) :
    (M.tensor N).d x y = M.d x.1 y.1 * (1 : Matrix N.ι N.ι R) x.2 y.2 +
      M.sign x.1 y.1 * N.d x.2 y.2 :=
  rfl

/-- The sign matrix of a tensor product is the product of the sign matrices. -/
theorem tensor_sign_apply (M : FreeFactorization R w₁) (N : FreeFactorization R w₂)
    (x y : M.ι × N.ι) : (M.tensor N).sign x y = M.sign x.1 y.1 * N.sign x.2 y.2 := by
  change diagonal (fun z : M.ι × N.ι => if M.parity z.1 + N.parity z.2 = 0 then (1 : R) else -1) x y
    = diagonal _ x.1 y.1 * diagonal _ x.2 y.2
  by_cases h : x = y
  · subst h
    rw [diagonal_apply_eq, diagonal_apply_eq, diagonal_apply_eq]
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 (M.parity x.1) with h₁ | h₁ <;> rcases h01 (N.parity x.2) with h₂ | h₂ <;>
      simp [h₁, h₂, (by decide : (1 : ZMod 2) + 1 = 0)]
  · rw [diagonal_apply_ne _ h]
    by_cases h₁ : x.1 = y.1
    · rw [diagonal_apply_ne _ fun h₂ => h (Prod.ext h₁ h₂), mul_zero]
    · rw [diagonal_apply_ne _ h₁, zero_mul]

/-- A renumbering of the first factor gives one of the tensor product. -/
theorem IsReindexed.tensor_right {M : FreeFactorization R w₁} {N : FreeFactorization R w₂}
    (h : IsReindexed M N) (P : FreeFactorization R w₃) :
    IsReindexed (M.tensor P) (N.tensor P) := by
  obtain ⟨φ, hp, hg, hd⟩ := h
  have hs (x y : M.ι) : N.sign (φ x) (φ y) = M.sign x y := by
    simp only [sign, diagonal_apply, φ.injective.eq_iff, hp]
  refine ⟨φ.prodCongr (Equiv.refl _), fun x => congrArg (· + P.parity x.2) (hp x.1),
    fun x => congrArg (· + P.deg x.2) (hg x.1), fun x y => ?_⟩
  refine (tensor_d_apply N P _ _).trans ((?_ : _ = _).trans (tensor_d_apply M P x y).symm)
  exact congrArg₂ (· + ·) (congrArg (· * _) (hd x.1 y.1)) (congrArg (· * _) (hs x.1 y.1))

/-- The tensor product is associative up to a renumbering of the basis. -/
theorem isReindexed_tensor_assoc (M : FreeFactorization R w₁) (N : FreeFactorization R w₂)
    (P : FreeFactorization R w₃) :
    IsReindexed (M.tensor (N.tensor P)) ((M.tensor N).tensor P) := by
  refine ⟨(Equiv.prodAssoc M.ι N.ι P.ι).symm, fun x => add_assoc _ _ _, fun x => add_assoc _ _ _,
    fun x y => ?_⟩
  have h₁ : (1 : Matrix (N.ι × P.ι) (N.ι × P.ι) R) x.2 y.2 =
      (1 : Matrix N.ι N.ι R) x.2.1 y.2.1 * (1 : Matrix P.ι P.ι R) x.2.2 y.2.2 := by
    rw [← one_kronecker_one]
    rfl
  refine ((tensor_d_apply (M.tensor N) P _ _).trans ?_).trans
    (tensor_d_apply M (N.tensor P) x y).symm
  change (M.tensor N).d (x.1, x.2.1) (y.1, y.2.1) * (1 : Matrix P.ι P.ι R) x.2.2 y.2.2 +
    (M.tensor N).sign (x.1, x.2.1) (y.1, y.2.1) * P.d x.2.2 y.2.2 =
      M.d x.1 y.1 * (1 : Matrix (N.ι × P.ι) (N.ι × P.ι) R) x.2 y.2 +
        M.sign x.1 y.1 * (N.tensor P).d x.2 y.2
  rw [h₁]
  refine (congrArg₂ (· + ·) (congrArg (· * _) (tensor_d_apply M N (x.1, x.2.1) (y.1, y.2.1)))
    (congrArg (· * _) (tensor_sign_apply M N (x.1, x.2.1) (y.1, y.2.1)))).trans
      (Eq.trans ?_ (congrArg (_ + M.sign x.1 y.1 * ·) (tensor_d_apply N P x.2 y.2)).symm)
  ring

/-- A renumbering of a factorization is one of the same factorization with equal data. -/
theorem isReindexed_koszul_of_eq {m : ℕ} {a a' b b' : Fin m → R} {k k' : Fin m → ℤ}
    (ha : a = a') (hb : b = b') (hk : k = k') :
    IsReindexed (koszul m a b k) (koszul m a' b' k') := by
  subst ha hb hk
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Equal data in the last factor give the same tensor product. -/
theorem isReindexed_tensor_rankOne_of_eq (M : FreeFactorization R w) {a a' b b' : R} {k k' : ℤ}
    (ha : a = a') (hb : b = b') (hk : k = k') :
    IsReindexed (M.tensor (rankOne a b k)) (M.tensor (rankOne a' b' k')) := by
  subst ha hb hk
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Leaving out the last entry of a joined sequence leaves it out of the second one. -/
theorem init_append {α : Type*} {m n : ℕ} (a : Fin m → α) (a' : Fin (n + 1) → α) :
    (Fin.init (n := m + n) (Fin.append (n := n + 1) a a') : Fin (m + n) → α) =
      Fin.append a (Fin.init a') := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    exact Fin.append_left a a' i
  · rw [Fin.append_right]
    exact Fin.append_right a a' i.castSucc

/-- The tensor product of two Koszul factorizations is the Koszul factorization of the joined
sequences, with its basis renumbered. -/
theorem isReindexed_koszul_tensor_koszul {m : ℕ} (a b : Fin m → R) (k : Fin m → ℤ) :
    ∀ (n : ℕ) (a' b' : Fin n → R) (k' : Fin n → ℤ),
      IsReindexed ((koszul m a b k).tensor (koszul n a' b' k'))
        (koszul (m + n) (Fin.append a a') (Fin.append b b') (Fin.append k k'))
  | 0, a', b', k' => by
    refine IsReindexed.trans ⟨Equiv.prodPUnit (koszul m a b k).ι, fun x => (add_zero _).symm,
      fun x => (add_zero _).symm, fun x y => ?_⟩ (isReindexed_koszul_of_eq
        (Fin.append_right_nil a a' rfl).symm (Fin.append_right_nil b b' rfl).symm
          (Fin.append_right_nil k k' rfl).symm)
    change (koszul m a b k).d x.1 y.1 = (koszul m a b k).d x.1 y.1 *
      (1 : Matrix Unit Unit R) () () + (koszul m a b k).sign x.1 y.1 * 0
    rw [mul_zero, add_zero, one_apply_eq, mul_one]
  | n + 1, a', b', k' => by
    have h := isReindexed_koszul_tensor_koszul a b k n (Fin.init a') (Fin.init b') (Fin.init k')
    have h₁ := (isReindexed_tensor_assoc (koszul m a b k)
      (koszul n (Fin.init a') (Fin.init b') (Fin.init k'))
      (rankOne (a' (Fin.last n)) (b' (Fin.last n)) (k' (Fin.last n)))).trans
        ((h.trans (isReindexed_koszul_of_eq (init_append a a').symm (init_append b b').symm
          (init_append k k').symm)).tensor_right
            (rankOne (a' (Fin.last n)) (b' (Fin.last n)) (k' (Fin.last n))))
    exact h₁.trans (isReindexed_tensor_rankOne_of_eq _ (Fin.append_right a a' (Fin.last n)).symm
      (Fin.append_right b b' (Fin.last n)).symm (Fin.append_right k k' (Fin.last n)).symm)

end FreeFactorization
