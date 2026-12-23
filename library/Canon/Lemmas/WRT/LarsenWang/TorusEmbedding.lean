import Canon.Lemmas.WRT.LarsenWang.TorusBlocks
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Data.Matrix.Block

/-!
# The algebra of the blocks of a one-holed torus

In an orthonormal basis of blocks, the matrices of two curves crossing once lie in the image of an
injective star homomorphism from the product of one matrix algebra for each length of a block,
the length two first.

## Main definitions

* `WRT.LarsenWang.colourDiag`: the diagonal matrices of a function of the colour.

## Main results

* `WRT.LarsenWang.exists_blockEmbedding`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix
open scoped InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An orthonormal basis gives a star homomorphism from the matrices on its index: that sending
the matrix of an operator in the basis to the operator. -/
lemma exists_starAlgHom_of_orthonormalBasis {N : Type*} [Fintype N] [DecidableEq N]
    (b : OrthonormalBasis N ℂ (EuclideanSpace ℂ n)) :
    ∃ Ψ : Matrix N N ℂ →⋆ₐ[ℂ] Matrix n n ℂ, Function.Injective Ψ ∧
      ∀ (M : Matrix N N ℂ) (x : Matrix n n ℂ),
        (∀ p, Matrix.toEuclideanLin x (b p) = ∑ q, M q p • b q) → Ψ M = x := by
  let U : Matrix n N ℂ := Matrix.of fun i p => b p i
  have h1 : Uᴴ * U = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 b.orthonormal p q,
      PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : U * Uᴴ = 1 := by
    ext i j
    have h := congrArg (fun v : EuclideanSpace ℂ n => v i)
      (b.sum_repr' (EuclideanSpace.single j (1 : ℂ)))
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right, one_mul, PiLp.single_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  refine ⟨{ toFun := fun M => U * M * Uᴴ
            map_one' := by rw [Matrix.mul_one, h2]
            map_mul' := fun M M' => ?_
            map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
            map_add' := fun M M' => by rw [Matrix.mul_add, Matrix.add_mul]
            commutes' := fun s => ?_
            map_star' := fun M => ?_ }, fun M M' h => ?_, fun M x h => ?_⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, h1, Matrix.one_mul]
  · rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h2,
      Algebra.algebraMap_eq_smul_one]
  · simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  · have h' := congrArg (fun X => Uᴴ * X * U) (show U * M * Uᴴ = U * M' * Uᴴ from h)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at h'
    simpa only [Matrix.mul_assoc, h1, Matrix.mul_one] using h'
  · have hx : x * U = U * M := by
      ext i p
      have h' := congrArg (fun v : EuclideanSpace ℂ n => v i) (h p)
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul] at h'
      rw [Matrix.mul_apply, Matrix.mul_apply,
        show ∑ q, U i q * M q p = ∑ q, M q p * b q i from
          Finset.sum_congr rfl fun q _ => mul_comm _ _, ← h']
      rfl
    show U * M * Uᴴ = x
    rw [← hx, Matrix.mul_assoc, h2, Matrix.mul_one]

variable {ι : Type*} (L : ι → ℕ)

/-- The diagonal matrices with a function of the colour, in a block of length two and in blocks
of the lengths `L`. -/
def colourDiag : (ℕ → ℂ) →ₐ[ℂ]
    Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ) :=
  AlgHom.prod
    ((diagonalAlgHom ℂ).comp (AlgHom.pi fun i : Fin 2 => Pi.evalAlgHom ℂ (fun _ : ℕ => ℂ) i))
    (AlgHom.pi fun e => (diagonalAlgHom ℂ).comp
      (AlgHom.pi fun i : Fin (L e) => Pi.evalAlgHom ℂ (fun _ : ℕ => ℂ) i))

/-- The first factor. -/
lemma colourDiag_fst (f : ℕ → ℂ) : (colourDiag L f).1 = diagonal fun i : Fin 2 => f i := rfl

/-- The further factors. -/
lemma colourDiag_snd (f : ℕ → ℂ) (e : ι) :
    (colourDiag L f).2 e = diagonal fun i : Fin (L e) => f i := rfl

/-- **The algebra of the blocks** of two curves crossing once, if some block has length two and
the top colour occurs. -/
theorem exists_blockEmbedding {A : ℂˣ} {m : ℕ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hm : 2 < m) {x y : Matrix n n ℂ}
    (h : IsTorusPair A m (Matrix.toEuclideanLin x) (Matrix.toEuclideanLin y))
    (h2 : ∃ v, v ≠ 0 ∧ Matrix.toEuclideanLin x v = colourValue A (1 : ℕ) • v ∧
      colourProj A m (Matrix.toEuclideanLin x) 2 (Matrix.toEuclideanLin y v) = 0)
    (htop : ∃ v, v ≠ 0 ∧ Matrix.toEuclideanLin x v = colourValue A (m - 1 : ℕ) • v) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → ℕ)
      (J : Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ))
      (Φ : (Matrix (Fin 2) (Fin 2) ℂ × (Π e, Matrix (Fin (L e)) (Fin (L e)) ℂ)) →⋆ₐ[ℂ]
        Matrix n n ℂ),
      Function.Injective Φ ∧ Φ (colourDiag L fun k => colourValue A k) = x ∧ Φ J = y ∧
      J.1 0 1 ≠ 0 ∧
      (∀ e, L e ≠ 2 ∧ L e ≤ m ∧
        (∀ i j : Fin (L e), (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → J.2 e i j = 0) ∧
        ∀ i j : Fin (L e), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → J.2 e i j ≠ 0) ∧
      ∃ e, L e = m := by
  classical
  obtain ⟨mult, ν, c, b, hbx, hby, hc⟩ := h.exists_blockBasis hA (by omega)
  obtain ⟨v, hv0, hv, hv2⟩ := h2
  obtain ⟨w, hw0, hw⟩ := htop
  have hmult2 := mult_two_ne_zero hA h.left hbx (by omega) h.right.isSymmetric hby hc hv hv0 hv2
  set two : Fin (m + 1) := ⟨2, by omega⟩
  obtain ⟨top, htop', hmulttop⟩ := exists_mult_ne_zero hA h.left hbx (by omega) hw hw0
  -- the index of the basis, the blocks of length two first
  let g : (Fin two × Fin (mult two)) ⊕
      (Σ e : {L : Fin (m + 1) // L ≠ two ∧ mult L ≠ 0}, Fin e.1 × Fin (mult e.1)) →
        Σ L : Fin (m + 1), Fin L × Fin (mult L) :=
    Sum.elim (fun q => ⟨two, q⟩) fun q => ⟨q.1.1, q.2⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro (p | ⟨⟨L, hL⟩, p⟩) (q | ⟨⟨L', hL'⟩, q⟩) h <;> simp only [g, Sum.elim_inl,
        Sum.elim_inr, Sigma.mk.injEq] at h
      · rw [eq_of_heq h.2]
      · exact absurd h.1.symm hL'.1
      · exact absurd h.1 hL.1
      · obtain ⟨rfl, h⟩ := h
        rw [eq_of_heq h]
    · rintro ⟨L, k, a⟩
      by_cases hL : L = two
      · subst hL
        exact ⟨Sum.inl (k, a), rfl⟩
      · exact ⟨Sum.inr ⟨⟨L, hL, fun h0 => Fin.elim0 (h0 ▸ a)⟩, k, a⟩, rfl⟩
  let e := (Equiv.ofBijective g hg).symm
  obtain ⟨Ψ, hΨ, hΨeq⟩ := exists_starAlgHom_of_orthonormalBasis (b.reindex e)
  have hb : ∀ p, b.reindex e p = b (g p) := fun p => by
    rw [b.reindex_apply]
    rfl
  let Θ : (Matrix (Fin two) (Fin two) ℂ ×
      (Π e : {L : Fin (m + 1) // L ≠ two ∧ mult L ≠ 0}, Matrix (Fin e.1) (Fin e.1) ℂ)) →⋆ₐ[ℂ]
        Matrix _ _ ℂ :=
    { toFun := fun X => fromBlocks (blockDiagonal fun _ : Fin (mult two) => X.1) 0 0
        (blockDiagonal' fun e => blockDiagonal fun _ : Fin (mult e.1) => X.2 e)
      map_one' := by
        simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply, ← Pi.one_def, blockDiagonal_one,
          blockDiagonal'_one, fromBlocks_one]
      map_mul' := fun X Y => by
        simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, fromBlocks_multiply, Matrix.mul_zero,
          Matrix.zero_mul, add_zero, zero_add, ← blockDiagonal_mul, ← blockDiagonal'_mul]
      map_zero' := by
        simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, ← Pi.zero_def, blockDiagonal_zero,
          blockDiagonal'_zero, fromBlocks_zero]
      map_add' := fun X Y => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, fromBlocks_add, add_zero,
          ← blockDiagonal_add, ← blockDiagonal'_add]
        exact congrArg (fromBlocks _ 0 0) (congrArg blockDiagonal'
          (funext fun e => blockDiagonal_add _ _))
      commutes' := fun s => by
        simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
          Prod.snd_one, Pi.smul_apply, Pi.one_apply, ← Pi.smul_def, ← Pi.one_def,
          blockDiagonal_smul, blockDiagonal'_smul, blockDiagonal_one, blockDiagonal'_one]
        rw [← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
      map_star' := fun X => by
        simp only [star_eq_conjTranspose, Prod.fst_star, Prod.snd_star, Pi.star_apply,
          fromBlocks_conjTranspose, blockDiagonal_conjTranspose, blockDiagonal'_conjTranspose,
          conjTranspose_zero] }
  have hΘ : Function.Injective Θ := fun X Y h => by
    obtain ⟨h1, -, -, h4⟩ := fromBlocks_inj.1 h
    refine Prod.ext (congrFun (blockDiagonal_injective h1) ⟨0, Nat.pos_of_ne_zero hmult2⟩)
      (funext fun e => congrFun (blockDiagonal_injective (congrFun (blockDiagonal'_injective h4) e))
        ⟨0, Nat.pos_of_ne_zero e.2.2⟩)
  -- both operators are blockwise
  have key : ∀ (z : Matrix n n ℂ) (K : ∀ L : Fin (m + 1), Matrix (Fin L) (Fin L) ℂ),
      (∀ L k a, Matrix.toEuclideanLin z (b ⟨L, k, a⟩) = ∑ l, K L l k • b ⟨L, l, a⟩) →
        Ψ (Θ (K two, fun e => K e.1)) = z := by
    intro z K hz
    refine hΨeq _ _ fun p => ?_
    rcases p with ⟨k, a⟩ | ⟨⟨L, hL⟩, k, a⟩ <;> rw [hb, Fintype.sum_sum_type]
    · show Matrix.toEuclideanLin z (b ⟨two, k, a⟩) = _
      rw [hz, Fintype.sum_prod_type]
      simp only [Θ, StarAlgHom.coe_mk', AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply, zero_smul,
        Finset.sum_const_zero, add_zero, blockDiagonal_apply, ite_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hb]
      rfl
    · show Matrix.toEuclideanLin z (b ⟨L, k, a⟩) = _
      rw [hz, Fintype.sum_sigma]
      simp only [Θ, StarAlgHom.coe_mk', AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, fromBlocks_apply₂₂, fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul,
        Finset.sum_const_zero, zero_add, hb]
      rw [Finset.sum_eq_single ⟨L, hL⟩ (fun e _ he => Finset.sum_eq_zero fun q _ => by
        rw [blockDiagonal'_apply_ne _ _ _ he, zero_smul]) (by simp), Fintype.sum_prod_type]
      simp only [blockDiagonal'_apply_eq, blockDiagonal_apply, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
  refine ⟨{L : Fin (m + 1) // L ≠ two ∧ mult L ≠ 0}, inferInstance, fun e => e.1,
    (blockMatrix two (ν two) (c two), fun e => blockMatrix e.1 (ν e.1) (c e.1)),
    Ψ.comp Θ, hΨ.comp hΘ, ?_, key y _ hby, ?_, fun e => ⟨fun he => e.2.1 (Fin.ext he),
      Nat.lt_succ_iff.1 e.1.2, fun i j hij => ?_, fun i j hij => ?_⟩,
    ⟨⟨top, ?_, hmulttop⟩, ?_⟩⟩
  · exact key x (fun L => diagonal fun i => colourValue A (i : ℕ)) fun L k a => by
      rw [hbx, Finset.sum_eq_single k (fun l _ hl => by rw [diagonal_apply_ne _ hl, zero_smul])
        (by simp), diagonal_apply_eq]
  · exact blockMatrix_ne_zero _ _ (hc two hmult2) (Or.inr rfl)
  · exact blockMatrix_eq_zero _ _ _ (by omega) (by omega) (by omega)
  · exact blockMatrix_ne_zero _ _ (hc e.1 e.2.2) (by omega)
  · intro h'
    have h'' := congrArg Fin.val h'
    simp only [two] at h''
    omega
  · show (top : ℕ) = m
    have := top.2
    omega

end WRT.LarsenWang

end
