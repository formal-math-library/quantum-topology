/-
The quantum invariant of a framed link coloured by the vector representation of the symplectic
quantum group.
-/
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.MixedLemmas.YangBaxter.UniversalBraiding

/-!
# The vector representation: the quantum invariant of a framed link

The state sum `YangBaxter.vectorFramedInvariant` of the closed formula for the braiding of the
vector representation is the quantum invariant of the closed braid, every component being coloured
by the vector representation.

In the quantum invariant the first letter of a braid word acts first, in the state sum the last
one.  This makes no difference, because the braiding is symmetric up to a rescaling of the basis.

## Main results

* `MixedLemmas.VectorRep.vectorFramedInvariant_eq_trace`: the state sum as a trace in which the
  first letter acts first.
* `MixedLemmas.VectorRep.isLinkValue_iff`: the quantum invariant of `sp_{2n}` is the state sum.
-/

open Matrix QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue YangBaxter

open scoped Kronecker Manifold

namespace MixedLemmas.VectorRep

section Reverse

variable {K : Type*} [Field K] {N n : ℕ}

/-- The operator of a word for the transposed matrix, in which the first letter acts first, is
the transpose of the matrix of the word, in which the last letter acts first. -/
theorem transpose_wordOp_transpose (c : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (w : List (Fin (n - 1) × Bool)) : (wordOp cᵀ w)ᵀ = wordMatrix c c⁻¹ n w := by
  induction w with
  | nil => exact transpose_one
  | cons l w ih =>
    have hl : siteOp l.1 (if l.2 then cᵀ else cᵀ⁻¹)ᵀ = letterMatrix c c⁻¹ n l := by
      obtain ⟨i, b⟩ := l
      ext f g
      cases b
      · rw [if_neg Bool.false_ne_true, transpose_nonsing_inv, transpose_transpose]
        rfl
      · rfl
    rw [wordOp, transpose_mul, ih, siteOp_transpose, hl, wordMatrix, wordMatrix, List.map_cons,
      List.prod_cons]

variable (ε : ℤˣ) {q : K} (hq : q ≠ 0)
include hq

/-- The coefficients of the invariant vector are not zero. -/
theorem vectorWeight_ne_zero (i : Fin N) : vectorWeight ε N q i ≠ 0 := by
  rw [vectorWeight]
  split_ifs
  · exact one_ne_zero
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [zpow_ne_zero _ hq]

/-- The braiding is symmetric up to a rescaling of the basis. -/
theorem kronecker_mul_vectorBraiding_transpose :
    (diagonal (vectorWeight ε N q) ⊗ₖ diagonal (vectorWeight ε N q)) * (vectorBraiding ε N q)ᵀ =
      vectorBraiding ε N q *
        (diagonal (vectorWeight ε N q) ⊗ₖ diagonal (vectorWeight ε N q)) := by
  rw [diagonal_kronecker_diagonal]
  ext p r
  obtain ⟨c, d⟩ := p
  obtain ⟨a, b⟩ := r
  have key : ∀ {u v x y z x' y' z' : K}, u * x = x' * v → u * y = y' * v → u * z = z' * v →
      u * (x + y - z) = (x' + y' - z') * v := fun h1 h2 h3 => by
    linear_combination h1 + h2 - h3
  have hrev : ∀ a b : Fin N, b = a.rev ↔ a = b.rev := fun a b => by rw [eq_comm, Fin.rev_eq_iff]
  rw [diagonal_mul, mul_diagonal, transpose_apply]
  refine key ?_ ?_ ?_
  · by_cases h : a = d ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h
      rcases eq_or_ne a b with rfl | h
      · simp [mul_comm]
      · simp [h, h.symm, hrev b a, mul_comm]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2.symm, h'.1.symm⟩, mul_zero, zero_mul]
  · by_cases h : (a, b) = (c, d)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact mul_comm _ _
    · rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.1.symm, mul_zero, zero_mul]
  · have hlt : d = c.rev → a = b.rev → (c < b ↔ a < d) := fun h1 h2 => by
      rw [h1, h2, Fin.rev_lt_rev]
    by_cases h : b = a.rev ∧ c = d.rev ∧ a < d
    · rw [if_pos h, if_pos ⟨(hrev _ _).2 h.2.1, (hrev _ _).2 h.1,
        (hlt ((hrev _ _).2 h.2.1) ((hrev _ _).2 h.1)).2 h.2.2⟩]
      have h1 := vectorWeight_ne_zero ε hq a
      have h2 := vectorWeight_ne_zero ε hq c
      field_simp
    · rw [if_neg h, if_neg fun h' => h ⟨(hrev _ _).2 h'.2.1, (hrev _ _).2 h'.1,
        (hlt h'.1 h'.2.1).1 h'.2.2⟩, mul_zero, zero_mul]

/-- The state sum as a trace in which the first letter of the word acts first. -/
theorem vectorFramedInvariant_eq_trace (w : List (Fin (n - 1) × Bool)) :
    vectorFramedInvariant ε N q n w =
      (powOp (diagonal fun a => q ^ (-vectorRho ε N a)) *
        wordOp (vectorBraiding ε N q) w : Matrix (Fin n → Fin N) (Fin n → Fin N) K).trace := by
  have hw : ∀ i, vectorWeight ε N q i ≠ 0 := vectorWeight_ne_zero ε hq
  have h1 : (diagonal fun i => (vectorWeight ε N q i)⁻¹) * diagonal (vectorWeight ε N q) = 1 := by
    simp [hw]
  have h2 : diagonal (vectorWeight ε N q) * (diagonal fun i => (vectorWeight ε N q i)⁻¹) = 1 := by
    simp [hw]
  have h3 : (tensorPow n (diagonal (vectorWeight ε N q)) *
      powOp (diagonal fun a => q ^ (-vectorRho ε N a)) : Matrix (Fin n → Fin N) _ K) =
      powOp (diagonal fun a => q ^ (-vectorRho ε N a)) *
        tensorPow n (diagonal (vectorWeight ε N q)) := by
    change tensorPow n _ * tensorPow n _ = tensorPow n _ * tensorPow n _
    rw [tensorPow_mul, tensorPow_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  rw [← trace_eq_of_mul_eq_mul (P := tensorPow n (diagonal (vectorWeight ε N q)))
    (Q := tensorPow n (diagonal fun i => (vectorWeight ε N q i)⁻¹))
    (A := powOp (diagonal fun a => q ^ (-vectorRho ε N a)) * wordOp (vectorBraiding ε N q)ᵀ w)
    (by rw [tensorPow_mul, h1, tensorPow_one]) (by rw [tensorPow_mul, h2, tensorPow_one])
    (by rw [← Matrix.mul_assoc, h3, Matrix.mul_assoc, tensorPow_mul_wordOp h1 h2
      (kronecker_mul_vectorBraiding_transpose ε hq), Matrix.mul_assoc])]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hp : (powOp (diagonal fun a => q ^ (-vectorRho ε N a)) : Matrix (Fin n → Fin N) _ K) =
      diagonal fun f => ∏ j, q ^ (-vectorRho ε N (f j)) := by
    ext f f'
    rcases eq_or_ne f f' with rfl | h
    · simp [powOp_apply]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      rw [powOp_apply, diagonal_apply_ne _ h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (diagonal_apply_ne _ hj)
  rw [hp, diag_apply, diagonal_mul, mul_comm, ← transpose_wordOp_transpose, transpose_apply]

end Reverse

variable {k : Type*} [Field k] {S : ClassicalSeries} {n : ℕ} {s : kˣ}

/-- **The quantum invariant of a framed link coloured by the vector representation** is the state
sum of the closed formula for the braiding. -/
theorem isLinkValue_iff (hS : S ≠ ClassicalSeries.A) (hn : S.minParam ≤ n)
    (hs : ¬ IsOfFinOrder s) {m r : ℕ} {w : List (Fin (r - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (h : Braid.IsFramedClosure w L e)
    {a : Fin (S.dim n)} (ha : (a.rev : ℕ) = 0) (x : k) :
    IsLinkValue (S.cartanDatum n) s L
        (fun _ => FurtherTheory.ClassicalRMatrix.coordinate S n a) x ↔
      x = vectorFramedInvariant S.formParity (S.dim n)
        (((s ^ (S.cartanDatum n).index) ^ S.scale : kˣ) : k) r w := by
  have hC := ClassicalSeries.isFiniteType_cartanDatum hS hn
  have hq := pow_index_pow_ne_one (S.cartanDatum n) s hC hs
  suffices hx : IsLinkValue (S.cartanDatum n) s L
      (fun _ => FurtherTheory.ClassicalRMatrix.coordinate S n a)
      (vectorFramedInvariant S.formParity (S.dim n)
        (((s ^ (S.cartanDatum n).index) ^ S.scale : kˣ) : k) r w) from
    ⟨fun h' => h'.unique hx, fun h' => h' ▸ hx⟩
  obtain ⟨π, hπ, -⟩ := ClassicalSeries.exists_isVectorRepresentation hS hn (hq 4 four_ne_zero)
  obtain ⟨w₀, hw₀⟩ := (CartanDatum.exists_isLongestWord_iff _).2 hC
  have hρ := isHighestWeightSum_frontRep hn hπ hq ha
  rw [Fin.rev_rev] at hρ
  refine ⟨hs, r, w, e, h, _, frontRep π, _, hρ, fun _ => ⟨a, rfl⟩, w₀, hw₀, ?_⟩
  rw [braiding_frontRep hn hπ hq hS hw₀, vectorFramedInvariant_eq_trace _ (Units.ne_zero _),
    braidValue, frontRep_K_neg_twoRho hπ hS hn]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_eq_one fun j _ => ?_, one_mul, diag_apply]
  split_ifs with h1 h2
  · rfl
  · exact (h2 ((h.bijective.2 _).imp fun c hc => ⟨hc, rfl⟩)).elim
  · rfl

/-- The highest weight of the vector representation of `sp_{2n}` is the first fundamental
weight. -/
theorem coordinate_C {a : Fin (ClassicalSeries.C.dim n)} (ha : (a.rev : ℕ) = 0) :
    FurtherTheory.ClassicalRMatrix.coordinate ClassicalSeries.C n a =
      fun i : Fin (ClassicalSeries.C.rank n) => if (i : ℕ) = 0 then 1 else 0 := by
  funext i
  have hi : (i : ℕ) < n := i.isLt
  have hr : (a : ℕ) = 2 * n - 1 := by
    have : (a : ℕ) < 2 * n := a.isLt
    have : 2 * n - (a + 1) = 0 := by rwa [Fin.val_rev] at ha
    omega
  have hd : ((ClassicalSeries.C.cartanDatum n).d i : ℤ) ≠ 0 := by
    exact_mod_cast ((ClassicalSeries.C.cartanDatum n).d_pos i).ne'
  refine mul_left_cancel₀ hd ?_
  rw [FurtherTheory.ClassicalRMatrix.d_mul_coordinate (by simp [ClassicalSeries.minParam]; omega),
    ClassicalSeries.rootWeightPairing, dotProduct,
    Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun l _ hl => ?_) (by simp)]
  · change _ = ((ClassicalSeries.symmetrizer _ n i : ℕ) : ℤ) * _
    simp only [ClassicalSeries.vectorWeight, ClassicalSeries.simpleRoot, ha, hr,
      ClassicalSeries.symmetrizer, ClassicalSeries.scale]
    split_ifs <;> simp <;> omega
  · have h : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
    have h' : (l : ℕ) ≠ 2 * n - 1 := by omega
    simp only [ClassicalSeries.vectorWeight, ha, hr, h, h', and_false, if_false, sub_zero,
      mul_zero]

end MixedLemmas.VectorRep
