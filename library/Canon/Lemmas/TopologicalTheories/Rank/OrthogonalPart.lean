/-
The signature of a pairing with an isotropic part orthogonal to a non-degenerate one.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Adjoint
import Canon.Lemmas.TopologicalFour.LTwoSignature.StableSignature

/-!
# An isotropic part orthogonal to a non-degenerate one

Let a hermitian pairing with values in `ℂ[Γ]` have rank at most `c + 2 r`, let `C` be `c` classes
whose Gram matrix kills no row and `L` be `r` independent classes, isotropic and orthogonal to
`C`.  Then the signature of the pairing is that of the Gram matrix of `C`: clearing the
`C`-components of the other classes of a maximal family leaves a non-degenerate form of rank
`2 r` with an isotropic half.

## Main results

* `FarTopology.Rank.vecMul_gram_eq_zero`: the Gram matrix of a maximal family kills no row.
* `FarTopology.Rank.hasPairingSignature_of_orthogonal`: the signature.
-/

open GroupRing TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open scoped Matrix

noncomputable section

namespace FarTopology.Rank

variable {Γ : Type} [Group Γ] {α : Type*} {B : α → α → MonoidAlgebra ℂ Γ}

/-- The involution of the group algebra commutes with finite sums. -/
theorem adjointElement_finsetSum {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℂ Γ) :
    adjointElement (∑ i ∈ s, f i) = ∑ i ∈ s, adjointElement (f i) :=
  map_sum (AddMonoidHom.mk' adjointElement adjointElement_add) f s

/-- A linear relation between the rows of a hermitian pairing is one between its columns. -/
theorem mul_adjointElement_eq_sum (hB : ∀ x y, B x y = adjointElement (B y x)) {k : ℕ}
    {y : Fin k → α} {z w : α} {a : MonoidAlgebra ℂ Γ} {d : Fin k → MonoidAlgebra ℂ Γ}
    (h : a * B z w = ∑ i, d i * B (y i) w) :
    B w z * adjointElement a = ∑ i, B w (y i) * adjointElement (d i) := by
  have h' := congrArg adjointElement h
  simp only [adjointElement_finsetSum, adjointElement_mul, ← hB] at h'
  exact h'

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

/-- The Gram matrix of a maximal independent family kills no row. -/
theorem vecMul_gram_eq_zero (hB : ∀ x y, B x y = adjointElement (B y x)) {k : ℕ} {y : Fin k → α}
    (hy : RowsIndependent B y)
    (hmax : ∀ z, ¬RowsIndependent B (Fin.snoc y z : Fin (k + 1) → α))
    (c : Fin k → MonoidAlgebra ℂ Γ)
    (hc : Matrix.vecMul c (Matrix.of fun i j => B (y i) (y j)) = 0) : c = 0 := by
  refine hy c fun z => ?_
  obtain ⟨a, ha, d, hd⟩ := exists_mul_eq_sum hy (hmax z)
  have hz : (∑ i, c i * B (y i) z) * adjointElement a = 0 := by
    simp only [Finset.sum_mul, mul_assoc, mul_adjointElement_eq_sum hB (hd _), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul]
    have hj : ∑ i, c i * B (y i) (y j) = 0 := congrFun hc j
    rw [hj, zero_mul]
  exact (mul_eq_zero.1 hz).resolve_right fun h => ha (adjointElement_eq_zero.1 h)

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
/-- Any row is cleared of its components along a non-degenerate family by a multiple of itself
and a combination of the rows of the family. -/
theorem exists_clearing (hΓ : HasFolnerSets Γ) {c : ℕ} (C : Fin c → α)
    (hC : ∀ d, Matrix.vecMul d (Matrix.of fun i j => B (C i) (C j)) = 0 → d = 0) (z : α) :
    ∃ a ≠ 0, ∃ d : Fin c → MonoidAlgebra ℂ Γ,
      ∀ j, a * B z (C j) = ∑ i, d i * B (C i) (C j) := by
  obtain ⟨x, hx, hx0⟩ := exists_vecMul_eq_zero hΓ (ι := Fin (c + 1)) (κ := Fin c) (by simp)
    (Matrix.of fun i j => B (Fin.snoc (α := fun _ => α) C z i) (C j))
  have hsum : ∀ j, ∑ i : Fin c, x i.castSucc * B (C i) (C j) +
      x (Fin.last c) * B z (C j) = 0 := fun j => by
    have h := congrFun hx0 j
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc] using h
  refine ⟨x (Fin.last c), fun h0 => hx ?_, fun i => -x i.castSucc, fun j => ?_⟩
  · refine funext (Fin.lastCases h0 fun i => congrFun (hC (fun i => x i.castSucc) ?_) i)
    funext j
    have h := hsum j
    rw [h0, zero_mul, add_zero] at h
    exact h
  · rw [eq_neg_of_add_eq_zero_right (hsum j)]
    simp [Finset.sum_neg_distrib]

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
/-- A non-degenerate family and classes independent and orthogonal to it are independent
together. -/
theorem rowsIndependent_append {c r : ℕ} (C : Fin c → α)
    (hC : ∀ d, Matrix.vecMul d (Matrix.of fun i j => B (C i) (C j)) = 0 → d = 0)
    (L : Fin r → α) (hL : RowsIndependent B L) (horth : ∀ i j, B (L i) (C j) = 0) :
    RowsIndependent B (Fin.append C L) := fun d hd => by
  have h1 : (fun i => d (Fin.castAdd r i)) = 0 := hC _ <| funext fun j => by
    have h := hd (C j)
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, horth, mul_zero,
      Finset.sum_const_zero, add_zero] at h
    exact h
  have h2 : (fun i => d (Fin.natAdd c i)) = 0 := hL _ fun z => by
    have h := hd z
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      fun i => show d (Fin.castAdd r i) = 0 from congrFun h1 i, zero_mul,
      Finset.sum_const_zero, zero_add] at h
    exact h
  exact funext (Fin.addCases (congrFun h1) (congrFun h2))

/-- **An isotropic part orthogonal to a non-degenerate one adds nothing**: a pairing of rank at
most `c + 2 r` with `r` independent isotropic classes orthogonal to `c` classes whose Gram matrix
kills no row has the signature of that matrix. -/
theorem hasPairingSignature_of_orthogonal (hΓ : HasFolnerSets Γ)
    (hB : ∀ x y, B x y = adjointElement (B y x)) {c r : ℕ}
    (hrank : ∀ x : Fin (c + 2 * r + 1) → α, ¬RowsIndependent B x)
    (C : Fin c → α) (hC : ∀ d, Matrix.vecMul d (Matrix.of fun i j => B (C i) (C j)) = 0 → d = 0)
    (L : Fin r → α) (hL : RowsIndependent B L) (hiso : ∀ i j, B (L i) (L j) = 0)
    (horth : ∀ i j, B (L i) (C j) = 0) {s : ℝ}
    (hs : IsL2Signature (Matrix.of fun i j => B (C i) (C j)) s) : HasPairingSignature B s := by
  classical
  obtain ⟨k, hk, y, hkle, hy, hyx, hmax⟩ := exists_maximal_extension hrank
    (show c + r ≤ c + 2 * r by omega) _ (rowsIndependent_append C hC L hL horth)
  obtain ⟨m, rfl⟩ : ∃ m, k = c + m := ⟨k - c, by omega⟩
  set y' : Fin m → α := fun j => y (Fin.natAdd c j)
  have hyC : ∀ i, y (Fin.castAdd m i) = C i := fun i => by
    have h := hyx (Fin.castAdd r i)
    rw [Fin.append_left] at h
    rw [← h]; rfl
  have hyL : ∀ i : Fin r, y' (Fin.castLE (by omega) i) = L i := fun i => by
    have h := hyx (Fin.natAdd c i)
    rw [Fin.append_right] at h
    rw [← h]; rfl
  -- the clearing of each of the other classes, trivial on those of `L`
  have hclear : ∀ j : Fin m, ∃ a ≠ 0, ∃ d : Fin c → MonoidAlgebra ℂ Γ,
      (∀ l, a * B (y' j) (C l) = ∑ i, d i * B (C i) (C l)) ∧
        ((j : ℕ) < r → a = 1 ∧ d = 0) := fun j => by
    by_cases hj : (j : ℕ) < r
    · refine ⟨1, one_ne_zero, 0, fun l => ?_, fun _ => ⟨rfl, rfl⟩⟩
      rw [show y' j = L ⟨j, hj⟩ from hyL ⟨j, hj⟩, horth]
      simp
    · obtain ⟨a, ha, d, hd⟩ := exists_clearing hΓ C hC (y' j)
      exact ⟨a, ha, d, hd, fun h => absurd h hj⟩
  choose a ha d hd htriv using hclear
  set e := finSumFinEquiv (m := c) (n := m)
  set G : Matrix (Fin (c + m)) (Fin (c + m)) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i j => B (y i) (y j) with hG
  set D : Matrix (Fin (c + m)) (Fin (c + m)) (MonoidAlgebra ℂ Γ) :=
    (Matrix.fromBlocks 1 0 (Matrix.of fun j i => -d j i) (Matrix.diagonal a)).reindex e e with hD
  set E : Matrix (Fin (c + m)) (Fin (c + m)) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i j => adjointElement (D j i) with hE
  have hD0 : ∀ x, Matrix.vecMul x D = 0 → x = 0 := fun x hx => by
    have hbot : ∀ j : Fin m, x (e (.inr j)) = 0 := fun j => by
      have h := congrFun hx (e (.inr j))
      simp [Matrix.vecMul, dotProduct, D, e, ← finSumFinEquiv.sum_comp, Matrix.diagonal] at h
      exact h.resolve_right (ha j)
    funext i
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · have h := congrFun hx (e (.inl i))
      simpa [Matrix.vecMul, dotProduct, D, e, ← finSumFinEquiv.sum_comp, Matrix.one_apply,
        fun j => show x (Fin.natAdd c j) = 0 from hbot j] using h
    · exact hbot i
  have hE0 : ∀ x, Matrix.vecMul x E = 0 → x = 0 := fun x hx => by
    have htop : ∀ i : Fin c, x (e (.inl i)) = 0 := fun i => by
      have h := congrFun hx (e (.inl i))
      simpa [Matrix.vecMul, dotProduct, E, D, e, ← finSumFinEquiv.sum_comp, Matrix.one_apply,
        apply_ite adjointElement] using h
    funext i
    obtain ⟨i | j, rfl⟩ := e.surjective i
    · exact htop i
    · have h := congrFun hx (e (.inr j))
      simp [Matrix.vecMul, dotProduct, E, D, e, ← finSumFinEquiv.sum_comp, Matrix.diagonal,
        apply_ite adjointElement, fun i => show x (Fin.castAdd m i) = 0 from htop i] at h
      exact h.resolve_right fun h0 => ha j (adjointElement_eq_zero.1 h0)
  set H := D * G * E
  have hGh : ∀ i j, G i j = adjointElement (G j i) := fun i j => hB _ _
  have hH : ∀ i j, H i j = adjointElement (H j i) := congr_hermitian hGh D
  -- the left lower block vanishes, and the upper one is that of `C`
  have hDG : ∀ i l, (D * G) (e (.inl i)) l = G (e (.inl i)) l := fun i l => by
    simp [Matrix.mul_apply, D, e, ← finSumFinEquiv.sum_comp, Matrix.one_apply]
  have hDG' : ∀ j l, (D * G) (e (.inr j)) (e (.inl l)) = 0 := fun j l => by
    simp [Matrix.mul_apply, D, e, ← finSumFinEquiv.sum_comp, Matrix.diagonal, hG, hyC]
    rw [show B (y (Fin.natAdd c j)) (C l) = B (y' j) (C l) from rfl, hd j l]
    exact neg_add_cancel _
  have hEtop : ∀ i (l : Fin c), E i (e (.inl l)) = if i = e (.inl l) then 1 else 0 := fun i l => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · rcases eq_or_ne l i with rfl | hne
      · simp [E, D, e]
      · simp [E, D, e, hne, hne.symm]
    · rw [if_neg (e.injective.ne Sum.inr_ne_inl)]
      simp [E, D, e]
  have hbl : ∀ j l, H (e (.inr j)) (e (.inl l)) = 0 := fun j l => by
    show (D * G * E) _ _ = 0
    rw [Matrix.mul_apply]
    simp only [hEtop, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hDG' j l
  have htr : ∀ l j, H (e (.inl l)) (e (.inr j)) = 0 := fun l j => by
    refine (hH _ _).trans ?_
    rw [hbl, adjointElement_zero]
  have htl : ∀ i l, H (e (.inl i)) (e (.inl l)) = B (C i) (C l) := fun i l => by
    show (D * G * E) _ _ = _
    rw [Matrix.mul_apply]
    simp only [hDG, hEtop, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [hG, e, hyC]
  set H' : Matrix (Fin m) (Fin m) (MonoidAlgebra ℂ Γ) :=
    Matrix.of fun i j => H (e (.inr i)) (e (.inr j)) with hH'
  have hblock : H =
      (Matrix.fromBlocks (Matrix.of fun i j => B (C i) (C j)) 0 0 H').reindex e e := by
    refine Matrix.ext fun i j => ?_
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
    · simpa using htl i j
    · simpa using htr i j
    · simpa using hbl i j
    · simp [hH']
  -- the part beside `C` kills no row
  have hH0 : ∀ x, Matrix.vecMul x H = 0 → x = 0 := fun x hx => by
    rw [show H = D * G * E from rfl, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at hx
    exact hD0 x (vecMul_gram_eq_zero hB hy hmax _ (hE0 _ hx))
  have hH'0 : ∀ x, Matrix.vecMul x H' = 0 → x = 0 := fun x hx => by
    have h := hH0 (Sum.elim (0 : Fin c → MonoidAlgebra ℂ Γ) x ∘ e.symm) <| funext fun l => by
      obtain ⟨l | l, rfl⟩ := e.surjective l
      · simp [Matrix.vecMul, dotProduct, ← e.sum_comp, Fintype.sum_sum_type, hbl]
      · have h := congrFun hx l
        simp [Matrix.vecMul, dotProduct, hH'] at h
        simp [Matrix.vecMul, dotProduct, ← e.sum_comp, Fintype.sum_sum_type, h]
    funext j
    simpa using congrFun h (e (.inr j))
  have hiso' : ∀ i j : Fin m, (i : ℕ) < r → (j : ℕ) < r → H' i j = 0 := fun i j hi hj => by
    obtain ⟨hai, hdi⟩ := htriv i hi
    obtain ⟨haj, hdj⟩ := htriv j hj
    have hL' : ∀ (l : Fin m) (h : (l : ℕ) < r), y (Fin.natAdd c l) = L ⟨l, h⟩ :=
      fun l h => hyL ⟨l, h⟩
    simp [hH', H, Matrix.mul_apply, E, D, e, ← finSumFinEquiv.sum_comp, Matrix.diagonal, hG,
      apply_ite adjointElement, hai, hdi, haj, hdj, hL' i hi, hL' j hj, hiso]
  have hm : m = 2 * r := by
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := exists_vecMul_eq_zero hΓ (ι := Fin r) (κ := Fin (m - r))
      (by simp; omega)
      fun i l => H' (Fin.castLE (by omega) i) ⟨r + l, by have := l.2; omega⟩
    refine hx ?_
    let x' : Fin m → MonoidAlgebra ℂ Γ := fun i => if h : (i : ℕ) < r then x ⟨i, h⟩ else 0
    have hx' : x' = 0 := hH'0 x' <| funext fun l => by
      have hsum : Matrix.vecMul x' H' l = ∑ i : Fin r, x i * H' (Fin.castLE (by omega) i) l := by
        simp only [Matrix.vecMul, dotProduct]
        refine (Finset.sum_subset
          (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb (show r ≤ m by omega))))
          fun i _ hi => ?_).symm.trans ?_
        · simp only [x']
          rw [dif_neg fun h => hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, rfl⟩), zero_mul]
        · rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun i _ => by simp [x']
      rw [hsum, Pi.zero_apply]
      by_cases hl : (l : ℕ) < r
      · exact Finset.sum_eq_zero fun i _ => by rw [hiso' _ _ (by simp) hl, mul_zero]
      · have h2 := congrFun hx0 ⟨(l : ℕ) - r, by omega⟩
        have h3 : (⟨r + ((l : ℕ) - r), by omega⟩ : Fin m) = l :=
          Fin.ext (show r + ((l : ℕ) - r) = l by omega)
        simpa [Matrix.vecMul, dotProduct, h3] using h2
    funext i
    exact Eq.trans (by simp [x']) (congrFun hx' (Fin.castLE (show r ≤ m by omega) i))
  have h0 : IsL2Signature H' 0 := by
    refine isL2Signature_zero_of_vanishes_on_half (fun i j => hH _ _)
      (s := Finset.univ.map (Fin.castLEEmb (show r ≤ m by omega))) (fun i hi j hj => ?_)
      (by simp [hm]) (regularOperator_injective hΓ H' hH'0)
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hj
    exact hiso' _ _ (by simp) (by simp)
  have hsH : IsL2Signature H s := by
    rw [hblock]
    simpa using isL2Signature_fromBlocks e hs h0
  obtain ⟨t, ht⟩ := exists_isL2Signature hGh
  refine ⟨c + m, y, fun z => exists_mul_eq_sum hy (hmax z), ?_⟩
  have h1 := isL2Signature_congr ht D (regularOperator_injective hΓ D hD0)
  exact isL2Signature_unique hsH h1 ▸ ht

end FarTopology.Rank

end
