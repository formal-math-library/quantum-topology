/-
Sums of the simple modules of quantum `sl₂`.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumInvariant.Modules

/-!
# Sums of the simple modules of quantum `sl₂`

For a parameter that is not a root of unity, quantum `sl₂` has, for every `m`, a module that is
the sum of the simple modules `V_0, …, V_(m - 1)`, each once, in matrix form with a basis
adapted to the decomposition.

## Main results

* `QuantumInvariant.exists_weylRep_mulVec_eq`: the module `V_n` is irreducible: the vectors
  `u y`, for `y ≠ 0`, fill the module. They form a subspace stable under `E` and `F`; applying
  `E` to a vector lowers its last nonzero coordinate, so the subspace contains `e_0`, and then
  all `e_k = F ^ k e_0 / [k]!`.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.reindex`: sums of highest weight modules are
  kept by renaming the basis.
* `QuantumInvariant.isHighestWeightSum_weylSum`: the block diagonal sum
  `QuantumInvariant.weylSum` of `V_0, …, V_(m - 1)` is a sum of highest weight modules.
* `QuantumInvariant.exists_isHighestWeightSum_sl2_range`: the same with the basis numbered by
  `Fin N`; the colours are exactly the weights `0, …, m - 1` and the block of colour `j` has
  `j + 1` elements.
-/

namespace QuantumGroup

namespace Sl2Weyl

variable {R : Type*} [CommRing R] (v : Rˣ) (n : ℕ)

/-- The coordinates of `E x` on the Weyl module of highest weight `n`:
`(E x)_i = [n - i] x_(i + 1)`, and `(E x)_n = 0`. -/
theorem E_mulVec_apply (x : Fin (n + 1) → R) (i : Fin (n + 1)) :
    (E v n).mulVec x i =
      if h : (i : ℕ) + 1 < n + 1 then qInt v ((n - (i : ℕ) : ℕ) : ℤ) * x ⟨(i : ℕ) + 1, h⟩
      else 0 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [E_apply, ite_mul, zero_mul]
  exact sum_ite_val_eq n ((i : ℕ) + 1) fun k => qInt v ((n - (i : ℕ) : ℕ) : ℤ) * x k

/-- On the Weyl module of highest weight `n`, `F e_k = [k + 1] e_(k + 1)` for `k < n`. -/
theorem F_mulVec_single (k : Fin (n + 1)) (h : (k : ℕ) + 1 < n + 1) :
    (F v n).mulVec (Pi.single k 1) =
      qInt v (((k : ℕ) + 1 : ℕ) : ℤ) • Pi.single (⟨(k : ℕ) + 1, h⟩ : Fin (n + 1)) (1 : R) := by
  funext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, F_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hi : (i : ℕ) = (k : ℕ) + 1
  · rw [if_pos hi, if_pos (Fin.ext hi), hi]
  · rw [if_neg hi, if_neg fun h' => hi (congrArg Fin.val h')]

end Sl2Weyl

end QuantumGroup

namespace QuantumInvariant

open QuantumGroup CartanDatum

section Irreducible

variable {K : Type*} [Field K] (s : Kˣ)

/-- For `s` not a root of unity, the quantum integers `[k]`, `k ≠ 0`, at `v = s ^ 2` do not
vanish. -/
theorem qInt_sq_ne_zero (hs : ¬ IsOfFinOrder s) {k : ℤ} (hk : k ≠ 0) :
    qInt (s ^ 2) k ≠ (0 : K) := by
  have hz : ∀ j : ℤ, j ≠ 0 → s ^ j ≠ 1 := fun j hj h =>
    hs (isOfFinOrder_iff_zpow_eq_one.mpr ⟨j, hj, h⟩)
  have hv : ((s ^ 2 : Kˣ) : K) - ((s ^ 2 : Kˣ) : K)⁻¹ ≠ 0 := by
    intro h
    have h2 : ((s ^ 2 : Kˣ) : K) = (((s ^ 2)⁻¹ : Kˣ) : K) := by
      rw [Units.val_inv_eq_inv_val]
      exact sub_eq_zero.mp h
    have h3 : s ^ 2 = (s ^ 2)⁻¹ := Units.ext h2
    refine hz 4 (by norm_num) ?_
    calc s ^ (4 : ℤ) = s ^ 2 * s ^ 2 := by
          rw [← pow_add]
          exact zpow_ofNat s 4
      _ = s ^ 2 * (s ^ 2)⁻¹ := by rw [← h3]
      _ = 1 := mul_inv_cancel _
  rw [Ne, qInt_eq_zero_iff _ hv]
  intro h
  refine hz (2 * (2 * k)) (by omega) ?_
  rw [zpow_mul, zpow_ofNat]
  exact h

/-- The module `V_n` of quantum `sl₂` at a parameter that is not a root of unity is
irreducible: every vector that is not zero is carried to every vector by some element of the
quantum group. -/
theorem exists_weylRep_mulVec_eq (hs : ¬ IsOfFinOrder s) (hs4 : (s : K) ^ 4 ≠ 1) (n : ℕ)
    {y : Fin (n + 1) → K} (hy : y ≠ 0) (t : Fin (n + 1) → K) :
    ∃ u, (weylRep s n hs4 u).mulVec y = t := by
  let W : Submodule K (Fin (n + 1) → K) :=
    { carrier := {t | ∃ u, (weylRep s n hs4 u).mulVec y = t}
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨u', rfl⟩
        exact ⟨u + u', by rw [map_add, Matrix.add_mulVec]⟩
      zero_mem' := ⟨0, by rw [map_zero, Matrix.zero_mulVec]⟩
      smul_mem' := by
        rintro c _ ⟨u, rfl⟩
        exact ⟨c • u, by rw [map_smul, Matrix.smul_mulVec]⟩ }
  have hyW : y ∈ W := ⟨1, by rw [map_one, Matrix.one_mulVec]⟩
  have hE : ∀ w ∈ W, (Sl2Weyl.E (s ^ 2) n).mulVec w ∈ W := by
    rintro _ ⟨u, rfl⟩
    exact ⟨Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 * u, by
      rw [map_mul, weylRep_E, Matrix.mulVec_mulVec]⟩
  have hF : ∀ w ∈ W, (Sl2Weyl.F (s ^ 2) n).mulVec w ∈ W := by
    rintro _ ⟨u, rfl⟩
    exact ⟨Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 * u, by
      rw [map_mul, weylRep_F, Matrix.mulVec_mulVec]⟩
  -- the highest weight vector lies in `W`
  have h0 : ∀ j : ℕ, ∀ w ∈ W, w ≠ 0 → (∀ i : Fin (n + 1), j < (i : ℕ) → w i = 0) →
      Pi.single (0 : Fin (n + 1)) (1 : K) ∈ W := by
    intro j
    induction j with
    | zero =>
      intro w hw hw0 hwj
      have hw00 : w 0 ≠ 0 := fun h => hw0 (funext fun i => by
        by_cases hi : i = 0
        · rw [hi, h]
          rfl
        · exact hwj i (Nat.pos_of_ne_zero fun h' => hi (Fin.ext h')))
      have he : Pi.single (0 : Fin (n + 1)) (1 : K) = (w 0)⁻¹ • w := by
        funext i
        by_cases hi : i = 0
        · rw [hi, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hw00]
        · rw [Pi.single_eq_of_ne hi, Pi.smul_apply,
            hwj i (Nat.pos_of_ne_zero fun h' => hi (Fin.ext h')), smul_zero]
      rw [he]
      exact W.smul_mem _ hw
    | succ j ih =>
      intro w hw hw0 hwj
      by_cases hj : ∀ i : Fin (n + 1), (i : ℕ) = j + 1 → w i = 0
      · refine ih w hw hw0 fun i hi => ?_
        by_cases h : (i : ℕ) = j + 1
        · exact hj i h
        · exact hwj i (by omega)
      · obtain ⟨i₀, hj'⟩ := not_forall.mp hj
        obtain ⟨hi₀, hwi₀⟩ := Classical.not_imp.mp hj'
        have hi₀n := i₀.isLt
        refine ih _ (hE w hw) (fun h => ?_) fun i hi => ?_
        · obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin (n + 1), (i₁ : ℕ) = j := ⟨⟨j, by omega⟩, rfl⟩
          have h1 := congrFun h i₁
          rw [Sl2Weyl.E_mulVec_apply, dif_pos (by omega)] at h1
          have h2 : (⟨(i₁ : ℕ) + 1, by omega⟩ : Fin (n + 1)) = i₀ := Fin.ext (by
            show (i₁ : ℕ) + 1 = (i₀ : ℕ)
            omega)
          rw [h2, Pi.zero_apply] at h1
          rcases mul_eq_zero.mp h1 with h3 | h3
          · exact qInt_sq_ne_zero s hs (by omega) h3
          · exact hwi₀ h3
        · rw [Sl2Weyl.E_mulVec_apply]
          split_ifs with h
          · rw [hwj _ (show j + 1 < (i : ℕ) + 1 by omega), mul_zero]
          · rfl
  have he0 : Pi.single (0 : Fin (n + 1)) (1 : K) ∈ W :=
    h0 n y hyW hy fun i hi => absurd i.isLt (by omega)
  -- all basis vectors lie in `W`
  have hek : ∀ k : ℕ, ∀ hk : k < n + 1, Pi.single (⟨k, hk⟩ : Fin (n + 1)) (1 : K) ∈ W := by
    intro k
    induction k with
    | zero => exact fun _ => he0
    | succ k ih =>
      intro hk
      have h1 := hF _ (ih (by omega))
      rw [Sl2Weyl.F_mulVec_single (s ^ 2) n ⟨k, by omega⟩ hk] at h1
      have hq : qInt (s ^ 2) ((k + 1 : ℕ) : ℤ) ≠ (0 : K) := qInt_sq_ne_zero s hs (by omega)
      have h2 := W.smul_mem (qInt (s ^ 2) ((k + 1 : ℕ) : ℤ))⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hq, one_smul] at h2
  have ht : t = ∑ k : Fin (n + 1), t k • Pi.single k (1 : K) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have htW : t ∈ W := by
    rw [ht]
    exact W.sum_mem fun k _ => W.smul_mem _ (hek k k.isLt)
  exact htW

end Irreducible

section Reindex

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K] {C : CartanDatum I}
  {s : Kˣ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- A sum of highest weight modules remains one when its basis is renamed along a bijection. -/
theorem IsLinkValue.IsHighestWeightSum.reindex
    {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K} {col : ι → I → ℤ}
    (h : IsLinkValue.IsHighestWeightSum C s ρ col) (e : ι ≃ ι') :
    IsLinkValue.IsHighestWeightSum C s
      ((Matrix.reindexAlgEquiv K K e : Matrix ι ι K →ₐ[K] Matrix ι' ι' K).comp ρ)
      (col ∘ e.symm) := by
  have hmv : ∀ u (x : ι → K),
      (((Matrix.reindexAlgEquiv K K e : Matrix ι ι K →ₐ[K] Matrix ι' ι' K).comp ρ) u).mulVec
        (x ∘ e.symm) = (ρ u).mulVec x ∘ e.symm := by
    intro u x
    show (Matrix.reindex e e (ρ u)).mulVec (x ∘ e.symm) = _
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    congr 2
    funext i
    simp
  have hcomp : ∀ x : ι' → K, (x ∘ e) ∘ e.symm = x := fun x => by
    funext b
    simp
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun u a b hab => h1 u (e.symm a) (e.symm b) hab, fun a => ?_⟩
  obtain ⟨⟨z, hz, hzc, hzw, hzs⟩, hirr⟩ := h2 (e.symm a)
  refine ⟨⟨z ∘ e.symm, fun h0 => hz ?_, fun b hb => hzc (e.symm b) hb, fun i => ?_, fun i => ?_⟩,
    fun y hy hyc t htc => ?_⟩
  · funext i
    simpa using congrFun h0 (e i)
  · rw [hmv, hzw i]
    rfl
  · rw [hmv, hzs i]
    rfl
  · have hy' : y ∘ e ≠ 0 := fun h0 => hy (by
      rw [← hcomp y, h0]
      rfl)
    have hcol : ∀ b, col b ≠ col (e.symm a) → (col ∘ e.symm) (e b) ≠ (col ∘ e.symm) a :=
      fun b hb => by simpa using hb
    obtain ⟨u, hu⟩ := hirr (y ∘ e) hy' (fun b hb => hyc (e b) (hcol b hb)) (t ∘ e)
      (fun b hb => htc (e b) (hcol b hb))
    refine ⟨u, ?_⟩
    have h3 := hmv u (y ∘ e)
    rw [hcomp, hu, hcomp] at h3
    exact h3

end Reindex

section Sum

variable {K : Type*} [Field K] (s : Kˣ) (hs4 : (s : K) ^ 4 ≠ 1) (m : ℕ)

/-- The coordinates of the product of a block diagonal matrix with a vector: each block acts
on the coordinates of its own block. -/
theorem blockDiagonal'_mulVec_apply {o : Type*} [Fintype o] [DecidableEq o] {m' : o → Type*}
    [∀ k, Fintype (m' k)] (M : ∀ k, Matrix (m' k) (m' k) K) (x : (Σ k, m' k) → K) (k : o)
    (i : m' k) :
    (Matrix.blockDiagonal' M).mulVec x ⟨k, i⟩ = (M k).mulVec (fun i' => x ⟨k, i'⟩) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp only [Matrix.blockDiagonal'_apply_eq]
    rfl
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun i' _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk'), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- The sum `V_0 ⊕ … ⊕ V_(m - 1)` of the modules of dimensions `1, …, m` of quantum `sl₂`, as
block diagonal matrices: the basis vector `⟨j, i⟩` is the basis vector `e_i` of `V_j`. -/
noncomputable def weylSum :
    Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
      Matrix (Σ j : Fin m, Fin ((j : ℕ) + 1)) (Σ j : Fin m, Fin ((j : ℕ) + 1)) K :=
  { (Matrix.blockDiagonal'RingHom (fun j : Fin m => Fin ((j : ℕ) + 1)) K).comp
      (RingHom.pi fun j : Fin m => (weylRep s j hs4 :
        Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →+*
          Matrix (Fin ((j : ℕ) + 1)) (Fin ((j : ℕ) + 1)) K)) with
    commutes' := fun r => by
      show Matrix.blockDiagonal' (fun j : Fin m => weylRep s j hs4 (algebraMap K _ r)) = _
      simp only [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      rw [Matrix.blockDiagonal'_diagonal]
      rfl }

/-- An element of the quantum group acts on the sum `V_0 ⊕ … ⊕ V_(m - 1)` by the block diagonal
matrix of its matrices on the summands. -/
theorem weylSum_apply (u : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))) :
    weylSum s hs4 m u = Matrix.blockDiagonal' fun j : Fin m => weylRep s j hs4 u :=
  rfl

/-- The colours of the basis vectors of `V_0 ⊕ … ⊕ V_(m - 1)`: the basis vectors of `V_j` have
the highest weight `j`. -/
def weylSumColour (a : Σ j : Fin m, Fin ((j : ℕ) + 1)) : Fin 1 → ℤ := fun _ => ((a.1 : ℕ) : ℤ)

/-- Two basis vectors of `V_0 ⊕ … ⊕ V_(m - 1)` have the same colour exactly when they lie in the
same summand. -/
theorem weylSumColour_eq_iff (a b : Σ j : Fin m, Fin ((j : ℕ) + 1)) :
    weylSumColour m a = weylSumColour m b ↔ a.1 = b.1 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [weylSumColour] at h0
    exact Fin.ext (by exact_mod_cast h0)
  · intro h
    unfold weylSumColour
    rw [h]

/-- For a parameter that is not a root of unity, the module `V_0 ⊕ … ⊕ V_(m - 1)` of quantum
`sl₂` is a sum of highest weight modules, with the colour `j` on the summand `V_j`. -/
theorem isHighestWeightSum_weylSum (hs : ¬ IsOfFinOrder s) :
    IsLinkValue.IsHighestWeightSum (typeA 1) s (weylSum s hs4 m) (weylSumColour m) := by
  refine ⟨fun u a b hab => ?_, fun a => ?_⟩
  · obtain ⟨j, i⟩ := a
    obtain ⟨j', i'⟩ := b
    rw [weylSum_apply]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ fun h => hab ((weylSumColour_eq_iff m _ _).mpr h)
  · obtain ⟨j, i⟩ := a
    refine ⟨⟨Pi.single ⟨j, 0⟩ 1, fun h => ?_, fun b hb => ?_, fun i₀ => ?_, fun i₀ => ?_⟩,
      fun y hy hyc t htc => ?_⟩
    · have h1 := congrFun h ⟨j, 0⟩
      rw [Pi.single_eq_same] at h1
      exact one_ne_zero h1
    · rw [Pi.single_apply, if_neg]
      rintro rfl
      exact hb ((weylSumColour_eq_iff m _ _).mpr rfl)
    · rw [weylSum_apply, Matrix.mulVec_single_one]
      funext b
      obtain ⟨j', i'⟩ := b
      rw [Matrix.col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      by_cases hj : j' = j
      · subst hj
        rw [Matrix.blockDiagonal'_apply_eq, weylRep_K, Matrix.diagonal_apply]
        by_cases hi : i' = 0
        · subst hi
          rw [if_pos rfl, if_pos rfl]
          have hd : ((typeA 1).d i₀ : ℤ) = 1 := rfl
          rw [index_typeA_one, hd, Subsingleton.elim i₀ 0, Finsupp.single_eq_same, ← zpow_mul]
          congr 2
          simp [weylSumColour]
        · rw [if_neg hi, if_neg fun h => hi (by simpa using h)]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj, if_neg fun h => hj (congrArg Sigma.fst h)]
    · rw [weylSum_apply, Matrix.mulVec_single_one]
      funext b
      obtain ⟨j', i'⟩ := b
      rw [Matrix.col_apply, Pi.zero_apply]
      by_cases hj : j' = j
      · subst hj
        rw [Matrix.blockDiagonal'_apply_eq, weylRep_E, Sl2Weyl.E_apply, if_neg (by simp)]
      · exact Matrix.blockDiagonal'_apply_ne _ _ _ hj
    · have hne : ∀ b : Σ j : Fin m, Fin ((j : ℕ) + 1), b.1 ≠ j →
          weylSumColour m b ≠ weylSumColour m ⟨j, i⟩ := fun b hb h =>
        hb ((weylSumColour_eq_iff m _ _).mp h)
      have hy' : (fun i' => y ⟨j, i'⟩) ≠ 0 := fun h0 => hy (funext fun b => by
        obtain ⟨j', i'⟩ := b
        by_cases hj : j' = j
        · subst hj
          exact congrFun h0 i'
        · exact hyc _ (hne _ hj))
      obtain ⟨u, hu⟩ := exists_weylRep_mulVec_eq s hs hs4 j hy' fun i' => t ⟨j, i'⟩
      refine ⟨u, funext fun b => ?_⟩
      obtain ⟨j', i'⟩ := b
      rw [weylSum_apply, blockDiagonal'_mulVec_apply]
      by_cases hj : j' = j
      · subst hj
        exact congrFun hu i'
      · have h0 : (fun i'' => y ⟨j', i''⟩) = 0 := funext fun i'' => hyc _ (hne _ hj)
        rw [h0, Matrix.mulVec_zero, Pi.zero_apply, htc _ (hne _ hj)]

end Sum

/-- For every `m`, quantum `sl₂` at a parameter that is not a root of unity has a sum of
highest weight modules whose colours are exactly the weights `0, …, m - 1`: the sum of the
modules `V_0, …, V_(m - 1)` of dimensions `1, …, m`. -/
theorem exists_isHighestWeightSum_sl2_range {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (m : ℕ) :
    ∃ (N : ℕ)
      (ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
        Matrix (Fin N) (Fin N) K)
      (col : Fin N → Fin 1 → ℤ),
      IsLinkValue.IsHighestWeightSum (typeA 1) s ρ col ∧
        Set.range col = {μ | 0 ≤ μ 0 ∧ μ 0 < (m : ℤ)} ∧
        ∀ a, Fintype.card {b // col b = col a} = (col a 0).toNat + 1 := by
  have hs4 : (s : K) ^ 4 ≠ 1 := fun h =>
    hs (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, Units.ext (by
      rw [Units.val_pow_eq_pow_val, h]
      rfl)⟩)
  let e : (Σ j : Fin m, Fin ((j : ℕ) + 1)) ≃ Fin (∑ j : Fin m, ((j : ℕ) + 1)) :=
    finSigmaFinEquiv
  refine ⟨_, (Matrix.reindexAlgEquiv K K e : _ →ₐ[K] _).comp (weylSum s hs4 m),
    weylSumColour m ∘ e.symm, (isHighestWeightSum_weylSum s hs4 m hs).reindex e, ?_, ?_⟩
  · ext μ
    simp only [Set.mem_range, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (e.symm a).1.isLt⟩
    · rintro ⟨h0, hm⟩
      have hlt : (μ 0).toNat < m := by omega
      refine ⟨e ⟨⟨(μ 0).toNat, hlt⟩, 0⟩, ?_⟩
      rw [Equiv.symm_apply_apply]
      funext i
      rw [Subsingleton.elim i 0]
      show (((μ 0).toNat : ℕ) : ℤ) = μ 0
      omega
  · intro a
    obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective a
    have h1 : ((weylSumColour m ∘ e.symm) (e ⟨j, i⟩) 0).toNat + 1 = (j : ℕ) + 1 := by
      simp [weylSumColour]
    rw [h1]
    refine (Fintype.card_congr (Equiv.ofBijective
      (fun i' : Fin ((j : ℕ) + 1) => (⟨e ⟨j, i'⟩, ?_⟩ :
        {b // (weylSumColour m ∘ e.symm) b = (weylSumColour m ∘ e.symm) (e ⟨j, i⟩)}))
      ⟨?_, ?_⟩).symm).trans (Fintype.card_fin _)
    · rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
      exact (weylSumColour_eq_iff m _ _).mpr rfl
    · intro i₁ i₂ h
      have h2 := e.injective (congrArg Subtype.val h)
      simpa using h2
    · rintro ⟨b, hb⟩
      obtain ⟨⟨j', i'⟩, rfl⟩ := e.surjective b
      have hj : j' = j := (weylSumColour_eq_iff m ⟨j', i'⟩ ⟨j, i⟩).mp (by simpa using hb)
      subst hj
      exact ⟨i', rfl⟩

end QuantumInvariant
