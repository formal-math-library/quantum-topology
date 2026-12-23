import Canon.Lemmas.QuantumSchurWeyl.Operators
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Vectors symmetric within blocks of positions

A monotone word `r` cuts the positions into blocks.  A vector is symmetric within the blocks when
each exchange of two neighbours in one block multiplies it by `q`.  Such a vector is determined by
its coefficients at the words that increase within each block.

* `QuantumSchurWeyl.symVec`: the symmetric vector of a sorted word.
* `QuantumSchurWeyl.IsBlockSymmetric.eq_sum_symVec`: the expansion in these vectors.
-/

namespace QuantumSchurWeyl

open HeckeAlgebraB HeckeAlgebraB.TensorRep

variable {K : Type*} [Field K] {N n : ℕ} {r : Fin n → Fin N}

/-- Every exchange of two neighbours in one block of `r` multiplies the vector by `q`. -/
def IsBlockSymmetric (q : K) (r : Fin n → Fin N) (y : (Fin n → Fin N) →₀ K) : Prop :=
  ∀ u v : Fin n, (v : ℕ) = u + 1 → r u = r v → exchange q u v y = q • y

/-- The word increases within each block of `r`. -/
def IsBlockSorted (r f : Fin n → Fin N) : Prop :=
  ∀ u v : Fin n, u ≤ v → r u = r v → f u ≤ f v

/-- The number of descents, not only between neighbours, within the blocks. -/
def blockInv (r f : Fin n → Fin N) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ r p.1 = r p.2 ∧ f p.2 < f p.1).card

/-- The words have the same letters in each block. -/
def SameBlocks (r f g : Fin n → Fin N) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), r ∘ σ = r ∧ g = f ∘ σ

/-- A word has the same blocks as itself. -/
theorem SameBlocks.refl (r f : Fin n → Fin N) : SameBlocks r f f := ⟨1, rfl, rfl⟩

/-- An exchange within a block keeps the letters of each block. -/
theorem SameBlocks.comp {f g : Fin n → Fin N} (h : SameBlocks r f g) {σ : Equiv.Perm (Fin n)}
    (hσ : r ∘ σ = r) : SameBlocks r f (g ∘ σ) := by
  obtain ⟨τ, hτ, rfl⟩ := h
  exact ⟨τ * σ, by rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ, hσ], rfl⟩

/-- The exchange of two positions of one block keeps the blocks. -/
theorem comp_swap_eq {u v : Fin n} (h : r u = r v) : r ∘ Equiv.swap u v = r := by
  funext p
  rcases eq_or_ne p u with rfl | hu
  · simp [h]
  rcases eq_or_ne p v with rfl | hv
  · simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne hu hv]

/-- Two sorted words with the same letters in each block are equal. -/
theorem SameBlocks.eq {f g : Fin n → Fin N} (h : SameBlocks r f g) (hr : Monotone r)
    (hf : IsBlockSorted r f) (hg : IsBlockSorted r g) : g = f := by
  obtain ⟨σ, hσ, rfl⟩ := h
  have mono : ∀ k : Fin n → Fin N, IsBlockSorted r k →
      Monotone fun m => toLex (r m, k m) := fun k hk u v huv => by
    rcases (hr huv).lt_or_eq with h | h
    · exact Prod.Lex.toLex_le_toLex.2 (.inl h)
    · exact Prod.Lex.toLex_le_toLex.2 (.inr ⟨h, hk u v huv h⟩)
  have hcomp : (fun m => toLex (r m, f m)) ∘ σ = fun m => toLex (r m, (f ∘ σ) m) := by
    funext m
    have h := congrFun hσ m
    simp only [Function.comp_apply] at h ⊢
    rw [h]
  have h := Tuple.unique_monotone (f := fun m => toLex (r m, f m)) (σ := σ) (τ := 1)
    (hcomp ▸ mono _ hg) (mono _ hf)
  funext m
  exact congrArg Prod.snd (congrArg ofLex ((congrFun hcomp m).symm.trans (congrFun h m)))

/-- A sorted word has no descents within the blocks. -/
theorem IsBlockSorted.blockInv_eq_zero {f : Fin n → Fin N} (hf : IsBlockSorted r f) :
    blockInv r f = 0 := by
  rw [blockInv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨u, v⟩ - ⟨h1, h2, h3⟩
  exact (hf u v h1.le h2).not_gt h3

/-- Exchanging an increasing pair of neighbours in one block adds one descent. -/
theorem blockInv_comp_swap {f : Fin n → Fin N} {u v : Fin n} (huv : (v : ℕ) = u + 1)
    (hr : r u = r v) (h : f u < f v) : blockInv r (f ∘ Equiv.swap u v) = blockInv r f + 1 := by
  classical
  set τ := Equiv.swap u v with hτ
  let S := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ r p.1 = r p.2 ∧ f p.2 < f p.1
  have huv' : u < v := Fin.lt_def.2 (by omega)
  have key : (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ r p.1 = r p.2 ∧ (f ∘ τ) p.2 < (f ∘ τ) p.1) =
      insert (u, v) (S.map (Equiv.prodCongr τ τ).toEmbedding) := by
    ext ⟨p, p'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map_equiv,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, hτ, Equiv.symm_swap,
      Function.comp_apply, S]
    have hr' := fun x => congrFun (comp_swap_eq (r := r) hr) x
    simp only [Function.comp_apply] at hr'
    simp only [hr']
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hp : (p, p') = (u, v)
      · exact .inl hp
      refine .inr ⟨?_, h2, h3⟩
      simp only [Prod.ext_iff, Fin.ext_iff] at hp
      rw [Fin.lt_def] at h1 ⊢
      simp only [Equiv.swap_apply_def]
      split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
    · rintro (hp | ⟨h1, h2, h3⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
        exact ⟨huv', hr, by simpa using h⟩
      refine ⟨?_, h2, h3⟩
      by_cases hp : Equiv.swap u v p = u ∧ Equiv.swap u v p' = v
      · rw [hp.1, hp.2] at h3
        exact absurd h3 h.not_gt
      rw [Fin.lt_def] at h1 ⊢
      simp only [Equiv.swap_apply_def] at h1 hp
      split_ifs at h1 hp <;> simp only [Fin.ext_iff, and_self, not_true_eq_false] at * <;> omega
  have hnot : (u, v) ∉ S.map (Equiv.prodCongr τ τ).toEmbedding := fun h' => by
    simp [hτ, S, Finset.mem_map_equiv, huv'.not_gt] at h'
  rw [blockInv, key, Finset.card_insert_of_notMem hnot, Finset.card_map, blockInv]

/-- A word that does not increase within its block has a descent between neighbours of one. -/
theorem exists_descent (hr : Monotone r) {f : Fin n → Fin N} (hf : ¬ IsBlockSorted r f) :
    ∃ u v : Fin n, (v : ℕ) = u + 1 ∧ r u = r v ∧ f v < f u := by
  by_contra hne
  refine hf fun u v huv h => ?_
  have step : ∀ (d : ℕ) (u v : Fin n), (v : ℕ) = u + d → r u = r v → f u ≤ f v := by
    intro d
    induction d with
    | zero => exact fun u v hd _ => le_of_eq (congrArg f (Fin.ext (by omega)))
    | succ d ih =>
      intro u v hd h
      let w : Fin n := ⟨u + d, by omega⟩
      have h1 : r u ≤ r w := hr (Fin.le_def.2 (Nat.le_add_right _ _))
      have h2 : r w ≤ r v := hr (Fin.le_def.2 (by simp only [w]; omega))
      have hw : r u = r w := le_antisymm h1 (h ▸ h2)
      exact (ih u w rfl hw).trans (le_of_not_gt fun hlt => hne
        ⟨w, v, by simp only [w]; omega, hw.symm.trans h, hlt⟩)
  exact step (v - u) u v (by have := Fin.le_def.1 huv; omega) h

open Classical in
/-- The vector that is symmetric within the blocks and is `1` at the sorted word `f` and `0` at the
other sorted words. -/
noncomputable def symVec (q : K) (r f : Fin n → Fin N) : (Fin n → Fin N) →₀ K :=
  Finsupp.equivFunOnFinite.symm fun g => if SameBlocks r f g then q ^ blockInv r g else 0

open Classical in
/-- The coefficients of this vector. -/
theorem symVec_apply (q : K) (r f g : Fin n → Fin N) :
    symVec q r f g = if SameBlocks r f g then q ^ blockInv r g else 0 := by
  simp [symVec]

/-- The exchange formula for the coefficient at a word with a given order at the two
positions. -/
theorem exchange_apply_cases {q : K} (hq : q ≠ 0) (u v : Fin n) (y : (Fin n → Fin N) →₀ K)
    (f : Fin n → Fin N) :
    (f u < f v → exchange q u v y f = y (f ∘ Equiv.swap u v)) ∧
      (f u = f v → exchange q u v y f = q * y f) ∧
      (f v < f u →
        exchange q u v y f = (q - q⁻¹) * y f + y (f ∘ Equiv.swap u v)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [exchange_apply]
  · rw [alpha_of_lt _ _ h, beta_of_lt _ h]
    field_simp
    ring
  · rw [h, alpha_self, beta_self]
    field_simp
    ring
  · rw [alpha_of_gt _ _ h, beta_of_gt _ h]
    field_simp

/-- The vector of a word is symmetric within the blocks. -/
theorem isBlockSymmetric_symVec {q : K} (hq : q ≠ 0) (r f : Fin n → Fin N) :
    IsBlockSymmetric q r (symVec q r f) := by
  classical
  intro u v huv hr
  refine Finsupp.ext fun g => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  have hsame : SameBlocks r f (g ∘ Equiv.swap u v) ↔ SameBlocks r f g := by
    refine ⟨fun h => ?_, fun h => h.comp (comp_swap_eq hr)⟩
    have h' := h.comp (σ := Equiv.swap u v) (comp_swap_eq hr)
    rwa [comp_swap_swap] at h'
  obtain ⟨hlt, heq, hgt⟩ := exchange_apply_cases hq u v (symVec q r f) g
  rcases lt_trichotomy (g u) (g v) with h | h | h
  · rw [hlt h, symVec_apply, symVec_apply, blockInv_comp_swap huv hr h]
    simp only [hsame]
    split_ifs <;> ring
  · rw [heq h]
  · have hinv := blockInv_comp_swap (f := g ∘ Equiv.swap u v) huv hr (by simpa using h)
    rw [comp_swap_swap] at hinv
    rw [hgt h, symVec_apply, symVec_apply, hinv]
    simp only [hsame]
    split_ifs
    · rw [pow_succ]
      field_simp
      ring
    · ring

/-- At sorted words the vector of `f` is the indicator of `f`. -/
theorem symVec_apply_sorted (q : K) (hr : Monotone r) {f g : Fin n → Fin N}
    (hf : IsBlockSorted r f) (hg : IsBlockSorted r g) :
    symVec q r f g = if g = f then 1 else 0 := by
  classical
  rw [symVec_apply, hg.blockInv_eq_zero, pow_zero]
  exact if_congr ⟨fun h => h.eq hr hf hg, fun h => h ▸ SameBlocks.refl r f⟩ rfl rfl

/-- A symmetric vector that vanishes at the sorted words is zero. -/
theorem IsBlockSymmetric.eq_zero {q : K} (hq : q ≠ 0) (hr : Monotone r)
    {y : (Fin n → Fin N) →₀ K} (hy : IsBlockSymmetric q r y)
    (h0 : ∀ g, IsBlockSorted r g → y g = 0) : y = 0 := by
  refine Finsupp.ext fun g => ?_
  induction hk : blockInv r g using Nat.strong_induction_on generalizing g with
  | _ k ih =>
    by_cases hg : IsBlockSorted r g
    · exact h0 g hg
    obtain ⟨u, v, huv, hb, hlt⟩ := exists_descent hr hg
    have hinv := blockInv_comp_swap (f := g ∘ Equiv.swap u v) huv hb (by simpa using hlt)
    rw [comp_swap_swap] at hinv
    have h := congrArg (fun z : (Fin n → Fin N) →₀ K => z g) (hy u v huv hb)
    simp only [(exchange_apply_cases hq u v y g).2.2 hlt, Finsupp.smul_apply, smul_eq_mul] at h
    rw [ih _ (by omega) (g ∘ Equiv.swap u v) rfl] at h
    simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero] at h
    have h' : q⁻¹ * y g = 0 := by linear_combination -h
    simpa [hq] using h'

/-- Symmetric vectors form a subspace. -/
noncomputable def blockSymmetric (q : K) (r : Fin n → Fin N) : Submodule K ((Fin n → Fin N) →₀ K) :=
  ⨅ (u : Fin n) (v : Fin n) (_ : (v : ℕ) = u + 1) (_ : r u = r v),
    LinearMap.ker (exchange q u v - q • LinearMap.id)

/-- Membership in that subspace. -/
theorem mem_blockSymmetric {q : K} {y : (Fin n → Fin N) →₀ K} :
    y ∈ blockSymmetric q r ↔ IsBlockSymmetric q r y := by
  simp [blockSymmetric, IsBlockSymmetric, sub_eq_zero]

open Classical in
/-- A symmetric vector is the combination of the vectors of sorted words with its coefficients
there. -/
theorem IsBlockSymmetric.eq_sum_symVec {q : K} (hq : q ≠ 0) (hr : Monotone r)
    {y : (Fin n → Fin N) →₀ K} (hy : IsBlockSymmetric q r y) :
    y = ∑ g ∈ Finset.univ.filter (IsBlockSorted r), y g • symVec q r g := by
  refine sub_eq_zero.1 (IsBlockSymmetric.eq_zero hq hr (mem_blockSymmetric.1 ?_) fun g hg => ?_)
  · exact sub_mem (mem_blockSymmetric.2 hy) (Submodule.sum_mem _ fun f _ =>
      Submodule.smul_mem _ _ (mem_blockSymmetric.2 (isBlockSymmetric_symVec hq r f)))
  · rw [Finsupp.sub_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single g]
    · simp [symVec_apply_sorted q hr hg hg]
    · intro f hf hne
      simp [symVec_apply_sorted q hr (Finset.mem_filter.1 hf).2 hg, hne.symm]
    · simp [hg]

end QuantumSchurWeyl
