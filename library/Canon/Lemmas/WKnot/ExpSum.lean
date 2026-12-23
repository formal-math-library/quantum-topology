import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Algebra.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Congruence.Basic

/-!
# Exponential sums and exponentials in algebras over `ℚ`

The algebra behind the expansion of long w-knots by cabling, with no reference to diagrams.

* Sums weighted by products of the coefficients `ε ^ k / k!` of exponentials (`WKnot.expSum`)
  and the rules for splitting them.
* The exponential identity of the third Reidemeister move (`WKnot.exp_triple_comm`): for
  `A`, `B`, `C` such that, under a linear map and in every context, `A` commutes with `B` and
  `A + B` commutes with `C`, the exponentials of `A`, `B`, `C` may be put in the reverse order.
-/

section

/-!
## Sums weighted by products of exponential coefficients

For a finite set `s` of indices, a weight `ε a` for each index and a quantity `G k` that
depends on a multiplicity `k a` for each index, `expSum ε s n G` is the sum of
`(∏ a ∈ s, ε a ^ k a / (k a)!) • G k` over all multiplicities `k` supported in `s` with total
`n`: the part of degree `n` of a product of exponentials. This file has the rules for
splitting such sums.

### Main results

* `WKnot.expSum_insert`: splitting off one index; `WKnot.expSum_singleton`,
  `WKnot.expSum_pair`, `WKnot.expSum_triple` are the sums over one, two and three indices.
* `WKnot.expSum_union_congr`: localisation to a part of the index set.
* `WKnot.expSum_image`: renaming the indices.
* `WKnot.sum_antidiagonal_pow_div_factorial`: the binomial formula with divided powers.
* `WKnot.sum_powerset_expSum_sdiff_of_lt`, `WKnot.sum_powerset_expSum_sdiff_card`: inclusion
  and exclusion over the subsets of a set of marked indices.
-/

namespace WKnot

open Finset

variable {ι κ V : Type*} [DecidableEq ι] [DecidableEq κ] [AddCommGroup V] [Module ℚ V]

/-- The coefficient `∏ a ∈ s, ε a ^ k a / (k a)!` of the multiplicity `k`. -/
def expWeight (ε : ι → ℚ) (s : Finset ι) (k : ι → ℕ) : ℚ :=
  ∏ a ∈ s, ε a ^ k a / (k a).factorial

/-- The sum of `expWeight ε s k • G k` over the multiplicities `k` supported in `s` with
total `n`. -/
noncomputable def expSum (ε : ι → ℚ) (s : Finset ι) (n : ℕ) (G : (ι → ℕ) → V) : V :=
  ∑ k ∈ piAntidiag s n, expWeight ε s k • G k

omit [DecidableEq ι] in
/-- The coefficient depends only on the multiplicities of the indices in `s`. -/
theorem expWeight_congr {ε : ι → ℚ} {s : Finset ι} {k k' : ι → ℕ} (h : ∀ a ∈ s, k a = k' a) :
    expWeight ε s k = expWeight ε s k' :=
  Finset.prod_congr rfl fun a ha => by rw [h a ha]

/-- The coefficient over `insert a s` splits off the factor of `a`. -/
theorem expWeight_insert {a : ι} {s : Finset ι} (ha : a ∉ s) (ε : ι → ℚ) (k : ι → ℕ) :
    expWeight ε (insert a s) k = ε a ^ k a / (k a).factorial * expWeight ε s k := by
  simp [expWeight, Finset.prod_insert ha]

/-- Two quantities that agree on the multiplicities supported in `s` with total `n` have the
same sum. -/
theorem expSum_congr {ε : ι → ℚ} {s : Finset ι} {n : ℕ} {G G' : (ι → ℕ) → V}
    (h : ∀ k ∈ piAntidiag s n, G k = G' k) : expSum ε s n G = expSum ε s n G' :=
  Finset.sum_congr rfl fun k hk => by rw [h k hk]

/-- Without indices only the zero multiplicity is left, in degree `0`. -/
theorem expSum_empty (ε : ι → ℚ) (n : ℕ) (G : (ι → ℕ) → V) :
    expSum ε ∅ n G = if n = 0 then G 0 else 0 := by
  unfold expSum
  rw [piAntidiag_empty]
  split_ifs with hn
  · simp [expWeight]
  · simp

/-- Splitting off one index. -/
theorem expSum_insert {a : ι} {s : Finset ι} (ha : a ∉ s) (ε : ι → ℚ) (n : ℕ)
    (G : (ι → ℕ) → V) :
    expSum ε (insert a s) n G =
      ∑ p ∈ antidiagonal n, (ε a ^ p.1 / (p.1).factorial) •
        expSum ε s p.2 (fun k => G (Function.update k a p.1)) := by
  unfold expSum
  rw [← Finset.cons_eq_insert a s ha, piAntidiag_cons ha n, Finset.sum_disjiUnion]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_map, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hfa : f a = 0 := by
    by_contra h
    exact ha ((mem_piAntidiag.1 hf).2 a h)
  have hup : (addRightEmbedding fun t => if t = a then p.1 else 0) f = Function.update f a p.1 := by
    funext t
    by_cases hta : t = a
    · subst hta
      simp [hfa]
    · simp [hta]
  rw [hup, Finset.cons_eq_insert, expWeight_insert ha, Function.update_self, mul_smul]
  congr 2
  exact expWeight_congr fun b hb => Function.update_of_ne (fun h : b = a => ha (h ▸ hb)) _ _

/-- The sum over one index has one term. -/
theorem expSum_singleton (ε : ι → ℚ) (a : ι) (n : ℕ) (G : (ι → ℕ) → V) :
    expSum ε {a} n G = (ε a ^ n / n.factorial) • G (fun x => if x = a then n else 0) := by
  have h : ({a} : Finset ι) = insert a ∅ := rfl
  rw [h, expSum_insert (Finset.notMem_empty a)]
  simp only [expSum_empty]
  rw [Finset.sum_eq_single (n, 0)]
  · have hG : Function.update (0 : ι → ℕ) a n = fun x => if x = a then n else 0 := by
      funext x
      by_cases hx : x = a
      · subst hx
        simp
      · simp [hx]
    simp [hG]
  · intro p hp hne
    have hp2 : p.2 ≠ 0 := by
      intro h0
      apply hne
      have := mem_antidiagonal.1 hp
      ext
      · simp only
        omega
      · exact h0
    simp [hp2]
  · intro h
    exact absurd (mem_antidiagonal.2 (by simp)) h

/-- The sum over two indices is a sum over the ways to split the degree in two. -/
theorem expSum_pair {a b : ι} (hab : a ≠ b) (ε : ι → ℚ) (n : ℕ) (G : (ι → ℕ) → V) :
    expSum ε {a, b} n G =
      ∑ p ∈ antidiagonal n, (ε a ^ p.1 / (p.1).factorial * (ε b ^ p.2 / (p.2).factorial)) •
        G (fun x => if x = a then p.1 else if x = b then p.2 else 0) := by
  rw [expSum_insert (by simpa using hab)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [expSum_singleton, smul_smul]
  congr 2
  funext x
  by_cases hx : x = a
  · subst hx
    simp
  · simp [hx]

/-- The sum over three indices is a sum over the ways to split the degree in three. -/
theorem expSum_triple {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ε : ι → ℚ) (n : ℕ)
    (G : (ι → ℕ) → V) :
    expSum ε {a, b, c} n G =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (ε a ^ p.1 / (p.1).factorial * (ε b ^ q.1 / (q.1).factorial) *
          (ε c ^ q.2 / (q.2).factorial)) •
          G (fun x => if x = a then p.1 else if x = b then q.1 else if x = c then q.2 else 0) := by
  rw [expSum_insert (by simp [hab, hac])]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [expSum_pair hbc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_smul, mul_assoc]
  congr 2
  funext x
  by_cases hx : x = a
  · subst hx
    simp
  · simp [hx]

/-- Localisation: two quantities whose sums over the multiplicities of the indices in `L`,
respectively `L'`, agree for every choice of the other multiplicities have the same sums
over all multiplicities. -/
theorem expSum_union_congr {s L L' : Finset ι} (hL : Disjoint s L) (hL' : Disjoint s L')
    (ε : ι → ℚ) (G G' : (ι → ℕ) → V)
    (h : ∀ (k : ι → ℕ) (d : ℕ),
      expSum ε L d (fun j => G (fun x => if x ∈ L then j x else k x)) =
        expSum ε L' d (fun j => G' (fun x => if x ∈ L' then j x else k x))) (n : ℕ) :
    expSum ε (s ∪ L) n G = expSum ε (s ∪ L') n G' := by
  induction s using Finset.induction_on generalizing G G' n with
  | empty =>
    rw [Finset.empty_union, Finset.empty_union]
    have key : ∀ (L : Finset ι) (G : (ι → ℕ) → V),
        expSum ε L n (fun j => G (fun x => if x ∈ L then j x else 0)) = expSum ε L n G := by
      intro L G
      refine expSum_congr fun j hj => ?_
      congr 1
      funext x
      by_cases hx : x ∈ L
      · simp [hx]
      · have : j x = 0 := by
          by_contra h0
          exact hx ((mem_piAntidiag.1 hj).2 x h0)
        simp [hx, this]
    rw [← key L G, ← key L' G']
    exact h 0 n
  | insert y s hy ih =>
    have hyL : y ∉ L := fun hmem => Finset.disjoint_left.1 hL (Finset.mem_insert_self y s) hmem
    have hyL' : y ∉ L' := fun hmem => Finset.disjoint_left.1 hL' (Finset.mem_insert_self y s) hmem
    have hsL : Disjoint s L := Finset.disjoint_of_subset_left (Finset.subset_insert y s) hL
    have hsL' : Disjoint s L' := Finset.disjoint_of_subset_left (Finset.subset_insert y s) hL'
    rw [Finset.insert_union, Finset.insert_union,
      expSum_insert (by simp [hy, hyL]), expSum_insert (by simp [hy, hyL'])]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    refine ih hsL hsL' _ _ (fun k d => ?_) p.2
    have key : ∀ (L : Finset ι), y ∉ L → ∀ (j : ι → ℕ),
        Function.update (fun x => if x ∈ L then j x else k x) y p.1 =
          fun x => if x ∈ L then j x else Function.update k y p.1 x := by
      intro L hyL j
      funext x
      by_cases hx : x = y
      · subst hx
        simp [hyL]
      · simp [hx]
    simp only [key L hyL, key L' hyL']
    exact h (Function.update k y p.1) d

/-- Renaming the indices. -/
theorem expSum_image {f : ι → κ} {s : Finset ι} (hf : Set.InjOn f s) (ε : κ → ℚ) (n : ℕ)
    (G : (ι → ℕ) → V) (hG : ∀ k k' : ι → ℕ, (∀ a ∈ s, k a = k' a) → G k = G k') :
    expSum ε (s.image f) n (fun k => G (k ∘ f)) = expSum (ε ∘ f) s n G := by
  induction s using Finset.induction_on generalizing G n with
  | empty =>
    rw [Finset.image_empty, expSum_empty, expSum_empty]
    rfl
  | insert a s ha ih =>
    have hfs : Set.InjOn f s := hf.mono (by simp)
    have hfa : f a ∉ s.image f := by
      intro hmem
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hmem
      have : b = a := hf (by simp [hb]) (by simp) hba
      exact ha (this ▸ hb)
    rw [Finset.image_insert, expSum_insert hfa, expSum_insert ha]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← ih hfs p.2 (fun k => G (Function.update k a p.1))]
    · refine expSum_congr fun k _ => hG _ _ fun b hb => ?_
      by_cases hba : b = a
      · subst hba
        simp
      · have hne : f b ≠ f a := fun h => hba (hf hb (by simp) h)
        simp [hba, hne]
    · intro k k' hkk'
      refine hG _ _ fun b hb => ?_
      by_cases hba : b = a
      · subst hba
        simp
      · have hbs : b ∈ s := by
          rcases Finset.mem_insert.1 hb with h | h
          · exact absurd h hba
          · exact h
        simp [hba, hkk' b hbs]

/-- The binomial formula with divided powers. -/
theorem sum_antidiagonal_pow_div_factorial (x y : ℚ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, (x ^ p.1 / (p.1).factorial * (y ^ p.2 / (p.2).factorial)) =
      (x + y) ^ n / n.factorial := by
  rw [(Commute.all x y).add_pow', Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = n := mem_antidiagonal.1 hp
  have h1 : ((p.1).factorial : ℚ) ≠ 0 := by exact_mod_cast (p.1).factorial_ne_zero
  have h2 : ((p.2).factorial : ℚ) ≠ 0 := by exact_mod_cast (p.2).factorial_ne_zero
  have h3 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc : (n.choose p.1 : ℚ) * (p.1).factorial * (p.2).factorial = n.factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
    rw [← Nat.choose_symm_add, hp'] at this
    exact_mod_cast this
  rw [nsmul_eq_mul]
  field_simp
  rw [← hc]
  ring

/-- Leaving out the indices of `T`: the sum over the multiplicities supported in `s \ T` is
the sum over those supported in `s` that vanish on `T`. -/
theorem expSum_sdiff (ε : ι → ℚ) (s T : Finset ι) (n : ℕ) (G : (ι → ℕ) → V) :
    expSum ε (s \ T) n G =
      ∑ k ∈ piAntidiag s n, (∏ a ∈ T, if k a = 0 then (1 : ℚ) else 0) • expWeight ε s k • G k := by
  have hind : ∀ k : ι → ℕ, (∏ a ∈ T, if k a = 0 then (1 : ℚ) else 0) =
      if ∀ a ∈ T, k a = 0 then 1 else 0 := by
    intro k
    split_ifs with hk
    · exact Finset.prod_eq_one fun a ha => by simp [hk a ha]
    · simp only [not_forall] at hk
      obtain ⟨a, ha, hka⟩ := hk
      exact Finset.prod_eq_zero ha (by simp [hka])
  have hfilter : piAntidiag (s \ T) n = (piAntidiag s n).filter fun k => ∀ a ∈ T, k a = 0 := by
    ext k
    simp only [mem_piAntidiag, Finset.mem_filter, Finset.mem_sdiff, ne_eq]
    constructor
    · rintro ⟨hsum, hsupp⟩
      have hT : ∀ a ∈ T, k a = 0 := fun a ha => by
        by_contra h0
        exact (hsupp a h0).2 ha
      refine ⟨⟨?_, fun a ha => (hsupp a ha).1⟩, hT⟩
      rw [← hsum]
      refine (Finset.sum_subset Finset.sdiff_subset fun a has hna => ?_).symm
      by_contra h0
      exact hna (Finset.mem_sdiff.2 (hsupp a h0))
    · rintro ⟨⟨hsum, hsupp⟩, hT⟩
      refine ⟨?_, fun a ha => ⟨hsupp a ha, fun haT => ha (hT a haT)⟩⟩
      rw [← hsum]
      refine Finset.sum_subset Finset.sdiff_subset fun a has hna => ?_
      by_contra h0
      exact hna (Finset.mem_sdiff.2 ⟨has, fun haT => h0 (hT a haT)⟩)
  unfold expSum
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hind k]
  split_ifs with hk
  · rw [one_smul]
    congr 1
    refine Finset.prod_subset Finset.sdiff_subset fun a has hna => ?_
    have haT : a ∈ T := by
      by_contra h
      exact hna (Finset.mem_sdiff.2 ⟨has, h⟩)
    simp [hk a haT]
  · rw [zero_smul]

/-- Inclusion and exclusion: the alternating sum over the subsets `S` of `M` of the sums in
which the indices of `M \ S` are left out is the sum over the multiplicities that vanish
nowhere on `M`, with the weights of the indices of `M` multiplied in. -/
theorem sum_powerset_expSum_sdiff (ε : ι → ℚ) (s M : Finset ι) (n : ℕ) (G : (ι → ℕ) → V) :
    ∑ S ∈ M.powerset, ((∏ a ∈ S, ε a) * ∏ a ∈ M \ S, (-ε a)) • expSum ε (s \ (M \ S)) n G =
      ∑ k ∈ piAntidiag s n, (∏ a ∈ M, if k a = 0 then 0 else ε a) • expWeight ε s k • G k := by
  simp only [expSum_sdiff, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  have hterm : ∀ a ∈ M, (if k a = 0 then (0 : ℚ) else ε a) =
      ε a + -ε a * (if k a = 0 then 1 else 0) := by
    intro a _
    split_ifs <;> ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- Inclusion and exclusion, below the number of marked indices: the alternating sum over
the subsets `S` of `M` of the sums in which the indices of `M \ S` are left out vanishes in
the degrees below `M.card`. -/
theorem sum_powerset_expSum_sdiff_of_lt {s M : Finset ι} (hM : M ⊆ s) (ε : ι → ℚ) {n : ℕ}
    (hn : n < M.card) (G : (ι → ℕ) → V) :
    ∑ S ∈ M.powerset, ((∏ a ∈ S, ε a) * ∏ a ∈ M \ S, (-ε a)) •
      expSum ε (s \ (M \ S)) n G = 0 := by
  rw [sum_powerset_expSum_sdiff]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hex : ∃ a ∈ M, k a = 0 := by
    by_contra! hne
    have h1 : M.card ≤ ∑ a ∈ M, k a := by
      simpa using Finset.card_nsmul_le_sum M k 1 fun a ha => Nat.one_le_iff_ne_zero.2 (hne a ha)
    have h2 : ∑ a ∈ M, k a ≤ ∑ a ∈ s, k a :=
      Finset.sum_le_sum_of_subset hM
    have h3 : ∑ a ∈ s, k a = n := (mem_piAntidiag.1 hk).1
    omega
  obtain ⟨a, ha, hka⟩ := hex
  rw [Finset.prod_eq_zero ha (by simp [hka]), zero_smul]

/-- Inclusion and exclusion, in the degree `M.card`: only the multiplicity that is `1` on
`M` and `0` elsewhere is left. -/
theorem sum_powerset_expSum_sdiff_card {s M : Finset ι} (hM : M ⊆ s) (ε : ι → ℚ)
    (G : (ι → ℕ) → V) :
    ∑ S ∈ M.powerset, ((∏ a ∈ S, ε a) * ∏ a ∈ M \ S, (-ε a)) •
      expSum ε (s \ (M \ S)) M.card G =
        (∏ a ∈ M, ε a ^ 2) • G (fun a => if a ∈ M then 1 else 0) := by
  rw [sum_powerset_expSum_sdiff]
  have hmem : (fun a => if a ∈ M then 1 else 0) ∈ piAntidiag s M.card := by
    rw [mem_piAntidiag]
    refine ⟨?_, fun a ha => ?_⟩
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hM]
      simp
    · by_contra has
      exact ha (if_neg fun haM => has (hM haM))
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · rw [smul_smul]
    congr 1
    have h1 : (∏ a ∈ M, if (if a ∈ M then 1 else 0) = 0 then (0 : ℚ) else ε a) = ∏ a ∈ M, ε a :=
      Finset.prod_congr rfl fun a ha => by simp [ha]
    have h2 : expWeight ε s (fun a => if a ∈ M then 1 else 0) = ∏ a ∈ M, ε a := by
      unfold expWeight
      rw [← Finset.prod_subset hM]
      · exact Finset.prod_congr rfl fun a ha => by simp [ha]
      · intro a _ ha
        simp [ha]
    rw [h1, h2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by ring
  · intro k hk hne
    have hex : ∃ a ∈ M, k a = 0 := by
      by_contra! hne'
      apply hne
      have hpos : ∀ a ∈ M, 1 ≤ k a := fun a ha => Nat.one_le_iff_ne_zero.2 (hne' a ha)
      have h1 : M.card ≤ ∑ a ∈ M, k a := by
        simpa using Finset.card_nsmul_le_sum M k 1 hpos
      have h2 : ∑ a ∈ s \ M, k a + ∑ a ∈ M, k a = ∑ a ∈ s, k a := Finset.sum_sdiff hM
      have h3 : ∑ a ∈ s, k a = M.card := (mem_piAntidiag.1 hk).1
      have h4 : ∑ a ∈ s \ M, k a = 0 := by omega
      have h5 : ∑ a ∈ M, k a = M.card := by omega
      have h6 : ∀ a ∈ M, k a = 1 := by
        intro a ha
        by_contra hka
        have hlt : ∑ a ∈ M, 1 < ∑ a ∈ M, k a :=
          Finset.sum_lt_sum hpos ⟨a, ha, lt_of_le_of_ne (hpos a ha) (Ne.symm hka)⟩
        simp at hlt
        omega
      funext a
      by_cases haM : a ∈ M
      · simp [haM, h6 a haM]
      · by_cases has : a ∈ s
        · simpa [haM] using (Finset.sum_eq_zero_iff.1 h4) a (Finset.mem_sdiff.2 ⟨has, haM⟩)
        · have : k a = 0 := by
            by_contra h0
            exact has ((mem_piAntidiag.1 hk).2 a h0)
          simp [haM, this]
    obtain ⟨a, ha, hka⟩ := hex
    rw [Finset.prod_eq_zero ha (by simp [hka]), zero_smul]

end WKnot


end

section

/-!
## Exponentials of three elements with two commutation rules

Let `A`, `B`, `C` be elements of an algebra over `ℚ` such that, modulo the kernel of a linear
map `Ψ` in every context, `A` commutes with `B` and `A + B` commutes with `C`. Then, under
`Ψ`, `exp (s A) exp (s B) exp (t C) = exp (t C) exp (s B) exp (s A)` and
`exp (s A) exp (t C) exp (- s B) = exp (- s B) exp (t C) exp (s A)`, degree by degree.

The proof passes to the quotient of the algebra by the ring congruence `x ~ y` iff
`Ψ (u * x * v) = Ψ (u * y * v)` for all `u`, `v` (`WKnot.contextCon`), where the commutation
rules hold on the nose, and computes there with the formal exponential series
`WKnot.expSeries x = ∑ x ^ n / n!`, which is multiplicative on commuting elements
(`WKnot.expSeries_mul_of_commute`).
-/

namespace WKnot

open Finset

section Series

variable {Q : Type*} [Ring Q] [Algebra ℚ Q]

/-- The formal exponential series `∑ x ^ n / n!` of an element of an algebra over `ℚ`. -/
noncomputable def expSeries (x : Q) : PowerSeries Q :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • x ^ n

/-- The coefficients of the formal exponential series. -/
theorem coeff_expSeries (x : Q) (n : ℕ) :
    PowerSeries.coeff n (expSeries x) = ((n.factorial : ℚ)⁻¹) • x ^ n :=
  PowerSeries.coeff_mk _ _

/-- The coefficients of the formal exponential series of a scalar multiple. -/
theorem coeff_expSeries_smul (s : ℚ) (x : Q) (n : ℕ) :
    PowerSeries.coeff n (expSeries (s • x)) = (s ^ n / (n.factorial : ℚ)) • x ^ n := by
  rw [coeff_expSeries, smul_pow, smul_smul, div_eq_mul_inv, mul_comm]

/-- The formal exponential series is multiplicative on commuting elements. -/
theorem expSeries_mul_of_commute {x y : Q} (h : Commute x y) :
    expSeries x * expSeries y = expSeries (x + y) := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_expSeries, h.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = n := mem_antidiagonal.1 hp
  rw [coeff_expSeries, coeff_expSeries, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul]
  congr 1
  have h1 : ((n.factorial : ℕ) : ℚ) = (n.choose p.1 : ℚ) * (p.1.factorial : ℚ)
      * (p.2.factorial : ℚ) := by
    rw [← hp', Nat.choose_symm_add]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial p.1 p.2).symm
  have h4 : (n.choose p.1 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (hp' ▸ Nat.le_add_right _ _)).ne'
  rw [h1, mul_assoc, mul_inv, mul_comm (n.choose p.1 : ℚ)⁻¹, mul_assoc, inv_mul_cancel₀ h4,
    mul_one, mul_inv]

/-- The formal exponential series of commuting elements commute. -/
theorem commute_expSeries {x y : Q} (h : Commute x y) :
    Commute (expSeries x) (expSeries y) := by
  change expSeries x * expSeries y = expSeries y * expSeries x
  rw [expSeries_mul_of_commute h, expSeries_mul_of_commute h.symm, add_comm]

/-- The coefficients of a product of three formal exponential series of scalar multiples,
bracketed to the right. -/
theorem coeff_expSeries_mul_mul (r s t : ℚ) (x y z : Q) (n : ℕ) :
    PowerSeries.coeff n (expSeries (r • x) * (expSeries (s • y) * expSeries (t • z)))
      = ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (r ^ p.1 / (p.1).factorial * (s ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • (x ^ p.1 * y ^ q.1 * z ^ q.2) := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_expSeries_smul, coeff_expSeries_smul, coeff_expSeries_smul, smul_mul_smul_comm,
    smul_mul_smul_comm, mul_assoc, mul_assoc]

/-- The coefficients of a product of three formal exponential series of scalar multiples,
bracketed to the left and read from the right. -/
theorem coeff_expSeries_mul_mul' (r s t : ℚ) (x y z : Q) (n : ℕ) :
    PowerSeries.coeff n ((expSeries (t • z) * expSeries (s • y)) * expSeries (r • x))
      = ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (r ^ p.1 / (p.1).factorial * (s ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • (z ^ q.2 * y ^ q.1 * x ^ p.1) := by
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, PowerSeries.coeff_mul, Finset.sum_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, coeff_expSeries_smul, coeff_expSeries_smul,
    coeff_expSeries_smul, smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  ring

/-- For commuting `a`, `b` such that `a + b` commutes with `c`, the products
`exp (s a) exp (s b) exp (t c)` and `exp (t c) exp (s b) exp (s a)` agree degree by degree. -/
theorem sum_smul_pow_mul_pow_mul_pow {a b c : Q} (hab : Commute a b) (hc : Commute (a + b) c)
    (s t : ℚ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (s ^ p.1 / (p.1).factorial * (s ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • (a ^ p.1 * b ^ q.1 * c ^ q.2) =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (s ^ p.1 / (p.1).factorial * (s ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • (c ^ q.2 * b ^ q.1 * a ^ p.1) := by
  rw [← coeff_expSeries_mul_mul, ← coeff_expSeries_mul_mul']
  congr 1
  have hab' : Commute (s • a) (s • b) := (hab.smul_left s).smul_right s
  have hc' : Commute (s • a + s • b) (t • c) := by
    rw [← smul_add]
    exact (hc.smul_left s).smul_right t
  rw [← mul_assoc, expSeries_mul_of_commute hab', (commute_expSeries hc').eq, mul_assoc,
    ← expSeries_mul_of_commute hab', (commute_expSeries hab').eq]

/-- The coefficients of a product of three formal exponential series of scalar multiples,
bracketed to the right, with the last two factors indexed in the opposite order. -/
theorem coeff_expSeries_mul_mul_swap (r s t : ℚ) (x y z : Q) (n : ℕ) :
    PowerSeries.coeff n (expSeries (r • x) * (expSeries (t • z) * expSeries (s • y)))
      = ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (r ^ p.1 / (p.1).factorial * (s ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • (x ^ p.1 * z ^ q.2 * y ^ q.1) := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, coeff_expSeries_smul, coeff_expSeries_smul,
    coeff_expSeries_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_assoc (x ^ p.1)]
  congr 1
  ring

/-- The coefficients of a product of three formal exponential series of scalar multiples,
bracketed to the left, with the last factor indexed first. -/
theorem coeff_expSeries_mul_mul_swap' (r s t : ℚ) (x y z : Q) (n : ℕ) :
    PowerSeries.coeff n ((expSeries (s • y) * expSeries (t • z)) * expSeries (r • x))
      = ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (r ^ p.1 / (p.1).factorial * (s ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • (y ^ q.1 * z ^ q.2 * x ^ p.1) := by
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_expSeries_smul, coeff_expSeries_smul, coeff_expSeries_smul, smul_mul_smul_comm,
    smul_mul_smul_comm]
  congr 1
  ring

/-- For commuting `a`, `b` such that `a + b` commutes with `c`, the products
`exp (s a) exp (t c) exp (- s b)` and `exp (- s b) exp (t c) exp (s a)` agree degree by
degree. -/
theorem sum_smul_pow_mul_pow_mul_pow_neg {a b c : Q} (hab : Commute a b)
    (hc : Commute (a + b) c) (s t : ℚ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (s ^ p.1 / (p.1).factorial * ((-s) ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • (a ^ p.1 * c ^ q.2 * b ^ q.1) =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (s ^ p.1 / (p.1).factorial * ((-s) ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • (b ^ q.1 * c ^ q.2 * a ^ p.1) := by
  rw [← coeff_expSeries_mul_mul_swap, ← coeff_expSeries_mul_mul_swap']
  congr 1
  have hda : Commute (a + b) a := (Commute.refl a).add_left hab.symm
  have hWX : Commute (expSeries ((-s) • (a + b))) (expSeries (s • a)) :=
    commute_expSeries ((hda.smul_left (-s)).smul_right s)
  have hWZ : Commute (expSeries ((-s) • (a + b))) (expSeries (t • c)) :=
    commute_expSeries ((hc.smul_left (-s)).smul_right t)
  have hb : (-s) • b = (-s) • (a + b) + s • a := by
    rw [smul_add, neg_smul, neg_smul]
    abel
  rw [hb, ← expSeries_mul_of_commute ((hda.smul_left (-s)).smul_right s)]
  calc expSeries (s • a) * (expSeries (t • c) * (expSeries (-s • (a + b)) * expSeries (s • a)))
      = expSeries (s • a) * ((expSeries (t • c) * expSeries (-s • (a + b)))
          * expSeries (s • a)) := by rw [mul_assoc]
    _ = expSeries (s • a) * ((expSeries (-s • (a + b)) * expSeries (t • c))
          * expSeries (s • a)) := by rw [hWZ.eq]
    _ = (expSeries (s • a) * expSeries (-s • (a + b))) * expSeries (t • c)
          * expSeries (s • a) := by simp only [mul_assoc]
    _ = expSeries (-s • (a + b)) * expSeries (s • a) * expSeries (t • c)
          * expSeries (s • a) := by rw [hWX.eq]

end Series

section Context

variable {R V : Type*} [Ring R] [Algebra ℚ R] [AddCommGroup V] [Module ℚ V]

/-- The ring congruence attached to a linear map `Ψ` on an algebra: `x` and `y` are congruent
when `Ψ (u * x * v) = Ψ (u * y * v)` for all `u` and `v`. -/
def contextCon (Ψ : R →ₗ[ℚ] V) : RingCon R where
  r x y := ∀ u v : R, Ψ (u * x * v) = Ψ (u * y * v)
  iseqv := ⟨fun _ _ _ => rfl, fun h u v => (h u v).symm, fun h h' u v => (h u v).trans (h' u v)⟩
  mul' := by
    intro w x y z hwx hyz u v
    have h1 := hwx u (y * v)
    have h2 := hyz (u * x) v
    simp only [mul_assoc] at h1 h2 ⊢
    exact h1.trans h2
  add' := by
    intro w x y z hwx hyz u v
    simp only [mul_add, add_mul, map_add, hwx u v, hyz u v]

/-- Congruent elements have the same image under the linear map. -/
theorem contextCon_apply_eq (Ψ : R →ₗ[ℚ] V) {x y : R} (h : contextCon Ψ x y) : Ψ x = Ψ y := by
  have := h 1 1
  simpa using this

/-- Let `A` commute with `B`, and `A + B` with `C`, modulo the kernel of the linear map `Ψ` in
every context.  Then the terms of degree `n` of `exp (s A) exp (s B) exp (t C)` and of
`exp (t C) exp (s B) exp (s A)` have the same image under `Ψ`. -/
theorem exp_triple_comm (Ψ : R →ₗ[ℚ] V) (A B C : R)
    (hAB : ∀ u v : R, Ψ (u * (A * B) * v) = Ψ (u * (B * A) * v))
    (hC : ∀ u v : R, Ψ (u * ((A + B) * C) * v) = Ψ (u * (C * (A + B)) * v))
    (s t : ℚ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (s ^ p.1 / (p.1).factorial * (s ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • Ψ (A ^ p.1 * B ^ q.1 * C ^ q.2) =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (s ^ p.1 / (p.1).factorial * (s ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • Ψ (C ^ q.2 * B ^ q.1 * A ^ p.1) := by
  have hab : Commute ((contextCon Ψ).mk' A) ((contextCon Ψ).mk' B) := by
    change (contextCon Ψ).mk' A * (contextCon Ψ).mk' B
      = (contextCon Ψ).mk' B * (contextCon Ψ).mk' A
    rw [← map_mul, ← map_mul]
    exact (contextCon Ψ).eq.2 hAB
  have hc : Commute ((contextCon Ψ).mk' A + (contextCon Ψ).mk' B) ((contextCon Ψ).mk' C) := by
    change ((contextCon Ψ).mk' A + (contextCon Ψ).mk' B) * (contextCon Ψ).mk' C
      = (contextCon Ψ).mk' C * ((contextCon Ψ).mk' A + (contextCon Ψ).mk' B)
    rw [← map_add, ← map_mul, ← map_mul]
    exact (contextCon Ψ).eq.2 hC
  have key := sum_smul_pow_mul_pow_mul_pow hab hc s t n
  have hsmul : ∀ (r : ℚ) (x : R), (contextCon Ψ).mk' (r • x) = r • (contextCon Ψ).mk' x :=
    fun r x => (contextCon Ψ).coe_smul r x
  simp only [← map_pow, ← map_mul, ← hsmul, ← map_sum] at key
  have := contextCon_apply_eq Ψ ((contextCon Ψ).eq.1 key)
  simpa only [map_sum, map_smul] using this

/-- Let `A` commute with `B`, and `A + B` with `C`, modulo the kernel of the linear map `Ψ` in
every context.  Then the terms of degree `n` of `exp (s A) exp (t C) exp (- s B)` and of
`exp (- s B) exp (t C) exp (s A)` have the same image under `Ψ`. -/
theorem exp_triple_comm_neg (Ψ : R →ₗ[ℚ] V) (A B C : R)
    (hAB : ∀ u v : R, Ψ (u * (A * B) * v) = Ψ (u * (B * A) * v))
    (hC : ∀ u v : R, Ψ (u * ((A + B) * C) * v) = Ψ (u * (C * (A + B)) * v))
    (s t : ℚ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (s ^ p.1 / (p.1).factorial * ((-s) ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • Ψ (A ^ p.1 * C ^ q.2 * B ^ q.1) =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        (s ^ p.1 / (p.1).factorial * ((-s) ^ q.1 / (q.1).factorial) *
          (t ^ q.2 / (q.2).factorial)) • Ψ (B ^ q.1 * C ^ q.2 * A ^ p.1) := by
  have hab : Commute ((contextCon Ψ).mk' A) ((contextCon Ψ).mk' B) := by
    change (contextCon Ψ).mk' A * (contextCon Ψ).mk' B
      = (contextCon Ψ).mk' B * (contextCon Ψ).mk' A
    rw [← map_mul, ← map_mul]
    exact (contextCon Ψ).eq.2 hAB
  have hc : Commute ((contextCon Ψ).mk' A + (contextCon Ψ).mk' B) ((contextCon Ψ).mk' C) := by
    change ((contextCon Ψ).mk' A + (contextCon Ψ).mk' B) * (contextCon Ψ).mk' C
      = (contextCon Ψ).mk' C * ((contextCon Ψ).mk' A + (contextCon Ψ).mk' B)
    rw [← map_add, ← map_mul, ← map_mul]
    exact (contextCon Ψ).eq.2 hC
  have key := sum_smul_pow_mul_pow_mul_pow_neg hab hc s t n
  have hsmul : ∀ (r : ℚ) (x : R), (contextCon Ψ).mk' (r • x) = r • (contextCon Ψ).mk' x :=
    fun r x => (contextCon Ψ).coe_smul r x
  simp only [← map_pow, ← map_mul, ← hsmul, ← map_sum] at key
  have := contextCon_apply_eq Ψ ((contextCon Ψ).eq.1 key)
  simpa only [map_sum, map_smul] using this

end Context

end WKnot


end
