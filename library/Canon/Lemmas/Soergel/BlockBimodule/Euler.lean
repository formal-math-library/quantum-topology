import Canon.Lemmas.Soergel.BlockBimodule.Exact
import Canon.Lemmas.Soergel.BlockBimodule.Splitting
import Canon.Lemmas.Soergel.EulerAdditive
import Canon.Lemmas.Soergel.RouquierBraid
import Canon.Lemmas.Braid.Basic

/-!
# The Euler characteristic of `R ⊗_{R^P} R ⊗ Y` as the symmetriser of the blocks

For a colouring with intervals as colour classes `Soergel.blockWords c n` lists a reduced word
for each permutation of the blocks, built from the runs that move the last strand of a block down.
The Euler characteristic of `R ⊗_{R^P} R ⊗ Y`, `1 ⊗ 1` in degree zero, is the sum of
`q^{ℓ} χ(F(x) ⊗ Y)` over these words `x` of length `ℓ`
(`Soergel.eulerCharacteristic_blockBimodule_tensor`): the Euler characteristic turns `R ⊗_{R^P} R`
into the symmetriser of the Hecke algebra of the blocks.

The induction splits off the last variable of a block by `Soergel.htpyEquiv_blockSplitting`.
-/

open LaurentPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex

variable {n : ℕ} {ι : Type*}

section Words

open scoped Classical in
/-- The runs that end at the strand `N` and stay inside its block: the empty one and, if the
strand before has the same colour, the runs ending there followed by the crossing of the two. -/
def blockRuns (c : Fin n → ι) : ℕ → List (List (Fin (n - 1)))
  | 0 => [[]]
  | N + 1 =>
    if h : N + 1 < n then
      if c ⟨N, by omega⟩ = c ⟨N + 1, h⟩ then
        [] :: (blockRuns c N).map (· ++ [⟨N, by omega⟩])
      else [[]]
    else [[]]

/-- Words for the permutations of the strands before `N` that preserve the colours. -/
def blockWords (c : Fin n → ι) : ℕ → List (List (Fin (n - 1)))
  | 0 => [[]]
  | N + 1 => (blockRuns c N).flatMap fun z => (blockWords c N).map (z ++ ·)

/-- The letters of a run are crossings inside a block, below its end. -/
theorem of_mem_blockRuns {c : Fin n → ι} {N : ℕ} {x : List (Fin (n - 1))}
    (hx : x ∈ blockRuns c N) {l : Fin (n - 1)} (hl : l ∈ x) :
    c (lo n l) = c (hi n l) ∧ (l : ℕ) < N := by
  induction N generalizing x l with
  | zero =>
    rw [blockRuns, List.mem_singleton] at hx
    simp [hx] at hl
  | succ N ih =>
    rw [blockRuns] at hx
    split_ifs at hx with h hc
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp at hl
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rcases List.mem_append.1 hl with hl | hl
        · exact ⟨(ih hy hl).1, Nat.lt_succ_of_lt (ih hy hl).2⟩
        · rw [List.mem_singleton] at hl
          subst hl
          exact ⟨hc, Nat.lt_succ_self N⟩
    all_goals
      rw [List.mem_singleton] at hx
      simp [hx] at hl

/-- The letters of a word are crossings inside a block, below `N`. -/
theorem of_mem_blockWords {c : Fin n → ι} {N : ℕ} {x : List (Fin (n - 1))}
    (hx : x ∈ blockWords c N) {l : Fin (n - 1)} (hl : l ∈ x) :
    c (lo n l) = c (hi n l) ∧ (l : ℕ) + 1 < N := by
  induction N generalizing x with
  | zero =>
    rw [blockWords, List.mem_singleton] at hx
    simp [hx] at hl
  | succ N ih =>
    rw [blockWords, List.mem_flatMap] at hx
    obtain ⟨z, hz, hx⟩ := hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rcases List.mem_append.1 hl with hl | hl
    · exact ⟨(of_mem_blockRuns hz hl).1, Nat.succ_lt_succ (of_mem_blockRuns hz hl).2⟩
    · exact ⟨(ih hy hl).1, Nat.lt_succ_of_lt (ih hy hl).2⟩

/-- The runs are the empty one at the first strand of a block. -/
theorem blockRuns_eq_of_earlierCount {c : Fin n → ι} {v : Fin n}
    (h : earlierCount c v = 0) : blockRuns c v = [[]] := by
  classical
  obtain ⟨v, hv⟩ := v
  cases v with
  | zero => rfl
  | succ N =>
    change blockRuns c (N + 1) = [[]]
    rw [blockRuns, dif_pos hv, if_neg]
    intro hc
    rw [earlierCount, Finset.card_eq_zero] at h
    have : (⟨N, by omega⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := by
      rw [← h]
      simp [hc]
    simp at this

/-- The colours of two neighbours in a block agree. -/
theorem eq_of_earlierCount_pos {c : Fin n → ι} (hc : HasIntervalFibres c) {v : Fin n}
    (h : 0 < earlierCount c v) :
    ∃ i : Fin (n - 1), hi n i = v ∧ c (lo n i) = c (hi n i) := by
  classical
  obtain ⟨b, hb⟩ := Finset.card_pos.1 h
  simp only [Finset.mem_filter] at hb
  obtain ⟨-, hbv, hcb⟩ := hb
  have hlt : (b : ℕ) < v := hbv
  refine ⟨⟨(v : ℕ) - 1, by omega⟩, Fin.ext (by simp [hi]; omega), ?_⟩
  have h1 : hi n (⟨(v : ℕ) - 1, by omega⟩ : Fin (n - 1)) = v := Fin.ext (by simp [hi]; omega)
  rw [h1, hc b (lo n ⟨(v : ℕ) - 1, by omega⟩) v (Fin.le_def.2 (by simp [lo]; omega))
    (Fin.le_def.2 (by simp [lo])) hcb, hcb]

/-- The runs ending at the upper strand of a crossing inside a block. -/
theorem blockRuns_hi {c : Fin n → ι} {i : Fin (n - 1)} (hcol : c (lo n i) = c (hi n i)) :
    blockRuns c (hi n i) = [] :: (blockRuns c (lo n i)).map (· ++ [i]) := by
  obtain ⟨i, hi'⟩ := i
  change blockRuns c (i + 1) = _
  rw [blockRuns, dif_pos (show i + 1 < n by omega),
    if_pos (show c ⟨i, by omega⟩ = c ⟨i + 1, by omega⟩ from hcol)]
  rfl

/-- The lengths of the runs are the numbers below the size of the block so far. -/
theorem map_length_blockRuns {c : Fin n → ι} (hc : HasIntervalFibres c) :
    ∀ (d : ℕ) (v : Fin n), earlierCount c v = d →
      (blockRuns c v).map List.length = List.range (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro v h
    rw [blockRuns_eq_of_earlierCount h]
    rfl
  | succ d ih =>
    intro v h
    obtain ⟨i, rfl, hcol⟩ := eq_of_earlierCount_pos hc (v := v) (by omega)
    rw [earlierCount_hi hcol] at h
    rw [blockRuns_hi hcol, List.map_cons, List.map_map, List.range_succ_eq_map,
      ← ih (lo n i) (by omega), List.map_map]
    simp [Function.comp_def]

end Words

section Powers

/-- The power `q^a`. -/
def qPow (a : ℤ) : LaurentSeries (LaurentPolynomial ℤ) := HahnSeries.single a 1

/-- Powers of `q` multiply by adding exponents. -/
theorem qPow_mul (a b : ℤ) : qPow a * qPow b = qPow (a + b) := by
  rw [qPow, qPow, qPow, HahnSeries.single_mul_single, mul_one]

/-- The zeroth power of `q` is one. -/
theorem qPow_zero : qPow 0 = 1 := rfl

/-- The powers `q^(2ℓ)` of the runs are the even powers below twice the size of the block so
far. -/
theorem map_qPow_blockRuns {c : Fin n → ι} (hc : HasIntervalFibres c) (v : Fin n) :
    ((blockRuns c v).map fun z => qPow (2 * (z.length : ℤ))) =
      (List.range (earlierCount c v + 1)).map fun j : ℕ => qPow (2 * (j : ℤ)) := by
  rw [← map_length_blockRuns hc _ v rfl, List.map_map]
  rfl

/-- The sum of `q^(2|g|)` over the exponents of the basis is the sum of `q^(2ℓ)` over the words. -/
theorem sum_qPow_blockExponents {c : Fin n → ι} (hc : HasIntervalFibres c) : ∀ N ≤ n,
    ∑ g ∈ blockExponents (splitFrom c N), qPow (2 * ∑ b, (g b : ℤ)) =
      ((blockWords c N).map fun x => qPow (2 * (x.length : ℤ))).sum := by
  classical
  intro N
  induction N with
  | zero =>
    intro _
    have hbox : blockExponents (splitFrom c 0) = {fun _ => 0} := by
      ext e
      simp [mem_blockExponents, earlierCount_splitFrom, funext_iff]
    simp [hbox, blockWords]
  | succ N ih =>
    intro hN
    obtain ⟨v, rfl⟩ : ∃ v : Fin n, (v : ℕ) = N := ⟨⟨N, by omega⟩, rfl⟩
    have hruns : ∑ j ∈ Finset.range (earlierCount c v + 1), qPow (2 * (j : ℤ)) =
        ((blockRuns c v).map fun z => qPow (2 * (z.length : ℤ))).sum := by
      rw [map_qPow_blockRuns hc]
      rfl
    rw [sum_blockExponents_splitFrom_succ, blockWords, List.map_flatMap, List.flatMap_def,
      List.sum_flatten, List.map_map]
    refine Eq.trans ?_ (congrArg List.sum (List.map_congr_left
      (f := fun z => qPow (2 * (z.length : ℤ)) *
        ((blockWords c v).map fun x => qPow (2 * (x.length : ℤ))).sum) fun z _ => ?_))
    · rw [List.sum_map_mul_right, ← hruns, ← ih (by omega), Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g hg => ?_
      rw [qPow_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), Function.update_self,
        ← Finset.add_sum_erase _ (fun b => (g b : ℤ)) (Finset.mem_univ v),
        apply_eq_zero_of_mem_blockExponents_splitFrom hg]
      congr 1
      rw [Finset.sum_congr rfl fun b hb => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]]
      push_cast
      ring
    · rw [Function.comp_apply, List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      rw [Function.comp_apply, qPow_mul, List.length_append]
      congr 1
      push_cast
      ring

/-- The sum of `q^(2|g|)` over the exponents of the basis is not zero. -/
theorem sum_qPow_blockExponents_ne_zero (c : Fin n → ι) :
    ∑ g ∈ blockExponents c, qPow (2 * ∑ b, (g b : ℤ)) ≠ 0 := by
  intro h
  have := congrArg (fun f : LaurentSeries (LaurentPolynomial ℤ) => f.coeff 0) h
  simp only [HahnSeries.coeff_sum, qPow, HahnSeries.coeff_zero] at this
  rw [Finset.sum_eq_single (0 : Fin n → ℕ)] at this
  · simp at this
  · intro g _ hg
    rw [HahnSeries.coeff_single_of_ne]
    intro h0
    refine hg (funext fun b => ?_)
    have : ∑ b, (g b : ℤ) = 0 := by omega
    exact_mod_cast (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Int.natCast_nonneg (g b)).1 this b
      (Finset.mem_univ b)
  · intro h0
    exact absurd (mem_blockExponents.2 fun _ => Nat.zero_le _) h0

end Powers

section Euler

variable {K : Type} [Field K]

variable (K) in
/-- The Rouquier complex of a positive word. -/
def positiveWordEH (x : List (Fin (n - 1))) : BimoduleComplex K n :=
  rouquierEH K n (x.map fun l => (l, true))

/-- The Rouquier complex of a concatenation of positive words. -/
theorem htpyEquiv_positiveWordEH_append (x y : List (Fin (n - 1))) :
    HtpyEquiv (positiveWordEH K (x ++ y)) ((positiveWordEH K x).tensor (positiveWordEH K y)) := by
  unfold positiveWordEH
  rw [List.map_append]
  exact htpyEquiv_rouquierEH_append _ _

/-- The Rouquier complex of one letter. -/
theorem htpyEquiv_positiveWordEH_singleton (i : Fin (n - 1)) :
    HtpyEquiv (positiveWordEH K [i]) (positiveEH K n i) :=
  HtpyEquiv.rightUnit _

/-- The braid of a positive word is the product of its generators. -/
theorem mk_map_true (x : List (Fin (n - 1))) :
    Braid.BraidGroup.mk n (FreeGroup.mk (x.map fun l => (l, true))) =
      (x.map Braid.BraidGroup.σ).prod := by
  induction x with
  | nil => exact map_one _
  | cons l x ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ← ih, ← List.singleton_append,
      ← FreeGroup.mul_mk, map_mul]
    rfl

/-- A crossing moves past a word of crossings far from it. -/
theorem htpyEquiv_positiveWordEH_comm (i : Fin (n - 1)) (y : List (Fin (n - 1)))
    (hy : ∀ l ∈ y, (l : ℕ) + 2 ≤ i) :
    HtpyEquiv (positiveWordEH K (y ++ [i])) (positiveWordEH K (i :: y)) := by
  refine rouquierEH_htpyEquiv_of_mk_eq K n _ _ ?_
  rw [mk_map_true, mk_map_true, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine (Commute.list_prod_left _ _ fun g hg => ?_).eq
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
  exact Braid.BraidGroup.σ_comm (hy l hl)

/-- The exponent sum of a positive word is its length. -/
theorem wordExp_map_true (x : List (Fin (n - 1))) :
    wordExp (x.map fun l => (l, true)) = x.length := by
  induction x with
  | nil => rfl
  | cons l x ih =>
    rw [List.map_cons, wordExp_cons, ih, List.length_cons, if_pos rfl]
    push_cast
    ring

/-- A word of crossings inside the blocks is absorbed at the cost of a power of `q`. -/
theorem eulerCharacteristic_positiveWordEH_blockBimodule {κ : Type*} {c : Fin n → κ}
    (hB : (blockBimodule K c).HasBoundedModel) (x : List (Fin (n - 1)))
    (hx : ∀ l ∈ x, c (lo n l) = c (hi n l)) {Y : BimoduleComplex K n} (hY : Y.HasBoundedModel)
    (w : ℤ) :
    eulerCharacteristic ((positiveWordEH K x).tensor ((blockBimodule K c).tensor Y)) w =
      qPow x.length * eulerCharacteristic ((blockBimodule K c).tensor Y) w := by
  unfold positiveWordEH
  rw [eulerCharacteristic_eq_of_htpyEquiv ((HtpyEquiv.assoc _ _ _).symm.trans
    ((htpyEquiv_rouquierEH_tensor_blockBimodule (x.map fun l => (l, true)) (by
      intro l hl
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
      exact hx a ha)).tensor (HtpyEquiv.refl Y))),
    eulerCharacteristic_eq_of_htpyEquiv ⟨HtpyData.shiftTensor _ _ _ _⟩,
    (hB.tensor hY).eulerCharacteristic_shift, wordExp_map_true]
  simp [qPow]

/-- The bimodule of a colouring with intervals as colour classes has a bounded free model. -/
theorem hasBoundedModel_blockBimodule {κ : Type*} {c : Fin n → κ} (hc : HasIntervalFibres c) :
    (blockBimodule K c).HasBoundedModel :=
  ⟨_, _, pieceBound_subalgebraTensor _ _, (hasRightBasis_blockBimodule hc).rightFree,
    HtpyEquiv.refl _⟩

/-- The bimodule depends only on the symmetric polynomials of the colouring. -/
theorem blockBimodule_congr {κ κ' : Type*} {c : Fin n → κ} {c' : Fin n → κ'}
    (h : blockInvariants K c = blockInvariants K c') : blockBimodule K c = blockBimodule K c' := by
  have key : ∀ (S T : Subalgebra K (MvPolynomial (Fin n) K)) (hS : IsGradedSubalgebra S)
      (hT : IsGradedSubalgebra T), S = T → subalgebraTensor S hS = subalgebraTensor T hT := by
    rintro S _ hS hT rfl
    rfl
  exact key _ _ _ _ h

variable {c : Fin n → ι} (hc : HasIntervalFibres c)
include hc

/-- The Euler characteristic of `B₁ ⊗ B_s ⊗ B₁ ⊗ Y` by the decomposition. -/
theorem eulerCharacteristic_blockSplitting {i : Fin (n - 1)} (hcol : c (lo n i) = c (hi n i))
    {Y : BimoduleComplex K n} (hY : Y.HasBoundedModel) (w : ℤ) :
    eulerCharacteristic ((blockBimodule K (splitFrom c (hi n i))).tensor
        (Bfun (lo n i) (hi n i) ((blockBimodule K (splitFrom c (hi n i))).tensor Y))) w =
      (∑ g ∈ blockExponents (splitFrom c (lo n i)), qPow (2 * ∑ b, (g b : ℤ))) *
        (qPow (-1) * eulerCharacteristic
            ((blockBimodule K (splitFrom c ((hi n i : ℕ) + 1))).tensor Y) w +
          qPow 1 * ((List.range (earlierCount c (lo n i))).map fun a : ℕ =>
            qPow (2 * (a : ℤ))).sum *
            eulerCharacteristic ((blockBimodule K (splitFrom c (hi n i))).tensor Y) w) := by
  have hpb : ∀ j : SplitIndex n, PieceBound (splitSummand (k := K) c i j) 1 := by
    rintro ⟨g, _ | a⟩
    all_goals have hg : (0 : ℤ) ≤ ∑ b, (g b : ℤ) :=
      Finset.sum_nonneg fun b _ => Int.natCast_nonneg _
    · exact (pieceBound_subalgebraTensor _ _).shift (2 * ∑ b, (g b : ℤ) - 1) 0 _
        (by omega) (by omega) (by omega)
    · exact (pieceBound_subalgebraTensor _ _).shift (2 * (∑ b, (g b : ℤ)) + 2 * a + 1) 0 _
        (by omega) (by omega) (by omega)
  rw [eulerCharacteristic_eq_of_htpyEquiv ((((HtpyEquiv.refl _).tensor
      (htpyEquiv_Bfun_tensor i _ Y)).symm.trans (HtpyEquiv.assoc _ _ _).symm).trans
      ((htpyEquiv_blockSplitting hc hcol).tensor (HtpyEquiv.refl Y))),
    eulerCharacteristic_sumOf_tensor hpb hY, splitList, List.map_flatMap, List.flatMap_def,
    List.sum_flatten, List.map_map, Finset.sum_mul, ← Finset.sum_map_toList]
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  rw [Function.comp_apply, List.map_cons, List.sum_cons, List.map_map]
  have hshift : ∀ (N : ℕ) (a : ℤ),
      eulerCharacteristic (((blockBimodule K (splitFrom c N)).shift a 0).tensor Y) w =
        qPow a * eulerCharacteristic ((blockBimodule K (splitFrom c N)).tensor Y) w := by
    intro N a
    rw [eulerCharacteristic_eq_of_htpyEquiv ⟨HtpyData.shiftTensor _ _ _ _⟩,
      ((hasBoundedModel_blockBimodule (hc.splitFrom N)).tensor hY).eulerCharacteristic_shift]
    simp [qPow]
  change eulerCharacteristic (((blockBimodule K (splitFrom c ((hi n i : ℕ) + 1))).shift
    (2 * ∑ b, (g b : ℤ) - 1) 0).tensor Y) w + _ = _
  rw [hshift, mul_add, ← mul_assoc (qPow _) (qPow (-1)), qPow_mul, ← sub_eq_add_neg,
    earlierCount_hi hcol, Nat.add_sub_cancel]
  congr 1
  rw [← mul_assoc, ← mul_assoc (qPow _) (qPow 1), qPow_mul, ← List.sum_map_mul_left,
    ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  change eulerCharacteristic (((blockBimodule K (splitFrom c (hi n i))).shift
    (2 * (∑ b, (g b : ℤ)) + 2 * a + 1) 0).tensor Y) w = _
  rw [hshift, qPow_mul]
  congr 2
  ring

/-- The Euler characteristic of `B ⊗ Y` for a colouring split from `N` on. -/
theorem eulerCharacteristic_splitFrom_tensor (w : ℤ) : ∀ N ≤ n,
    ∀ Y : BimoduleComplex K n, Y.HasBoundedModel →
      eulerCharacteristic ((blockBimodule K (splitFrom c N)).tensor Y) w =
        ((blockWords c N).map fun x =>
          qPow x.length * eulerCharacteristic ((positiveWordEH K x).tensor Y) w).sum := by
  classical
  intro N
  induction N with
  | zero =>
    intro _ Y hY
    have hbox : blockExponents (splitFrom c 0) = {fun _ => 0} := by
      ext e
      simp [mem_blockExponents, earlierCount_splitFrom, funext_iff]
    have hreg : HasRightBasis (regular K n) Unit :=
      ⟨ofPoly.symm.trans (LinearEquiv.funUnique Unit K _).symm, fun _ _ _ => rfl⟩
    have hmul := isChainMap_blockMul (k := K) (splitFrom c 0)
    have hsurj : Function.Surjective (blockMul (k := K) (splitFrom c 0)) := fun f =>
      ⟨ofPoly.symm f ⊗ₜ[blockInvariants K (splitFrom c 0)] 1, by
        refine (subalgebraLift_tmul _ _).trans ?_
        rw [map_one, Module.End.one_apply, lact_regular, mul_one]
        exact ofPoly.apply_symm_apply f⟩
    have hbij := (hasRightBasis_blockBimodule (hc.splitFrom 0)).bijective_of_surjective hreg
      (by rw [Fintype.card_coe, hbox, Finset.card_singleton, Fintype.card_unit]) hmul.xr hsurj
    have h0 : HtpyEquiv (blockBimodule K (splitFrom c 0)) (regular K n) :=
      ⟨HtpyData.ofEquiv' (LinearEquiv.ofBijective _ hbij) hmul.toIsBimodHom fun _ =>
        (map_zero _).trans rfl⟩
    rw [eulerCharacteristic_eq_of_htpyEquiv (h0.tensor (HtpyEquiv.refl Y))]
    simp [blockWords, qPow_zero, positiveWordEH]
    rfl
  | succ N ih =>
    intro hN Y hY
    obtain ⟨v, rfl⟩ : ∃ v : Fin n, (v : ℕ) = N := ⟨⟨N, by omega⟩, rfl⟩
    replace ih := ih (by omega)
    rcases Nat.eq_zero_or_pos (earlierCount c v) with h | h
    · have heq : blockInvariants K (splitFrom c ((v : ℕ) + 1)) =
          blockInvariants K (splitFrom c v) := by
        refine le_antisymm (blockInvariants_splitFrom_succ_le c v) (blockInvariants_mono ?_)
        intro a b hab
        rcases splitFrom_eq_iff.1 hab with rfl | ⟨ha, hb, hcab⟩
        · exact rfl
        · rw [earlierCount, Finset.card_eq_zero] at h
          have hnone : ∀ x : Fin n, (x : ℕ) < v → c x ≠ c v := fun x hx hxv => by
            have : x ∈ (∅ : Finset (Fin n)) := by
              rw [← h]
              simp [hxv, show x < v from hx]
            simp at this
          refine splitFrom_eq_iff.2 ?_
          rcases Nat.lt_or_ge a v with ha' | ha'
          · rcases Nat.lt_or_ge b v with hb' | hb'
            · exact Or.inr ⟨ha', hb', hcab⟩
            · exact absurd hcab (by rw [show b = v from Fin.ext (by omega)]; exact hnone a ha')
          · rcases Nat.lt_or_ge b v with hb' | hb'
            · exact absurd hcab.symm
                (by rw [show a = v from Fin.ext (by omega)]; exact hnone b hb')
            · exact Or.inl (Fin.ext (by omega))
      rw [blockBimodule_congr heq, ih Y hY, blockWords, blockRuns_eq_of_earlierCount h]
      simp
    obtain ⟨i, rfl, hcol⟩ := eq_of_earlierCount_pos hc h
    obtain ⟨B, hB⟩ : ∃ B, B = blockBimodule K (splitFrom c (hi n i)) := ⟨_, rfl⟩
    have hBm : B.HasBoundedModel := hB ▸ hasBoundedModel_blockBimodule (hc.splitFrom _)
    have hF : ∀ x : List (Fin (n - 1)), (positiveWordEH K x).HasBoundedModel :=
      fun x => HasBoundedModel.rouquierEH _
    have hZ : (B.tensor Y).HasBoundedModel := hBm.tensor hY
    have habs : ∀ (x : List (Fin (n - 1))),
        (∀ l ∈ x, c (lo n l) = c (hi n l) ∧ (l : ℕ) < (lo n i : ℕ)) →
        eulerCharacteristic ((positiveWordEH K x).tensor (B.tensor Y)) w =
          qPow x.length * eulerCharacteristic (B.tensor Y) w := by
      intro x hx
      subst hB
      refine eulerCharacteristic_positiveWordEH_blockBimodule hBm x (fun l hl => ?_) hY w
      obtain ⟨h1, h2⟩ := hx l hl
      refine splitFrom_eq_iff.2 (Or.inr ⟨?_, ?_, h1⟩) <;>
        simp only [lo, hi] at h2 ⊢ <;> omega
    -- the sum over the non-empty runs
    obtain ⟨A, hA⟩ : ∃ A, A = ((blockRuns c (lo n i)).map fun z =>
        qPow ((z ++ [i]).length) *
          eulerCharacteristic ((positiveWordEH K (z ++ [i])).tensor (B.tensor Y)) w).sum := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = ((blockRuns c (lo n i)).map fun z =>
        qPow (2 * (z.length : ℤ))).sum := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = ((blockWords c (lo n i)).map fun x =>
        qPow (2 * (x.length : ℤ))).sum := ⟨_, rfl⟩
    -- the left hand side of the recursion
    have key : eulerCharacteristic (B.tensor (Bfun (lo n i) (hi n i) (B.tensor Y))) w =
        P * (qPow (-1) * (A + S * eulerCharacteristic (B.tensor Y) w)) := by
      conv_lhs => rw [show B.tensor (Bfun (lo n i) (hi n i) (B.tensor Y)) =
        (blockBimodule K (splitFrom c (hi n i))).tensor (Bfun (lo n i) (hi n i) (B.tensor Y)) by
          rw [hB], ih _ (hZ.Bfun i),
        show ((hi n i : Fin n) : ℕ) = (lo n i : ℕ) + 1 from rfl, blockWords, List.map_flatMap,
        List.flatMap_def, List.sum_flatten, List.map_map]
      rw [List.map_congr_left (g := fun z => P * (qPow (-1) *
        (qPow ((z ++ [i]).length) *
          eulerCharacteristic ((positiveWordEH K (z ++ [i])).tensor (B.tensor Y)) w +
          qPow (2 * (z.length : ℤ)) * eulerCharacteristic (B.tensor Y) w))) fun z hz => ?_,
        List.sum_map_mul_left, List.sum_map_mul_left, List.sum_map_add, List.sum_map_mul_right,
        ← hA, ← hS]
      rw [Function.comp_apply, List.map_map, hP, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
      rw [Function.comp_apply, eulerCharacteristic_positiveEH_tensor (hF _) hZ]
      have hz' : ∀ l ∈ z, c (lo n l) = c (hi n l) ∧ (l : ℕ) < (lo n i : ℕ) :=
        fun l hl => of_mem_blockRuns hz hl
      have hy' : ∀ l ∈ y, c (lo n l) = c (hi n l) ∧ (l : ℕ) + 1 < (lo n i : ℕ) :=
        fun l hl => of_mem_blockWords hy hl
      have e2 : eulerCharacteristic ((positiveWordEH K (z ++ y)).tensor (B.tensor Y)) w =
          qPow y.length * (qPow z.length * eulerCharacteristic (B.tensor Y) w) := by
        rw [habs _ fun l hl => (List.mem_append.1 hl).elim (hz' l)
          fun hl => ⟨(hy' l hl).1, Nat.lt_of_succ_lt (hy' l hl).2⟩, ← mul_assoc, qPow_mul,
          List.length_append]
        congr 2
        push_cast
        ring
      have e1 : eulerCharacteristic ((positiveWordEH K (z ++ y)).tensor
          ((positiveEH K n i).tensor (B.tensor Y))) w =
          qPow y.length *
            eulerCharacteristic ((positiveWordEH K (z ++ [i])).tensor (B.tensor Y)) w := by
        subst hB
        have h1 : HtpyEquiv ((positiveWordEH K (z ++ y)).tensor
            ((positiveEH K n i).tensor ((blockBimodule K (splitFrom c (hi n i))).tensor Y)))
            ((positiveWordEH K (z ++ [i])).tensor (((blockBimodule K
              (splitFrom c (hi n i))).shift y.length 0).tensor Y)) := by
          have a1 : HtpyEquiv ((positiveWordEH K (z ++ y)).tensor (positiveEH K n i))
              ((positiveWordEH K (z ++ [i])).tensor (positiveWordEH K y)) := by
            refine ((((HtpyEquiv.refl _).tensor (htpyEquiv_positiveWordEH_singleton i).symm).trans
              (htpyEquiv_positiveWordEH_append _ _).symm)).trans ?_
            refine HtpyEquiv.trans ?_ (htpyEquiv_positiveWordEH_append _ _)
            rw [List.append_assoc, List.append_assoc, List.singleton_append]
            exact (htpyEquiv_positiveWordEH_append z (y ++ [i])).trans
              (((HtpyEquiv.refl _).tensor (htpyEquiv_positiveWordEH_comm i y fun l hl => by
                have := (hy' l hl).2
                simp only [lo] at this
                omega)).trans (htpyEquiv_positiveWordEH_append z (i :: y)).symm)
          refine ((HtpyEquiv.assoc _ _ _).symm.trans (a1.tensor (HtpyEquiv.refl _))).trans
            ((HtpyEquiv.assoc _ _ _).trans ((HtpyEquiv.refl _).tensor
              ((HtpyEquiv.assoc _ _ _).symm.trans (HtpyEquiv.tensor ?_ (HtpyEquiv.refl Y)))))
          have := htpyEquiv_rouquierEH_tensor_blockBimodule (k := K)
            (c := splitFrom c (hi n i)) (y.map fun l => (l, true)) (fun l hl => by
              obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
              have := (hy' a ha).2
              refine splitFrom_eq_iff.2 (Or.inr ⟨?_, ?_, (hy' a ha).1⟩) <;>
                simp only [lo, hi] at this ⊢ <;> omega)
          rwa [wordExp_map_true] at this
        rw [eulerCharacteristic_eq_of_htpyEquiv (h1.trans
          (((HtpyEquiv.refl _).tensor ⟨HtpyData.shiftTensor _ _ _ _⟩).trans
            (HtpyEquiv.tensorShift _ _ _ _))), ((hF _).tensor hZ).eulerCharacteristic_shift]
        simp [qPow]
      rw [e1, e2, show HahnSeries.single (-1 : ℤ) (1 : LaurentPolynomial ℤ) = qPow (-1) from rfl]
      simp only [← mul_assoc, qPow_mul, mul_add, List.length_append, List.length_singleton]
      push_cast
      ring_nf
    rw [hB, eulerCharacteristic_blockSplitting hc hcol hY, ← hB] at key
    have hPne : P ≠ 0 := by
      rw [hP, ← sum_qPow_blockExponents hc (lo n i) (by omega)]
      exact sum_qPow_blockExponents_ne_zero _
    rw [sum_qPow_blockExponents hc (lo n i) (by omega), ← hP] at key
    have h2 := mul_left_cancel₀ hPne key
    -- the coefficient of the smaller block
    have hSsum : S = 1 + qPow 2 *
        ((List.range (earlierCount c (lo n i))).map fun a : ℕ => qPow (2 * (a : ℤ))).sum := by
      rw [hS, map_qPow_blockRuns hc, List.range_succ_eq_map, List.map_cons,
        List.sum_cons, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      rw [Function.comp_apply, qPow_mul]
      congr 1
      push_cast
      ring
    have hfull : eulerCharacteristic
        ((blockBimodule K (splitFrom c ((hi n i : ℕ) + 1))).tensor Y) w =
        ((blockRuns c (hi n i)).map fun z => qPow z.length *
          eulerCharacteristic ((positiveWordEH K z).tensor (B.tensor Y)) w).sum := by
      rw [blockRuns_hi hcol, List.map_cons, List.sum_cons, List.map_map]
      have hunit : eulerCharacteristic ((positiveWordEH K []).tensor (B.tensor Y)) w =
          eulerCharacteristic (B.tensor Y) w :=
        eulerCharacteristic_eq_of_htpyEquiv (HtpyEquiv.leftUnit _) w
      rw [hunit, List.length_nil, Nat.cast_zero, qPow_zero, one_mul, Function.comp_def, ← hA]
      rw [hSsum] at h2
      have h3 := congrArg (fun x => qPow 1 * x) h2
      simp only [mul_add, ← mul_assoc, qPow_mul, add_neg_cancel, qPow_zero, one_mul,
        add_mul] at h3
      norm_num at h3
      linear_combination h3
    -- trace and the induction hypothesis
    rw [hfull, blockWords, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
    rw [Function.comp_apply, List.map_map, (hF z).eulerCharacteristic_tensor_comm hZ,
      eulerCharacteristic_eq_of_htpyEquiv (HtpyEquiv.assoc _ _ _), hB, ih _ (hY.tensor (hF z)),
      ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [Function.comp_apply, ← eulerCharacteristic_eq_of_htpyEquiv (HtpyEquiv.assoc _ _ _),
      ((hF x).tensor hY).eulerCharacteristic_tensor_comm (hF z), ← mul_assoc, qPow_mul,
      eulerCharacteristic_eq_of_htpyEquiv ((HtpyEquiv.assoc _ _ _).symm.trans
        ((htpyEquiv_positiveWordEH_append z x).symm.tensor (HtpyEquiv.refl Y))),
      List.length_append, Nat.cast_add]

/-- **The Euler characteristic of `R ⊗_{R^P} R ⊗ Y`** is the symmetriser of the blocks applied
to `Y`: the sum of `q^ℓ χ(F(x) ⊗ Y)` over the words `x` of the permutations of the blocks. -/
theorem eulerCharacteristic_blockBimodule_tensor {Y : BimoduleComplex K n}
    (hY : Y.HasBoundedModel) (w : ℤ) :
    eulerCharacteristic ((blockBimodule K c).tensor Y) w =
      ((blockWords c n).map fun x =>
        qPow x.length * eulerCharacteristic ((positiveWordEH K x).tensor Y) w).sum := by
  have h : blockInvariants K c = blockInvariants K (splitFrom c n) :=
    le_antisymm (blockInvariants_mono fun a b hab =>
      (splitFrom_eq_iff.1 hab).elim (fun h => h ▸ rfl) fun h => h.2.2)
      (blockInvariants_mono fun a b hab =>
        splitFrom_eq_iff.2 (Or.inr ⟨a.isLt, b.isLt, hab⟩))
  rw [blockBimodule_congr h]
  exact eulerCharacteristic_splitFrom_tensor hc w n le_rfl Y hY

end Euler

end Soergel
