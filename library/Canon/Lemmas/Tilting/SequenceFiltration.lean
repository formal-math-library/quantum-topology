/-
Filtrations indexed by the natural numbers whose successive quotients belong to a given family of
modules.
-/
import Canon.Lemmas.Tilting.Filtration
import Mathlib.Data.ENat.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Order.OrderIsoNat
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Sequences of submodules with prescribed subquotients

Let `A` be a ring and `W j` a family of `A`-modules.  A sequence `F 0 ≤ F 1 ≤ ⋯` of submodules of
an `A`-module `V` is a filtration with `n` steps and subquotients in the family, for `n` a
natural number or `⊤`, when it starts at `0`, exhausts `V`, equals `V` from `n` on, and every
quotient `F (i + 1) / F i` with `i < n` is isomorphic to some `W j`.  Good filtrations of modules
over a quantum group are of this kind.

## Main definitions

* `Tilting.IsSequenceFiltration W n F`: the sequence `F` is such a filtration.

## Main results

* `Tilting.hasFiltration_iff_exists_isSequenceFiltration`: the modules with a filtration with
  finitely many steps are those of `Tilting.HasFiltration`.
* `Tilting.IsSequenceFiltration.lt_succ`, `Tilting.IsSequenceFiltration.ne_top_of_isNoetherian`:
  when no `W j` is zero the first `n` steps are strict, and a Noetherian module has no filtration
  with infinitely many steps.
* `Tilting.isSequenceFiltration_supported`: the filtration of a countable direct sum of copies of
  `W j` by the finite partial sums.
-/

namespace Tilting

variable {A : Type*} [Ring A] {ι : Type*} (W : ι → Type*) [∀ i, AddCommGroup (W i)]
  [∀ i, Module A (W i)] {V : Type*} [AddCommGroup V] [Module A V] {V' : Type*} [AddCommGroup V']
  [Module A V']

/-- The sequence `F 0, F 1, …` of submodules of `V` is a filtration with `n` steps whose
subquotients are in the family `W`: `F 0 = 0`, each `F i` lies in `F (i + 1)`, the union of the
`F i` is `V`, `F i = V` for `i ≥ n`, and for `i < n` the quotient of `F (i + 1)` by `F i` is
isomorphic to `W j` for some `j`.  The number `n` is a natural number or `⊤`. -/
def IsSequenceFiltration (n : ℕ∞) (F : ℕ → Submodule A V) : Prop :=
  F 0 = ⊥ ∧ (∀ i, F i ≤ F (i + 1)) ∧ ⨆ i, F i = ⊤ ∧ (∀ i : ℕ, n ≤ i → F i = ⊤) ∧
    ∀ i : ℕ, (i : ℕ∞) < n →
      ∃ j : ι, Nonempty ((F (i + 1) ⧸ (F i).submoduleOf (F (i + 1))) ≃ₗ[A] W j)

variable {W} {n : ℕ∞} {F : ℕ → Submodule A V}

/-- The members of a filtration increase. -/
theorem IsSequenceFiltration.monotone (h : IsSequenceFiltration W n F) : Monotone F :=
  monotone_nat_of_le_succ h.2.1

/-- The steps of a filtration before the `n`-th are filtration steps. -/
theorem IsSequenceFiltration.isFiltrationStep (h : IsSequenceFiltration W n F) {i : ℕ}
    (hi : (i : ℕ∞) < n) : IsFiltrationStep W (F i) (F (i + 1)) :=
  ⟨h.2.1 i, h.2.2.2.2 i hi⟩

/-- The quotient of a submodule `N'` by its part in a submodule `N` that contains it is zero, so
it is not isomorphic to a module that is not zero. -/
theorem not_nonempty_linearEquiv_of_le {N N' : Submodule A V} (h : N' ≤ N) (M : Type*)
    [AddCommGroup M] [Module A M] [Nontrivial M] :
    ¬ Nonempty ((N' ⧸ N.submoduleOf N') ≃ₗ[A] M) := by
  rintro ⟨e⟩
  have htop : N.submoduleOf N' = ⊤ := Submodule.submoduleOf_eq_top.2 h
  have hsub : Subsingleton (N' ⧸ N.submoduleOf N') := by
    rw [htop]
    infer_instance
  exact not_subsingleton M e.symm.toEquiv.subsingleton

/-- When no member of the family is zero, the steps of a filtration before the `n`-th are
strict. -/
theorem IsSequenceFiltration.lt_succ (hW : ∀ j, Nontrivial (W j))
    (h : IsSequenceFiltration W n F) {i : ℕ} (hi : (i : ℕ∞) < n) : F i < F (i + 1) := by
  refine lt_of_le_of_ne (h.2.1 i) fun heq => ?_
  obtain ⟨j, he⟩ := h.2.2.2.2 i hi
  exact not_nonempty_linearEquiv_of_le heq.ge (W j) he

/-- A Noetherian module has no filtration with infinitely many steps whose subquotients are not
zero. -/
theorem IsSequenceFiltration.ne_top_of_isNoetherian [IsNoetherian A V]
    (hW : ∀ j, Nontrivial (W j)) (h : IsSequenceFiltration W n F) : n ≠ ⊤ := by
  rintro rfl
  exact not_strictMono_of_wellFoundedGT F
    (strictMono_nat_of_lt_succ fun i => h.lt_succ hW (ENat.natCast_lt_top i))

/-- A filtration with no steps exists only on the zero module. -/
theorem IsSequenceFiltration.subsingleton_of_zero (h : IsSequenceFiltration W 0 F) :
    Subsingleton V := by
  have h1 : (⊥ : Submodule A V) = ⊤ := h.1.symm.trans (h.2.2.2.1 0 le_rfl)
  exact (Submodule.subsingleton_iff A).1 (subsingleton_of_bot_eq_top h1)

variable (W) in
/-- On the zero module every sequence of submodules is a filtration with no steps. -/
theorem isSequenceFiltration_zero_of_subsingleton [Subsingleton V] (F : ℕ → Submodule A V) :
    IsSequenceFiltration W 0 F :=
  ⟨Subsingleton.elim _ _, fun _ => le_of_eq (Subsingleton.elim _ _), Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ hi => absurd hi not_lt_bot⟩

/-- The image of a filtration under an isomorphism of modules is a filtration with the same
number of steps. -/
theorem IsSequenceFiltration.map (e : V ≃ₗ[A] V') (h : IsSequenceFiltration W n F) :
    IsSequenceFiltration W n fun i => (F i).map (e : V →ₗ[A] V') := by
  refine ⟨?_, fun i => Submodule.map_mono (h.2.1 i), ?_, fun i hi => ?_, fun i hi => ?_⟩
  · change (F 0).map (e : V →ₗ[A] V') = ⊥
    rw [h.1, Submodule.map_bot]
  · rw [← Submodule.map_iSup, h.2.2.1, Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  · change (F i).map (e : V →ₗ[A] V') = ⊤
    rw [h.2.2.2.1 i hi, Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  · exact ((h.isFiltrationStep hi).map e.injective).2

/-- A filtration with subquotients in a family `W` is one with subquotients in a family `W'`
when every member of `W` is isomorphic to a member of `W'`. -/
theorem IsSequenceFiltration.of_family {ι' : Type*} (W' : ι' → Type*)
    [∀ i, AddCommGroup (W' i)] [∀ i, Module A (W' i)]
    (hW : ∀ j, ∃ j', Nonempty (W j ≃ₗ[A] W' j')) (h : IsSequenceFiltration W n F) :
    IsSequenceFiltration W' n F := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i hi => ?_⟩
  obtain ⟨j, ⟨e⟩⟩ := h.2.2.2.2 i hi
  obtain ⟨j', ⟨e'⟩⟩ := hW j
  exact ⟨j', ⟨e.trans e'⟩⟩

variable (W) in
/-- A module has a filtration with finitely many steps and subquotients in the family exactly
when it has a filtration in the sense of `Tilting.HasFiltration`. -/
theorem hasFiltration_iff_exists_isSequenceFiltration :
    HasFiltration A W V ↔
      ∃ (m : ℕ) (F : ℕ → Submodule A V), IsSequenceFiltration W (m : ℕ∞) F := by
  constructor
  · rintro ⟨m, G, h0, hm, hle, hq⟩
    refine ⟨m, fun i => if h : i ≤ m then G ⟨i, Nat.lt_succ_of_le h⟩ else ⊤, ?_, fun i => ?_, ?_,
      fun i hi => ?_, fun i hi => ?_⟩
    · change (if h : 0 ≤ m then G ⟨0, Nat.lt_succ_of_le h⟩ else ⊤) = ⊥
      rw [dif_pos (Nat.zero_le m)]
      exact h0
    · change (if h : i ≤ m then G ⟨i, Nat.lt_succ_of_le h⟩ else ⊤) ≤
        if h : i + 1 ≤ m then G ⟨i + 1, Nat.lt_succ_of_le h⟩ else ⊤
      by_cases h1 : i + 1 ≤ m
      · rw [dif_pos h1, dif_pos (Nat.le_of_succ_le h1)]
        exact hle ⟨i, h1⟩
      · rw [dif_neg h1]
        exact le_top
    · refine eq_top_iff.2 (le_trans ?_ (le_iSup _ m))
      change ⊤ ≤ if h : m ≤ m then G ⟨m, Nat.lt_succ_of_le h⟩ else ⊤
      rw [dif_pos le_rfl]
      exact hm.ge
    · have hi' : m ≤ i := Nat.cast_le.1 hi
      change (if h : i ≤ m then G ⟨i, Nat.lt_succ_of_le h⟩ else ⊤) = ⊤
      by_cases h1 : i ≤ m
      · obtain rfl : i = m := le_antisymm h1 hi'
        rw [dif_pos le_rfl]
        exact hm
      · rw [dif_neg h1]
    · have hi' : i < m := Nat.cast_lt.1 hi
      change ∃ j : ι, Nonempty
        (((if h : i + 1 ≤ m then G ⟨i + 1, Nat.lt_succ_of_le h⟩ else ⊤ : Submodule A V) ⧸
          (if h : i ≤ m then G ⟨i, Nat.lt_succ_of_le h⟩ else ⊤ : Submodule A V).submoduleOf
            (if h : i + 1 ≤ m then G ⟨i + 1, Nat.lt_succ_of_le h⟩ else ⊤)) ≃ₗ[A] W j)
      rw [dif_pos (show i + 1 ≤ m from hi'), dif_pos hi'.le]
      exact hq ⟨i, hi'⟩
  · rintro ⟨m, F, h0, hle, -, htop, hq⟩
    exact ⟨m, fun j => F j, h0, htop m le_rfl, fun j => hle j,
      fun j => hq j (Nat.cast_lt.2 j.2)⟩

variable (W) in
/-- A module isomorphic to a member of the family has a filtration with one step: `0`, then the
whole module. -/
theorem isSequenceFiltration_one {j : ι} (e : V ≃ₗ[A] W j) :
    IsSequenceFiltration W 1 fun i => if i = 0 then (⊥ : Submodule A V) else ⊤ := by
  refine ⟨if_pos rfl, fun i => ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · change (if i = 0 then (⊥ : Submodule A V) else ⊤) ≤ if i + 1 = 0 then ⊥ else ⊤
    rw [if_neg (Nat.succ_ne_zero i)]
    exact le_top
  · refine eq_top_iff.2 (le_trans ?_ (le_iSup _ 1))
    change ⊤ ≤ if 1 = 0 then (⊥ : Submodule A V) else ⊤
    rw [if_neg one_ne_zero]
  · change (if i = 0 then (⊥ : Submodule A V) else ⊤) = ⊤
    have hi' : 1 ≤ i := Nat.cast_le.1 (by exact_mod_cast hi)
    rw [if_neg (Nat.one_le_iff_ne_zero.1 hi')]
  · have hi' : i < 1 := Nat.cast_lt.1 (by exact_mod_cast hi)
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi'
    change ∃ j' : ι, Nonempty
      (((if 0 + 1 = 0 then (⊥ : Submodule A V) else ⊤ : Submodule A V) ⧸
        (if 0 = 0 then (⊥ : Submodule A V) else ⊤ : Submodule A V).submoduleOf
          (if 0 + 1 = 0 then (⊥ : Submodule A V) else ⊤)) ≃ₗ[A] W j')
    rw [if_pos rfl, if_neg (Nat.succ_ne_zero 0)]
    exact ((isFiltrationStep_top_iff W ⊥).2
      ⟨j, ⟨(Submodule.quotEquivOfEqBot ⊥ rfl).trans e⟩⟩).2

variable (W) in
/-- A submodule isomorphic to a member of the family whose quotient is isomorphic to a member of
the family gives a filtration with two steps: `0`, the submodule, then the whole module. -/
theorem isSequenceFiltration_two (N : Submodule A V) {j₁ j₂ : ι} (e₁ : N ≃ₗ[A] W j₁)
    (e₂ : (V ⧸ N) ≃ₗ[A] W j₂) :
    IsSequenceFiltration W 2 fun i => if i = 0 then ⊥ else if i = 1 then N else ⊤ := by
  refine ⟨if_pos rfl, fun i => ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · change (if i = 0 then ⊥ else if i = 1 then N else ⊤) ≤
      if i + 1 = 0 then ⊥ else if i + 1 = 1 then N else ⊤
    rcases i with _ | _ | i
    · simp
    · simp
    · simp
  · refine eq_top_iff.2 (le_trans ?_ (le_iSup _ 2))
    change ⊤ ≤ if 2 = 0 then ⊥ else if 2 = 1 then N else ⊤
    simp
  · change (if i = 0 then ⊥ else if i = 1 then N else ⊤) = ⊤
    have hi' : 2 ≤ i := Nat.cast_le.1 (by exact_mod_cast hi)
    rw [if_neg (by omega), if_neg (by omega)]
  · have hi' : i < 2 := Nat.cast_lt.1 (by exact_mod_cast hi)
    change ∃ j' : ι, Nonempty
      (((if i + 1 = 0 then ⊥ else if i + 1 = 1 then N else ⊤ : Submodule A V) ⧸
        (if i = 0 then ⊥ else if i = 1 then N else ⊤ : Submodule A V).submoduleOf
          (if i + 1 = 0 then ⊥ else if i + 1 = 1 then N else ⊤)) ≃ₗ[A] W j')
    rcases i with _ | _ | i
    · rw [if_pos rfl, if_neg (Nat.succ_ne_zero 0), if_pos rfl]
      refine ⟨j₁, ⟨?_⟩⟩
      refine (Submodule.quotEquivOfEqBot _ ?_).trans e₁
      rw [Submodule.submoduleOf, Submodule.comap_bot, Submodule.ker_subtype]
    · rw [if_neg (show ¬ (0 + 1 = 0) by omega), if_pos (show 0 + 1 = 1 from rfl),
        if_neg (show ¬ (0 + 1 + 1 = 0) by omega), if_neg (show ¬ (0 + 1 + 1 = 1) by omega)]
      exact ((isFiltrationStep_top_iff W N).2 ⟨j₂, ⟨e₂⟩⟩).2
    · omega

variable (W) in
/-- The countable direct sum of copies of a member `W j` of the family has a filtration with
infinitely many steps: its `k`-th member consists of the families that vanish from `k` on, and
the quotient of the `(k + 1)`-st member by the `k`-th is the `k`-th summand. -/
theorem isSequenceFiltration_supported (j : ι) :
    IsSequenceFiltration W ⊤ fun k => Finsupp.supported (W j) A (Set.Iio k) := by
  refine ⟨?_, fun i => Finsupp.supported_mono (Set.Iio_subset_Iio (Nat.le_succ i)), ?_,
    fun i hi => absurd hi (not_le.2 (ENat.natCast_lt_top i)), fun i _ => ⟨j, ⟨?_⟩⟩⟩
  · change Finsupp.supported (W j) A (Set.Iio 0) = ⊥
    rw [show Set.Iio (0 : ℕ) = ∅ from
      Set.eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero x hx, Finsupp.supported_empty]
  · refine eq_top_iff.2 fun f _ => ?_
    refine Submodule.mem_iSup_of_mem (f.support.sup id + 1) ?_
    rw [Finsupp.mem_supported]
    intro x hx
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  · let g : Finsupp.supported (W j) A (Set.Iio (i + 1)) →ₗ[A] W j :=
      (Finsupp.lapply i).comp (Submodule.subtype _)
    have hsurj : Function.Surjective g := fun w =>
      ⟨⟨Finsupp.single i w, Finsupp.single_mem_supported A w (Set.mem_Iio.2 (Nat.lt_succ_self i))⟩,
        Finsupp.single_eq_same⟩
    have hker : LinearMap.ker g =
        (Finsupp.supported (W j) A (Set.Iio i)).submoduleOf
          (Finsupp.supported (W j) A (Set.Iio (i + 1))) := by
      ext ⟨f, hf⟩
      rw [LinearMap.mem_ker]
      change f i = 0 ↔ f ∈ Finsupp.supported (W j) A (Set.Iio i)
      rw [Finsupp.mem_supported] at hf ⊢
      constructor
      · intro h0 x hx
        have hx1 : x < i + 1 := hf hx
        have hxi : x ≠ i := fun h => (Finsupp.mem_support_iff.1 hx) (h ▸ h0)
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hx1) hxi
      · intro h
        by_contra h0
        exact lt_irrefl i (h (Finsupp.mem_support_iff.2 h0))
    exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj)

end Tilting
