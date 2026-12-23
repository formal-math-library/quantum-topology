import Canon.Other.Proofs.Lemmas.FiniteType.Associator.Extraction
import Canon.Other.Proofs.Lemmas.FiniteType.StrandSystem.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The part of a strand system that is linear in every strand

Making `v i` parallel copies of every strand `i` is a polynomial function of `v`. The coefficient
`linearPart` that is linear in every `v i` is killed by deleting any strand, and a substitution
that lists some strands several times is on it the sum over the ways to keep one of the copies.

## Main results

* `mem_boundedPoly_copies`: copies are polynomial of degree at most that of the system.
* `subst_linearPart`: substitutions are additive in the copies of a strand.
* `pull_blocks_linearPart`: pulling back blocks of strands.
-/

noncomputable section

namespace Canon.FiniteType.StrandSystem

open Finset Multilinear

variable {k : Type*} [Field k] {V : ℕ → Type*} [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)]
  (S : StrandSystem k V) {a b m M : ℕ}

/-- `v i` parallel copies of every strand `i`. -/
def copies (v : Fin m → ℕ) (i : Fin m) : List (Fin m) :=
  List.replicate (v i) i

/-- The strands of each block of `p`, in increasing order. -/
def blocks (p : Fin m → Fin a) (j : Fin a) : List (Fin m) :=
  (List.finRange m).filter fun i => p i = j

/-- The part that is linear in the numbers of copies of all strands: the product of the first
Eulerian idempotents of the strands. -/
def linearPart (M : ℕ) : V m →ₗ[k] V m :=
  (extract k (Fin m) M).comp (LinearMap.pi fun v => S.subst (copies v))

theorem linearPart_apply (x : V m) :
    S.linearPart M x = extract k (Fin m) M fun v => S.subst (copies v) x :=
  rfl

theorem subst_linearPart_eq_extract (L : Fin a → List (Fin m))
    (x : V m) :
    S.subst L (S.linearPart M x) =
      extract k (Fin m) M fun v => S.subst (fun j => (L j).flatMap (copies v)) x := by
  rw [S.linearPart_apply, map_extract]
  simp only [S.subst_subst]

variable [CharZero k]

/-- A substitution omitting some strand kills the linear part. -/
theorem subst_linearPart_eq_zero (L : Fin a → List (Fin m)) {i : Fin m}
    (h : ∀ j, i ∉ L j) (x : V m) :
    S.subst L (S.linearPart M x) = 0 := by
  rw [S.subst_linearPart_eq_extract]
  refine extract_eq_zero_of_update k _ i fun u t =>
    congrArg (fun σ => S.subst σ x) (funext fun j => List.flatMap_congr fun l hl => ?_)
  have hli : l ≠ i := fun e => h j (e ▸ hl)
  simp [copies, Function.update_of_ne hli]

/-- The linear part of an image with an empty strand vanishes. -/
theorem linearPart_subst_eq_zero (σ : Fin m → List (Fin a)) {i : Fin m} (h : σ i = [])
    (x : V a) :
    S.linearPart M (S.subst σ x) = 0 := by
  rw [S.linearPart_apply]
  refine extract_eq_zero_of_update k _ i fun u t => ?_
  simp only [S.subst_subst]
  refine congrArg (fun τ => S.subst τ x) (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp [copies, List.flatMap_replicate, h]
  · simp [copies, Function.update_of_ne hj]

/-- Copies of strands are polynomial in their numbers. -/
theorem mem_boundedPoly_copies (z : V m) :
    (fun v => S.subst (copies v) z) ∈
      boundedPoly k (Fin m) S.degree (V m) := by
  refine mem_boundedPoly k fun u i r hr => ?_
  let T : Finset (Fin (m + r)) := univ.map (Fin.natAddEmb m)
  let σ : Fin (m + r) → List (Fin m) := Fin.addCases (fun j => [j]) fun _ => [i]
  let τ : Fin m → List (Fin (m + r)) := fun j =>
    if j = i then (List.finRange r).map (Fin.natAdd m)
    else List.replicate (u j) (Fin.castAdd r j)
  have hT : T.card = r := by simp [T]
  have key := congrArg (S.subst τ)
    (S.alternatingSum T (by rw [hT]; exact hr) (S.subst σ z))
  simp only [map_sum, map_smul, map_zero, S.subst_subst] at key
  have hword : ∀ U ∈ T.powerset,
      (fun j => (τ j).flatMap fun l =>
        ((if l ∈ U then [] else [l] : List (Fin (m + r))).flatMap σ)) =
      copies (Function.update u i (r - U.card)) := by
    intro U hU
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [τ, if_pos rfl, copies, Function.update_self]
      refine List.eq_replicate_iff.2 ⟨?_, fun l hl => ?_⟩
      · rw [List.length_flatMap, List.map_map]
        have hU' : U = (univ.filter fun t : Fin r => Fin.natAdd m t ∈ U).map
            (Fin.natAddEmb m) := by
          ext l
          refine ⟨fun hl => ?_, fun hl => ?_⟩
          · obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_powerset.1 hU hl)
            exact Finset.mem_map.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hl
            exact (Finset.mem_filter.1 ht).2
        rw [← Fin.sum_univ_def, show (∑ t : Fin r, _) =
            ∑ t : Fin r, if Fin.natAdd m t ∈ U then 0 else 1 from Finset.sum_congr rfl fun t _ => by
              by_cases ht : Fin.natAdd m t ∈ U <;> simp [ht, σ]]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
          mul_one, Finset.filter_not, Finset.card_sdiff]
        conv_rhs => rw [hU', Finset.card_map]
        simp [Finset.card_univ]
      · obtain ⟨w, hw, hl⟩ := List.mem_flatMap.1 hl
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hw
        by_cases ht : Fin.natAdd m t ∈ U <;> simp_all [σ]
    · have hU' : Fin.castAdd r j ∉ U := fun hl => by
        obtain ⟨t, -, ht⟩ := Finset.mem_map.1 (Finset.mem_powerset.1 hU hl)
        have := congrArg Fin.val ht
        simp at this
        omega
      simp [τ, hj, copies, List.flatMap_replicate, hU', σ]
  rw [Finset.sum_congr rfl fun U hU => by rw [hword U hU], Finset.sum_powerset_apply_card
    (fun c => (-1 : k) ^ c • S.subst (copies (Function.update u i (r - c))) z), hT,
    ← Finset.sum_range_reflect] at key
  refine Eq.trans (Finset.sum_congr rfl fun l hl => ?_) key
  have hlr : l ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  rw [show r + 1 - 1 - l = r - l by omega, Nat.choose_symm hlr, show r - (r - l) = l by omega,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_comm]

omit [CharZero k] in
/-- A substitution of parallel copies as a function of the numbers of copies in each place. -/
theorem subst_places (L : Fin a → List (Fin m)) (v : Fin a × Fin m → ℕ)
    (x : V m) :
    S.subst (fun j => (L j).map fun i => finProdFinEquiv (j, i))
        (S.subst (copies (v ∘ finProdFinEquiv.symm))
          (S.subst (fun t : Fin (a * m) => [(finProdFinEquiv.symm t).2]) x)) =
      S.subst (fun j => (L j).flatMap fun i => List.replicate (v (j, i)) i) x := by
  rw [S.subst_subst, S.subst_subst]
  refine congrArg (fun σ => S.subst σ x) (funext fun j => ?_)
  rw [List.flatMap_map, List.flatMap_assoc]
  refine List.flatMap_congr fun i _ => ?_
  simp only [copies, List.flatMap_replicate, Function.comp_apply, Equiv.symm_apply_apply]
  simp

omit [CharZero k] in
/-- Keeping one place for each strand. -/
theorem extract_places (L : Fin a → List (Fin m)) (p : Fin m → Fin a)
    (x : V m) :
    extract k (Fin m) M (fun u => S.subst (fun j => (L j).flatMap fun i =>
        List.replicate (if (p i, i) = (j, i) then u i else 0) i) x) =
      S.subst (fun j => (L j).filter fun i => p i = j) (S.linearPart M x) := by
  rw [S.subst_linearPart_eq_extract]
  refine congrArg (extract k (Fin m) M) (funext fun u =>
    congrArg (fun σ => S.subst σ x) (funext fun j => ?_))
  simp only [Prod.mk.injEq, and_true]
  induction L j with
  | nil => rfl
  | cons i T ih => by_cases h : p i = j <;> simp [copies, ih, h]

/-- On the linear part any substitution is the sum over the ways to keep one place for each
strand. -/
theorem subst_linearPart_eq_sum (hM : a * S.degree ≤ M) (hN : S.degree ≤ M)
    (L : Fin a → List (Fin m)) (x : V m) :
    S.subst L (S.linearPart M x) =
      ∑ p : Fin m → Fin a,
        S.subst (fun j => (L j).filter fun i => p i = j) (S.linearPart M x) := by
  let P : (Fin a × Fin m → ℕ) → V a :=
    fun v => S.subst (fun j => (L j).flatMap fun i => List.replicate (v (j, i)) i) x
  have hP : P ∈ boundedPoly k (Fin a × Fin m) S.degree _ := by
    have h := map_mem_boundedPoly k (S.subst fun j => (L j).map fun i =>
        finProdFinEquiv (j, i))
      (comp_equiv_mem_boundedPoly k finProdFinEquiv (S.mem_boundedPoly_copies
        (S.subst (fun t : Fin (a * m) => [(finProdFinEquiv.symm t).2]) x)))
    simp only [S.subst_places] at h
    exact h
  let C : ((i : Fin m) → {l : Fin a × Fin m // l.2 = i}) ≃ (Fin m → Fin a) :=
    { toFun := fun χ i => (χ i).1.1
      invFun := fun p i => ⟨(p i, i), rfl⟩
      left_inv := fun χ => funext fun i => Subtype.ext (Prod.ext rfl (χ i).2.symm)
      right_inv := fun p => rfl }
  have hfib : ∀ i : Fin m,
      (univ.filter fun l : Fin a × Fin m => l.2 = i).card * S.degree ≤ M := fun i => by
    rw [show (univ.filter fun l : Fin a × Fin m => l.2 = i) = univ ×ˢ {i} by
      ext ⟨j, l⟩; simp [eq_comm]]
    simpa using hM
  have hdiag := extract_diag k (fun l : Fin a × Fin m => l.2) hfib hP hN
  rw [← C.symm.sum_comp] at hdiag
  rw [S.subst_linearPart_eq_extract]
  exact hdiag.trans (Finset.sum_congr rfl fun p _ => S.extract_places L p x)

/-- On the linear part a substitution listing each strand in several places is the sum over the
ways to keep one place for each strand. -/
theorem subst_linearPart (hM : a * S.degree ≤ M) (hN : S.degree ≤ M)
    (A : Fin a → Finset (Fin m)) (x : V m) :
    S.subst (fun j => (List.finRange m).filter (· ∈ A j)) (S.linearPart M x) =
      ∑ p ∈ univ.filter (fun p : Fin m → Fin a => ∀ i, i ∈ A (p i)),
        S.subst (blocks p) (S.linearPart M x) := by
  rw [S.subst_linearPart_eq_sum hM hN, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · refine congrArg (fun σ => S.subst σ _) (funext fun j => ?_)
    rw [List.filter_filter]
    exact List.filter_congr fun i _ => by
      by_cases h : p i = j
      · simp [← h, hp i]
      · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.1 hp
    refine S.subst_linearPart_eq_zero _ (i := i) (fun j hj => hi ?_) x
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
    rw [of_decide_eq_true h2]
    exact of_decide_eq_true (List.mem_filter.1 h1).2

/-- Pulling back blocks of the linear part: the sum over the blocks lying over them. -/
theorem pull_blocks_linearPart (hM : a * S.degree ≤ M) (hN : S.degree ≤ M)
    (f : Fin a → Fin b) (r : Fin m → Fin b)
    (x : V m) :
    S.pull f (S.subst (blocks r) (S.linearPart M x)) =
      ∑ p ∈ univ.filter (fun p : Fin m → Fin a => f ∘ p = r),
        S.subst (blocks p) (S.linearPart M x) := by
  rw [pull, S.subst_subst]
  refine Eq.trans ?_ ((S.subst_linearPart hM hN
    (fun j => univ.filter fun i => r i = f j) x).trans ?_)
  · refine congrArg (fun σ => S.subst σ _) (funext fun j => ?_)
    simp [blocks]
  · refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
    simp [funext_iff, eq_comm]

omit [CharZero k] in
/-- Moving blocks of strands along an injection. -/
theorem extend_blocks (ι : Fin b ↪ Fin a) (r : Fin m → Fin b)
    (x : V m) :
    S.extend ι (S.subst (blocks r) x) = S.subst (blocks (ι ∘ r)) x := by
  rw [extend, S.subst_subst]
  refine congrArg (fun σ => S.subst σ x) (funext fun j => ?_)
  by_cases h : ∃ s, ι s = j
  · obtain ⟨s, rfl⟩ := h
    rw [filter_finRange_eq_singleton (fun t => ι.injective.eq_iff), List.flatMap_singleton]
    simp [blocks]
  · rw [List.filter_eq_nil_iff.2 fun s _ => by simpa using fun e => h ⟨s, e⟩, List.flatMap_nil]
    exact (List.filter_eq_nil_iff.2 fun i _ => by simpa using fun e => h ⟨r i, e⟩).symm

end Canon.FiniteType.StrandSystem
