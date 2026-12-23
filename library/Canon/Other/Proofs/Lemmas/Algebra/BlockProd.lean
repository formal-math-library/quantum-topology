import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.EnvelopingPower
import Canon.Other.Proofs.Lemmas.Algebra.TensorLegs.Merge

/-!
# Ordered products over the fibres of a map of indices

A family indexed by `Fin m` is multiplied, in increasing order, along the fibres of a map to
`Fin n`.

## Main definitions

* `Canon.blockProd`: the products over the fibres.

## Main statements

* `Canon.blockProd_mul_mulSingle`, `blockProd_mulSingle_mul`: a factor at an end of a fibre.
* `Canon.mergeFactors_blockProd`: merging two fibres one of which lies before the other.
* `Canon.blockProd_comp_pairs`: pairs of neighbours.
-/

namespace Canon

open Function

variable {G : Type*} [Monoid G] {m n : ℕ}

/-- The ordered products of a family over the fibres of `f`. -/
def blockProd (f : Fin m → Fin n) (x : Fin m → G) (a : Fin n) : G :=
  (List.ofFn fun i ↦ if f i = a then x i else 1).prod

theorem blockProd_one (f : Fin m → Fin n) : blockProd f (1 : Fin m → G) = 1 := funext fun a ↦ by
  simp [blockProd]

/-- A factor at the last place with a value other than `1` goes to the end of the product. -/
theorem prod_map_mul_mulSingle {ι : Type*} [DecidableEq ι] [LT ι] (u : ι → G) (p : ι) (y : G) :
    ∀ {l : List ι}, l.Pairwise (· < ·) → p ∈ l → (∀ q ∈ l, p < q → u q = 1) → l.Nodup →
      (l.map (u * Pi.mulSingle p y : ι → G)).prod = (l.map u).prod * y
  | a :: l, hl, hp, hlast, hnd => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 hl
    obtain ⟨ha', hnd⟩ := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 hp with rfl | hp
    · have h₁ : ∀ q ∈ l, u q = 1 := fun q hq ↦ hlast q (List.mem_cons_of_mem _ hq) (ha q hq)
      have h₂ : l.map (u * Pi.mulSingle p y : ι → G) = l.map u := List.map_congr_left fun q hq ↦ by
        simp [show q ≠ p from fun e ↦ ha' (e ▸ hq)]
      have h₃ : (l.map u).prod = 1 := List.prod_eq_one fun z hz ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
        exact h₁ q hq
      simp [h₂, h₃]
    · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        prod_map_mul_mulSingle u p y hl hp (fun q hq ↦ hlast q (List.mem_cons_of_mem _ hq)) hnd]
      have : a ≠ p := fun e ↦ ha' (e ▸ hp)
      simp [this, mul_assoc]

/-- A factor at the first place with a value other than `1` goes to the front of the product. -/
theorem prod_map_mulSingle_mul {ι : Type*} [DecidableEq ι] [LT ι] (u : ι → G) (p : ι) (y : G) :
    ∀ {l : List ι}, l.Pairwise (· < ·) → p ∈ l → (∀ q ∈ l, q < p → u q = 1) → l.Nodup →
      (l.map (Pi.mulSingle p y * u : ι → G)).prod = y * (l.map u).prod
  | a :: l, hl, hp, hfirst, hnd => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 hl
    obtain ⟨ha', hnd⟩ := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 hp with rfl | hp
    · have h₂ : l.map (Pi.mulSingle p y * u : ι → G) = l.map u := List.map_congr_left fun q hq ↦ by
        simp [show q ≠ p from fun e ↦ ha' (e ▸ hq)]
      simp [h₂, mul_assoc]
    · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        prod_map_mulSingle_mul u p y hl hp (fun q hq ↦ hfirst q (List.mem_cons_of_mem _ hq)) hnd]
      simp [hfirst a List.mem_cons_self (ha p hp), show a ≠ p from fun e ↦ ha' (e ▸ hp)]

/-- A factor behind the last index of its fibre. -/
theorem blockProd_mul_mulSingle (f : Fin m → Fin n) (x : Fin m → G) {p : Fin m} (y : G)
    (hp : ∀ q, f q = f p → q ≤ p) :
    blockProd f (x * Pi.mulSingle p y) = blockProd f x * Pi.mulSingle (f p) y := funext fun a ↦ by
  simp only [blockProd, List.ofFn_eq_map, Pi.mul_apply]
  rcases eq_or_ne a (f p) with rfl | ha
  · rw [Pi.mulSingle_eq_same, ← prod_map_mul_mulSingle (fun i ↦ if f i = f p then x i else 1) p y
      (List.pairwise_lt_finRange m) (List.mem_finRange p)
      (fun q _ hq ↦ if_neg fun e ↦ (hp q e).not_gt hq) (List.nodup_finRange m)]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rcases eq_or_ne i p with rfl | hi <;> simp [*]
  · rw [Pi.mulSingle_eq_of_ne ha, mul_one]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rcases eq_or_ne i p with rfl | hi <;> simp [ha.symm, *]

/-- A factor in front of the first index of its fibre. -/
theorem blockProd_mulSingle_mul (f : Fin m → Fin n) (x : Fin m → G) {p : Fin m} (y : G)
    (hp : ∀ q, f q = f p → p ≤ q) :
    blockProd f (Pi.mulSingle p y * x) = Pi.mulSingle (f p) y * blockProd f x := funext fun a ↦ by
  simp only [blockProd, List.ofFn_eq_map, Pi.mul_apply]
  rcases eq_or_ne a (f p) with rfl | ha
  · rw [Pi.mulSingle_eq_same, ← prod_map_mulSingle_mul (fun i ↦ if f i = f p then x i else 1) p y
      (List.pairwise_lt_finRange m) (List.mem_finRange p)
      (fun q _ hq ↦ if_neg fun e ↦ (hp q e).not_gt hq) (List.nodup_finRange m)]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rcases eq_or_ne i p with rfl | hi <;> simp [*]
  · rw [Pi.mulSingle_eq_of_ne ha, one_mul]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rcases eq_or_ne i p with rfl | hi <;> simp [ha.symm, *]

/-- The products over two sets of indices, the first before the second. -/
theorem prod_map_ite_mul {ι : Type*} [LT ι] (x : ι → G) (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q] (hPQ : ∀ i, P i → Q i → False) :
    ∀ {l : List ι}, l.Pairwise (· < ·) → (∀ i ∈ l, ∀ j ∈ l, Q i → P j → ¬i < j) →
      (l.map fun i ↦ if P i then x i else 1).prod * (l.map fun i ↦ if Q i then x i else 1).prod =
        (l.map fun i ↦ if P i ∨ Q i then x i else 1).prod
  | [], _, _ => by simp
  | a :: l, hl, hord => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 hl
    have ih := prod_map_ite_mul x P Q hPQ hl
      fun i hi j hj ↦ hord i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.prod_cons]
    by_cases hP : P a
    · rw [if_pos hP, if_pos (Or.inl hP), if_neg (hPQ a hP), one_mul, mul_assoc, ih]
    · rw [if_neg hP, one_mul]
      by_cases hQ : Q a
      · rw [if_pos hQ, if_pos (Or.inr hQ)]
        have h₁ : (l.map fun i ↦ if P i then x i else 1).prod = 1 := List.prod_eq_one fun z hz ↦ by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
          exact if_neg fun hPj ↦ hord a List.mem_cons_self j (List.mem_cons_of_mem _ hj) hQ hPj
            (ha j hj)
        rw [h₁, one_mul] at ih ⊢
        rw [ih]
      · rw [if_neg hQ, if_neg (not_or.2 ⟨hP, hQ⟩), one_mul, one_mul, ih]

/-- Merging the fibre of `j` behind that of `i` which lies before it gives the products over the
fibres with the two made one. -/
theorem mergeFactors_blockProd {B : Type*} [Ring B] {N n' : ℕ} (f : Fin m → Fin n)
    (f' : Fin m → Fin n') {i j : Fin n}
    (hij : i ≠ j) (π : Fin n ↪ Fin N) (π' : Fin n' ↪ Fin N)
    (he : ∀ p, π' (f' p) = if f p = j then π i else π (f p))
    (hcover : ∀ a, a ≠ j → π a ∈ Set.range π') (hπ' : π j ∉ Set.range π')
    (hsub : Set.range π' ⊆ Set.range π)
    (hlt : ∀ p q, f p = i → f q = j → p < q) (x : Fin m → B) :
    LegMerge.mergeFactors (π i) (π j) (extend π (blockProd f x) 1) =
      extend π' (blockProd f' x) 1 := funext fun l ↦ by
  rw [LegMerge.mergeFactors_apply]
  by_cases hlj : l = π j
  · subst hlj
    rw [if_pos rfl, extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ hπ' ⟨b, hb⟩, Pi.one_apply]
  rw [if_neg hlj]
  by_cases hl : l ∈ Set.range π
  · obtain ⟨a, rfl⟩ := hl
    have ha : a ≠ j := fun e ↦ hlj (by rw [e])
    obtain ⟨b, hb⟩ := hcover a ha
    rw [← hb, π'.injective.extend_apply, hb]
    simp only [π.injective.extend_apply, π.injective.eq_iff]
    have hcond : ∀ p, f' p = b ↔ (if f p = j then i else f p) = a := fun p ↦ by
      rw [← π'.injective.eq_iff, he, hb, ← apply_ite π, π.injective.eq_iff]
    by_cases hai : a = i
    · subst hai
      rw [if_pos rfl]
      simp only [blockProd, List.ofFn_eq_map, hcond]
      rw [prod_map_ite_mul x (f · = a) (f · = j) (fun p h h' ↦ hij (h.symm.trans h'))
        (List.pairwise_lt_finRange m) fun p _ q _ hp hq ↦ (hlt q p hq hp).asymm]
      refine congrArg List.prod (List.map_congr_left fun p _ ↦ ?_)
      by_cases hp : f p = j <;> simp [hp]
    · rw [if_neg hai]
      simp only [blockProd, hcond]
      refine congrArg List.prod (congrArg List.ofFn (funext fun p ↦ ?_))
      by_cases hp : f p = j
      · simp [hp, Ne.symm ha, Ne.symm hai]
      · simp [hp]
  · rw [extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ hl (hsub ⟨b, hb⟩),
      if_neg fun e ↦ hl ⟨i, e.symm⟩, extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ hl ⟨b, hb⟩]

/-- The fibres of a map of pairs of neighbours, pair by pair. -/
theorem blockProd_comp_pairs (f : Fin m → Fin n) (x : Fin (m * 2) → G) :
    blockProd (fun p : Fin (m * 2) ↦ f ⟨(p : ℕ) / 2, by omega⟩) x =
      blockProd f fun a ↦ x ⟨(a : ℕ) * 2, by omega⟩ * x ⟨(a : ℕ) * 2 + 1, by omega⟩ :=
  funext fun b ↦ by
    rw [blockProd, blockProd, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun a ↦ ?_))
    have h₀ : (⟨((a : ℕ) * 2 + 0) / 2, by omega⟩ : Fin m) = a := Fin.ext (by simp)
    have h₁ : (⟨((a : ℕ) * 2 + 1) / 2, by omega⟩ : Fin m) = a := Fin.ext (by simp; omega)
    by_cases h : f a = b <;> simp [List.ofFn_succ, h₁, h]

end Canon
