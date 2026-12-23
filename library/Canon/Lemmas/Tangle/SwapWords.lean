import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Words of swaps of neighbouring places

A letter `(k, _)` with `k + 1 < M` exchanges the places `k` and `k + 1` among the places
`0, …, M - 1`; the other letters do nothing.  A word acts on an assignment of places letter by
letter, the first letter first.  This file records the elementary properties of this action and
shows that any two bijective assignments of `M` places are related by a word.

## Main definitions and results

* `TangleB.swapPlace`, `TangleB.wordPlaces`: the action of a letter and of a word.
* `TangleB.exists_wordPlaces_eq`: any bijective assignment of places is carried to any other one
  by a word.
-/

namespace TangleB

/-- The exchange of the places `k` and `k + 1`. -/
def swapPlace (k p : ℕ) : ℕ := if p = k then k + 1 else if p = k + 1 then k else p

/-- The places of a family of objects after the swaps of a word have been applied in turn, the
first letter first: a letter `(k, _)` with `k + 1 < M` exchanges the places `k` and `k + 1`, and
any other letter does nothing. -/
def wordPlaces (M : ℕ) {ι : Type*} (w : List (ℕ × Bool)) (ρ : ι → ℕ) : ι → ℕ :=
  w.foldl (fun ρ x => if x.1 + 1 < M then swapPlace x.1 ∘ ρ else ρ) ρ

/-- Exchanging two neighbouring places twice does nothing. -/
theorem swapPlace_swapPlace (k p : ℕ) : swapPlace k (swapPlace k p) = p := by
  unfold swapPlace
  split_ifs <;> omega

/-- The exchange of two places below `M` preserves the places below `M`. -/
theorem swapPlace_lt {M k p : ℕ} (hk : k + 1 < M) (hp : p < M) : swapPlace k p < M := by
  unfold swapPlace
  split_ifs <;> omega

/-- The exchange of two neighbouring places is injective. -/
theorem swapPlace_injective (k : ℕ) : Function.Injective (swapPlace k) :=
  Function.LeftInverse.injective (swapPlace_swapPlace k)

/-- The empty word does nothing. -/
theorem wordPlaces_nil (M : ℕ) {ι : Type*} (ρ : ι → ℕ) : wordPlaces M [] ρ = ρ := rfl

/-- The action of a word whose first letter is given. -/
theorem wordPlaces_cons (M : ℕ) {ι : Type*} (x : ℕ × Bool) (w : List (ℕ × Bool)) (ρ : ι → ℕ) :
    wordPlaces M (x :: w) ρ =
      wordPlaces M w (if x.1 + 1 < M then swapPlace x.1 ∘ ρ else ρ) := rfl

/-- A concatenated word acts by its first part, then by its second part. -/
theorem wordPlaces_append (M : ℕ) {ι : Type*} (w v : List (ℕ × Bool)) (ρ : ι → ℕ) :
    wordPlaces M (w ++ v) ρ = wordPlaces M v (wordPlaces M w ρ) :=
  List.foldl_append

/-- A word keeps places below `M` below `M`. -/
theorem wordPlaces_lt {M : ℕ} {ι : Type*} (w : List (ℕ × Bool)) {ρ : ι → ℕ}
    (h : ∀ i, ρ i < M) (i : ι) : wordPlaces M w ρ i < M := by
  induction w generalizing ρ with
  | nil => exact h i
  | cons x w ih =>
    rw [wordPlaces_cons]
    refine ih fun j => ?_
    split_ifs with hx
    · exact swapPlace_lt hx (h j)
    · exact h j

/-- A word keeps different objects at different places. -/
theorem wordPlaces_injective {M : ℕ} {ι : Type*} (w : List (ℕ × Bool)) {ρ : ι → ℕ}
    (h : Function.Injective ρ) : Function.Injective (wordPlaces M w ρ) := by
  induction w generalizing ρ with
  | nil => exact h
  | cons x w ih =>
    rw [wordPlaces_cons]
    refine ih ?_
    split_ifs with hx
    · exact (swapPlace_injective x.1).comp h
    · exact h

/-- A word in which every swap is performed twice in a row does nothing. -/
theorem wordPlaces_flatMap_pair (M : ℕ) {ι : Type*} (u : List (ℕ × Bool × Bool)) (ρ : ι → ℕ) :
    wordPlaces M (u.flatMap fun x => [(x.1, x.2.1), (x.1, x.2.2)]) ρ = ρ := by
  induction u generalizing ρ with
  | nil => rfl
  | cons x u ih =>
    rw [List.flatMap_cons, wordPlaces_append, ih]
    show wordPlaces M [(x.1, x.2.1), (x.1, x.2.2)] ρ = ρ
    rw [wordPlaces_cons, wordPlaces_cons, wordPlaces_nil]
    by_cases hx : x.1 + 1 < M
    · simp only [if_pos hx]
      funext i
      exact swapPlace_swapPlace x.1 (ρ i)
    · simp only [if_neg hx]

/-- A permutation of the places below `M`, extended by the identity to all natural numbers. -/
def permPlace {M : ℕ} (σ : Equiv.Perm (Fin M)) (p : ℕ) : ℕ :=
  if h : p < M then σ ⟨p, h⟩ else p

/-- Every permutation of the places below `M` is the action of a word. -/
theorem exists_wordPlaces_eq_permPlace {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    ∃ w : List (ℕ × Bool), ∀ {ι : Type*} (ρ : ι → ℕ), wordPlaces M w ρ = permPlace σ ∘ ρ := by
  rcases M with _ | n
  · refine ⟨[], fun ρ => ?_⟩
    funext i
    simp [wordPlaces_nil, permPlace]
  · have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction with
    | mem σ hmem =>
      obtain ⟨i, rfl⟩ := hmem
      refine ⟨[((i : ℕ), false)], fun ρ => ?_⟩
      have hi : (i : ℕ) + 1 < n + 1 := by omega
      rw [wordPlaces_cons, wordPlaces_nil]
      simp only [if_pos hi]
      funext j
      show swapPlace (i : ℕ) (ρ j) = permPlace (Equiv.swap i.castSucc i.succ) (ρ j)
      unfold permPlace swapPlace
      by_cases hp : ρ j < n + 1
      · rw [dif_pos hp]
        by_cases h1 : ρ j = (i : ℕ)
        · have e : (⟨ρ j, hp⟩ : Fin (n + 1)) = i.castSucc := Fin.ext h1
          rw [if_pos h1, e, Equiv.swap_apply_left]
          rfl
        · rw [if_neg h1]
          by_cases h2 : ρ j = (i : ℕ) + 1
          · have e : (⟨ρ j, hp⟩ : Fin (n + 1)) = i.succ := Fin.ext h2
            rw [if_pos h2, e, Equiv.swap_apply_right]
            rfl
          · rw [if_neg h2, Equiv.swap_apply_of_ne_of_ne]
            · exact fun h => h1 (congrArg Fin.val h)
            · exact fun h => h2 (congrArg Fin.val h)
      · rw [dif_neg hp, if_neg (by omega), if_neg (by omega)]
    | one =>
      refine ⟨[], fun ρ => ?_⟩
      funext i
      simp [wordPlaces_nil, permPlace]
    | mul σ₁ σ₂ _ _ ih₁ ih₂ =>
      obtain ⟨w₁, h₁⟩ := ih₁
      obtain ⟨w₂, h₂⟩ := ih₂
      refine ⟨w₂ ++ w₁, fun ρ => ?_⟩
      rw [wordPlaces_append, h₂, h₁]
      funext i
      show permPlace σ₁ (permPlace σ₂ (ρ i)) = permPlace (σ₁ * σ₂) (ρ i)
      unfold permPlace
      by_cases hp : ρ i < n + 1
      · rw [dif_pos hp, dif_pos hp, dif_pos (σ₂ ⟨ρ i, hp⟩).is_lt]
        rfl
      · rw [dif_neg hp, dif_neg hp, dif_neg hp]

/-- Any bijective assignment of the `M` places to `M` objects is carried to any other one by a
word of swaps of neighbouring places. -/
theorem exists_wordPlaces_eq {M : ℕ} {ι : Type*} [Fintype ι] (hι : Fintype.card ι = M)
    {ρ τ : ι → ℕ} (hρ : Function.Injective ρ) (hρM : ∀ i, ρ i < M)
    (hτ : Function.Injective τ) (hτM : ∀ i, τ i < M) :
    ∃ w : List (ℕ × Bool), wordPlaces M w ρ = τ := by
  have hbij : ∀ {f : ι → ℕ} (hf : Function.Injective f) (hfM : ∀ i, f i < M),
      Function.Bijective fun i => (⟨f i, hfM i⟩ : Fin M) := by
    intro f hf hfM
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => hf ?_, ?_⟩
    · exact congrArg Fin.val hij
    · rw [hι, Fintype.card_fin]
  let eρ : ι ≃ Fin M := Equiv.ofBijective _ (hbij hρ hρM)
  let eτ : ι ≃ Fin M := Equiv.ofBijective _ (hbij hτ hτM)
  obtain ⟨w, hw⟩ := exists_wordPlaces_eq_permPlace (eρ.symm.trans eτ)
  refine ⟨w, ?_⟩
  rw [hw]
  funext i
  show permPlace (eρ.symm.trans eτ) (ρ i) = τ i
  unfold permPlace
  rw [dif_pos (hρM i)]
  have e : (⟨ρ i, hρM i⟩ : Fin M) = eρ i := rfl
  rw [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

end TangleB
