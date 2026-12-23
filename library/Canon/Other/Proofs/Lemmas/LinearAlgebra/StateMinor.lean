import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Minors indexed by occupied positions

A state of `n` positions, each empty or occupied, names the set of its occupied positions. The
matrix of minors of `M` indexed by states is the action of `M` on the exterior algebra in the
standard basis. Right multiplication by a matrix that moves two neighbouring columns into
combinations of each other acts on the minors by a matrix with at most two entries in a column, and
the signed trace of the minors is `det (1 - M)`.

## Main results

* `Canon.stateMinor_mul_pairMix`
* `Canon.sum_neg_one_pow_mul_stateMinor`
-/

noncomputable section

open Matrix Finset

namespace Canon

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The occupied positions of a state. -/
def occupied (f : Fin n → Fin 2) : Finset (Fin n) := univ.filter fun i => f i = 1

@[simp] lemma mem_occupied {f : Fin n → Fin 2} {i : Fin n} : i ∈ occupied f ↔ f i = 1 := by
  simp [occupied]

lemma occupied_injective : Function.Injective (occupied : (Fin n → Fin 2) → Finset (Fin n)) :=
  fun f g h => funext fun i => by
    have := congrArg (i ∈ ·) h
    simp only [mem_occupied, eq_iff_iff] at this
    generalize f i = u, g i = v at this
    revert u v; decide

/-- The minor of `M` on the rows occupied in `g` and the columns occupied in `f`, both in
increasing order; it is zero unless the two numbers agree. -/
def stateMinor (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) R :=
  of fun g f => if h : (occupied g).card = (occupied f).card then
    (M.submatrix ((occupied g).orderEmbOfFin rfl) ((occupied f).orderEmbOfFin h.symm)).det else 0

lemma stateMinor_apply (M : Matrix (Fin n) (Fin n) R) {g f : Fin n → Fin 2} {k : ℕ}
    (hg : (occupied g).card = k) (hf : (occupied f).card = k) :
    stateMinor M g f =
      (M.submatrix ((occupied g).orderEmbOfFin hg) ((occupied f).orderEmbOfFin hf)).det := by
  subst hg
  rw [stateMinor, of_apply, dif_pos hf.symm]

lemma stateMinor_of_card_ne (M : Matrix (Fin n) (Fin n) R) {g f : Fin n → Fin 2}
    (h : (occupied g).card ≠ (occupied f).card) : stateMinor M g f = 0 := by
  rw [stateMinor, of_apply, dif_neg h]

/-- The minors of the identity matrix form the identity matrix. -/
@[simp] lemma stateMinor_one : stateMinor (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext g f
  by_cases h : (occupied g).card = (occupied f).card
  · rw [stateMinor_apply _ h rfl]
    by_cases hgf : g = f
    · subst hgf
      rw [Matrix.submatrix_one _ ((occupied g).orderEmbOfFin h).injective, det_one, one_apply_eq]
    · rw [one_apply_ne hgf]
      obtain ⟨i, hi, hni⟩ := Finset.not_subset.1 fun hs =>
        hgf (occupied_injective (Finset.eq_of_subset_of_card_le hs h.ge))
      obtain ⟨k, rfl⟩ : i ∈ Set.range ((occupied g).orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      refine det_eq_zero_of_row_eq_zero k fun l => ?_
      rw [submatrix_apply, one_apply_ne]
      exact fun e => hni (e ▸ Finset.orderEmbOfFin_mem _ _ l)
  · rw [stateMinor_of_card_ne _ h, one_apply_ne]
    exact fun e => h (e ▸ rfl)

variable (p : Fin n) (x a b : R)

/-- The matrix that sends the basis vector of `p` to `x` times itself plus `b` times that of
`p + 1`, that of `p + 1` to `a` times that of `p`, and keeps the others. -/
def pairMix : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  of fun i j =>
    if j = p.castSucc then (if i = p.castSucc then x else if i = p.succ then b else 0)
    else if j = p.succ then (if i = p.castSucc then a else 0)
    else if i = j then 1 else 0

lemma mul_pairMix_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    (M * pairMix p x a b) i j =
      if j = p.castSucc then x * M i p.castSucc + b * M i p.succ
      else if j = p.succ then a * M i p.castSucc else M i j := by
  have hne : p.castSucc ≠ p.succ := by simp [Fin.ext_iff]
  rw [mul_apply]
  by_cases h₁ : j = p.castSucc
  · subst h₁
    rw [if_pos rfl, Finset.sum_eq_add_of_mem p.castSucc p.succ (mem_univ _) (mem_univ _) hne
      (fun c _ hc => by simp [pairMix, hc.1, hc.2])]
    simp [pairMix, hne.symm, mul_comm]
  by_cases h₂ : j = p.succ
  · subst h₂
    rw [if_neg hne.symm, if_pos rfl, Finset.sum_eq_single p.castSucc
      (fun c _ hc => by simp [pairMix, hne.symm, hc]) (by simp)]
    simp [pairMix, hne.symm, mul_comm]
  · rw [if_neg h₁, if_neg h₂, Finset.sum_eq_single j
      (fun c _ hc => by simp [pairMix, h₁, h₂, hc]) (by simp)]
    simp [pairMix, h₁, h₂]

/-- The action of `pairMix` on states: a state goes to itself and to the one with the two
positions exchanged. -/
def pairMixState : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) R :=
  of fun h f =>
    if h = f then
      if f p.castSucc = 1 then (if f p.succ = 1 then -(a * b) else x)
      else (if f p.succ = 1 then 0 else 1)
    else if h = f ∘ Equiv.swap p.castSucc p.succ then (if f p.castSucc = 1 then b else a)
    else 0

lemma occupied_comp_swap (f : Fin (n + 1) → Fin 2) :
    occupied (f ∘ Equiv.swap p.castSucc p.succ) =
      (occupied f).map (Equiv.swap p.castSucc p.succ).toEmbedding := by
  ext i
  simp [Finset.mem_map_equiv]

variable {p} in
lemma swap_strictMonoOn {T : Finset (Fin (n + 1))}
    (h : p.castSucc ∉ T ∨ p.succ ∉ T) :
    StrictMonoOn (Equiv.swap p.castSucc p.succ) (T : Set (Fin (n + 1))) := by
  intro i hi j hj hij
  rw [Finset.mem_coe] at hi hj
  have hc : (p.castSucc : ℕ) = p := Fin.val_castSucc p
  have hs : (p.succ : ℕ) = p + 1 := Fin.val_succ p
  have hne : ((i : ℕ) ≠ p ∧ (j : ℕ) ≠ p) ∨ ((i : ℕ) ≠ p + 1 ∧ (j : ℕ) ≠ p + 1) := by
    rcases h with h | h
    · exact Or.inl ⟨hc ▸ Fin.val_ne_of_ne (ne_of_mem_of_not_mem hi h),
        hc ▸ Fin.val_ne_of_ne (ne_of_mem_of_not_mem hj h)⟩
    · exact Or.inr ⟨hs ▸ Fin.val_ne_of_ne (ne_of_mem_of_not_mem hi h),
        hs ▸ Fin.val_ne_of_ne (ne_of_mem_of_not_mem hj h)⟩
  simp only [Fin.lt_def, Equiv.swap_apply_def, Fin.ext_iff] at hij ⊢
  split_ifs <;> omega

/-- Right multiplication by `pairMix` acts on minors by `pairMixState`. -/
theorem stateMinor_mul_pairMix (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    stateMinor (M * pairMix p x a b) = stateMinor M * pairMixState p x a b := by
  classical
  have hne : p.castSucc ≠ p.succ := by simp [Fin.ext_iff]
  set s := Equiv.swap p.castSucc p.succ with hs
  ext g f
  have hcard : (occupied (f ∘ s)).card = (occupied f).card := by
    rw [occupied_comp_swap, Finset.card_map]
  by_cases hgf : (occupied g).card = (occupied f).card
  swap
  · rw [stateMinor_of_card_ne _ hgf, mul_apply, Finset.sum_eq_zero]
    intro h _
    by_cases e₁ : h = f
    · rw [e₁, stateMinor_of_card_ne _ hgf, zero_mul]
    by_cases e₂ : h = f ∘ s
    · rw [e₂, stateMinor_of_card_ne _ (hcard ▸ hgf), zero_mul]
    · simp [pairMixState, e₁, e₂, ← hs]
  set eg := (occupied g).orderEmbOfFin hgf
  set ef := (occupied f).orderEmbOfFin rfl
  have hef : ∀ k, f (ef k) = 1 := fun k => mem_occupied.1 (Finset.orderEmbOfFin_mem _ _ k)
  have hsurj : ∀ i, f i = 1 → ∃ k, ef k = i := fun i hi => by
    have : i ∈ Set.range ef := by rw [Finset.range_orderEmbOfFin]; exact mem_occupied.2 hi
    exact this
  rw [stateMinor_apply _ hgf rfl, mul_apply]
  by_cases hboth : f p.castSucc = f p.succ
  · -- the exchange fixes the state
    have hfix : f ∘ s = f := funext fun i => by
      rw [Function.comp_apply, hs, Equiv.swap_apply_def]
      split_ifs with e₁ e₂
      · rw [e₁, hboth]
      · rw [e₂, hboth]
      · rfl
    rw [Finset.sum_eq_single f (fun h _ hh => by simp [pairMixState, hh, ← hs, hfix]) (by simp),
      stateMinor_apply _ hgf rfl, pairMixState, of_apply, if_pos rfl]
    by_cases h₁ : f p.castSucc = 1
    · obtain ⟨k₀, hk₀⟩ := hsurj _ h₁
      obtain ⟨k₁, hk₁⟩ := hsurj _ (hboth ▸ h₁)
      have hk : k₀ ≠ k₁ := fun e => hne (hk₀.symm.trans (e ▸ hk₁))
      set N := M.submatrix eg ef
      have hsub : (M * pairMix p x a b).submatrix eg ef =
          (N.updateCol k₁ (a • Nᵀ k₀)).updateCol k₀ (x • Nᵀ k₀ + b • Nᵀ k₁) := by
        ext i k
        rw [submatrix_apply, mul_pairMix_apply]
        by_cases e₀ : k = k₀
        · subst e₀; simp [hk₀, hk₁, N]
        by_cases e₁ : k = k₁
        · subst e₁; simp [hk₁, hk₀, hne.symm, updateCol_ne e₀, N]
        · rw [updateCol_ne e₀, updateCol_ne e₁,
            if_neg (fun e => e₀ (ef.injective (e.trans hk₀.symm))),
            if_neg (fun e => e₁ (ef.injective (e.trans hk₁.symm)))]
          rfl
      rw [hsub, if_pos h₁, if_pos (hboth ▸ h₁), det_updateCol_add, det_updateCol_smul,
        det_updateCol_smul, updateCol_comm _ hk.symm, det_updateCol_smul,
        updateCol_comm _ hk.symm, det_updateCol_smul]
      have hz : ((N.updateCol k₀ (Nᵀ k₀)).updateCol k₁ (Nᵀ k₀)).det = 0 :=
        det_zero_of_column_eq hk fun i => by simp [updateCol_ne hk]
      have hswap : ((N.updateCol k₀ (Nᵀ k₁)).updateCol k₁ (Nᵀ k₀)) =
          N.submatrix id (Equiv.swap k₀ k₁) := by
        ext i k
        by_cases e₁ : k = k₁
        · subst e₁; simp [N]
        by_cases e₀ : k = k₀
        · subst e₀; simp [updateCol_ne e₁, N]
        · simp [updateCol_ne e₁, updateCol_ne e₀, Equiv.swap_apply_of_ne_of_ne e₀ e₁]
      rw [hz, hswap, det_permute', Equiv.Perm.sign_swap hk]
      simp
      ring
    · rw [if_neg h₁, if_neg (hboth ▸ h₁), mul_one]
      congr 1
      ext i k
      have n₀ : ef k ≠ p.castSucc := fun e => h₁ (by rw [← e]; exact hef k)
      have n₁ : ef k ≠ p.succ := fun e => h₁ (by rw [hboth, ← e]; exact hef k)
      rw [submatrix_apply, mul_pairMix_apply, if_neg n₀, if_neg n₁]
      rfl
  · -- exactly one of the two positions is occupied
    have hswap_ne : f ∘ s ≠ f := fun e => hboth (by simpa [hs] using (congrFun e p.castSucc).symm)
    have hone : p.castSucc ∉ occupied f ∨ p.succ ∉ occupied f := by
      simp only [mem_occupied]
      by_contra hh
      push Not at hh
      exact hboth (hh.1.trans hh.2.symm)
    have hefs : (occupied (f ∘ s)).orderEmbOfFin hcard = s ∘ ef :=
      (Finset.orderEmbOfFin_unique hcard (fun k => by simpa [hs] using hef k) fun i j hij =>
        swap_strictMonoOn hone (Finset.orderEmbOfFin_mem _ _ i) (Finset.orderEmbOfFin_mem _ _ j)
          (ef.strictMono hij)).symm
    rw [Finset.sum_eq_add_of_mem f (f ∘ s) (mem_univ _) (mem_univ _) hswap_ne.symm
      (fun h _ hh => by simp [pairMixState, hh.1, hh.2, ← hs]), stateMinor_apply _ hgf rfl,
      stateMinor_apply _ hgf hcard, hefs]
    simp only [pairMixState, of_apply, if_pos, hswap_ne, if_false, ← hs]
    set N := M.submatrix eg ef
    by_cases h₁ : f p.castSucc = 1
    · have h₂ : ¬ f p.succ = 1 := fun e => hboth (h₁.trans e.symm)
      obtain ⟨k₀, hk₀⟩ := hsurj _ h₁
      have n₁ : ∀ k, ef k ≠ p.succ := fun k e => h₂ (by rw [← e]; exact hef k)
      have hsub : (M * pairMix p x a b).submatrix eg ef =
          N.updateCol k₀ (x • Nᵀ k₀ + b • fun i => M (eg i) p.succ) := by
        ext i k
        rw [submatrix_apply, mul_pairMix_apply]
        by_cases e₀ : k = k₀
        · subst e₀; simp [hk₀, N]
        · rw [updateCol_ne e₀, if_neg (fun e => e₀ (ef.injective (e.trans hk₀.symm))),
            if_neg (n₁ k)]
          rfl
      have hother : (M.submatrix eg (s ∘ ef)) = N.updateCol k₀ fun i => M (eg i) p.succ := by
        ext i k
        by_cases e₀ : k = k₀
        · subst e₀; simp [hk₀, hs]
        · rw [updateCol_ne e₀, submatrix_apply, Function.comp_apply, hs,
            Equiv.swap_apply_of_ne_of_ne (fun e => e₀ (ef.injective (e.trans hk₀.symm)))
              (n₁ k)]
          rfl
      have hsame : N.updateCol k₀ (Nᵀ k₀) = N := updateCol_eq_self _ _
      rw [hsub, hother, det_updateCol_add, det_updateCol_smul, det_updateCol_smul, hsame, if_pos h₁,
        if_neg h₂, if_pos h₁]
      ring
    · have h₂ : f p.succ = 1 := by
        generalize f p.castSucc = u, f p.succ = v at h₁ hboth ⊢
        revert u v; decide
      obtain ⟨k₁, hk₁⟩ := hsurj _ h₂
      have n₀ : ∀ k, ef k ≠ p.castSucc := fun k e => h₁ (by rw [← e]; exact hef k)
      have hsub : (M * pairMix p x a b).submatrix eg ef =
          N.updateCol k₁ (a • fun i => M (eg i) p.castSucc) := by
        ext i k
        rw [submatrix_apply, mul_pairMix_apply, if_neg (n₀ k)]
        by_cases e₁ : k = k₁
        · subst e₁; simp [hk₁]
        · rw [updateCol_ne e₁, if_neg (fun e => e₁ (ef.injective (e.trans hk₁.symm)))]
          rfl
      have hother : (M.submatrix eg (s ∘ ef)) = N.updateCol k₁ fun i => M (eg i) p.castSucc := by
        ext i k
        by_cases e₁ : k = k₁
        · subst e₁; simp [hk₁, hs]
        · rw [updateCol_ne e₁, submatrix_apply, Function.comp_apply, hs,
            Equiv.swap_apply_of_ne_of_ne (n₀ k)
              (fun e => e₁ (ef.injective (e.trans hk₁.symm)))]
          rfl
      rw [hsub, hother, det_updateCol_smul, if_neg h₁, if_pos h₂, if_neg h₁]
      ring

/-- The signed trace of the minors is `det (1 - M)`. -/
theorem sum_neg_one_pow_mul_stateMinor (M : Matrix (Fin n) (Fin n) R) :
    ∑ f, (-1) ^ (occupied f).card * stateMinor M f f = (1 - M).det := by
  classical
  have hdet : (1 - M).det = ∑ S : Finset (Fin n),
      det (of (S.piecewise (-M).row (1 : Matrix (Fin n) (Fin n) R).row)) := by
    rw [show (1 : Matrix (Fin n) (Fin n) R) - M = -M + 1 by abel]
    exact MultilinearMap.map_add_univ
      (detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R).toMultilinearMap (-M).row
      (1 : Matrix (Fin n) (Fin n) R).row
  rw [hdet]
  refine Fintype.sum_bijective occupied ⟨occupied_injective, fun S =>
    ⟨fun i => if i ∈ S then 1 else 0, ?_⟩⟩ _ _ fun f => ?_
  · ext i; by_cases hi : i ∈ S <;> simp [hi]
  rw [stateMinor_apply _ rfl rfl, det_piecewise_one_eq_submatrix_det]
  let e : Fin (occupied f).card ≃ ↥(occupied f) := ((occupied f).orderIsoOfFin rfl).toEquiv
  rw [← det_submatrix_equiv_self e, show
      ((-M).submatrix (Subtype.val : ↥(occupied f) → Fin n) Subtype.val).submatrix e e =
        -(M.submatrix ((occupied f).orderEmbOfFin rfl) ((occupied f).orderEmbOfFin rfl)) by
    ext; rfl, det_neg]
  simp

end Canon
