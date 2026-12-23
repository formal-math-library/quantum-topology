import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Group
import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Visits
import Canon.Other.Proofs.Lemmas.Braid.Closure.WordValue

/-!
# A block cable without one letter as a cable with one letter on top

A word with one letter deleted from the grid of two neighbouring blocks, one of a doubled strand
and one of a single strand, has as braid a conjugate of a letter between the positions `1` and `2`
times a block cable, the doubled block in the first slot and the single one in the second. The
word cabled is conjugate to the word given, and the conjugator keeps track of the strand of the
single block.

## Main definitions

* `Canon.BraidWord.HasTopForm`: a conjugate of a letter inside two blocks times a cable.

## Main results

* `Canon.BraidWord.exists_topForm`, `Canon.BraidWord.exists_topForm_of_right`
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup CableFormula

variable {n N : ℕ}

/-- Exchanging the positions of a generator fixes those away from it. -/
theorem toPerm_natGen_apply {k : ℕ} (hk : k + 2 ≤ N) (y : Fin N) :
    (toPerm (natGen N k) y : ℕ) = if (y : ℕ) = k then k + 1 else if (y : ℕ) = k + 1 then k
      else (y : ℕ) := by
  rw [natGen_of_lt (by omega : k < N - 1), toPerm_σ]
  simp only [Equiv.swap_apply_def, left, right, Fin.ext_iff]
  split_ifs <;> simp_all

/-- A letter between the blocks at `j`, of two strands and of one, times a cable of a conjugate
word, conjugated. The position `p` of the word is at the double block, `q` at the single one, and
the conjugator takes the single strand to `P`. -/
def HasTopForm (β : BraidGroup n) (s : Fin n → ℕ) (X : BraidGroup N) (P : Fin N) (p q : Fin n)
    (j : Fin (n - 1)) : Prop :=
  ∃ (w : BraidWord n) (c : BraidGroup n) (γ : BraidGroup N),
    ofWord w = c⁻¹ * β * c ∧ toPerm c (left j) = p ∧ toPerm c (right j) = q ∧
      X = γ * ((natGen N (blockStart (s ∘ toPerm c) (left j) + 1))⁻¹ *
          cableValue N w (s ∘ toPerm c)) * γ⁻¹ ∧
        ∀ y : Fin N, (y : ℕ) = blockStart (s ∘ toPerm c) (left j) + 2 → toPerm γ y = P

/-- The sizes carried along a conjugation travel back to themselves. -/
theorem comp_toPerm_conj {β c γ : BraidGroup n} {s : Fin n → ℕ} (hfix : s ∘ toPerm β = s)
    (h : γ = c⁻¹ * β * c) : (s ∘ toPerm c) ∘ toPerm γ = s ∘ toPerm c := by
  funext x
  have e := congrFun hfix (toPerm c x)
  simp only [Function.comp_apply] at e
  simp [h, map_mul, e]

/-- The cable of the two letters carrying a double and a single block over a third one. -/
theorem cableValue_pair (t : Fin n → ℕ) {j k : Fin (n - 1)} (hjk : (j : ℕ) = k + 1)
    (hl : t (left j) = 2) (hr : t (right j) = 1) :
    let t' := (t ∘ Equiv.swap (left k) (right k)) ∘ Equiv.swap (left j) (right j)
    blockStart t' (left k) = blockStart t (left k) ∧
      cableValue N ([(j, true), (k, true)] : BraidWord n) t' =
        lettersValue N ((gridLetters 1 (t (left k))).map fun x =>
            (blockStart t (left k) + 2 + x, true)) *
          lettersValue N ((gridLetters 2 (t (left k))).map fun x =>
            (blockStart t (left k) + x, true)) := by
  intro t'
  have hlj : left j = right k := Fin.ext (by simp [left, right, hjk])
  have hne : left k ≠ left j := by simp [Fin.ext_iff, left, hjk]
  have hne' : left k ≠ right j := by simp [Fin.ext_iff, left, right, hjk]; omega
  have hne'' : right j ≠ right k := by simp [Fin.ext_iff, right, hjk]
  set u := t ∘ Equiv.swap (left k) (right k) with hu
  have u₁ : u (left k) = 2 := by simp [hu, ← hlj, hl]
  have u₂ : u (right k) = t (left k) := by simp [hu]
  have b₁ : blockStart u (left k) = blockStart t (left k) :=
    blockStart_comp_swap_left t k
  have b₂ : blockStart t' (left k) = blockStart t (left k) :=
    (blockStart_comp_swap u j hne').trans b₁
  have v₁ : t' (left k) = 2 := by
    show u (Equiv.swap (left j) (right j) (left k)) = 2
    rw [Equiv.swap_apply_of_ne_of_ne hne hne', u₁]
  have v₂ : t' (left j) = 1 := by
    simp [t', Equiv.swap_apply_of_ne_of_ne hne'.symm hne'', hr]
  have v₃ : t' (right j) = t (left k) := by simp [t', hlj]
  have b₃ : blockStart t' (left j) = blockStart t (left k) + 2 := by
    rw [hlj, blockStart_right, b₂, v₁]
  refine ⟨b₂, ?_⟩
  have hback : t' ∘ Equiv.swap (left j) (right j) = u := by funext x; simp [t', hu]
  rw [cableValue_cons, cableValue_cons, cableValue_nil, mul_one]
  dsimp only
  rw [hback]
  simp only [blockGrid, v₂, v₃, b₃, u₁, u₂, b₁, List.map_map, Function.comp_def, Prod.map_apply,
    id_eq]

/-- The two grids carry the single strand two places below the start. -/
theorem toPerm_grids_apply {o r : ℕ} (hr : r = 1 ∨ r = 2) (h : o + 3 + r ≤ N) (y : Fin N)
    (hy : (y : ℕ) = o + r + 2) :
    (toPerm (lettersValue N ((gridLetters 1 r).map fun x => (o + 2 + x, true)) *
      lettersValue N ((gridLetters 2 r).map fun x => (o + x, true))) y : ℕ) = o + 2 := by
  rcases hr with rfl | rfl <;>
    simp (disch := omega) [gridLetters, rowLetters, List.range_succ, lettersValue, letterElement,
      toPerm_natGen_apply, hy, Equiv.Perm.mul_apply, add_assoc]

/-- The letter and the two blocks slide one slot to the left over a third block. -/
theorem HasTopForm.shift {β : BraidGroup n} {s : Fin n → ℕ} {X : BraidGroup N} {P : Fin N}
    {p q : Fin n} {j k : Fin (n - 1)} (hs : ∀ x, s x = 1 ∨ s x = 2) (hN : ∑ x, s x = N)
    (hfix : s ∘ toPerm β = s) (hp : s p = 2) (hq : s q = 1) (hjk : (j : ℕ) = k + 1)
    (h : HasTopForm β s X P p q j) : HasTopForm β s X P p q k := by
  obtain ⟨w, c, γ, hw, hcp, hcq, hX, hP⟩ := h
  set t := s ∘ toPerm c with ht
  have hlj : left j = right k := Fin.ext (by simp [left, right, hjk])
  have tlj : t (left j) = 2 := by simp [ht, hcp, hp]
  have trj : t (right j) = 1 := by simp [ht, hcq, hq]
  obtain ⟨hb, hK⟩ := cableValue_pair (N := N) t hjk tlj trj
  set a : BraidWord n := [(j, true), (k, true)] with ha
  set t' := (t ∘ Equiv.swap (left k) (right k)) ∘ Equiv.swap (left j) (right j) with ht'
  have hpa : toPerm (ofWord a) =
      Equiv.swap (left j) (right j) * Equiv.swap (left k) (right k) := by
    rw [ha, toPerm_ofWord_cons, toPerm_ofWord_cons, ofWord_nil, map_one, mul_one]
  have hta : t' ∘ toPerm (ofWord a) = t := by funext x; simp [ht', hpa]
  set o := blockStart t (left k) with ho
  set r := t (left k) with hr
  have hoj : blockStart t (left j) = o + r := by rw [hlj, blockStart_right]
  have hsum : o + 3 + r ≤ N := by
    have h1 := add_le_sum t (right j)
    rw [blockStart_right, hoj, tlj, trj, show ∑ x, t x = N from
      ((toPerm c).sum_comp Finset.univ s (fun _ _ => Finset.mem_univ _)).trans hN] at h1
    omega
  have hā := cableValue_inverse (N := N) a t' fun x => hs _
  rw [hta] at hā
  set K := cableValue N a t' with hKdef
  have hg : natGen N (o + 1) * K = K * natGen N (o + r + 1) := by
    rw [hK]; exact natGen_mul_grids (hs _) hsum
  have hc : t' = s ∘ toPerm (c * (ofWord a)⁻¹) := by
    funext x
    simp [ht', ht, hpa]
  have hinv : ofWord ((a.map fun x => (x.1, !x.2)).reverse : BraidWord n) = (ofWord a)⁻¹ := by
    simp [ha, ofWord_cons, mul_inv_rev]
  have hπ : ∀ x y, toPerm (ofWord a) y = x → toPerm (c * (ofWord a)⁻¹) x = toPerm c y :=
    fun x y e => by simp [← e, Equiv.Perm.mul_apply]
  refine ⟨a ++ w ++ (a.map fun x => (x.1, !x.2)).reverse, c * (ofWord a)⁻¹, γ * K⁻¹, ?_,
    (hπ _ (left j) ?_).trans hcp, (hπ _ (right j) ?_).trans hcq, ?_, fun y hy => ?_⟩
  · rw [ofWord_append, ofWord_append, hinv, hw]; group
  · rw [hpa, Equiv.Perm.mul_apply,
      show Equiv.swap (left k) (right k) (left j) = left k by rw [hlj, Equiv.swap_apply_right]]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · simp [Fin.ext_iff, left, hjk]
    · simp [Fin.ext_iff, left, right, hjk]; omega
  · rw [hpa, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (a := left k) (b := right k)
      (by simp [Fin.ext_iff, left, right, hjk]; omega) (by simp [Fin.ext_iff, right, hjk]),
      Equiv.swap_apply_right, hlj]
  · rw [← hc, hb, cableValue_append, cableValue_append, hta, ofWord_append, map_mul,
      Equiv.Perm.coe_mul, ← Function.comp_assoc, hta, comp_toPerm_conj hfix hw, hā, hX, hoj,
      eq_mul_inv_iff_mul_eq.2 hg, ← hKdef]
    group
  · rw [← hc, hb] at hy
    rw [map_mul, map_inv, Equiv.Perm.mul_apply]
    refine (congrArg (toPerm γ) ?_).trans (hP ⟨o + r + 2, by omega⟩ (by simp [hoj]))
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    refine Fin.ext (hy.trans ?_)
    rw [hK]
    exact (toPerm_grids_apply (hs _) hsum _ rfl).symm

/-- A letter between a single strand and a double one is the mirrored one. -/
theorem HasTopForm.of_mirror {n : ℕ} {β : BraidGroup (n + 1)} {s : Fin (n + 1) → ℕ}
    {X : BraidGroup N} {P : Fin N} {p q : Fin (n + 1)} {j : Fin (n + 1 - 1)} {w : BraidWord (n + 1)}
    {c : BraidGroup (n + 1)} {γ : BraidGroup N} (hs : ∀ x, s x = 1 ∨ s x = 2) (hN : ∑ x, s x = N)
    (hp : s p = 2) (hq : s q = 1) (hw : ofWord w = c⁻¹ * β * c) (hcq : toPerm c (left j) = q)
    (hcp : toPerm c (right j) = p)
    (hX : X = γ * ((natGen N (blockStart (s ∘ toPerm c) (left j)))⁻¹ *
      cableValue N w (s ∘ toPerm c)) * γ⁻¹)
    (hP : ∀ y : Fin N, (y : ℕ) = blockStart (s ∘ toPerm c) (left j) → toPerm γ y = P) :
    HasTopForm β s X P p q j.rev := by
  set t := s ∘ toPerm c with ht
  have hsum : ∑ x, t x = N :=
    ((toPerm c).sum_comp Finset.univ s fun _ _ => Finset.mem_univ _).trans hN
  have hl : left j.rev = (right j).rev := Fin.ext (by simp [left, right])
  have hr : right j.rev = (left j).rev := Fin.ext (by have := j.isLt; simp [left, right]; omega)
  have hinv : ∀ x, toPerm (halfTwist (n + 1))⁻¹ x = x.rev := fun x => by
    rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, toPerm_halfTwist, Fin.rev_rev]
  have hc : s ∘ toPerm (c * (halfTwist (n + 1))⁻¹) = t ∘ Fin.rev := by
    funext x
    rw [Function.comp_apply, map_mul, Equiv.Perm.mul_apply, hinv]
    rfl
  have ho : blockStart (t ∘ Fin.rev) (left j.rev) + blockStart t (left j) + 3 = N := by
    have h := blockStart_rev t (right j)
    rw [blockStart_right, hsum, ht, Function.comp_apply, Function.comp_apply, hcq, hcp, hp, hq,
      ← ht] at h
    rw [hl]
    omega
  refine ⟨w.map mirrorLetter, c * (halfTwist (n + 1))⁻¹, γ * (halfTwist N)⁻¹, ?_, ?_, ?_, ?_,
    fun y hy => ?_⟩
  · rw [ofWord_map_mirrorLetter, hw]; group
  · rw [map_mul, Equiv.Perm.mul_apply, hinv, hl, Fin.rev_rev, hcp]
  · rw [map_mul, Equiv.Perm.mul_apply, hinv, hr, Fin.rev_rev, hcq]
  · rw [hc, cableValue_mirror w t (fun x => hs _) hsum, hX]
    set o' := blockStart (t ∘ Fin.rev) (left j.rev)
    set o := blockStart t (left j)
    have hσ : natGen N (o' + 1) = halfTwist N * natGen N o * (halfTwist N)⁻¹ := by
      rw [natGen_of_lt (by omega : o < N - 1), natGen_of_lt (by omega : o' + 1 < N - 1),
        halfTwist_mul_σ, mul_inv_cancel_right]
      congr 1
      ext
      simp only [Fin.val_rev]
      omega
    rw [hσ]; group
  · rw [hc] at hy
    rw [map_mul, Equiv.Perm.mul_apply]
    refine hP _ ?_
    rw [map_inv, Equiv.Perm.inv_def]
    have : (toPerm (halfTwist N)).symm y = y.rev := by
      rw [Equiv.symm_apply_eq, toPerm_halfTwist, Fin.rev_rev]
    rw [this, Fin.val_rev, hy]
    omega

/-- Slide a form down to the first slot. -/
theorem HasTopForm.to_zero {β : BraidGroup n} {s : Fin n → ℕ} {X : BraidGroup N} {P : Fin N}
    {p q : Fin n} (hs : ∀ x, s x = 1 ∨ s x = 2) (hN : ∑ x, s x = N) (hfix : s ∘ toPerm β = s)
    (hp : s p = 2) (hq : s q = 1) : ∀ (m : ℕ) (j : Fin (n - 1)), (j : ℕ) = m →
      HasTopForm β s X P p q j → HasTopForm β s X P p q ⟨0, j.pos⟩
  | 0, j, hj, h => by rwa [show (⟨0, j.pos⟩ : Fin (n - 1)) = j from Fin.ext hj.symm]
  | m + 1, j, hj, h =>
    to_zero hs hN hfix hp hq m ⟨m, by have := j.isLt; omega⟩ rfl
      (h.shift hs hN hfix hp hq (by simpa))

/-- The block cable of a closed word, one letter deleted from the grid of a double and a single
block, is conjugate to a letter between the positions `1` and `2` times a cable with the double
block in the first slot and the single one in the second. -/
theorem exists_topForm {n N : ℕ} (u v : BraidWord (n + 1)) (i : Fin (n + 1 - 1))
    (s : Fin (n + 1) → ℕ) (hs : ∀ x, s x = 1 ∨ s x = 2) (hN : ∑ x, s x = N)
    (hfix : s ∘ toPerm (ofWord (u ++ (i, true) :: v : BraidWord (n + 1))) = s) {a b : Fin (n + 1)}
    (hab : a = left i ∧ b = right i ∨ a = right i ∧ b = left i)
    (ha : s (toPerm (ofWord u) a) = 2) (hb : s (toPerm (ofWord u) b) = 1) {d : ℕ} (hd : d < 2)
    (y₀ : Fin N) (hy₀ : (y₀ : ℕ) = blockStart (s ∘ toPerm (ofWord u)) b) :
    HasTopForm (ofWord (u ++ (i, true) :: v : BraidWord (n + 1))) s
      (lettersValue N (blockLetters u s ++
        (blockGrid (s ∘ toPerm (ofWord u)) (i, true)).eraseIdx d ++
        blockLetters v (s ∘ toPerm (ofWord (u ++ [(i, true)] : BraidWord (n + 1))))))
      (toPerm (cableValue N u s) y₀) (toPerm (ofWord u) a) (toPerm (ofWord u) b) ⟨0, i.pos⟩ := by
  set β := ofWord (u ++ (i, true) :: v : BraidWord (n + 1))
  set x : BraidWord (n + 1) := [(i, true)] with hx
  set s₁ := s ∘ toPerm (ofWord u) with hs₁
  set s₂ := s ∘ toPerm (ofWord (u ++ x : BraidWord (n + 1))) with hs₂
  set o := blockStart s₁ (left i) with ho
  set U := cableValue N u s with hU
  set V := cableValue N v s₂ with hV
  set G := lettersValue N (blockGrid s₁ (i, true)) with hG
  have hGx : cableValue N x s₁ = G := by rw [hx, cableValue_cons, cableValue_nil, mul_one]
  have hβ : β = ofWord u * (ofWord x * ofWord v) := by
    rw [← ofWord_append, ← ofWord_append]; rfl
  have hfix' : s₂ ∘ toPerm (ofWord v) = s := by
    rw [hs₂, ofWord_append, Function.comp_assoc, ← Equiv.Perm.coe_mul, ← map_mul, mul_assoc, ← hβ]
    exact hfix
  have hW₁ : cableValue N (v ++ (u ++ x) : BraidWord (n + 1)) s₂ = V * (U * G) := by
    rw [cableValue_append, cableValue_append, hfix', ← hs₁, hGx]
  have hW₂ : cableValue N (x ++ (v ++ u) : BraidWord (n + 1)) s₁ = G * (V * U) := by
    rw [cableValue_append, cableValue_append, hGx, show s₁ ∘ toPerm (ofWord x) = s₂ by
      rw [hs₁, hs₂, ofWord_append, map_mul, Equiv.Perm.coe_mul, Function.comp_assoc], hfix']
  have hw₁ : ofWord (v ++ (u ++ x) : BraidWord (n + 1)) =
      (ofWord (u ++ x : BraidWord (n + 1)))⁻¹ * β * ofWord (u ++ x : BraidWord (n + 1)) := by
    rw [ofWord_append, ofWord_append, hβ]; group
  have hw₂ : ofWord (x ++ (v ++ u) : BraidWord (n + 1)) = (ofWord u)⁻¹ * β * ofWord u := by
    rw [ofWord_append, ofWord_append, hβ]; group
  have hux : ∀ z, toPerm (ofWord (u ++ x : BraidWord (n + 1))) z =
      toPerm (ofWord u) (Equiv.swap (left i) (right i) z) := fun z => by
    rw [hx, ofWord_append, map_mul, toPerm_ofWord_cons, ofWord_nil, map_one, mul_one]; rfl
  have ho₂ : blockStart s₂ (left i) = o := by
    rw [ho, ← blockStart_comp_swap_left s₁ i]
    exact congrArg (blockStart · _) (funext fun z => congrArg s (hux z))
  have hlast : o + 3 ≤ N := by
    have h1 := add_le_sum s₁ (right i)
    rw [blockStart_right, ← ho, show ∑ z, s₁ z = N from
      ((toPerm (ofWord u)).sum_comp Finset.univ s fun _ _ => Finset.mem_univ _).trans hN] at h1
    rcases hab with ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e <;> subst e' <;>
      simp only [hs₁, Function.comp_apply] at h1 <;> omega
  rw [lettersValue_append, lettersValue_append]
  show HasTopForm β s (U * lettersValue N ((blockGrid s₁ (i, true)).eraseIdx d) * V) _ _ _ _
  set o₀ : Fin N := ⟨o, by omega⟩
  have two : ∀ z, s z = 2 → ∀ z', s z' = 1 → ∀ j : Fin (n + 1 - 1),
      HasTopForm β s (U * lettersValue N ((blockGrid s₁ (i, true)).eraseIdx d) * V)
        (toPerm U y₀) z z' j →
      HasTopForm β s (U * lettersValue N ((blockGrid s₁ (i, true)).eraseIdx d) * V)
        (toPerm U y₀) z z' ⟨0, i.pos⟩ :=
    fun z hz z' hz' j h => h.to_zero hs hN hfix hz hz' _ j rfl
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hy : (y₀ : ℕ) = o + 2 := by rw [hy₀, blockStart_right, ← ho, hs₁, Function.comp_apply, ha]
    have hgrid : blockGrid s₁ (i, true) = [(o + 1, true), (o, true)] := by
      simp [blockGrid, show s₁ (left i) = _ from ‹s (toPerm (ofWord u) (left i)) = _›,
        show s₁ (right i) = _ from ‹s (toPerm (ofWord u) (right i)) = _›, ← ho, gridLetters,
        rowLetters, List.range_succ]
    have hGv : G = natGen N (o + 1) * natGen N o := by
      simp [hG, hgrid, lettersValue, letterElement]
    interval_cases d
    · refine two _ ha _ hb i ⟨x ++ (v ++ u), ofWord u, U, hw₂, rfl, rfl, ?_, fun y hy' => ?_⟩
      · rw [← hs₁, hW₂, ← ho, hGv, show lettersValue N ((blockGrid s₁ (i, true)).eraseIdx 0) =
          natGen N o by simp [hgrid, lettersValue, letterElement]]
        group
      · exact congrArg _ (Fin.ext (hy'.trans hy.symm))
    · refine two _ ha _ hb i.rev (.of_mirror hs hN ha hb hw₁ ?_ ?_ (γ := U * G) ?_ fun y hy' => ?_)
      · rw [hux, Equiv.swap_apply_left]
      · rw [hux, Equiv.swap_apply_right]
      · rw [← hs₂, hW₁, ho₂, hGv, show lettersValue N ((blockGrid s₁ (i, true)).eraseIdx 1) =
          natGen N (o + 1) by simp [hgrid, lettersValue, letterElement]]
        group
      · rw [← hs₂, ho₂] at hy'
        rw [map_mul, Equiv.Perm.mul_apply]
        refine congrArg _ (Fin.ext (Eq.trans ?_ hy.symm))
        simp (disch := omega) [hGv, Equiv.Perm.mul_apply, toPerm_natGen_apply, hy']
  · have hy : (y₀ : ℕ) = o := hy₀
    have hgrid : blockGrid s₁ (i, true) = [(o, true), (o + 1, true)] := by
      simp [blockGrid, show s₁ (left i) = _ from ‹s (toPerm (ofWord u) (left i)) = _›,
        show s₁ (right i) = _ from ‹s (toPerm (ofWord u) (right i)) = _›, ← ho, gridLetters,
        rowLetters, List.range_succ]
    have hGv : G = natGen N o * natGen N (o + 1) := by
      simp [hG, hgrid, lettersValue, letterElement]
    interval_cases d
    · refine two _ ha _ hb i.rev (.of_mirror hs hN ha hb hw₂ rfl rfl (γ := U) ?_ fun y hy' => ?_)
      · rw [← hs₁, hW₂, ← ho, hGv, show lettersValue N ((blockGrid s₁ (i, true)).eraseIdx 0) =
          natGen N (o + 1) by simp [hgrid, lettersValue, letterElement]]
        group
      · exact congrArg _ (Fin.ext (hy'.trans hy.symm))
    · refine two _ ha _ hb i ⟨v ++ (u ++ x), ofWord (u ++ x : BraidWord (n + 1)), U * G, hw₁,
        ?_, ?_, ?_, fun y hy' => ?_⟩
      · rw [hux, Equiv.swap_apply_left]
      · rw [hux, Equiv.swap_apply_right]
      · rw [← hs₂, hW₁, ho₂, hGv, show lettersValue N ((blockGrid s₁ (i, true)).eraseIdx 1) =
          natGen N o by simp [hgrid, lettersValue, letterElement]]
        group
      · rw [← hs₂, ho₂] at hy'
        rw [map_mul, Equiv.Perm.mul_apply]
        refine congrArg _ (Fin.ext (Eq.trans ?_ hy.symm))
        simp (disch := omega) [hGv, Equiv.Perm.mul_apply, toPerm_natGen_apply, hy']

/-- With the double block on the left of the crossing and the strands of the cable counted, the
cable without one letter of its grid is conjugate to a letter between the positions `1` and `2`
times a cable, and the conjugator takes the position `2` to the single block of the crossing. -/
theorem exists_topForm_of_right {n N : ℕ} (u v : BraidWord (n + 1)) (e : Fin (n + 1 - 1))
    (s : Fin (n + 1) → ℕ) (hs : ∀ x, s x = 1 ∨ s x = 2) (hN : ∑ x, s x = N)
    (hfix : s ∘ toPerm (ofWord (u ++ (e, true) :: v : BraidWord (n + 1))) = s)
    (hl : s (toPerm (ofWord u) (left e)) = 2) (hr : s (toPerm (ofWord u) (right e)) = 1) {d : ℕ}
    (hd : d = 0 ∨ d = 1) (P : Fin N)
    (hP : (P : ℕ) = blockStart s (toPerm (ofWord u) (right e))) :
    HasTopForm (ofWord (u ++ (e, true) :: v : BraidWord (n + 1))) s
      (ofWord (toWord N (blockLetters u s ++
        ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
          blockLetters v (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e))))))
      P (toPerm (ofWord u) (left e)) (toPerm (ofWord u) (right e)) ⟨0, e.pos⟩ := by
  have hsum : ∀ c : BraidGroup (n + 1), ∑ x, (s ∘ toPerm c) x = N := fun c =>
    ((toPerm c).sum_comp Finset.univ s fun _ _ => Finset.mem_univ _).trans hN
  have hperm : toPerm (ofWord (u ++ [(e, true)] : BraidWord (n + 1))) =
      toPerm (ofWord u) * Equiv.swap (left e) (right e) := by
    rw [ofWord_append, map_mul, toPerm_ofWord_cons, ofWord_nil, map_one, mul_one]
  rw [← Function.comp_assoc, Function.comp_assoc s, ← Equiv.Perm.coe_mul, ← hperm,
    ofWord_toWord fun b hb => ?_, ← List.append_assoc]
  · obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin N,
        (y₀ : ℕ) = blockStart (s ∘ toPerm (ofWord u)) (right e) := by
      refine ⟨⟨blockStart (s ∘ toPerm (ofWord u)) (right e), ?_⟩, rfl⟩
      have h1 := add_le_sum (s ∘ toPerm (ofWord u)) (right e)
      rw [hsum, Function.comp_apply, hr] at h1
      omega
    have h := exists_topForm u v e s hs hN hfix (Or.inl ⟨rfl, rfl⟩) hl hr (d := d)
      (by omega) y₀ hy₀
    rwa [show toPerm (cableValue N u s) y₀ = P from Fin.ext <| by
      rw [toPerm_cableValue_apply u s hN (right e) (k := 0) (by omega) y₀ (by simp [hy₀]), hP,
        add_zero]] at h
  · simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb
    · exact (add_two_le_of_mem_blockLetters hb).trans hN.le
    · exact (add_two_le_of_mem_blockGrid (List.mem_of_mem_eraseIdx hb)).trans
        (hsum _).le
    · exact (add_two_le_of_mem_blockLetters hb).trans (hsum _).le

end Canon.BraidWord
