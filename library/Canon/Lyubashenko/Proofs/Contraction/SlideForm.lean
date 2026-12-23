import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BandSlideForm

/-!
# A band slide with the strand slid on the outside

A band slide is, up to directions and conjugation, the passage from a closed braid to its cable
with one letter below.  Here the position of the component slid is the first one, that of the
component slid over the second, both counted as in the diagram of the closed braid.

## Main results

* `Lyubashenko.Contraction.exists_outerForm`
-/

open Canon Canon.BraidGroup Canon.BraidWord Canon.CableFormula Canon.FiniteType.LMO

noncomputable section

namespace Lyubashenko.Contraction

variable {n N : ℕ}

/-- The letter and the two blocks slide one slot to the right over a third block. -/
theorem hasTopForm_unshift {β : BraidGroup n} {s : Fin n → ℕ} {X : BraidGroup N} {P : Fin N}
    {p q : Fin n} {j k : Fin (n - 1)} (hs : ∀ x, s x = 1 ∨ s x = 2) (hN : ∑ x, s x = N)
    (hfix : s ∘ toPerm β = s) (hp : s p = 2) (hq : s q = 1) (hjk : (j : ℕ) = k + 1)
    (h : HasTopForm β s X P p q k) : HasTopForm β s X P p q j := by
  obtain ⟨w, c, γ, hw, hcp, hcq, hX, hP⟩ := h
  set a : BraidWord n := [(j, true), (k, true)] with ha
  have hlj : left j = right k := Fin.ext (by simp [left, right, hjk])
  have hpa : toPerm (ofWord a) =
      Equiv.swap (left j) (right j) * Equiv.swap (left k) (right k) := by
    rw [ha, toPerm_ofWord_cons, toPerm_ofWord_cons, ofWord_nil, map_one, mul_one]
  set t' := s ∘ toPerm c with ht'
  set t := s ∘ toPerm (c * ofWord a) with ht
  have hta : t' ∘ toPerm (ofWord a) = t := by
    funext x; simp [ht', ht]
  have hal : toPerm (ofWord a) (left j) = left k := by
    rw [hpa, Equiv.Perm.mul_apply,
      show Equiv.swap (left k) (right k) (left j) = left k by rw [hlj, Equiv.swap_apply_right]]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · simp [Fin.ext_iff, left, hjk]
    · simp [Fin.ext_iff, left, right, hjk]; omega
  have har : toPerm (ofWord a) (right j) = right k := by
    rw [hpa, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (a := left k) (b := right k)
      (by simp [Fin.ext_iff, left, right, hjk]; omega) (by simp [Fin.ext_iff, right, hjk]),
      Equiv.swap_apply_right, hlj]
  have tlj : t (left j) = 2 := by simp [← hta, ht', hal, hcp, hp]
  have trj : t (right j) = 1 := by simp [← hta, ht', har, hcq, hq]
  have hback : (t ∘ Equiv.swap (left k) (right k)) ∘ Equiv.swap (left j) (right j) = t' := by
    funext x; simp [← hta, hpa]
  obtain ⟨hb, hK⟩ := cableValue_pair (N := N) t hjk tlj trj
  rw [hback] at hb hK
  set o := blockStart t (left k) with ho
  set r := t (left k) with hr
  have hoj : blockStart t (left j) = o + r := by rw [hlj, blockStart_right]
  have hsum : o + 3 + r ≤ N := by
    have h1 := add_le_sum t (right j)
    rw [blockStart_right, hoj, tlj, trj, show ∑ x, t x = N from
      ((toPerm (c * ofWord a)).sum_comp Finset.univ s (fun _ _ => Finset.mem_univ _)).trans hN]
      at h1
    omega
  set K := cableValue N a t' with hKdef
  have hg : natGen N (o + 1) * K = K * natGen N (o + r + 1) := by
    rw [hK]; exact natGen_mul_grids (hs _) hsum
  have hinv : ofWord ((a.map fun x => (x.1, !x.2)).reverse : BraidWord n) = (ofWord a)⁻¹ := by
    simp [ha, ofWord_cons, mul_inv_rev]
  have hā := cableValue_inverse (N := N) a t' fun x => hs _
  rw [hta] at hā
  refine ⟨(a.map fun x => (x.1, !x.2)).reverse ++ w ++ a, c * ofWord a, γ * K, ?_, ?_, ?_, ?_,
    fun y hy => ?_⟩
  · rw [ofWord_append, ofWord_append, hinv, hw]; group
  · rw [map_mul, Equiv.Perm.mul_apply, hal, hcp]
  · rw [map_mul, Equiv.Perm.mul_apply, har, hcq]
  · have h1 : t ∘ toPerm (ofWord ((a.map fun x => (x.1, !x.2)).reverse : BraidWord n)) = t' := by
      funext x; rw [hinv]; simp [← hta]
    have h2 : t ∘ toPerm (ofWord ((a.map fun x => (x.1, !x.2)).reverse ++ w : BraidWord n)) =
        t' := by
      rw [ofWord_append, map_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc, h1, ht',
        comp_toPerm_conj hfix hw]
    have e : (natGen N (o + r + 1))⁻¹ = K⁻¹ * (natGen N (o + 1))⁻¹ * K := by
      rw [show natGen N (o + r + 1) = K⁻¹ * (natGen N (o + 1) * K) by rw [hg]; group]
      group
    rw [← ht, hoj, cableValue_append, cableValue_append, h1, h2, hā, ← hKdef, e, hX, hb]
    group
  · rw [← ht, hoj] at hy
    rw [map_mul, Equiv.Perm.mul_apply]
    refine hP _ ?_
    rw [hb, hK]
    exact toPerm_grids_apply (hs _ : r = 1 ∨ r = 2) hsum y hy

/-- A form slides to every slot on the right of it. -/
theorem hasTopForm_of_le {β : BraidGroup n} {s : Fin n → ℕ} {X : BraidGroup N} {P : Fin N}
    {p q : Fin n} (hs : ∀ x, s x = 1 ∨ s x = 2) (hN : ∑ x, s x = N) (hfix : s ∘ toPerm β = s)
    (hp : s p = 2) (hq : s q = 1) {k : Fin (n - 1)} :
    ∀ (d : ℕ) (j : Fin (n - 1)), (j : ℕ) = k + d → HasTopForm β s X P p q k →
      HasTopForm β s X P p q j
  | 0, j, hj, h => by rwa [show j = k from Fin.ext hj]
  | d + 1, j, hj, h => hasTopForm_unshift hs hN hfix hp hq (k := ⟨k + d, by omega⟩) hj
      (hasTopForm_of_le hs hN hfix hp hq d _ rfl h)

/-- **A band slide on closed braids, the strand slid outside.**  In the order of the diagrams the
component slid is at the first place and the one slid over at the second; the result is the cable,
doubled on the second, over a negative letter between the first two places, framed one more on
the component through the first place. -/
theorem exists_outerForm {A B : SpatialFramedLink} (h : A.IsBandSlide B) :
    ∃ (m N : ℕ) (v : BraidWord (m + 2)) (s : Fin (m + 2) → ℕ) (zero : Fin (N + 3 - 1))
      (A' C : SpatialFramedLink) (f : Fin (m + 2) → Fin A'.numComponents)
      (g : Fin (N + 3) → Fin C.numComponents)
      (φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ k, IsFraming (C.curve k) (φ k)),
      A.IsIsotopicUnoriented A' ∧
      IsLabelledClosure (ofWord (v.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 2))) A'
        (f ∘ Fin.rev) ∧
      f 0 ≠ f 1 ∧ (∀ q, s q = if f q = f 1 then 2 else 1) ∧ ∑ q, s q = N + 3 ∧
      (zero : ℕ) = 0 ∧
      IsLabelledClosure (ofWord (((zero, false) :: toWord (N + 3) (blockLetters v s) :
          BraidWord (N + 3)).map (Prod.map Fin.rev _root_.id) : BraidWord (N + 3))) C
        (g ∘ Fin.rev) ∧
      (∀ k, (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber k = C.framingNumber k +
        if g 0 = k then 1 else 0) ∧
      (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).IsIsotopicUnoriented B := by
  obtain ⟨m, N, w, t, one, W, A', C, f, g, φ, hφ, hAA, hf, h01, ht, hN, hone, rfl, hg, -, hfr,
      hB⟩ := h.exists_closedBraids
  obtain ⟨N, rfl⟩ : ∃ M, N = M + 3 := by
    refine ⟨N - 3, ?_⟩
    have := one.isLt
    omega
  have ht' : ∀ q, t q = if f q = f 0 then 2 else 1 := fun q => by
    rw [ht]
    exact if_congr ((hf.apply_eq_iff 0 q).symm.trans eq_comm) rfl rfl
  have hf01 : f 1 ≠ f 0 := fun e => h01 ((hf.apply_eq_iff _ _).1 e.symm)
  have hs : ∀ x, t x = 1 ∨ t x = 2 := fun x => by rw [ht']; split_ifs <;> simp
  have hfix : t ∘ toPerm (ofWord w) = t := funext fun p => by
    rw [Function.comp_apply, ht', ht',
      (hf.apply_eq_iff _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left]
  have hone' : natGen (N + 3) 1 = σ one := by
    rw [natGen_of_lt (by omega : 1 < N + 3 - 1)]
    exact congrArg σ (Fin.ext hone.symm)
  have h0 : HasTopForm (ofWord w) t ((natGen (N + 3) 1)⁻¹ * cableValue (N + 3) w t)
      (⟨2, by omega⟩ : Fin (N + 3)) 0 1 ⟨0, by omega⟩ := by
    have hz : blockStart t (left (⟨0, by omega⟩ : Fin (m + 2 - 1))) = 0 :=
      Finset.sum_eq_zero fun q hq => absurd (Finset.mem_Iio.1 hq) (by simp [left])
    refine ⟨w, 1, 1, by simp, ?_, ?_, ?_, fun y hy => ?_⟩
    · simp [left]
    · simp [right]
    · rw [map_one, Equiv.Perm.coe_one, Function.comp_id, hz]
      group
    · rw [map_one, Equiv.Perm.coe_one, Function.comp_id, hz] at hy
      rw [map_one, Equiv.Perm.one_apply]
      exact Fin.ext (by simpa using hy)
  obtain ⟨w', c, γ, hw', hcl, hcr, hX, hγ⟩ := hasTopForm_of_le hs hN hfix (by rw [ht', if_pos rfl])
    (by rw [ht', if_neg hf01]) m ⟨m, by omega⟩ (by simp) h0
  set j : Fin (m + 2 - 1) := ⟨m, by omega⟩
  set t₁ := t ∘ toPerm c
  have hN₁ : ∑ q, t₁ q = N + 3 :=
    ((toPerm c).sum_comp Finset.univ t fun _ _ => Finset.mem_univ _).trans hN
  have hr1 : right j = Fin.last (m + 1) := Fin.ext (by simp [right, j])
  have hl1 : left j = (1 : Fin (m + 2)).rev := Fin.ext (by simp [left, j])
  have hlast : blockStart t₁ (left j) = N := by
    have e := blockStart_rev t₁ (right j)
    rw [hr1, Fin.rev_last, hN₁] at e
    have e0 : blockStart (t₁ ∘ Fin.rev) 0 = 0 :=
      Finset.sum_eq_zero fun q hq => absurd (Finset.mem_Iio.1 hq) (by simp)
    have el : t₁ (left j) = 2 := by simp [t₁, hcl, ht']
    have er : t₁ (right j) = 1 := by simp [t₁, hcr, ht', hf01]
    rw [e0, ← hr1, blockStart_right, el, er] at e
    omega
  have hA : IsLabelledClosure (ofWord w') A' (f ∘ toPerm c) := by
    rw [hw']; exact hf.conj c
  have hC := (hg.conj (natGen (N + 3) 1)).conj γ
  have hv : ((w'.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 2)).map
      (Prod.map Fin.rev _root_.id) : BraidWord (m + 2)) = w' := map_rev_map_rev w'
  set v : BraidWord (m + 2) := w'.map (Prod.map Fin.rev _root_.id)
  refine ⟨m, N, v, t₁ ∘ Fin.rev, ⟨0, by omega⟩, A', C, (f ∘ toPerm c) ∘ Fin.rev,
    (g ∘ toPerm (natGen (N + 3) 1) ∘ toPerm γ) ∘ Fin.rev, φ, hφ, hAA, ?_, ?_, ?_, ?_, rfl, ?_,
    ?_, hB⟩
  · rw [hv, Function.comp_assoc, Fin.rev_involutive.comp_self, Function.comp_id]
    exact hA
  · simp only [Function.comp_apply, Fin.rev_zero, ← hr1, ← hl1, hcl, hcr]
    exact hf01
  · intro q
    simp only [t₁, Function.comp_apply, ← hl1, hcl, ht']
  · exact (Equiv.sum_comp Fin.revPerm t₁).trans hN₁
  · rw [Function.comp_assoc (g ∘ _), Fin.rev_involutive.comp_self, Function.comp_id]
    convert hC using 1
    · have hm := cableValue_mirror (N := N + 3) v (t₁ ∘ Fin.rev)
        (fun x => hs _) ((Equiv.sum_comp Fin.revPerm t₁).trans hN₁)
      rw [Function.comp_assoc, Fin.rev_involutive.comp_self, Function.comp_id] at hm
      have hvm : (v.map mirrorLetter : BraidWord (m + 2)) = w' := hv
      rw [hvm] at hm
      rw [show (((⟨0, by omega⟩, false) :: toWord (N + 3) (blockLetters v (t₁ ∘ Fin.rev)) :
          BraidWord (N + 3)).map (Prod.map Fin.rev _root_.id) : BraidWord (N + 3)) =
        (((⟨0, by omega⟩, false) :: toWord (N + 3) (blockLetters v (t₁ ∘ Fin.rev)) :
          BraidWord (N + 3)).map mirrorLetter) from rfl, ofWord_map_mirrorLetter, ofWord_cons,
        ofWord_toWord (N := N + 3) (v := blockLetters v (t₁ ∘ Fin.rev)) fun b hb =>
          (add_two_le_of_mem_blockLetters hb).trans
            ((Equiv.sum_comp Fin.revPerm t₁).trans hN₁).le]
      rw [hlast] at hX
      have hσ : natGen (N + 3) (N + 1) * halfTwist (N + 3) =
          halfTwist (N + 3) * natGen (N + 3) 0 := by
        rw [natGen_of_lt (by omega : N + 1 < N + 3 - 1), natGen_of_lt (by omega : 0 < N + 3 - 1),
          halfTwist_mul_σ]
        congr 2
      rw [ofWord_append, ofWord_cons, ofWord_nil, ← hone', ofWord_toWord (N := N + 3) fun b hb =>
        (add_two_le_of_mem_blockLetters hb).trans hN.le]
      simp only [cond_false, ← natGen_of_lt (by omega : 0 < N + 3 - 1)]
      change _ = γ⁻¹ * ((natGen (N + 3) 1)⁻¹ *
        (cableValue (N + 3) w t * ((natGen (N + 3) 1)⁻¹ * 1)) * natGen (N + 3) 1) * γ
      have hX' : (natGen (N + 3) 1)⁻¹ * (cableValue (N + 3) w t * ((natGen (N + 3) 1)⁻¹ * 1)) *
          natGen (N + 3) 1 = (natGen (N + 3) 1)⁻¹ * cableValue (N + 3) w t := by group
      have hσ' : (natGen (N + 3) (N + 1))⁻¹ =
          halfTwist (N + 3) * (natGen (N + 3) 0)⁻¹ * (halfTwist (N + 3))⁻¹ := by
        rw [show natGen (N + 3) (N + 1) =
          halfTwist (N + 3) * natGen (N + 3) 0 * (halfTwist (N + 3))⁻¹ by rw [← hσ]; group]
        group
      rw [hX', hX, hm, hσ']
      simp only [cableValue]
      group
    · rfl
  · intro k
    obtain ⟨y, rfl⟩ := hg.surjective k
    rw [hfr, hg.framingNumber_eq_closedBraidSelfWrithe y]
    refine congrArg _ (if_congr ?_ rfl rfl)
    rw [Function.comp_apply, Fin.rev_zero, Function.comp_apply, Function.comp_apply,
      hγ _ (by simp [hlast]), closedBraidCircle_eq_iff, ← hg.apply_eq_iff]
    rw [show toPerm (natGen (N + 3) 1) ⟨2, by omega⟩ = left one from Fin.ext (by
      rw [toPerm_natGen_apply (by omega)]; simp [left, hone])]

end Lyubashenko.Contraction
