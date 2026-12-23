import Canon.Other.Proofs.Lemmas.Braid.BlockCable.TopForm
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Conjugation
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosureFraming
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BraidForm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BraidedSlide

/-!
# The normal form of a band slide on closed braids

A closed braid with a crossing of the component `i` over `j` and its cable, doubled on `j`, without
one letter of that crossing become by conjugations a closed braid with `j` through the first and
`i` through the second position and its cable followed by a negative letter between the second and
the third place. So a band slide is, up to directions, the passage between these two closed braids,
the framing of the joined component one more than its self-writhe.

## Main results

* `Canon.BraidGroup.IsLabelledClosure.exists_bandSlideForm`
* `Canon.SpatialFramedLink.IsBandSlide.exists_closedBraids`
-/

noncomputable section

namespace Canon.BraidGroup

open BraidWord CableFormula

/-- **The normal form of a band slide.** A closed braid with a crossing of `i` over `j` and its
cable without one letter of the crossing become, by conjugations, a closed braid with `j` in the
first and `i` in the second position and its cable with a negative letter at the end between the
places `1` and `2`, the component of the single strand of the crossing through the place `1`. -/
theorem IsLabelledClosure.exists_bandSlideForm {n N : ℕ} {M C : SpatialFramedLink}
    {i j : Fin M.numComponents} (hij : i ≠ j) {u v : BraidWord (n + 1)} {e : Fin (n + 1 - 1)}
    {f : Fin (n + 1) → Fin M.numComponents} {g : Fin (N + 1) → Fin C.numComponents}
    {s : Fin (n + 1) → ℕ} {d : ℕ}
    (hM : IsLabelledClosure (ofWord (u ++ (e, true) :: v : BraidWord (n + 1))) M f)
    (hl : f (toPerm (ofWord u) (left e)) = j) (hr : f (toPerm (ofWord u) (right e)) = i)
    (hs : ∀ p, s p = if f p = j then 2 else 1) (hN : ∑ p, s p = N + 1) (hd : d = 0 ∨ d = 1)
    (hC : IsLabelledClosure (ofWord (toWord (N + 1) (blockLetters u s ++
      ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
        blockLetters v (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) C g)
    (P : Fin (N + 1)) (hP : (P : ℕ) = blockStart s (toPerm (ofWord u) (right e))) :
    ∃ (w : BraidWord (n + 1)) (h : Fin (n + 1) → Fin M.numComponents) (one : Fin (N + 1 - 1))
      (k : Fin (N + 1) → Fin C.numComponents),
      IsLabelledClosure (ofWord w) M h ∧ h (left (⟨0, e.pos⟩ : Fin (n + 1 - 1))) = j ∧
        h (right (⟨0, e.pos⟩ : Fin (n + 1 - 1))) = i ∧ (one : ℕ) = 1 ∧
        ∑ p, (if h p = j then 2 else 1) = N + 1 ∧
        IsLabelledClosure (ofWord
          (toWord (N + 1) (blockLetters w fun p => if h p = j then 2 else 1) ++ [(one, false)] :
            BraidWord (N + 1))) C k ∧
        k (left one) = g P := by
  set β := ofWord (u ++ (e, true) :: v : BraidWord (n + 1))
  have hfix : s ∘ toPerm β = s := funext fun p => by
    rw [Function.comp_apply, hs, hs,
      (hM.apply_eq_iff _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left]
  obtain ⟨w, c, γ, hw, hcl, hcr, hX, hγ⟩ := exists_topForm_of_right u v e s
    (fun p => by rw [hs]; split_ifs <;> simp) hN hfix (by rw [hs, if_pos hl])
    (by rw [hs, hr, if_neg hij]) hd P hP
  have ht : s ∘ toPerm c = fun p => if f (toPerm c p) = j then 2 else 1 := funext fun p => hs _
  have h0 : blockStart (s ∘ toPerm c) (left (⟨0, e.pos⟩ : Fin (n + 1 - 1))) = 0 :=
    Finset.sum_eq_zero fun q hq => absurd (Finset.mem_Iio.1 hq) (by simp [left])
  rw [h0] at hγ
  rw [h0, ht] at hX
  set t := fun p => if f (toPerm c p) = j then 2 else 1 with htdef
  have hsum : ∑ p, t p = N + 1 := (Finset.sum_congr rfl fun p _ => congrFun ht.symm p).trans
    (((toPerm c).sum_comp Finset.univ s fun _ _ => Finset.mem_univ _).trans hN)
  have hone : 1 < N + 1 - 1 := by
    have h2 := add_le_sum t (right (⟨0, e.pos⟩ : Fin (n + 1 - 1)))
    have hl2 : t (left (⟨0, e.pos⟩ : Fin (n + 1 - 1))) = 2 := by simp [t, hcl, hl]
    have hr1 : t (right (⟨0, e.pos⟩ : Fin (n + 1 - 1))) = 1 := by simp [t, hcr, hr, hij]
    rw [ht] at h0
    rw [blockStart_right, h0, hl2, hr1, hsum] at h2
    omega
  refine ⟨w, f ∘ toPerm c, ⟨1, hone⟩, g ∘ toPerm γ ∘ toPerm (natGen (N + 1) 1)⁻¹,
    by simpa [hw] using hM.conj c, by simp [hcl, hl], by simp [hcr, hr], rfl, hsum, ?_, ?_⟩
  · have h := hC.conj (γ * (natGen (N + 1) 1)⁻¹)
    rw [map_mul, Equiv.Perm.coe_mul] at h
    convert h using 1
    simp only [Function.comp_apply]
    rw [← htdef, hX, ofWord_append, ofWord_cons, ofWord_nil,
      ofWord_toWord fun b hb => (add_two_le_of_mem_blockLetters hb).trans hsum.le,
      natGen_of_lt hone]
    simp [cableValue]
    group
  · have h2 : toPerm (natGen (N + 1) 1)⁻¹ (left (⟨1, hone⟩ : Fin (N + 1 - 1))) =
        right ⟨1, hone⟩ := by
      rw [natGen_of_lt hone, map_inv, toPerm_σ, Equiv.swap_inv, Equiv.swap_apply_left]
    simp only [Function.comp_apply, h2]
    exact congrArg g (hγ _ (by simp [right]))

end Canon.BraidGroup

namespace Canon.SpatialFramedLink

open BraidGroup BraidWord CableFormula FiniteType.LMO

/-- **A band slide on closed braids.** Up to directions, the link slid is the closure of a word
whose first position lies on the component slid over and the second on the one slid, and the
result of the slide is that of its cable, doubled on the first component, followed by a negative
letter between the places `1` and `2`; both are framed by self-writhes, except one more on the
component through the place `1`. -/
theorem IsBandSlide.exists_closedBraids {A B : SpatialFramedLink} (h : A.IsBandSlide B) :
    ∃ (m N : ℕ) (w : BraidWord (m + 2)) (t : Fin (m + 2) → ℕ) (one : Fin (N - 1))
      (W : BraidWord N) (A' C : SpatialFramedLink) (f : Fin (m + 2) → Fin A'.numComponents)
      (g : Fin N → Fin C.numComponents)
      (φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ k, IsFraming (C.curve k) (φ k)),
      A.IsIsotopicUnoriented A' ∧ IsLabelledClosure (ofWord w) A' f ∧
      ¬(toPerm (ofWord w)).SameCycle 0 1 ∧
      (∀ q, t q = if (toPerm (ofWord w)).SameCycle 0 q then 2 else 1) ∧ ∑ q, t q = N ∧
      (one : ℕ) = 1 ∧ W = toWord N (blockLetters w t) ++ [(one, false)] ∧
      IsLabelledClosure (ofWord W) C g ∧
      (∀ p, A'.framingNumber (f p) = closedBraidSelfWrithe w (closedBraidCircle w p)) ∧
      (∀ y, (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (g y) =
        closedBraidSelfWrithe W (closedBraidCircle W y) +
          if closedBraidCircle W (left one) = closedBraidCircle W y then 1 else 0) ∧
      (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).IsIsotopicUnoriented B := by
  obtain ⟨M, i, j, p, ρ, hAM, hb, hg, hbb, ⟨hM⟩, hB⟩ := h.exists_braided_site
  obtain ⟨n, u, v, e, f, s, N, d, C, g, φ, hφ, hf, hl, hr, hs, hN, hd, hC, hfr, hiso⟩ :=
    hM.exists_word_of_isSlideAt hb hg hbb hB
  have hlt : blockStart s (toPerm (ofWord u) (right e)) < N + 1 := by
    have h1 := add_le_sum s (toPerm (ofWord u) (right e))
    rw [hN, hs (toPerm (ofWord u) (right e)), hr, if_neg hM.ne] at h1
    omega
  obtain ⟨w, f', one, g', hw, h0, h1, hone, hsum, hC', hP⟩ :=
    hf.exists_bandSlideForm hM.ne hl hr hs hN hd hC
      (Fin.ofNat (N + 1) (blockStart s (toPerm (ofWord u) (right e)))) (Nat.mod_eq_of_lt hlt)
  obtain _ | m := n
  · exact e.elim0
  have hcyc : ∀ q, f' q = j ↔ (toPerm (ofWord w)).SameCycle 0 q := fun q => by
    rw [← hw.apply_eq_iff, eq_comm, ← h0]
    rfl
  have ht : (fun q => if f' q = j then (2 : ℕ) else 1) =
      fun q => if (toPerm (ofWord w)).SameCycle 0 q then 2 else 1 :=
    funext fun q => if_congr (hcyc q) rfl rfl
  refine ⟨m, N + 1, w, fun q => if f' q = j then 2 else 1, one, _, M, C, f', g', φ, hφ, hAM, hw,
    fun hc => hM.ne ((h1.symm.trans ((hw.apply_eq_iff _ _).2 hc.symm)).trans h0),
    fun q => congrFun ht q, hsum, hone, rfl, hC', hw.framingNumber_eq_closedBraidSelfWrithe,
    fun y => ?_, hiso⟩
  rw [hfr, ← hP, hC'.framingNumber_eq_closedBraidSelfWrithe y]
  refine congrArg _ (if_congr ?_ rfl rfl)
  rw [closedBraidCircle_eq_iff, hC'.apply_eq_iff]

end Canon.SpatialFramedLink
