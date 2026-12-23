import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.ClosureCycle
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotWords
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Insertion

/-!
# Words of knots are colour-connected

A lift of a closed braid word under a change of colours is fixed by the colours of the strands
above the nested minima, and these are constant on the cycles of the permutation. So the closure
of a braid with one cycle, and with it every word of a knot, takes one colour only.

## Main result

* `Canon.Knot.HasWord.colourConnected`
-/

namespace Canon

namespace SlicedTangle

open BraidWord (closureLetterSlice)

variable {κ : Type} {f : κ → Unit} {q : List (Slice κ (NoCoupon κ))}
  {L T : List (TangleEnd κ)}

/-- A lift of nested minima ends in a line and its dual, which has every colour of the lift. -/
theorem exists_of_recolour_cupsWord : ∀ {s : List (TangleEnd Unit)}
    {q : List (Slice κ (NoCoupon κ))} {L : List (TangleEnd κ)}, IsPath [] q L →
    recolour f q = cupsWord s →
    ∃ c, L = c ++ dualEnds c ∧ c.map (Prod.map f _root_.id) = s ∧
      ∀ x ∈ q, ∀ b ∈ x.tgt, ∃ b' ∈ L, b'.1 = b.1
  | [], q, L, hq, e => by
    obtain rfl := List.map_eq_nil_iff.1 e
    obtain rfl : [] = L := hq
    exact ⟨[], rfl, rfl, by simp⟩
  | a :: s, q, L, hq, e => by
    obtain ⟨x, q, rfl, hx, eq₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨l, a', r, rfl, hl, ha, hr⟩ := exists_of_colourStrands_eq_cup hx
    obtain rfl := List.map_eq_nil_iff.1 hl
    obtain rfl := List.map_eq_nil_iff.1 hr
    obtain ⟨-, hq⟩ := hq
    obtain ⟨q', t, hq', e', rfl, rfl⟩ := exists_lift_whisker (isPath_cupsWord s) [a] [a.flip] hq eq₁
      (l₁ := [a']) (s₁ := []) (r₁ := [a'.flip]) rfl (by simp [ha]) rfl
      (by simp [map_flip, ha])
    obtain ⟨c, rfl, hc, hcol⟩ := exists_of_recolour_cupsWord hq' e'
    refine ⟨a' :: c, by simp, by simp [ha, hc], fun x hx b hb => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [Slice.tgt, Generator.tgt] at hb
      rcases hb with rfl | rfl
      · exact ⟨b, by simp, rfl⟩
      · exact ⟨a', by simp, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      simp [Slice.whisker, Slice.tgt] at hb
      rcases hb with rfl | hb | hb | hb | rfl
      · exact ⟨b, by simp, rfl⟩
      iterate 3
        obtain ⟨b', hb', e⟩ := hcol y hy b (by simp [Slice.tgt, hb])
        exact ⟨b', by simp at hb' ⊢; tauto, e⟩
      exact ⟨a'.flip, by simp, rfl⟩

/-- A lift of nested maxima starts from a line and its dual and has their colours only. -/
theorem exists_of_recolour_capsWord : ∀ {s : List (TangleEnd Unit)}
    {q : List (Slice κ (NoCoupon κ))} {L : List (TangleEnd κ)}, IsPath L q [] →
    recolour f q = capsWord s → L.map (Prod.map f _root_.id) = s ++ dualEnds s →
    ∃ c, L = c ++ dualEnds c ∧ c.map (Prod.map f _root_.id) = s ∧
      ∀ x ∈ q, ∀ b ∈ x.tgt, ∃ b' ∈ L, b'.1 = b.1
  | [], q, L, hq, e, hL => by
    obtain rfl := List.map_eq_nil_iff.1 e
    obtain rfl : L = [] := hq
    exact ⟨[], rfl, rfl, by simp⟩
  | a :: s, q, L, hq, e, hL => by
    rw [dualEnds_cons, List.cons_append] at hL
    obtain ⟨a₀, L, rfl, ha₀, hL⟩ := List.map_eq_cons_iff.1 hL
    rw [← List.append_assoc] at hL
    obtain ⟨mid, ae, rfl, hmid, hae⟩ := List.map_eq_append_iff.1 hL
    obtain ⟨a₁, rfl, ha₁⟩ := List.map_eq_singleton_iff.1 hae
    obtain ⟨q, qc, rfl, eq₁, ec⟩ := List.map_eq_append_iff.1 e
    obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.1 ec
    obtain ⟨T, hq₁, hx'⟩ := isPath_append_iff.1 hq
    obtain ⟨q', t, hq', e', rfl, rfl⟩ := exists_lift_whisker (isPath_capsWord s) [a] [a.flip] hq₁
      eq₁ (l₁ := [a₀]) (s₁ := mid) (r₁ := [a₁]) rfl (by simp [ha₀]) hmid (by simp [ha₁])
    obtain ⟨l, b, r, rfl, hl, -, hr⟩ := exists_of_colourStrands_eq_cap hx
    obtain rfl := List.map_eq_nil_iff.1 hl
    obtain rfl := List.map_eq_nil_iff.1 hr
    obtain ⟨hsrc, -⟩ := hx'
    simp [Slice.src, Generator.src] at hsrc
    have ht : t = [] := by
      cases t with
      | nil => rfl
      | cons => simp at hsrc
    subst ht
    simp at hsrc
    obtain ⟨rfl, rfl⟩ := hsrc
    obtain ⟨c, rfl, hc, hcol⟩ := exists_of_recolour_capsWord hq' e' hmid
    refine ⟨b :: c, by simp, by simp [ha₀, hc], fun x hx b₀ hb => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      simp [Slice.whisker, Slice.tgt] at hb
      rcases hb with rfl | hb | hb | hb | rfl
      · exact ⟨b₀, by simp, rfl⟩
      iterate 3
        obtain ⟨b', hb', e⟩ := hcol y hy b₀ (by simp [Slice.tgt, hb])
        exact ⟨b', by simp at hb' ⊢; tauto, e⟩
      exact ⟨b.flip, by simp, rfl⟩
    · rw [List.mem_singleton.1 hx] at hb
      simp [Slice.tgt, Generator.tgt] at hb

/-- A lift of the letters permutes the colours of the downward strands. -/
theorem exists_of_recolour_letters {n : ℕ} : ∀ {l : List (Fin (n - 1) × Bool)}
    {q : List (Slice κ (NoCoupon κ))} {c d T : List (TangleEnd κ)}, IsPath (c ++ d) q T →
    c.length = n → recolour f q = l.map (closureLetterSlice n) →
    T = braidEnds c (l.reverse : BraidWord n) ++ d ∧
      ∀ x ∈ q, ∀ b ∈ x.tgt, ∃ b' ∈ c ++ d, b'.1 = b.1
  | [], q, c, d, T, hq, hc, e => by
    obtain rfl := List.map_eq_nil_iff.1 e
    exact ⟨hq.symm, by simp⟩
  | g :: l, q, c, d, T, hq, hc, e => by
    obtain ⟨x, q, rfl, hx, eq₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨l', a, b, r', rfl, hl', -, -, -⟩ := exists_of_colourStrands_eq_crossing hx
    obtain ⟨hsrc, hq⟩ := hq
    have hlen : l'.length = g.1 := by
      simpa using congrArg List.length hl'
    have hg : (g.1 : ℕ) + 1 < n := by omega
    simp only [Slice.src, Generator.src] at hsrc
    rw [show l' ++ ([a, b] ++ r') = (l' ++ [a, b]) ++ r' by simp] at hsrc
    obtain ⟨z, hc', hd⟩ : ∃ z, c = (l' ++ [a, b]) ++ z ∧ r' = z ++ d := by
      rcases List.append_eq_append_iff.1 hsrc with ⟨z, h₁, h₂⟩ | ⟨z, h₁, h₂⟩
      · exact ⟨z, h₁, h₂⟩
      · have := congrArg List.length h₁
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        obtain rfl : z = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨[], by simpa using h₁.symm, by simpa using h₂.symm⟩
    subst hc' hd
    have hswap : swapAt (l' ++ [a, b] ++ z) g.1 = l' ++ [b, a] ++ z := by
      rw [← hlen]
      simpa [swapAt] using swapAt_append_left l' (a :: b :: z) 0
    obtain ⟨hT, hcol⟩ := exists_of_recolour_letters (c := l' ++ [b, a] ++ z) (d := d)
      (by simpa [Slice.tgt, Generator.tgt] using hq) (by simpa using hc) eq₁
    refine ⟨?_, fun x hx e he => ?_⟩
    · simp only [hT, List.reverse_cons, braidEnds_append, braidEnds, hswap]
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨e, by simp [Slice.tgt, Generator.tgt] at he ⊢; tauto, rfl⟩
      · obtain ⟨e', he', h⟩ := hcol x hx e he
        exact ⟨e', by simp at he' ⊢; tauto, h⟩

/-- The closure of a braid word whose permutation has one cycle takes one colour only. -/
theorem colourConnected_closureSlices {n : ℕ} {w : BraidWord n}
    (h : ∀ i j, (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle i j) :
    ColourConnected w.closureSlices := by
  intro κ f q hq e
  obtain ⟨q₁, q', rfl, e₁, e'⟩ := List.map_eq_append_iff.1 e
  obtain ⟨q₂, q₃, rfl, e₂, e₃⟩ := List.map_eq_append_iff.1 e'
  obtain ⟨L, h₁, h'⟩ := isPath_append_iff.1 hq
  obtain ⟨T, h₂, h₃⟩ := isPath_append_iff.1 h'
  obtain ⟨c, rfl, hc, hcol₁⟩ := exists_of_recolour_cupsWord h₁ e₁
  have hlen : c.length = n := by simpa using congrArg List.length hc
  obtain ⟨rfl, hcol₂⟩ := exists_of_recolour_letters h₂ hlen e₂
  simp only [List.reverse_reverse] at h₃
  have hbe := isPath_braidSlices (Coupon := NoCoupon κ) c w
  obtain ⟨c', hc', hmap, hcol₃⟩ := exists_of_recolour_capsWord (s := List.replicate n ((), false))
    h₃ e₃ (by
      have hT := (IsPath.colourStrands (Coupon := NoCoupon Unit) f h₂).tgt_unique
        (t' := List.replicate n ((), false) ++ List.replicate n ((), true))
      rw [BraidWord.dualEnds_replicate]
      simp only [List.reverse_reverse] at hT
      refine hT ?_
      rw [List.map_append, hc, show (dualEnds c).map (Prod.map f _root_.id) =
        List.replicate n (((), true) : TangleEnd Unit) by
          rw [← BraidWord.dualEnds_replicate, ← hc]
          simp [dualEnds, List.map_reverse, Function.comp_def, map_flip]]
      exact e₂ ▸ BraidWord.isPath_closureLetterSlices _)
  obtain ⟨hbraid, hdual⟩ := List.append_inj hc' (by
    simpa [hlen] using (congrArg List.length hmap).symm)
  have hfix : braidEnds c w = c := by
    rw [hbraid]
    simpa using congrArg dualEnds hdual.symm
  have hinv : ∀ p : Fin n,
      c[(BraidGroup.toPerm (BraidGroup.ofWord w) p : ℕ)]? = c[(p : ℕ)]? := fun p => by
    have := getElem?_braidEnds c hlen w p
    rwa [hfix] at this
  have hpow : ∀ (k : ℕ) (p : Fin n),
      c[((BraidGroup.toPerm (BraidGroup.ofWord w) ^ k) p : ℕ)]? = c[(p : ℕ)]? := fun k p => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hinv, ih]
  have hmem : ∀ a ∈ c ++ dualEnds c, ∃ a' ∈ c, a'.1 = a.1 := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact ⟨a, ha, rfl⟩
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
      exact ⟨a', ha', rfl⟩
  have hone : ∀ a ∈ c ++ dualEnds c, ∀ b ∈ c ++ dualEnds c, a.1 = b.1 := fun a ha b hb => by
    obtain ⟨a', ha', ea⟩ := hmem a ha
    obtain ⟨b', hb', eb⟩ := hmem b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb'
    obtain ⟨k, hk⟩ := (h ⟨i, hlen ▸ hi⟩ ⟨j, hlen ▸ hj⟩).exists_nat_pow_eq
    have := hpow k ⟨i, hlen ▸ hi⟩
    rw [hk, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi] at this
    rw [← ea, ← eb, Option.some.inj this]
  have hall : ∀ x ∈ q₁ ++ (q₂ ++ q₃), ∀ a ∈ x.tgt, ∃ a' ∈ c ++ dualEnds c, a'.1 = a.1 := by
    intro x hx a ha
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact hcol₁ x hx a ha
    · exact hcol₂ x hx a ha
    · obtain ⟨a', ha', e⟩ := hcol₃ x hx a ha
      rw [hfix] at ha'
      exact ⟨a', ha', e⟩
  intro x hx a ha y hy b hb _
  obtain ⟨a', ha', ea⟩ := hall x hx a ha
  obtain ⟨b', hb', eb⟩ := hall y hy b hb
  rw [← ea, ← eb]
  exact hone a' ha' b' hb'

end SlicedTangle

/-- A word of a knot takes one colour only. -/
theorem Knot.HasWord.colourConnected {K : Knot} {v : CodeValue.Word} (h : K.HasWord v) :
    SlicedTangle.ColourConnected v := by
  obtain ⟨n, β, hK⟩ := K.1.exists_closure
  obtain ⟨-, hcyc⟩ := hK.sameCycle
  obtain ⟨w, rfl, hw⟩ := hK
  exact (SlicedTangle.colourConnected_closureSlices hcyc).of_plainIsotopic
    ((Knot.hasWord_of_closure hw).plainIsotopic h K.1.isIsotopic_refl)

end Canon
