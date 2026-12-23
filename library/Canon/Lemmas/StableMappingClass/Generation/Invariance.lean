/-
The handles of a diagram do not depend on the choices up to moves, and survive slides.
-/
import Canon.Lemmas.StableMappingClass.Generation.Local

/-!
# The handles of a diagram up to moves

All reductions of a non-degenerate diagram give related lists of handles: two first cuts are
joined through cuts that share a chord, and for these the comparison lives on four chords.
A slide of a letter over its neighbour keeps the handles up to moves, as the comparison lives on
two or four chords.

## Main results

* `StableMappingClass.Generation.related_of_reduces`
* `StableMappingClass.Generation.related_of_meet`
-/

open FreeGroup

namespace StableMappingClass.Generation

variable {ι G : Type*}

/-- The chords of a cut. -/
def Cut.chords (e : Cut ι) : List ι := [e.x.1, e.y.1]

/-- The two chords of a cut are different and occur in the word. -/
theorem Cut.chords_spec {e : Cut ι} (h : Quadratic e.word) :
    e.chords.Nodup ∧ ∀ i ∈ e.chords, ∃ z ∈ e.word, z.1 = i := by
  have hnd := (e.word_perm.nodup_iff).1 h.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [Cut.chords, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_iff,
      List.nodup_nil, and_true]
    intro he
    rcases fst_eq_fst_iff.1 he with h' | h'
    · exact hnd.1.1 h'
    · exact hnd.1.2.2.1 h'
  · simp only [Cut.chords, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    exacts [⟨e.x, e.word_perm.mem_iff.2 (by simp), rfl⟩,
      ⟨e.y, e.word_perm.mem_iff.2 (by simp), rfl⟩]

/-- The four chords of two cuts one after the other. -/
theorem Cut.chords_two_spec {e r : Cut ι} (h : Quadratic e.word) (hr : r.word = e.rest) :
    (e.chords ++ r.chords).Nodup ∧ ∀ i ∈ e.chords ++ r.chords, ∃ z ∈ e.word, z.1 = i := by
  obtain ⟨h₁, h₂⟩ := e.chords_spec h
  obtain ⟨h₃, h₄⟩ := r.chords_spec (hr ▸ h.rest)
  refine ⟨List.nodup_append.2 ⟨h₁, h₃, fun a ha b hb hab => ?_⟩, fun i hi => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h₄ b hb
    have := h.fst_ne_of_mem_rest (hr ▸ hz)
    subst hab
    simp [Cut.chords, this] at ha
  · rcases List.mem_append.1 hi with hi | hi
    · exact h₂ i hi
    · obtain ⟨z, hz, rfl⟩ := h₄ i hi
      exact ⟨z, e.word_perm.mem_iff.2 (by simp [hr ▸ hz]), rfl⟩

/-- All reductions of a word give related handles. -/
def WellDefined [Group G] (f : ι → G) (W : List (ι × Bool)) : Prop :=
  ∀ H H', Reduces f W H → Reduces f W H' → Related H H'

section

variable [Group G] {f : ι → G} {W : List (ι × Bool)}

/-- Two sequences of cuts on the same chords give related reductions of the word, once that is
known of shorter words. -/
theorem related_of_chains (hW : Nondegenerate W)
    (hlt : ∀ V : List (ι × Bool), V.length < W.length → Nondegenerate V → WellDefined f V)
    {j : ℕ} (hj : j = 1 ∨ j = 2) {e e' : Cut ι} {es es' : List (Cut ι)}
    (hlen : (e :: es).length = j) (hlen' : (e' :: es').length = j)
    (hes : IsCutChain W (e :: es)) (hes' : IsCutChain W (e' :: es')) {L : List ι} (hL : L.Nodup)
    (hLn : L.length = 2 * j) (hmem : ∀ i ∈ L, ∃ z ∈ W, z.1 = i)
    (hp : ∀ c ∈ e :: es, c.x.1 ∈ L ∧ c.y.1 ∈ L) (hp' : ∀ c ∈ e' :: es', c.x.1 ∈ L ∧ c.y.1 ∈ L)
    {H H' : List (G × G)} (hH : Reduces f e.rest H) (hH' : Reduces f e'.rest H') :
    Related (e.handle f :: H) (e'.handle f :: H') := by
  classical
  obtain ⟨χ, σ, T, hT, hins, hinst, -⟩ :=
    exists_instance hW.1 hL (by omega) hmem
  rw [hLn] at hT hins hinst
  rw [← hinst] at hes hes'
  obtain ⟨d, hd, hdes⟩ := hins.exists_mem_chains hes hp
  obtain ⟨d', hd', hdes'⟩ := hins.exists_mem_chains hes' hp'
  rw [hlen] at hd
  rw [hlen'] at hd'
  obtain ⟨hrel, hrest⟩ := related_chains (fun k => wordValue f (σ k)) hj hT hd hd'
  obtain ⟨-, hr, hv⟩ := hins.of_mem_chains hd
  obtain ⟨-, hr', hv'⟩ := hins.of_mem_chains hd'
  rw [hdes] at hr hv
  rw [hdes'] at hr' hv'
  rw [← hv, ← hv'] at hrel
  rw [hrest, ← hr'] at hr
  rw [hinst] at hes hes' hr
  -- shorter words
  have hnd : Nondegenerate (chainRest W (e :: es)) := hes.nondegenerate hW
  obtain ⟨H₂, hH₂⟩ := hnd.exists_reduces f
  obtain ⟨hew, hes₁⟩ := hes
  obtain ⟨hew', hes₁'⟩ := hes'
  have h₁ : Related H (chainHandles f es ++ H₂) := by
    refine hlt _ ?_ (Nondegenerate.rest (hew ▸ hW)) _ _ hH (hes₁.reduces hH₂)
    have := e.length_rest
    rw [hew] at this
    omega
  have h₂ : Related H' (chainHandles f es' ++ H₂) := by
    refine hlt _ ?_ (Nondegenerate.rest (hew' ▸ hW)) _ _ hH' (hes₁'.reduces ?_)
    · have := e'.length_rest
      rw [hew'] at this
      omega
    · have : chainRest W (e :: es) = chainRest W (e' :: es') := hr
      rw [this] at hH₂
      exact hH₂
  exact ((h₁.cons _).trans (hrel.append [] H₂)).trans (h₂.cons _).symm

/-- Two first cuts with a common chord give related reductions. -/
theorem related_of_meet (hW : Nondegenerate W)
    (hlt : ∀ V : List (ι × Bool), V.length < W.length → Nondegenerate V → WellDefined f V)
    {e e' : Cut ι} (he : e.word = W) (he' : e'.word = W) (hmeet : ∃ i ∈ e.chords, i ∈ e'.chords)
    {H H' : List (G × G)} (hH : Reduces f e.rest H) (hH' : Reduces f e'.rest H') :
    Related (e.handle f :: H) (e'.handle f :: H') := by
  classical
  obtain ⟨hnd, hmem⟩ := e.chords_spec (he ▸ hW.1)
  obtain ⟨hnd', hmem'⟩ := e'.chords_spec (he' ▸ hW.1)
  by_cases hall : ∀ i ∈ e'.chords, i ∈ e.chords
  · refine related_of_chains hW hlt (j := 1) (.inl rfl) (es := []) (es' := []) rfl rfl
      ⟨he, trivial⟩ ⟨he', trivial⟩ hnd rfl (he ▸ hmem) ?_ ?_ hH hH'
    · simp [Cut.chords]
    · intro c hc
      rw [List.mem_singleton] at hc
      subst hc
      exact ⟨hall _ (by simp [Cut.chords]), hall _ (by simp [Cut.chords])⟩
  · simp only [not_forall, exists_prop] at hall
    obtain ⟨i, hi, hie⟩ := hall
    obtain ⟨k, hk, hk'⟩ := hmeet
    obtain ⟨z, hz, rfl⟩ := hmem' i hi
    have hzr : z ∈ e.rest := by
      have hz' : z ∈ e.word := by rw [he, ← he']; exact hz
      have := e.word_perm.mem_iff.1 hz'
      simp only [List.mem_cons] at this
      rcases this with rfl | rfl | rfl | rfl | this
      all_goals try exact this
      all_goals simp [Cut.chords, flipLetter] at hie
    obtain ⟨r, hr, hrz⟩ := (Nondegenerate.rest (e := e) (he ▸ hW)).exists_partner hzr
    obtain ⟨hL, hLmem⟩ := e.chords_two_spec (he ▸ hW.1) hr
    have hsub : ∀ i ∈ e'.chords, i ∈ e.chords ++ r.chords := by
      have hz' : z.1 ∈ r.chords := by rcases hrz with h | h <;> simp [Cut.chords, h]
      have hzk : z.1 ≠ k := fun h => hie (h ▸ hk)
      intro i' hi'
      have : i' = z.1 ∨ i' = k := by
        simp only [Cut.chords, List.mem_cons, List.not_mem_nil, or_false] at hi hk' hi'
        rcases hi with hi | hi <;> rcases hk' with hk' | hk' <;> rcases hi' with hi' | hi' <;>
          simp_all
      rcases this with rfl | rfl
      exacts [List.mem_append_right _ hz', List.mem_append_left _ hk]
    -- the cut completing the second one
    obtain ⟨χ, σ, T, hT, hins, hinst, -⟩ :=
      exists_instance hW.1 hL (.inr rfl) (he ▸ hLmem)
    have hes : IsCutChain (instWord σ (symWord 4 T)) [e, r] := by
      rw [show instWord σ (symWord 4 T) = W from hinst]; exact ⟨he, hr, trivial⟩
    have hp : ∀ c ∈ [e, r], c.x.1 ∈ e.chords ++ r.chords ∧ c.y.1 ∈ e.chords ++ r.chords := by
      simp [Cut.chords]
    obtain ⟨d, hd, -⟩ := hins.exists_mem_chains hes hp
    obtain ⟨e₁, he₁, hc₁, hinst₁⟩ :=
      hins.exists_cut (show e'.word = instWord σ (symWord 4 T) by rw [he']; exact hinst.symm)
      (hsub _ (by simp [Cut.chords])) (hsub _ (by simp [Cut.chords]))
    have hcheck : checkLinks T = true := List.all_eq_true.1 checkLinks_true T hT
    rw [checkLinks, if_neg] at hcheck
    swap
    · rw [List.isEmpty_iff]; exact List.ne_nil_of_mem hd
    have := List.all_eq_true.1 hcheck e₁ (mem_cuts.2 ⟨he₁, hc₁⟩)
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
    obtain ⟨r₁, hr₁⟩ := List.exists_mem_of_ne_nil _ this
    obtain ⟨hr₁w, hr₁c⟩ := mem_cuts.1 hr₁
    have hins₁ := hins.rest he₁ hc₁
    have hr' : (IsInstance.instCut χ σ r₁).word = e'.rest := by
      rw [hins₁.word_instCut hr₁c, hr₁w, ← IsInstance.rest_instCut (χ := χ), hinst₁]
    refine related_of_chains hW hlt (j := 2) (.inr rfl) (es := [r])
      (es' := [IsInstance.instCut χ σ r₁]) rfl rfl ⟨he, hr, trivial⟩ ⟨he', hr', trivial⟩ hL rfl
      (he ▸ hLmem) hp ?_ hH hH'
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hsub _ (by simp [Cut.chords]), hsub _ (by simp [Cut.chords])⟩
    · constructor
      · have := hins.chord_mem r₁.x.1 hr₁c.1
        rcases hx : r₁.x.2 <;> simpa [IsInstance.instCut, chordLetter, hx, flipLetter] using this
      · have := hins.chord_mem r₁.y.1 hr₁c.2
        rcases hy : r₁.y.2 <;> simpa [IsInstance.instCut, chordLetter, hy, flipLetter] using this

/-- All reductions of a non-degenerate word give related handles. -/
theorem wellDefined (f : ι → G) :
    ∀ {W : List (ι × Bool)}, Nondegenerate W → WellDefined f W := by
  classical
  intro W
  induction hn : W.length using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  intro hW
  subst hn
  have hlt : ∀ V : List (ι × Bool), V.length < W.length → Nondegenerate V → WellDefined f V :=
    fun V hV => ih _ hV rfl
  intro H₀ H₁ h₀ h₁
  -- the first cuts
  have inv : ∀ {H}, Reduces f W H → (W = [] ∧ H = []) ∨
      ∃ (e : Cut ι) (K : List (G × G)), e.word = W ∧ H = e.handle f :: K ∧ Reduces f e.rest K := by
    intro H h
    cases h with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons e h => exact .inr ⟨e, _, rfl, rfl, h⟩
  rcases inv h₀ with ⟨hW₀, rfl⟩ | ⟨e, K, he, rfl, hK⟩ <;>
    rcases inv h₁ with ⟨hW₁, rfl⟩ | ⟨e', K', he', rfl, hK'⟩
  · exact .refl _
  · have := e'.length_rest; rw [he', hW₀, List.length_nil] at this; omega
  · have := e.length_rest; rw [he, hW₁, List.length_nil] at this; omega
  by_cases hmeet : ∃ i ∈ e.chords, i ∈ e'.chords
  · exact related_of_meet hW hlt he he' hmeet hK hK'
  simp only [not_exists, not_and] at hmeet
  obtain ⟨hL₁, hm₁⟩ := e.chords_spec (he ▸ hW.1)
  obtain ⟨hL₂, hm₂⟩ := e'.chords_spec (he' ▸ hW.1)
  have hL : (e.chords ++ e'.chords).Nodup :=
    List.nodup_append.2 ⟨hL₁, hL₂, fun a ha b hb hab => hmeet a ha (hab ▸ hb)⟩
  have hm : ∀ i ∈ e.chords ++ e'.chords, ∃ z ∈ W, z.1 = i := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    exacts [he ▸ hm₁ i hi, he' ▸ hm₂ i hi]
  obtain ⟨χ, σ, T, hT, hins, hinst, -⟩ := exists_instance hW.1 hL (.inr rfl) hm
  obtain ⟨E, hE, hEc, hEi⟩ :=
    hins.exists_cut (show e.word = instWord σ (symWord 4 T) by rw [he]; exact hinst.symm)
    (by simp [Cut.chords]) (by simp [Cut.chords])
  obtain ⟨E', hE', hEc', hEi'⟩ :=
    hins.exists_cut (show e'.word = instWord σ (symWord 4 T) by rw [he']; exact hinst.symm)
    (by simp [Cut.chords]) (by simp [Cut.chords])
  have hmemL : ∀ (c : ℕ × Bool), c.1 < 4 →
      (chordLetter χ c).1 ∈ e.chords ++ e'.chords := fun c hc => by
    have := hins.chord_mem c.1 hc
    rcases h : c.2 <;> simpa [chordLetter, h, flipLetter] using this
  have hcheck : checkLinks T = true := List.all_eq_true.1 checkLinks_true T hT
  rw [checkLinks] at hcheck
  split_ifs at hcheck with hnil
  · -- no completion: a cut meets both
    have h := List.all_eq_true.1 (List.all_eq_true.1 hcheck E (mem_cuts.2 ⟨hE, hEc⟩)) E'
      (mem_cuts.2 ⟨hE', hEc'⟩)
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    have hshared : ∀ {c d : Cut ℕ},
        ((c.x.1 = d.x.1 ∨ c.x.1 = d.y.1) ∨ c.y.1 = d.x.1) ∨ c.y.1 = d.y.1 →
        ∃ i ∈ (IsInstance.instCut χ σ c).chords, i ∈ (IsInstance.instCut χ σ d).chords := by
      have hname : ∀ a : ℕ × Bool, (chordLetter χ a).1 = (χ a.1).1 := fun a => by
        rcases ha : a.2 <;> simp [chordLetter, ha, flipLetter]
      intro c d h
      simp only [Cut.chords, IsInstance.instCut, hname]
      rcases h with ((h | h) | h) | h
      · exact ⟨(χ c.x.1).1, by simp, by simp [h]⟩
      · exact ⟨(χ c.x.1).1, by simp, by simp [h]⟩
      · exact ⟨(χ c.y.1).1, by simp, by simp [h]⟩
      · exact ⟨(χ c.y.1).1, by simp, by simp [h]⟩
    rcases h with h | ⟨c, hc, h₁', h₂'⟩
    · exfalso
      obtain ⟨i, hi, hi'⟩ := hshared h
      rw [hEi] at hi
      rw [hEi'] at hi'
      exact hmeet i hi hi'
    obtain ⟨hcw, hcc⟩ := mem_cuts.1 hc
    have hcut : (IsInstance.instCut χ σ c).word = W := by
      rw [hins.word_instCut hcc, hcw]; exact hinst
    obtain ⟨J, hJ⟩ := (Nondegenerate.rest (e := IsInstance.instCut χ σ c)
      (hcut ▸ hW)).exists_reduces f
    refine (related_of_meet hW hlt he hcut ?_ hK hJ).trans
      (related_of_meet hW hlt hcut he' ?_ hJ hK')
    · obtain ⟨i, hi, hi'⟩ := hshared h₁'
      exact ⟨i, hEi ▸ hi', hi⟩
    · obtain ⟨i, hi, hi'⟩ := hshared h₂'
      exact ⟨i, hi, hEi' ▸ hi'⟩
  · have hne₁ := List.all_eq_true.1 hcheck E (mem_cuts.2 ⟨hE, hEc⟩)
    have hne₂ := List.all_eq_true.1 hcheck E' (mem_cuts.2 ⟨hE', hEc'⟩)
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne₁ hne₂
    obtain ⟨R, hR⟩ := List.exists_mem_of_ne_nil _ hne₁
    obtain ⟨R', hR'⟩ := List.exists_mem_of_ne_nil _ hne₂
    have conv : ∀ {E₀ : Cut ℕ} {e₀ : Cut ι} {R₀ : Cut ℕ}, E₀.word = symWord 4 T →
        IsChordCut 4 E₀ → IsInstance.instCut χ σ E₀ = e₀ → R₀ ∈ cuts 4 E₀.rest →
        (IsInstance.instCut χ σ R₀).word = e₀.rest := fun hE₀ hc₀ hi₀ hR₀ => by
      obtain ⟨hw, hc⟩ := mem_cuts.1 hR₀
      rw [(hins.rest hE₀ hc₀).word_instCut hc, hw, ← IsInstance.rest_instCut (χ := χ), hi₀]
    refine related_of_chains hW hlt (j := 2) (.inr rfl)
      (es := [IsInstance.instCut χ σ R]) (es' := [IsInstance.instCut χ σ R']) rfl rfl
      ⟨he, conv hE hEc hEi hR, trivial⟩ ⟨he', conv hE' hEc' hEi' hR', trivial⟩ hL rfl hm
      ?_ ?_ hK hK' <;>
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨by simp [Cut.chords], by simp [Cut.chords]⟩
      · first
          | exact ⟨hmemL _ (mem_cuts.1 hR).2.1, hmemL _ (mem_cuts.1 hR).2.2⟩
          | exact ⟨hmemL _ (mem_cuts.1 hR').2.1, hmemL _ (mem_cuts.1 hR').2.2⟩

/-- All reductions of a non-degenerate word give related handles. -/
theorem related_of_reduces {H H' : List (G × G)} (hW : Nondegenerate W) (h : Reduces f W H)
    (h' : Reduces f W H') : Related H H' :=
  wellDefined f hW H H' h h'

end

end StableMappingClass.Generation
