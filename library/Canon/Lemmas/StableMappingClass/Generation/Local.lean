/-
Reading the finite checks on the instances.
-/
import Canon.Lemmas.StableMappingClass.Generation.Certificates
import Canon.Lemmas.StableMappingClass.Generation.Instance

/-!
# Reading the checks on a diagram

A diagram with two or four chosen chords is an instance of a canonical one.  The checks on the
latter say that its sequences of cuts at the chosen chords leave the same word and give related
handles.

## Main results

* `StableMappingClass.Generation.exists_instance`
* `StableMappingClass.Generation.related_chains`
* `StableMappingClass.Generation.exists_cuts`
-/

open FreeGroup

namespace StableMappingClass.Generation

variable {ι G : Type*}

/-- A sequence of cuts of a word, one after the other. -/
def IsCutChain : List (ι × Bool) → List (Cut ι) → Prop
  | _, [] => True
  | W, e :: es => e.word = W ∧ IsCutChain e.rest es

/-- A sequence of cuts followed by a reduction of what is left is a reduction. -/
theorem IsCutChain.reduces [Group G] {f : ι → G} : ∀ {W : List (ι × Bool)} {es : List (Cut ι)},
    IsCutChain W es → ∀ {H : List (G × G)}, Reduces f (chainRest W es) H →
      Reduces f W (chainHandles f es ++ H)
  | _, [], _, _, h => h
  | _, e :: _, hes, _, h => by
    obtain ⟨rfl, hes⟩ := hes
    exact .cons e (IsCutChain.reduces hes h)

/-- What is left after a sequence of cuts is non-degenerate. -/
theorem IsCutChain.nondegenerate : ∀ {W : List (ι × Bool)} {es : List (Cut ι)},
    IsCutChain W es → Nondegenerate W → Nondegenerate (chainRest W es)
  | _, [], _, h => h
  | _, e :: es, hes, h => by
    obtain ⟨rfl, hes⟩ := hes
    show Nondegenerate (chainRest e.rest es)
    exact IsCutChain.nondegenerate hes h.rest

/-- The letters left after a sequence of cuts lie in the word and have none of its chords. -/
theorem IsCutChain.fst_ne : ∀ {W : List (ι × Bool)} {es : List (Cut ι)}, IsCutChain W es →
    Quadratic W → ∀ z ∈ chainRest W es, z ∈ W ∧ ∀ e ∈ es, z.1 ≠ e.x.1 ∧ z.1 ≠ e.y.1
  | _, [], _, _, z, hz => ⟨hz, by simp⟩
  | _, e :: es, hes, hW, z, hz => by
    obtain ⟨rfl, hes⟩ := hes
    obtain ⟨h₁, h₂⟩ := IsCutChain.fst_ne hes hW.rest z hz
    refine ⟨e.word_perm.mem_iff.2 (by simp [h₁]), fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    exacts [hW.fst_ne_of_mem_rest h₁, h₂ e' he']

/-- A canonical diagram holds every chord with both its letters. -/
theorem matchings_spec :
    (∀ M ∈ matchings 2, (∀ c ∈ M, flipLetter c ∈ M) ∧ ∀ k < 2, (k, true) ∈ M) ∧
      ∀ M ∈ matchings 4, (∀ c ∈ M, flipLetter c ∈ M) ∧ ∀ k < 4, (k, true) ∈ M := by
  decide +kernel

/-- A chord code of a symbolic word is one of the diagram. -/
theorem mem_of_mem_symWord {n : ℕ} : ∀ {T : List (ℕ × Bool)} {k : ℕ}, n ≤ k →
    ∀ {c : ℕ × Bool}, c ∈ symWord k T → c.1 < n → c ∈ T
  | [], k, hk, c, hc, hcn => by simp [symWord] at hc; subst hc; exact absurd hcn (not_lt.2 hk)
  | t :: T, k, hk, c, hc, hcn => by
    simp only [symWord, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact absurd hcn (not_lt.2 hk)
    · simp
    · exact List.mem_cons_of_mem _ (mem_of_mem_symWord (hk.trans (Nat.le_succ k)) hc hcn)

/-- The codes of the diagram occur in its symbolic word. -/
theorem subset_symWord : ∀ {T : List (ℕ × Bool)} {k : ℕ}, T ⊆ symWord k T
  | [], _ => by simp
  | _ :: _, k => List.cons_subset.2 ⟨by simp [symWord],
      fun _ hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (subset_symWord hc))⟩

/-- A diagram with two or four chosen chords is an instance of a canonical one. -/
theorem exists_instance [DecidableEq ι] {W : List (ι × Bool)} (hW : Quadratic W) {L : List ι}
    (hL : L.Nodup) (hn : L.length = 2 ∨ L.length = 4) (hmem : ∀ i ∈ L, ∃ z ∈ W, z.1 = i) :
    ∃ χ σ T, T ∈ matchings L.length ∧
      IsInstance (· ∈ L) L.length χ σ (symWord L.length T) ∧
      instWord σ (symWord L.length T) = W ∧ ∀ k < L.length, (k, true) ∈ symWord L.length T := by
  have hboth : ∀ i ∈ L, ∀ b, (i, b) ∈ W := fun i hi b => by
    obtain ⟨⟨j, c⟩, hz, rfl⟩ := hmem i hi
    have hflip := hW.2 _ hz
    rcases b <;> rcases c <;> simp_all [flipLetter]
  set T₀ := W.filter fun z => decide (z.1 ∈ L) with hT₀
  have hquad : Quadratic T₀ := by
    refine ⟨hW.1.filter _, fun z hz => ?_⟩
    simp only [hT₀, List.mem_filter] at hz ⊢
    exact ⟨hW.2 z hz.1, hz.2⟩
  have hlen : T₀.length = 2 * L.length := by
    have hperm : T₀.Perm (L.map (fun i => (i, true)) ++ L.map (fun i => (i, false))) := by
      refine (List.perm_ext_iff_of_nodup hquad.1 ?_).2 fun ⟨i, b⟩ => ?_
      · refine List.nodup_append.2 ⟨hL.map fun _ _ h => (Prod.mk.inj h).1,
          hL.map fun _ _ h => (Prod.mk.inj h).1, ?_⟩
        simp
      · cases b <;> simp [hT₀] <;> exact fun hi => hboth i hi _
    rw [hperm.length_eq]
    simp [two_mul]
  obtain ⟨i₀, hi₀⟩ : ∃ i, i ∈ L := by
    rcases L with - | ⟨i, L⟩
    · simp at hn
    · exact ⟨i, by simp⟩
  have : Inhabited ι := ⟨i₀⟩
  obtain ⟨χ, M, hM, hTM, hlt, hχ⟩ := exists_matching hquad hlen
  obtain ⟨seg, hseg, hinst⟩ :=
    exists_segments (· ∈ L) χ M L.length le_rfl hlt W (by rw [← hTM])
  have hspec : (∀ c ∈ M, flipLetter c ∈ M) ∧ ∀ k < L.length, (k, true) ∈ M := by
    rcases hn with h | h <;> rw [h] at hM ⊢
    exacts [matchings_spec.1 M hM, matchings_spec.2 M hM]
  refine ⟨χ, _, M, hM, ?_, hinst, fun k hk => subset_symWord (hspec.2 k hk)⟩
  refine ⟨fun k hk => if_pos hk, fun k hk => ?_, fun k hk z hz => ?_, fun c hc hcn => ?_, ?_⟩
  · have := hχ k hk
    simp only [hT₀, List.mem_filter, decide_eq_true_eq] at this
    exact this.2
  · rw [if_neg (not_lt.2 hk)] at hz
    exact hseg k z hz
  · exact subset_symWord (hspec.1 c (mem_of_mem_symWord le_rfl hc hcn))
  · rw [hinst]
    exact hW.1

/-- The checks for the sequences of cuts of one and of two handles. -/
theorem exists_checkChains {j : ℕ} (hj : j = 1 ∨ j = 2) {T : List (ℕ × Bool)}
    (hT : T ∈ matchings (2 * j)) : ∃ certs, checkChains j T certs = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT
  rcases hj with rfl | rfl
  · exact ⟨chainCertsOne[i]'(by rw [length_certs.1]; exact hi), List.all_eq_true.1 checkChains_one
      _ (List.mem_iff_getElem.2 ⟨i, by simp [length_certs.1, hi], List.getElem_zip⟩)⟩
  · exact ⟨chainCertsTwo[i]'(by rw [length_certs.2.2.1]; exact hi),
      List.all_eq_true.1 checkChains_two
      _ (List.mem_iff_getElem.2 ⟨i, by simp [length_certs.2.2.1, hi], List.getElem_zip⟩)⟩

/-- The checks for the slides in one and in two handles. -/
theorem exists_checkSlides {j : ℕ} (hj : j = 1 ∨ j = 2) {T : List (ℕ × Bool)}
    (hT : T ∈ matchings (2 * j)) : ∃ certs, checkSlides j T certs = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT
  rcases hj with rfl | rfl
  · exact ⟨slideCertsOne[i]'(by rw [length_certs.2.1]; exact hi), List.all_eq_true.1 checkSlides_one
      _ (List.mem_iff_getElem.2 ⟨i, by simp [length_certs.2.1, hi], List.getElem_zip⟩)⟩
  · exact ⟨slideCertsTwo[i]'(by rw [length_certs.2.2.2]; exact hi),
      List.all_eq_true.1 checkSlides_two
      _ (List.mem_iff_getElem.2 ⟨i, by simp [length_certs.2.2.2, hi], List.getElem_zip⟩)⟩

/-- The listed sequences of cuts have the given number of cuts, all at chord codes. -/
theorem length_of_mem_chains {n : ℕ} : ∀ {j : ℕ} {S : List (ℕ × Bool)} {d : List (Cut ℕ)},
    d ∈ chains n j S → d.length = j ∧ ∀ e ∈ d, IsChordCut n e
  | 0, S, d, hd => by
    simp only [chains, List.mem_singleton] at hd
    subst hd
    simp
  | j + 1, S, d, hd => by
    simp only [chains, List.mem_flatMap, List.mem_map] at hd
    obtain ⟨e, he, ds, hds, rfl⟩ := hd
    obtain ⟨h₁, h₂⟩ := length_of_mem_chains hds
    exact ⟨by simp [h₁], List.forall_mem_cons.2 ⟨(mem_cuts.1 he).2, h₂⟩⟩

/-- The values of the handles of symbolic cuts. -/
theorem map_chainHandles [Group G] {κ : Type*} (F : ℕ → G) (g : κ → Sym) (es : List (Cut κ)) :
    (chainHandles g es).map (Prod.map (Sym.eval F) (Sym.eval F)) =
      chainHandles (fun k => Sym.eval F (g k)) es := by
  simp [chainHandles, List.map_map, Function.comp_def, Sym.eval_handle]

variable {p : ι → Prop} {n : ℕ} {χ : ℕ → ι × Bool} {σ : ℕ → List (ι × Bool)}

/-- The instances of the listed sequences of cuts. -/
theorem IsInstance.of_mem_chains : ∀ {j : ℕ} {S : List (ℕ × Bool)} {d : List (Cut ℕ)},
    IsInstance p n χ σ S → d ∈ chains n j S →
      IsCutChain (instWord σ S) (d.map (IsInstance.instCut χ σ)) ∧
      chainRest (instWord σ S) (d.map (IsInstance.instCut χ σ)) = instWord σ (chainRest S d) ∧
      ∀ {G : Type*} [Group G] (f : ι → G), chainHandles f (d.map (IsInstance.instCut χ σ)) =
        chainHandles (fun k => wordValue f (σ k)) d
  | 0, S, d, h, hd => by
    simp only [chains, List.mem_singleton] at hd
    subst hd
    exact ⟨trivial, rfl, fun f => rfl⟩
  | j + 1, S, d, h, hd => by
    simp only [chains, List.mem_flatMap, List.mem_map] at hd
    obtain ⟨e, he, ds, hds, rfl⟩ := hd
    obtain ⟨hw, hc⟩ := mem_cuts.1 he
    obtain ⟨h₁, h₂, h₃⟩ := IsInstance.of_mem_chains (h.rest hw hc) hds
    refine ⟨⟨by rw [h.word_instCut hc, hw], ?_⟩, ?_, fun f => ?_⟩
    · rw [IsInstance.rest_instCut]
      exact h₁
    · rw [List.map_cons, chainRest, IsInstance.rest_instCut, h₂]
      rfl
    · have := h₃ f
      simp only [chainHandles, List.map_cons, h.handle_instCut f hc] at this ⊢
      rw [this]

/-- Sequences of cuts at chosen chords are among the listed ones. -/
theorem IsInstance.exists_mem_chains : ∀ {es : List (Cut ι)} {S : List (ℕ × Bool)},
    IsInstance p n χ σ S → IsCutChain (instWord σ S) es → (∀ e ∈ es, p e.x.1 ∧ p e.y.1) →
      ∃ d ∈ chains n es.length S, d.map (IsInstance.instCut χ σ) = es
  | [], S, _, _, _ => ⟨[], by simp [chains], rfl⟩
  | e :: es, S, h, hes, hp => by
    obtain ⟨he, hes⟩ := hes
    obtain ⟨e', hw, hc, hinst⟩ := h.exists_cut he (hp e (by simp)).1 (hp e (by simp)).2
    rw [← hinst, IsInstance.rest_instCut] at hes
    obtain ⟨d, hd, hd'⟩ := IsInstance.exists_mem_chains (h.rest hw hc) hes
      fun a ha => hp a (List.mem_cons_of_mem _ ha)
    refine ⟨e' :: d, ?_, by rw [List.map_cons, hinst, hd']⟩
    simp only [List.length_cons, chains, List.mem_flatMap, List.mem_map]
    exact ⟨e', mem_cuts.2 ⟨hw, hc⟩, d, hd, rfl⟩

/-- Two sequences of cuts of a canonical diagram leave the same and give related handles. -/
theorem related_chains [Group G] (F : ℕ → G) {j : ℕ} (hj : j = 1 ∨ j = 2) {T : List (ℕ × Bool)}
    (hT : T ∈ matchings (2 * j)) {d d' : List (Cut ℕ)}
    (hd : d ∈ chains (2 * j) j (symWord (2 * j) T))
    (hd' : d' ∈ chains (2 * j) j (symWord (2 * j) T)) :
    Related (chainHandles F d) (chainHandles F d') ∧
      chainRest (symWord (2 * j) T) d = chainRest (symWord (2 * j) T) d' := by
  obtain ⟨certs, hc⟩ := exists_checkChains hj hT
  simp only [checkChains] at hc
  rcases hds : chains (2 * j) j (symWord (2 * j) T) with - | ⟨d₀, ds⟩
  · rw [hds] at hd; simp at hd
  rw [hds] at hc hd hd'
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  have key : ∀ d ∈ d₀ :: ds, Related (chainHandles F d₀) (chainHandles F d) ∧
      chainRest (symWord (2 * j) T) d = chainRest (symWord (2 * j) T) d₀ := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
    obtain ⟨h₁, h₂⟩ := hc.2 _ (List.mem_iff_getElem.2
      ⟨i, by rw [List.length_zip, hc.1, min_self]; exact hi, List.getElem_zip⟩)
    refine ⟨?_, h₁⟩
    have := related_map F (certs[i]'(by rw [hc.1]; exact hi)) h₂
    rw [map_chainHandles, map_chainHandles] at this
    simpa only [Sym.eval_atom] using this
  exact ⟨(key d hd).1.symm.trans (key d' hd').1, (key d hd).2.trans (key d' hd').2.symm⟩

end StableMappingClass.Generation
