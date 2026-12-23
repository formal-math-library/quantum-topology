import Canon.Lemmas.WFoam.Symbol.AugSpan

/-!
# The powers of the augmentation ideal are spanned by singular foams

For the circuit algebras of w-tangled foams and of orientable w-tangled foams the sum over the
skeleta of the powers `I ^ m` of the augmentation ideal is spanned by the alternating sums
`WFoamB.altClass` of the valid diagrams with at least `m` crossings, each crossing made singular
(`WFoamB.augPart_eq_singPart`). In one direction every diagram is glued from crossings, vertices,
caps and wens, and a singular crossing lies in `I`. In the other direction the span is kept by
the operations: an auxiliary operation sends a crossing to a block of crossings, and the
alternating sum over blocks is a combination of alternating sums over at least as many
crossings.
-/

namespace WFoamB

open Diagram AlgStructure

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {A : Diagram Bool → Prop}

/-- The span of the singular foams with at least `m` singular crossings. -/
noncomputable def singPart (K : Type*) [Field K] (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (A : Diagram Bool → Prop) (m : ℕ) :
    Submodule K (FoamClass M u →₀ K) :=
  Submodule.span K {x | ∃ d : Diagram Bool, d.Valid ∧ A d ∧ m ≤ d.chords.length ∧
    altClass K M u d = x}

variable {K : Type*} [Field K]

/-- A singular foam with at least `m` crossings is in the span. -/
theorem altClass_mem_singPart {d : Diagram Bool} (hd : d.Valid) (hA : A d) {m : ℕ}
    (hm : m ≤ d.chords.length) : altClass K M u d ∈ singPart K M u A m :=
  Submodule.subset_span ⟨d, hd, hA, hm, rfl⟩

/-- The spans decrease. -/
theorem singPart_antitone {m n : ℕ} (h : m ≤ n) : singPart K M u A n ≤ singPart K M u A m :=
  Submodule.span_le.2 fun _ ⟨_, hd, hA, hn, e⟩ => e ▸ altClass_mem_singPart hd hA (h.trans hn)

/-- An alternating sum over some crossings of a diagram of the class in question. -/
theorem IsFoamData.altSum_mem_singPart (h : IsFoamData M u G A) {d : Diagram Bool}
    (hd : d.Valid) (hA : A d) {T : Finset ℕ} (hT : T ⊆ Finset.range d.chords.length) {m : ℕ}
    (hm : m ≤ T.card) : altSum K (keptClass K M u d) T ∈ singPart K M u A m := by
  rw [← altClass_kept hT]
  refine altClass_mem_singPart (hd.kept T) (h.adm_kept d T hA) ?_
  rwa [chords_kept, length_keptAttrs, rank_eq_card fun k hk => Finset.mem_range.1 (hT hk)]

/-- The class of a valid diagram is the sum of the singular foams of its subdiagrams. -/
theorem single_classOf_eq_sum {d : Diagram Bool} (hd : d.Valid) :
    Finsupp.single (classOf M u d) (1 : K) =
      ∑ T ∈ (Finset.range d.chords.length).powerset, altSum K (keptClass K M u d) T := by
  rw [← eq_sum_altSum, keptClass, kept_eq_self hd fun k hk => Finset.mem_range.2 hk]

/-- Every generated class is in the zeroth span. -/
theorem IsFoamData.single_mem_singPart_zero (h : IsFoamData M u G A) {x : FoamClass M u}
    (hx : IsGenerated M u G x) (c : K) : Finsupp.single x c ∈ singPart K M u A 0 := by
  obtain ⟨d, hd, hA, rfl⟩ := h.exists_rep hx
  rw [← Finsupp.smul_single_one, single_classOf_eq_sum hd]
  exact Submodule.smul_mem _ c (Submodule.sum_mem _ fun T hT =>
    h.altSum_mem_singPart hd hA (Finset.mem_powerset.1 hT) (Nat.zero_le _))

/-- The class of a valid diagram minus that of its skeleton is in the first span. -/
theorem IsFoamData.single_sub_skeleton_mem (h : IsFoamData M u G A) {d : Diagram Bool}
    (hd : d.Valid) (hA : A d) :
    Finsupp.single (classOf M u d) (1 : K) - Finsupp.single (classOf M u d.skeleton) 1 ∈
      singPart K M u A 1 := by
  have h0 : altSum K (keptClass K M u d) ∅ =
      Finsupp.single (classOf M u d.skeleton) (1 : K) := by
    rw [altSum_empty, keptClass, kept_empty]
  rw [single_classOf_eq_sum hd, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), h0,
    add_sub_cancel_left]
  refine Submodule.sum_mem _ fun T hT => ?_
  obtain ⟨hT0, hT'⟩ := Finset.mem_erase.1 hT
  exact h.altSum_mem_singPart hd hA (Finset.mem_powerset.1 hT')
    (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT0))

/-- Disjoint union adds the numbers of singular crossings. -/
theorem IsFoamData.juxtClassLin_mem_singPart (h : IsFoamData M u G A) {m n : ℕ}
    {p q : FoamClass M u →₀ K} (hp : p ∈ singPart K M u A m) (hq : q ∈ singPart K M u A n) :
    juxtClassLin p q ∈ singPart K M u A (m + n) := by
  refine (Submodule.span_le (p := (singPart K M u A (m + n)).comap (juxtClassLin.flip q))).2
    ?_ hp
  rintro _ ⟨a, ha, hAa, hm, rfl⟩
  refine (Submodule.span_le (p := (singPart K M u A (m + n)).comap
    (juxtClassLin (altClass K M u a)))).2 ?_ hq
  rintro _ ⟨b, hb, hAb, hn, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, ← altClass_juxt ha hb]
  exact altClass_mem_singPart (ha.juxt hb) (h.adm_juxt a b hAa hAb)
    (by rw [chords_juxt, List.length_append]; omega)

/-- Wiring diagrams keep the numbers of singular crossings. -/
theorem IsFoamData.mapDomain_rewire_mem_singPart (h : IsFoamData M u G A)
    {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) {m : ℕ}
    {p : FoamClass M u →₀ K} (hp : p ∈ singPart K M u A m) :
    Finsupp.mapDomain (FoamClass.rewire D) p ∈ singPart K M u A m := by
  refine (Submodule.span_le (p := (singPart K M u A m).comap
    (Finsupp.lmapDomain K K (FoamClass.rewire D)))).2 ?_ hp
  rintro _ ⟨d, hd, hA, hm, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Finsupp.lmapDomain_apply, ← altClass_rewire D hd]
  exact altClass_mem_singPart (hd.rewire D) (h.adm_rewire ins out D d hA)
    (by rw [chords_rewire]; exact hm)

/-- Auxiliary operations do not lower the numbers of singular crossings. -/
theorem IsFoamData.mapDomain_aux_mem_singPart (h : IsFoamData M u G A) (i : κ) {m : ℕ}
    {p : FoamClass M u →₀ K} (hp : p ∈ singPart K M u A m) :
    Finsupp.mapDomain (FoamClass.aux i) p ∈ singPart K M u A m := by
  refine (Submodule.span_le (p := (singPart K M u A m).comap
    (Finsupp.lmapDomain K K (FoamClass.aux i)))).2 ?_ hp
  rintro _ ⟨d, hd, hA, hm, rfl⟩
  obtain ⟨B, hB, hBs, hBk⟩ := h.commutes i d hd
  rw [SetLike.mem_coe, Submodule.mem_comap, altClass, map_altSum]
  have h1 : altSum K (fun S => Finsupp.lmapDomain K K (FoamClass.aux i) (keptClass K M u d S))
      (Finset.range d.chords.length) =
      altSum K (fun S => keptClass K M u (u i d) (S.biUnion B))
        (Finset.range d.chords.length) := by
    refine altSum_congr fun S hS => ?_
    rw [Finsupp.lmapDomain_apply, keptClass, keptClass, Finsupp.mapDomain_single,
      ← classOf_aux i (hd.kept S) (h.valid_aux i _ (hd.kept S)), hBk S hS]
  rw [h1]
  refine Submodule.span_le.2 ?_ (altSum_biUnion_mem B (keptClass K M u (u i d)) hB)
  rintro _ ⟨T, hT, hTc, rfl⟩
  refine h.altSum_mem_singPart (h.valid_aux i d hd) (h.adm_aux i d hA) ?_ ?_
  · exact hT.trans (Finset.biUnion_subset.2 fun c hc => hBs c (Finset.mem_range.1 hc))
  · rw [Finset.card_range] at hTc
    exact hm.trans hTc

/-- The disjoint union of several combinations adds their numbers of singular crossings. -/
theorem IsFoamData.foldr_juxtClassLin_mem_singPart (h : IsFoamData M u G A) :
    ∀ {n : ℕ} (t : Fin n → ℕ) (p : Fin n → FoamClass M u →₀ K),
      (∀ i, p i ∈ singPart K M u A (t i)) →
      (List.ofFn p).foldr (fun x y => juxtClassLin x y)
        (Finsupp.single (classOf M u Diagram.empty) 1) ∈ singPart K M u A (∑ i, t i) := by
  intro n
  induction n with
  | zero =>
    intro t p _
    rw [List.ofFn_zero, List.foldr_nil, Fin.sum_univ_zero]
    exact h.single_mem_singPart_zero (h.generated _ valid_empty h.adm_empty) 1
  | succ n ih =>
    intro t p hp
    rw [List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ]
    exact h.juxtClassLin_mem_singPart (hp 0) (ih _ _ fun i => hp i.succ)

/-- A member of a power of the augmentation ideal is a combination of singular foams. -/
theorem IsFoamData.mapDomain_mem_singPart (h : IsFoamData M u G A) {m : ℕ}
    {α : (presentedSig M u G).Kind} {f : (presented M u G).Obj α →₀ K}
    (hf : AugPow (presented M u G) K m α f) :
    Finsupp.mapDomain Subtype.val f ∈ singPart K M u A m := by
  induction hf with
  | zero m α =>
    erw [Finsupp.mapDomain_zero]
    exact Submodule.zero_mem _
  | all α f =>
    induction f using Finsupp.induction_linear with
    | zero => erw [Finsupp.mapDomain_zero]; exact Submodule.zero_mem _
    | add x y hx hy => erw [Finsupp.mapDomain_add]; exact Submodule.add_mem _ hx hy
    | single x c => erw [Finsupp.mapDomain_single]; exact h.single_mem_singPart_zero x.2.1 c
  | aug α f hsum =>
    obtain ⟨x₀, hx₀, hs₀⟩ := α.2
    obtain ⟨d₀, hd₀, -, rfl⟩ := h.exists_rep hx₀
    have key : ∀ g : (presented M u G).Obj α →₀ K,
        Finsupp.mapDomain Subtype.val g -
          Finsupp.single (classOf M u d₀.skeleton) (g.sum fun _ c => c) ∈
            singPart K M u A 1 := by
      intro g
      induction g using Finsupp.induction_linear with
      | zero =>
        erw [Finsupp.mapDomain_zero, Finsupp.sum_zero_index, Finsupp.single_zero, sub_zero]
        exact Submodule.zero_mem _
      | add x y hx hy =>
        erw [Finsupp.mapDomain_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.single_add, add_sub_add_comm]
        exact Submodule.add_mem _ hx hy
      | single x c =>
        erw [Finsupp.mapDomain_single, Finsupp.sum_single_index rfl]
        obtain ⟨d, hd, hA, hdx⟩ := h.exists_rep x.2.1
        have hsk : classOf M u d.skeleton = classOf M u d₀.skeleton :=
          h.skeleton_eq d d₀ hd hd₀
            ((((congrArg FoamClass.skeleton hdx).trans x.2.2)).trans hs₀.symm)
        rw [← hdx, ← hsk, ← Finsupp.smul_single_one (classOf M u d) c,
          ← Finsupp.smul_single_one (classOf M u d.skeleton) c, ← smul_sub]
        exact Submodule.smul_mem _ c (h.single_sub_skeleton_mem hd hA)
    have h1 := key f
    rwa [hsum, Finsupp.single_zero, sub_zero] at h1
  | op β t g _ ih =>
    rcases β with ⟨D, l⟩ | ⟨i, α⟩
    · rw [mapDomain_opLin_wiring D l g]
      exact h.mapDomain_rewire_mem_singPart D.2.2
        (h.foldr_juxtClassLin_mem_singPart t _ ih)
    · rw [mapDomain_opLin_aux i α g]
      exact h.mapDomain_aux_mem_singPart i
        ((congrArg (singPart K M u A) (Fin.sum_univ_one t).symm).le (ih ⟨0, Nat.zero_lt_one⟩))
  | add m α f g _ _ hx hy => erw [Finsupp.mapDomain_add]; exact Submodule.add_mem _ hx hy
  | smul m α c f _ hx => erw [Finsupp.mapDomain_smul]; exact Submodule.smul_mem _ c hx
  | anti m α f _ hx => exact singPart_antitone (Nat.le_succ m) hx

/-- Lying in the power given by the number of singular crossings is a property closed under
gluing. -/
theorem IsFoamData.closedUnderGluing_altClass_mem (h : IsFoamData M u G A) :
    ClosedUnderGluing fun d =>
      altClass K M u d ∈ augPart K M u G d.chords.length := by
  have h0 : ∀ d : Diagram Bool, d.Valid → A d → d.chords = [] →
      altClass K M u d ∈ augPart K M u G d.chords.length := fun d hd hA hc => by
    rw [altClass_of_chords_eq_nil hd hc, hc]
    exact single_mem_augPart_zero (h.generated d hd hA) 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d d' hd hd' hs hp
    have hl : d'.chords.length = d.chords.length := congrArg List.length hs.2.2.2.1
    rw [← altClass_eq_of_cong (K := K) hl fun S _ =>
      Cong.of M u (h.same (hd.kept S) (hd'.kept S) (hs.kept S)), hl]
    exact hp
  · intro a b ha hb hpa hpb
    rw [altClass_juxt ha hb, chords_juxt, List.length_append]
    exact juxtClassLin_mem_augPart h hpa hpb
  · intro ins out D d hd _ hp
    rw [altClass_rewire D hd, chords_rewire]
    exact mapDomain_rewire_mem_augPart h D hp
  · exact h0 _ valid_empty h.adm_empty rfl
  · intro s
    have hv : (WFoamB.crossing s).Valid := by revert s; decide
    have hA : A (WFoamB.crossing s) := h.adm_of_wenFree (by revert s; decide)
    have h1 : altClass K M u (WFoamB.crossing s) =
        Finsupp.single (classOf M u (WFoamB.crossing s)) 1 -
          Finsupp.single (classOf M u (WFoamB.crossing s).skeleton) 1 := by
      rw [altClass, show Finset.range (WFoamB.crossing s).chords.length = insert 0 ∅ from rfl,
        altSum_insert K _ (Finset.notMem_empty 0), altSum_empty, altSum_empty, keptClass,
        keptClass, kept_eq_self hv (by
          intro k hk
          have : k = 0 := by simpa [WFoamB.crossing, chords_mk] using hk
          simp [this]), kept_empty]
    rw [h1]
    refine sub_mem_augPart_one (h.generated _ hv hA)
      (h.generated _ hv.skeleton (h.adm_of_wenFree (by cases s <;> decide))) ?_
    exact (Quot.sound (Cong.of _ _ (Or.inr ⟨hv, rfl⟩))).symm
  · intro t a b c
    exact h0 _ (by revert t a b c; decide)
      (h.adm_of_wenFree (by revert t a b c; decide)) rfl
  · exact h0 _ (by decide) (h.adm_of_wenFree (by decide)) rfl
  · exact h0 _ valid_capOut (h.adm_of_wenFree (by decide)) rfl

/-- A singular foam lies in the power given by its number of singular crossings. -/
theorem IsFoamData.altClass_mem_augPart (h : IsFoamData M u G A) {d : Diagram Bool}
    (hd : d.Valid) (hA : A d) :
    altClass K M u d ∈ augPart K M u G d.chords.length := by
  refine h.closedUnderGluing_altClass_mem.of_valid hd ?_
  refine h.wen.imp (fun hw => ?_) fun hw => hw d hA
  have hv : (WFoamB.wen : Diagram Bool).Valid := by decide
  have hc : (WFoamB.wen : Diagram Bool).chords = [] := rfl
  rw [altClass_of_chords_eq_nil hv hc, hc]
  exact single_mem_augPart_zero (h.generated _ hv hw) 1

/-- The sum over the skeleta of the powers `I ^ m` of the augmentation ideal is the span of the
singular foams with at least `m` singular crossings. -/
theorem IsFoamData.augPart_eq_singPart (h : IsFoamData M u G A) (m : ℕ) :
    augPart K M u G m = singPart K M u A m := by
  refine le_antisymm (augPart_le fun α f hf => h.mapDomain_mem_singPart hf) ?_
  refine Submodule.span_le.2 ?_
  rintro _ ⟨d, hd, hA, hm, rfl⟩
  exact augPart_antitone hm (h.altClass_mem_augPart hd hA)

end WFoamB
