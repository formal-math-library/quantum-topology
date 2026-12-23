/-
A connected space cut by spheres into caps and product regions.
-/
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Product
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Separation.Hausdorff

/-!
# Spaces cut into caps and product regions

A finite family of pieces, each with a set of ends, in which every end belongs to exactly two
pieces and two pieces meet in their common ends.  If each is a cap with one end or a product region
with two ends, product regions are absorbed by their neighbours, so a connected space with such a
family consists of two caps with one end, or of two product regions with the same two ends.

* `NecksCaps.IsPieceFamily`: such a family, for any kind of pieces.
* `NecksCaps.IsPieceFamily.merge`: two neighbours may be counted as one piece.
* `NecksCaps.IsPieceFamily.exists_two_caps_or_two_products`: the reduction.
-/

open Set Topology

noncomputable section

namespace NecksCaps

variable {S : Type*} [TopologicalSpace S] {X : Type*} [TopologicalSpace X] {ι : Type*}

variable (S) in
/-- A cap (in the sense `P`) with one end, or a product region with two ends. -/
def IsCapOrProduct (P : Set X → Set X → Prop) (K : Set X) (E : Set (Set X)) : Prop :=
  (∃ A, E = {A} ∧ P K A) ∨ ∃ A B, A ≠ B ∧ E = {A, B} ∧ IsProductBetween S K A B

/-- The sets `body k`, `k ∈ t`, cover the space; each is, with its ends, of kind `P k`; two of them
meet in their common ends; and every end of one of them is an end of exactly one other. -/
structure IsPieceFamily (P : ι → Set X → Set (Set X) → Prop) (t : Finset ι) (body : ι → Set X)
    (ends : ι → Set (Set X)) : Prop where
  kind : ∀ k ∈ t, P k (body k) (ends k)
  cover : ∀ x, ∃ k ∈ t, x ∈ body k
  inter : ∀ k ∈ t, ∀ l ∈ t, k ≠ l → body k ∩ body l = ⋃₀ (ends k ∩ ends l)
  mate : ∀ k ∈ t, ∀ A ∈ ends k, ∃! l, l ∈ t ∧ l ≠ k ∧ A ∈ ends l

variable {P : ι → Set X → Set (Set X) → Prop}

/-- If all other pieces miss two pieces, the two cover a connected space. -/
theorem IsPieceFamily.union_eq_univ [PreconnectedSpace X] {t : Finset ι} {body : ι → Set X}
    {ends : ι → Set (Set X)} (h : IsPieceFamily P t body ends)
    (hclosed : ∀ m ∈ t, IsClosed (body m)) {k l : ι} (hne : (body k).Nonempty) (hk : k ∈ t)
    (hl : l ∈ t) (hmiss : ∀ m ∈ t, m ≠ k → m ≠ l → ends k ∩ ends m = ∅ ∧ ends l ∩ ends m = ∅) :
    body k ∪ body l = univ := by
  classical
  set W := ⋃ m ∈ (t.erase k).erase l, body m with hW
  have hWc : IsClosed W := isClosed_biUnion_finset fun m hm =>
    hclosed m (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  have hVc : IsClosed (body k ∪ body l) := (hclosed k hk).union (hclosed l hl)
  have hdisj : Disjoint (body k ∪ body l) W := by
    simp only [hW, disjoint_iUnion_right, Finset.mem_erase]
    rintro m ⟨hml, hmk, hm⟩
    rw [disjoint_iff_inter_eq_empty, union_inter_distrib_right, h.inter k hk m hm hmk.symm,
      h.inter l hl m hm hml.symm, (hmiss m hm hmk hml).1, (hmiss m hm hmk hml).2, sUnion_empty,
      union_empty]
  have hcompl : W = (body k ∪ body l)ᶜ := by
    refine subset_antisymm hdisj.subset_compl_left fun x hx => ?_
    obtain ⟨m, hm, hxm⟩ := h.cover x
    refine mem_iUnion₂.2 ⟨m, Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hm⟩⟩, hxm⟩
    · rintro rfl; exact hx (Or.inr hxm)
    · rintro rfl; exact hx (Or.inl hxm)
  have hclopen : IsClopen (body k ∪ body l) :=
    ⟨hVc, isClosed_compl_iff.1 (hcompl ▸ hWc)⟩
  exact hclopen.eq_univ (hne.mono subset_union_left)

omit [TopologicalSpace X] in
/-- Merging the piece `l` into the piece `k` along their one common end leaves a piece family. -/
theorem IsPieceFamily.merge [DecidableEq ι] {t : Finset ι} {body : ι → Set X}
    {ends : ι → Set (Set X)} (h : IsPieceFamily P t body ends) {k l : ι} (hk : k ∈ t) (hl : l ∈ t)
    (hkl : k ≠ l) {B : Set X} (hkB : B ∈ ends k) (hlB : B ∈ ends l)
    (hone : ends k ∩ ends l = {B})
    (hnew : P k (body k ∪ body l) ((ends k ∪ ends l) \ {B})) :
    IsPieceFamily P (t.erase l) (Function.update body k (body k ∪ body l))
      (Function.update ends k ((ends k ∪ ends l) \ {B})) := by
  have hB : ∀ m ∈ t, m ≠ k → m ≠ l → B ∉ ends m := fun m hm hmk hml hBm =>
    hml ((h.mate k hk B hkB).unique ⟨hm, hmk, hBm⟩ ⟨hl, hkl.symm, hlB⟩)
  have hends : ∀ m ∈ t, m ≠ k → m ≠ l →
      ((ends k ∪ ends l) \ {B}) ∩ ends m = ends k ∩ ends m ∪ ends l ∩ ends m := fun m hm hmk hml => by
    ext A
    simp only [mem_inter_iff, mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hA | hA, -⟩, hAm⟩
      exacts [Or.inl ⟨hA, hAm⟩, Or.inr ⟨hA, hAm⟩]
    · rintro (⟨hA, hAm⟩ | ⟨hA, hAm⟩)
      exacts [⟨⟨Or.inl hA, fun e => hB m hm hmk hml (e ▸ hAm)⟩, hAm⟩,
        ⟨⟨Or.inr hA, fun e => hB m hm hmk hml (e ▸ hAm)⟩, hAm⟩]
  refine ⟨fun m hm => ?_, fun x => ?_, fun m hm m' hm' hmm' => ?_, fun m hm A hA => ?_⟩
  · obtain ⟨hml, hm⟩ := Finset.mem_erase.1 hm
    by_cases hmk : m = k
    · subst hmk
      simpa using hnew
    · simpa [hmk] using h.kind m hm
  · obtain ⟨m, hm, hxm⟩ := h.cover x
    by_cases hmk : m = k
    · subst hmk
      exact ⟨m, Finset.mem_erase.2 ⟨hkl, hm⟩, by simp [hxm]⟩
    · by_cases hml : m = l
      · subst hml
        exact ⟨k, Finset.mem_erase.2 ⟨hkl, hk⟩, by simp [hxm]⟩
      · exact ⟨m, Finset.mem_erase.2 ⟨hml, hm⟩, by simp [hmk, hxm]⟩
  · obtain ⟨hml, hm⟩ := Finset.mem_erase.1 hm
    obtain ⟨hml', hm'⟩ := Finset.mem_erase.1 hm'
    by_cases hmk : m = k
    · subst hmk
      have hm'k : m' ≠ m := hmm'.symm
      simp only [Function.update_self, Function.update_of_ne hm'k, hends m' hm' hm'k hml']
      rw [union_inter_distrib_right, h.inter m hm m' hm' hmm', h.inter l hl m' hm' hml'.symm,
        sUnion_union]
    · by_cases hm'k : m' = k
      · subst hm'k
        simp only [Function.update_self, Function.update_of_ne hmk]
        rw [inter_comm (ends m), hends m hm hmk hml, inter_comm, union_inter_distrib_right,
          h.inter m' hm' m hm hmm'.symm, h.inter l hl m hm hml.symm, sUnion_union]
      · simp only [Function.update_of_ne hmk, Function.update_of_ne hm'k]
        exact h.inter m hm m' hm' hmm'
  · obtain ⟨hml, hm⟩ := Finset.mem_erase.1 hm
    by_cases hmk : m = k
    · subst hmk
      rw [Function.update_self] at hA
      obtain ⟨hA, hAB⟩ := hA
      rcases hA with hA | hA
      · obtain ⟨w, ⟨hw, hwm, hAw⟩, huniq⟩ := h.mate m hm A hA
        have hwl : w ≠ l := fun e => hAB (hone.le ⟨hA, e ▸ hAw⟩)
        refine ⟨w, ⟨Finset.mem_erase.2 ⟨hwl, hw⟩, hwm, by simpa [hwm] using hAw⟩, ?_⟩
        rintro y ⟨hy, hym, hAy⟩
        exact huniq y ⟨(Finset.mem_erase.1 hy).2, hym, by simpa [hym] using hAy⟩
      · obtain ⟨w, ⟨hw, hwl, hAw⟩, huniq⟩ := h.mate l hl A hA
        have hwm : w ≠ m := fun e => hAB (hone.le ⟨e ▸ hAw, hA⟩)
        refine ⟨w, ⟨Finset.mem_erase.2 ⟨hwl, hw⟩, hwm, by simpa [hwm] using hAw⟩, ?_⟩
        rintro y ⟨hy, hym, hAy⟩
        obtain ⟨hyl, hy⟩ := Finset.mem_erase.1 hy
        exact huniq y ⟨hy, hyl, by simpa [hym] using hAy⟩
    · rw [Function.update_of_ne hmk] at hA
      obtain ⟨w, ⟨hw, hwm, hAw⟩, huniq⟩ := h.mate m hm A hA
      have hAB : A ≠ B := fun e => hB m hm hmk hml (e ▸ hA)
      by_cases hw' : w = k ∨ w = l
      · refine ⟨k, ⟨Finset.mem_erase.2 ⟨hkl, hk⟩, Ne.symm hmk, ?_⟩, ?_⟩
        · rw [Function.update_self]
          rcases hw' with rfl | rfl
          exacts [⟨Or.inl hAw, hAB⟩, ⟨Or.inr hAw, hAB⟩]
        · rintro y ⟨hy, hym, hAy⟩
          obtain ⟨hyl, hyt⟩ := Finset.mem_erase.1 hy
          by_contra hyk
          rw [Function.update_of_ne hyk] at hAy
          rcases hw' with rfl | rfl
          · exact hyk (huniq y ⟨hyt, hym, hAy⟩)
          · exact hyl (huniq y ⟨hyt, hym, hAy⟩)
      · rw [not_or] at hw'
        refine ⟨w, ⟨Finset.mem_erase.2 ⟨hw'.2, hw⟩, hwm, by simpa [hw'.1] using hAw⟩, ?_⟩
        rintro y ⟨hy, hym, hAy⟩
        by_cases hyk : y = k
        · subst hyk
          rw [Function.update_self] at hAy
          rcases hAy.1 with hAy' | hAy'
          · exact huniq y ⟨hk, hym, hAy'⟩
          · exact absurd (huniq l ⟨hl, Ne.symm hml, hAy'⟩).symm hw'.2
        · exact huniq y ⟨(Finset.mem_erase.1 hy).2, hym, by simpa [hyk] using hAy⟩

/-- **A connected space cut into caps and product regions** consists of two caps with one end, or
of two product regions with the same two ends. -/
theorem IsPieceFamily.exists_two_caps_or_two_products [CompactSpace S] [Nonempty S] [T2Space X]
    [PreconnectedSpace X] [Nonempty X] {P : Set X → Set X → Prop}
    (hPc : ∀ K A, P K A → IsClosed K) (hne : ∀ K A, P K A → K.Nonempty)
    (hP : ∀ K L A B : Set X, P K A → IsProductBetween S L A B → K ∩ L = A → P (K ∪ L) B) {t : Finset ι}
    {body : ι → Set X} {ends : ι → Set (Set X)} (h : IsPieceFamily (fun _ => IsCapOrProduct S P) t body ends) :
    (∃ K L A : Set X, P K A ∧ P L A ∧ K ∪ L = univ ∧ K ∩ L = A) ∨
      ∃ K L A B : Set X, IsProductBetween S K A B ∧ IsProductBetween S L A B ∧ K ∪ L = univ ∧
        K ∩ L = A ∪ B := by
  classical
  have closed : ∀ {s : Finset ι} {body : ι → Set X} {ends : ι → Set (Set X)},
      IsPieceFamily (fun _ => IsCapOrProduct S P) s body ends →
        (∀ m ∈ s, IsClosed (body m)) ∧ ∀ m ∈ s, (body m).Nonempty := fun h => by
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · rcases h.kind m hm with ⟨A, -, hA⟩ | ⟨A, B, -, -, hAB⟩
      exacts [hPc _ _ hA, hAB.isCompact.isClosed]
    · rcases h.kind m hm with ⟨A, -, hA⟩ | ⟨A, B, -, -, e, -, he, -, -⟩
      exacts [hne _ _ hA, he ▸ range_nonempty e]
  induction hn : t.card using Nat.strong_induction_on generalizing t body ends with
  | _ n ih =>
    subst hn
    have hless : ∀ {l : ι}, l ∈ t → (t.erase l).card < t.card := fun hl => Finset.card_erase_lt_of_mem hl
    by_cases hcap : ∃ k ∈ t, ∃ A, ends k = {A} ∧ P (body k) A
    · obtain ⟨k, hk, A, hkA, hPk⟩ := hcap
      have hA : A ∈ ends k := hkA ▸ mem_singleton A
      obtain ⟨l, ⟨hl, hlk, hAl⟩, huniq⟩ := h.mate k hk A hA
      have hone : ends k ∩ ends l = {A} := by
        rw [hkA]; exact inter_eq_left.2 (singleton_subset_iff.2 hAl)
      have hint : body k ∩ body l = A := by rw [h.inter k hk l hl hlk.symm, hone, sUnion_singleton]
      rcases h.kind l hl with ⟨A', hlA, hPl⟩ | ⟨B, C, hBC, hlBC, hL⟩
      · obtain rfl : A = A' := by simpa [hlA] using hAl
        refine Or.inl ⟨_, _, A, hPk, hPl, h.union_eq_univ (closed h).1 ((closed h).2 k hk) hk hl fun m hm hmk hml => ?_, hint⟩
        rw [hkA, hlA, and_self]
        exact singleton_inter_eq_empty.2 fun hAm => hml (huniq m ⟨hm, hmk, hAm⟩)
      · obtain ⟨D, hAD, hlD, hLD⟩ : ∃ D, A ≠ D ∧ ends l = {A, D} ∧
            IsProductBetween S (body l) A D := by
          rcases (by simpa [hlBC] using hAl : A = B ∨ A = C) with rfl | rfl
          · exact ⟨C, hBC, hlBC, hL⟩
          · exact ⟨B, hBC.symm, hlBC.trans (pair_comm B A), hL.symm⟩
        refine ih _ (hless hl) (h.merge hk hl hlk.symm hA hAl hone (Or.inl ⟨D, ?_, ?_⟩)) rfl
        · rw [hkA, hlD]
          ext Z
          simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨(rfl | rfl | rfl), hZ⟩ <;> first | rfl | exact absurd rfl hZ
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hAD.symm⟩
        · exact hP _ _ A D hPk hLD hint
    · push Not at hcap
      obtain ⟨k, hk, -⟩ := h.cover (Classical.arbitrary X)
      have prod : ∀ m ∈ t, ∀ Z ∈ ends m, ∃ D, Z ≠ D ∧ ends m = {Z, D} ∧
          IsProductBetween S (body m) Z D := fun m hm Z hZ => by
        rcases h.kind m hm with ⟨A, h₁, h₂⟩ | ⟨B, C, hBC, hm', hL⟩
        · exact absurd h₂ (hcap m hm A h₁)
        · rcases (by simpa [hm'] using hZ : Z = B ∨ Z = C) with rfl | rfl
          · exact ⟨C, hBC, hm', hL⟩
          · exact ⟨B, hBC.symm, hm'.trans (pair_comm B Z), hL.symm⟩
      obtain ⟨A, B, hAB, hkAB, hK⟩ : ∃ A B, A ≠ B ∧ ends k = {A, B} ∧
          IsProductBetween S (body k) A B := by
        rcases h.kind k hk with ⟨A, h₁, h₂⟩ | hh
        exacts [absurd h₂ (hcap k hk A h₁), hh]
      have hB : B ∈ ends k := hkAB ▸ mem_insert_of_mem A rfl
      obtain ⟨l, ⟨hl, hlk, hBl⟩, huniq⟩ := h.mate k hk B hB
      obtain ⟨C, hBC, hlBC, hL⟩ := prod l hl B hBl
      by_cases hCA : C = A
      · subst hCA
        refine Or.inr ⟨_, _, C, B, hK, hL.symm,
          h.union_eq_univ (closed h).1 ((closed h).2 k hk) hk hl fun m hm hmk hml => ?_, ?_⟩
        · rw [hkAB, hlBC, pair_comm B C, and_self]
          refine eq_empty_of_forall_notMem ?_
          rintro Z ⟨(rfl | rfl), hZm⟩
          · obtain ⟨w, -, hw⟩ := h.mate k hk Z (hkAB ▸ mem_insert Z _)
            exact hml ((hw m ⟨hm, hmk, hZm⟩).trans
              (hw l ⟨hl, hlk, hlBC ▸ mem_insert_of_mem B rfl⟩).symm)
          · exact hml (huniq m ⟨hm, hmk, hZm⟩)
        · rw [h.inter k hk l hl hlk.symm, hkAB, hlBC, pair_comm B C, inter_self, sUnion_pair]
      · have hone : ends k ∩ ends l = {B} := by
          rw [hkAB, hlBC]
          ext Z
          simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hZ⟩
            · rcases hZ with hZ | hZ
              exacts [absurd hZ hAB, absurd hZ.symm hCA]
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
        refine ih _ (hless hl) (h.merge hk hl hlk.symm hB hBl hone
          (Or.inr ⟨A, C, Ne.symm hCA, ?_, hK.union hL ?_⟩)) rfl
        · rw [hkAB, hlBC]
          ext Z
          simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨((rfl | rfl) | rfl | rfl), hZ⟩
            exacts [Or.inl rfl, absurd rfl hZ, absurd rfl hZ, Or.inr rfl]
          · rintro (rfl | rfl)
            exacts [⟨Or.inl (Or.inl rfl), hAB⟩, ⟨Or.inr (Or.inr rfl), hBC.symm⟩]
        · rw [h.inter k hk l hl hlk.symm, hone, sUnion_singleton]

end NecksCaps

end
