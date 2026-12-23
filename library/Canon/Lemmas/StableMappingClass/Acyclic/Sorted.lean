/-
Acyclicity in sorted chains.
-/
import Canon.Lemmas.StableMappingClass.Acyclic.Chains

/-!
# Sorted chains

A relation that is a strict linear order on every face picks one list for each face. The chains
on these lists form the oriented chain complex, that of the semi-simplicial set of ordered faces;
`Acyclic.exists_sorted` says that it is exact in the lengths of acyclicity.
-/

namespace StableMappingClass.Acyclic

variable {V : Type*} (r : V → V → Prop) [DecidableRel r] [DecidableEq V]

/-- A relation is a strict linear order on every face of `K`. -/
structure OrdersFaces (K : Set (Finset V)) : Prop where
  irrefl : ∀ s ∈ K, ∀ a ∈ s, ¬ r a a
  trans : ∀ s ∈ K, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, r a b → r b c → r a c
  total : ∀ s ∈ K, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b ∨ r b a

/-- Insert a vertex in a sorted list, with a sign for each step and zero for a repetition. -/
noncomputable def insertSorted (a : V) : List V → (List V →₀ ℤ)
  | [] => Finsupp.single [a] 1
  | b :: l => if a = b then 0 else if r a b then Finsupp.single (a :: b :: l) 1
      else - cone b (insertSorted a l)

/-- The sorting of a list, with the sign of the permutation, and zero for a repetition. -/
noncomputable def sortList : List V → (List V →₀ ℤ)
  | [] => Finsupp.single [] 1
  | a :: l => Finsupp.linearCombination ℤ (insertSorted r a) (sortList l)

variable {r} {K : Set (Finset V)}

/-- Inserting a vertex in a sorted list of a face gives sorted lists. -/
theorem insertSorted_mem (h : OrdersFaces r K) {s : Finset V} (hs : s ∈ K) {a : V} (ha : a ∈ s)
    {l : List V} (hls : ∀ v ∈ l, v ∈ s) (hl : l.Pairwise r) :
    insertSorted r a l ∈ Finsupp.supported ℤ ℤ
      {t | t.Pairwise r ∧ t.length = l.length + 1 ∧ ∀ v, v ∈ t ↔ v = a ∨ v ∈ l} := by
  induction l with
  | nil =>
    refine Finsupp.single_mem_supported ℤ 1 ?_
    exact ⟨List.pairwise_singleton _ _, rfl, by simp⟩
  | cons b l ih =>
    have hl' := List.pairwise_cons.1 hl
    have hb : b ∈ s := hls b (by simp)
    rw [insertSorted]
    split_ifs with hab hr
    · exact zero_mem _
    · refine Finsupp.single_mem_supported ℤ 1 ?_
      refine ⟨List.pairwise_cons.2 ⟨fun c hc => ?_, hl⟩, rfl, by simp⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hr
      · exact h.trans s hs a ha b hb c (hls c (by simp [hc])) hr (hl'.1 c hc)
    · refine neg_mem (cone_mem (fun t ht => ?_) (ih (fun v hv => hls v (by simp [hv])) hl'.2))
      refine ⟨List.pairwise_cons.2 ⟨fun c hc => ?_, ht.1⟩, by simp [ht.2.1], fun v => ?_⟩
      · rcases (ht.2.2 c).1 hc with rfl | hc
        · exact (h.total s hs c ha b hb hab).resolve_left hr
        · exact hl'.1 c hc
      · simp only [List.mem_cons, ht.2.2 v]
        tauto

/-- Sorting a list of a face gives sorted lists with the same vertices. -/
theorem sortList_mem (h : OrdersFaces r K) {s : Finset V} (hs : s ∈ K) {l : List V}
    (hls : ∀ v ∈ l, v ∈ s) :
    sortList r l ∈ Finsupp.supported ℤ ℤ
      {t | t.Pairwise r ∧ t.length = l.length ∧ ∀ v, v ∈ t ↔ v ∈ l} := by
  induction l with
  | nil =>
    refine Finsupp.single_mem_supported ℤ 1 ?_
    exact ⟨List.Pairwise.nil, rfl, fun _ => Iff.rfl⟩
  | cons a l ih =>
    refine map_mem (Finsupp.linearCombination ℤ (insertSorted r a)) (fun t ht => ?_)
      (ih fun v hv => hls v (by simp [hv]))
    rw [Finsupp.linearCombination_single, one_smul]
    refine Finsupp.supported_mono ?_ (insertSorted_mem h hs (hls a (by simp))
      (fun v hv => hls v (List.mem_cons_of_mem _ ((ht.2.2 v).1 hv))) ht.1)
    rintro u ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, by simp [h₂, ht.2.1], fun v => by simp [h₃, ht.2.2]⟩

/-- The boundary of an insertion into a sorted list. -/
theorem bd_insertSorted (h : OrdersFaces r K) {s : Finset V} (hs : s ∈ K) {a : V} (ha : a ∈ s)
    {l : List V} (hls : ∀ v ∈ l, v ∈ s) (hl : l.Pairwise r) :
    bd (insertSorted r a l) = Finsupp.single l 1 -
      Finsupp.linearCombination ℤ (insertSorted r a) (bdList l) := by
  induction l with
  | nil => simp [insertSorted, bd_single, bdList]
  | cons b l ih =>
    have hl' := List.pairwise_cons.1 hl
    have hb : b ∈ s := hls b (by simp)
    have hlt : ∀ c ∈ l, c ∈ s := fun c hc => hls c (by simp [hc])
    -- a vertex at most `b` is inserted at the front of any sublist of the tail
    have hfront : a = b ∨ r a b → ∀ t : List V, t ⊆ l →
        insertSorted r a t = Finsupp.single (a :: t) 1 := by
      intro hab t ht
      cases t with
      | nil => rfl
      | cons c t =>
        have hc : c ∈ l := ht List.mem_cons_self
        have hac : r a c := hab.elim (fun e => e ▸ hl'.1 c hc)
          fun e => h.trans s hs a ha b hb c (hlt c hc) e (hl'.1 c hc)
        rw [insertSorted, if_neg (fun e : a = c => h.irrefl s hs a ha (by
          subst e; exact hac)), if_pos hac]
    rw [insertSorted, bdList]
    split_ifs with hab hr
    · subst hab
      rw [map_zero, map_sub, Finsupp.linearCombination_single, one_smul,
        hfront (Or.inl rfl) l (fun _ => id)]
      have : Finsupp.linearCombination ℤ (insertSorted r a) (cone a (bdList l)) = 0 :=
        map_congr (f := Finsupp.linearCombination ℤ (insertSorted r a) ∘ₗ cone a) (g := 0)
          (fun t _ => by simp [Finsupp.linearCombination_single, insertSorted]) (bdList_mem l)
      simp [this]
    · rw [bd_single, one_smul, bdList, map_sub, Finsupp.linearCombination_single, one_smul,
        hfront (Or.inr hr) l (fun _ => id)]
      have : Finsupp.linearCombination ℤ (insertSorted r a) (cone b (bdList l)) =
          cone a (cone b (bdList l)) :=
        map_congr (f := Finsupp.linearCombination ℤ (insertSorted r a) ∘ₗ cone b)
          (g := cone a ∘ₗ cone b)
          (fun t _ => by simp [Finsupp.linearCombination_single, insertSorted, hab, hr])
          (bdList_mem l)
      rw [this, bdList, map_sub, cone_single]
    · rw [map_neg, bd_cone, ih (fun v hv => hls v (by simp [hv])) hl'.2, map_sub,
        map_sub, Finsupp.linearCombination_single, one_smul]
      have : Finsupp.linearCombination ℤ (insertSorted r a) (cone b (bdList l)) =
          - cone b (Finsupp.linearCombination ℤ (insertSorted r a) (bdList l)) :=
        LinearMap.congr_fun (hom_ext
          (f := Finsupp.linearCombination ℤ (insertSorted r a) ∘ₗ cone b)
          (g := -(cone b ∘ₗ Finsupp.linearCombination ℤ (insertSorted r a))) fun t => by
            simp [Finsupp.linearCombination_single, insertSorted, hab, hr]) _
      rw [this, cone_single]
      abel

/-- Sorting is a chain map on the lists of a face. -/
theorem bd_sortList (h : OrdersFaces r K) {s : Finset V} (hs : s ∈ K) {l : List V}
    (hls : ∀ v ∈ l, v ∈ s) :
    bd (sortList r l) = Finsupp.linearCombination ℤ (sortList r) (bdList l) := by
  induction l with
  | nil => simp [sortList, bdList]
  | cons a l ih =>
    have hls' : ∀ v ∈ l, v ∈ s := fun v hv => hls v (by simp [hv])
    rw [sortList, bdList, map_sub, Finsupp.linearCombination_single, one_smul]
    have h1 := map_congr
      (f := bd ∘ₗ Finsupp.linearCombination ℤ (insertSorted r a))
      (g := LinearMap.id - Finsupp.linearCombination ℤ (insertSorted r a) ∘ₗ bd)
      (fun t ht => by
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
          Finsupp.linearCombination_single, one_smul, bd_single]
        exact bd_insertSorted h hs (hls a (by simp)) (fun v hv => hls' v ((ht.2.2 v).1 hv)) ht.1)
      (sortList_mem h hs hls')
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h1
    rw [h1, ih hls']
    congr 1
    exact LinearMap.congr_fun (hom_ext
      (f := Finsupp.linearCombination ℤ (insertSorted r a) ∘ₗ
        Finsupp.linearCombination ℤ (sortList r))
      (g := Finsupp.linearCombination ℤ (sortList r) ∘ₗ cone a)
      fun t => by simp [Finsupp.linearCombination_single, sortList]) _

/-- A sorted list is left alone by sorting. -/
theorem sortList_eq_self (h : OrdersFaces r K) {l : List V} (hlK : l.toFinset ∈ K)
    (hl : l.Pairwise r) : sortList r l = Finsupp.single l 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hl' := List.pairwise_cons.1 hl
    have hfront : insertSorted r a l = Finsupp.single (a :: l) 1 := by
      cases l with
      | nil => rfl
      | cons b l =>
        have hab := hl'.1 b List.mem_cons_self
        rw [insertSorted, if_neg (fun e : a = b => h.irrefl _ hlK a (by simp) (by
          subst e; exact hab)), if_pos hab]
    suffices hrec : sortList r l = Finsupp.single l 1 by
      rw [sortList, hrec, Finsupp.linearCombination_single, one_smul, hfront]
    clear ih hfront
    have key : ∀ t : List V, t.Pairwise r → (∀ v ∈ t, v ∈ (a :: l).toFinset) →
        sortList r t = Finsupp.single t 1 := by
      intro t
      induction t with
      | nil => intros; rfl
      | cons c t iht =>
        intro ht hts
        have ht' := List.pairwise_cons.1 ht
        rw [sortList, iht ht'.2 (fun v hv => hts v (by simp [hv])),
          Finsupp.linearCombination_single, one_smul]
        cases t with
        | nil => rfl
        | cons b t =>
          have hcb := ht'.1 b List.mem_cons_self
          rw [insertSorted, if_neg (fun e : c = b => h.irrefl _ hlK c (hts c (by simp)) (by
            subst e; exact hcb)), if_pos hcb]
    exact key l hl'.2 (fun v hv => by simp [hv])

/-- **Exactness of sorted chains.** In an acyclic complex whose faces are ordered by `r`, a
cycle of sorted lists is the boundary of a chain of sorted lists. -/
theorem exists_sorted {m : ℕ} (hKm : Acyclic K m) (h : OrdersFaces r K)
    {k : ℕ} (hk : k < m) {z : List V →₀ ℤ}
    (hz : z ∈ Finsupp.supported ℤ ℤ
      {l : List V | l.Pairwise r ∧ l.length = k ∧ l.toFinset ∈ K})
    (hbd : bd z = 0) :
    ∃ y ∈ Finsupp.supported ℤ ℤ
      {l : List V | l.Pairwise r ∧ l.length = k + 1 ∧ l.toFinset ∈ K}, bd y = z := by
  obtain ⟨y, hy, hyz⟩ := hKm k hk z
    (Finsupp.supported_mono (fun l hl => hl.2) hz) hbd
  refine ⟨Finsupp.linearCombination ℤ (sortList r) y, map_mem _ (fun l hl => ?_) hy, ?_⟩
  · rw [Finsupp.linearCombination_single, one_smul]
    refine Finsupp.supported_mono ?_ (sortList_mem h hl.2 fun v hv => List.mem_toFinset.2 hv)
    rintro t ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂.trans hl.1, ?_⟩
    have : t.toFinset = l.toFinset := by ext v; simpa using h₃ v
    rw [this]; exact hl.2
  · have h1 := map_congr (f := bd ∘ₗ Finsupp.linearCombination ℤ (sortList r))
      (g := Finsupp.linearCombination ℤ (sortList r) ∘ₗ bd)
      (fun l hl => by
        simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, bd_single]
        exact bd_sortList h hl.2 fun v hv => List.mem_toFinset.2 hv) hy
    simp only [LinearMap.comp_apply, hyz] at h1
    rw [h1]
    exact map_congr (g := LinearMap.id) (fun l hl => by
      rw [Finsupp.linearCombination_single, one_smul]
      exact sortList_eq_self h hl.2.2 hl.1) hz

end StableMappingClass.Acyclic
