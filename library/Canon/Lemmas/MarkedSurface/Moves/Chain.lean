/-
A state sum along a chain of crosscut moves.
-/
import Canon.Lemmas.MarkedSurface.Moves.Crosscut
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main

/-!
# A state sum along a chain of crosscut moves

Let `Λ 0, ..., Λ n` be a chain of crosscut moves of simple diagrams and `K` a simple diagram in
general position with the two ends of the chain, but not necessarily with the diagrams between.
A function `N` on subsets that does not change under one crosscut move of the second of two
diagrams in general position (in a disc whose boundary circle is in general position with the
first diagram) takes the same value on `K ∪ Λ 0` and on `K ∪ Λ n`.

The first diagram is moved instead: a chain of crosscut moves leads from `K` to a diagram `K'` in
general position with all diagrams and all boundary circles of the chain, every diagram of this
second chain being in general position with `Λ 0` and `Λ n`.  Then `N` is constant along the
second chain against `Λ 0`, along the first chain against `K'`, and along the second chain
against `Λ n`.

## Main results

* `MarkedSurface.InGeneralPosition.isGeneralAt`: sets in general position are in general position
  at every point of the first.
* `MarkedSurface.IsGeneralAt.of_inter_eq_left`: general position at a point depends only on the
  germ of the first set.
* `MarkedSurface.inter_compl_eq_of_chain`: the diagrams of a chain agree off the discs.
* `MarkedSurface.union_eq_of_chain_of`: the chain lemma, with the existence of the second chain
  and the invariance under one crosscut move as hypotheses.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- Sets in general position are in general position at every point of the first. -/
theorem InGeneralPosition.isGeneralAt {K L : Set S} (h : InGeneralPosition M K L) {x : S}
    (hx : x ∈ K) : IsGeneralAt M K L x := by
  by_cases hxL : x ∈ L
  · by_cases hxM : x ∈ M
    · obtain ⟨dirs, hne, hnorm, hstar⟩ := h.2.marked x (Or.inl hx) hxM
      exact Or.inr (Or.inr ⟨hxM, h.1.2 x ⟨hx, hxL⟩ hxM, dirs, hne, hnorm, hstar⟩)
    · exact Or.inr (Or.inl ⟨hxM, h.1.1 x ⟨hx, hxL⟩ hxM⟩)
  · exact Or.inl hxL

/-- Looking like `A` near `p` depends only on the part of the set in an open neighbourhood of
`p`. -/
private theorem planarAt_of_inter_eq {K K' U : Set S} {p : S} {A : Set ℂ}
    (hK : PlanarAt K p A) (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) :
    PlanarAt K' p A := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨hx, hxU⟩
  have h1 : x ∈ K' ↔ x ∈ K := by
    have h2 : x ∈ K ∩ U ↔ x ∈ K' ∩ U := by rw [h]
    exact ⟨fun hx' => (h2.2 ⟨hx', hxU⟩).1, fun hx' => (h2.1 ⟨hx', hxU⟩).1⟩
  exact h1.trans (hKe x hx)

/-- General position of `K` and `L` at a point depends only on the germ of `K` there: it passes
to every set which agrees with `K` on an open neighbourhood of the point. -/
theorem IsGeneralAt.of_inter_eq_left {K K' L O : Set S} {x : S} (h : IsGeneralAt M K L x)
    (hO : IsOpen O) (hx : x ∈ O) (hKK' : K ∩ O = K' ∩ O) : IsGeneralAt M K' L x := by
  have hmem : ∀ y ∈ O, (y ∈ K' ↔ y ∈ K) := fun y hy => by
    have h2 : y ∈ K ∩ O ↔ y ∈ K' ∩ O := by rw [hKK']
    exact ⟨fun hy' => (h2.2 ⟨hy', hy⟩).1, fun hy' => (h2.1 ⟨hy', hy⟩).1⟩
  rcases h with h | ⟨hxM, e, hxe, hx0, hKe, hLe⟩ | ⟨hxM, ⟨U, hU, hKL⟩, dirs, hne, hnorm, hstar⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨hxM, e.restrOpen O hO, ⟨hxe, hx⟩, hx0, ?_, ?_⟩)
    · rw [image_inter_source_eq_iff] at hKe ⊢
      exact fun y hy => (hmem y hy.2).trans (hKe y hy.1)
    · rw [image_inter_source_eq_iff] at hLe ⊢
      exact fun y hy => hLe y hy.1
  · refine Or.inr (Or.inr ⟨hxM, ⟨U ∩ O, Filter.inter_mem hU (hO.mem_nhds hx), ?_⟩, dirs, hne,
      hnorm, ?_⟩)
    · ext y
      constructor
      · rintro ⟨⟨hyK', hyL⟩, hyU, hyO⟩
        rw [← hKL]
        exact ⟨⟨(hmem y hyO).1 hyK', hyL⟩, hyU⟩
      · intro hy
        have hy' : y ∈ K ∩ L ∩ U := hKL ▸ hy
        rw [mem_singleton_iff] at hy
        exact ⟨⟨(hmem y (hy ▸ hx)).2 hy'.1.1, hy'.1.2⟩, hy'.2, hy ▸ hx⟩
    · have hU' : (K ∪ L) ∩ O = (K' ∪ L) ∩ O := by
        rw [union_inter_distrib_right, union_inter_distrib_right, hKK']
      rcases hstar with hP | ⟨hpos, hH⟩
      · exact Or.inl (planarAt_of_inter_eq hP hO hx hU')
      · exact Or.inr ⟨hpos, hH.of_inter_eq hO hx hU'⟩

/-- A closed disc is compact. -/
theorem IsDisk.isCompact {B C : Set S} (hD : IsDisk B C) : IsCompact B := by
  obtain ⟨f, hf, rfl, -⟩ := hD
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact isCompact_range hf.continuous

/-- The diagrams of a chain of crosscut moves agree off the union of the discs of the chain. -/
theorem inter_compl_eq_of_chain {n : ℕ} {Λ B C : ℕ → Set S}
    (h : ∀ i < n, IsCrosscutMove M (B i) (C i) (Λ i) (Λ (i + 1))) {i : ℕ} (hi : i ≤ n) :
    Λ i ∩ (⋃ j ∈ Finset.range n, B j)ᶜ = Λ n ∩ (⋃ j ∈ Finset.range n, B j)ᶜ := by
  have hstep : ∀ j < n, Λ j ∩ (⋃ j ∈ Finset.range n, B j)ᶜ =
      Λ (j + 1) ∩ (⋃ j ∈ Finset.range n, B j)ᶜ := by
    intro j hj
    obtain ⟨U, -, hU, hΛ⟩ := (h j hj).eqOn
    ext y
    have hiff : y ∈ (⋃ j ∈ Finset.range n, B j)ᶜ → (y ∈ Λ j ↔ y ∈ Λ (j + 1)) := by
      intro hy
      have hyB : y ∉ B j := fun hyB =>
        hy (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hyB⟩)
      have hyU : y ∈ U := hU (Or.inr hyB)
      have h2 : y ∈ Λ j ∩ U ↔ y ∈ Λ (j + 1) ∩ U := by rw [hΛ]
      exact ⟨fun hy' => (h2.1 ⟨hy', hyU⟩).1, fun hy' => (h2.2 ⟨hy', hyU⟩).1⟩
    exact ⟨fun hy => ⟨(hiff hy.2).1 hy.1, hy.2⟩, fun hy => ⟨(hiff hy.2).2 hy.1, hy.2⟩⟩
  have hall : ∀ m ≤ n, Λ 0 ∩ (⋃ j ∈ Finset.range n, B j)ᶜ =
      Λ m ∩ (⋃ j ∈ Finset.range n, B j)ᶜ := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun hm => (ih (Nat.le_of_succ_le hm)).trans (hstep m hm)
  exact (hall i hi).symm.trans (hall n le_rfl)

/-- **The chain lemma.**  Let `N` be a function on subsets which does not change under a crosscut
move of the second of two simple diagrams in general position, in a disc whose boundary circle is
in general position with the first diagram and passes through no common point (`hdisc`).  Then
`N` does not change along a chain of crosscut moves of the second diagram, as soon as the first
diagram is in general position with the two ends of the chain.

The other hypothesis is a statement about crosscut moves which is proved elsewhere: a simple
diagram is moved into general position with finitely many others by crosscut moves (`hsgp`). -/
theorem union_eq_of_chain_of [T2Space S] (hM : M.Finite) {Y : Type*} {N : Set S → Y}
    (hsgp : ∀ {K : Set S}, IsSimpleDiagram M K → ∀ {Xs Ps : Set (Set S)}, Xs.Finite →
      (∀ X ∈ Xs, IsSimpleDiagram M X) → Ps ⊆ Xs → (∀ X ∈ Ps, InGeneralPosition M K X) →
      ∀ {F U Q : Set S}, F.Finite → F ⊆ U → IsOpen U → Disjoint U M → IsCompact Q → Q ⊆ U →
      (∀ X ∈ Xs, ∀ x ∈ K, x ∉ Q → IsGeneralAt M K X x) →
      ∃ (n : ℕ) (κ : ℕ → Set S), κ 0 = K ∧
        (∀ i < n, ∃ B C, IsCrosscutMove M B C (κ i) (κ (i + 1)) ∧ B ⊆ U ∧
          ∀ X ∈ Ps, InGeneralPosition M X C ∧ X ∩ κ i ∩ C = ∅) ∧
        (∀ i ≤ n, ∀ X ∈ Ps, InGeneralPosition M (κ i) X) ∧
        (∀ X ∈ Xs, InGeneralPosition M (κ n) X) ∧ Disjoint (κ n) F)
    (hdisc : ∀ {K L L' B C : Set S}, IsSimpleDiagram M K → IsSimpleDiagram M L →
      IsSimpleDiagram M L' → IsCrosscutMove M B C L L' → InGeneralPosition M K L →
      InGeneralPosition M K L' → InGeneralPosition M K C → K ∩ L ∩ C = ∅ →
      N (K ∪ L) = N (K ∪ L'))
    {K : Set S} (hK : IsSimpleDiagram M K) {n : ℕ} {Λ : ℕ → Set S}
    (hΛ : IsSimpleDiagram M (Λ 0))
    (hchain : ∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1)))
    (h0 : InGeneralPosition M K (Λ 0)) (hn : InGeneralPosition M K (Λ n)) :
    N (K ∪ Λ 0) = N (K ∪ Λ n) := by
  classical
  -- the discs and circles of the chain
  have hex : ∀ i, ∃ BC : Set S × Set S,
      i < n → IsCrosscutMove M BC.1 BC.2 (Λ i) (Λ (i + 1)) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨B, C, h⟩ := hchain i hi
      exact ⟨(B, C), fun _ => h⟩
    · exact ⟨(∅, ∅), fun h => absurd h hi⟩
  choose BC hBC using hex
  set B : ℕ → Set S := fun i => (BC i).1 with hB
  set C : ℕ → Set S := fun i => (BC i).2 with hC
  have hmove : ∀ i < n, IsCrosscutMove M (B i) (C i) (Λ i) (Λ (i + 1)) := hBC
  -- the diagrams of the chain are simple
  have hΛs : ∀ i ≤ n, IsSimpleDiagram M (Λ i) := by
    intro i
    induction i with
    | zero => exact fun _ => hΛ
    | succ i ih => exact fun hi => (hmove i hi).isSimpleDiagram (ih (Nat.le_of_succ_le hi))
  -- the data of the general position statement
  set Q : Set S := ⋃ j ∈ Finset.range n, B j with hQ
  have hQc : IsCompact Q :=
    (Finset.range n).isCompact_biUnion fun j hj =>
      (hmove j (Finset.mem_range.1 hj)).isDisk.isCompact
  have hQM : Q ⊆ Mᶜ := by
    intro y hy hyM
    obtain ⟨j, hj, hyB⟩ := mem_iUnion₂.1 hy
    exact disjoint_left.1 (hmove j (Finset.mem_range.1 hj)).disjoint hyB hyM
  have hCB : ∀ i < n, C i ⊆ B i := fun i hi => (hmove i hi).isDisk.circle_subset_disc
  have hCQ : ∀ i < n, C i ⊆ Q := fun i hi y hy =>
    mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, hCB i hi hy⟩
  set Xs : Set (Set S) := Λ '' Iic n ∪ C '' Iio n with hXs
  set F : Set S := ⋃ j ∈ Finset.range n, Λ j ∩ C j with hF
  have hXsfin : Xs.Finite := ((finite_Iic n).image _).union ((finite_Iio n).image _)
  have hXss : ∀ X ∈ Xs, IsSimpleDiagram M X := by
    rintro X (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact hΛs i (mem_Iic.1 hi)
    · exact (hmove i (mem_Iio.1 hi)).isDisk.isSimpleDiagram (hmove i (mem_Iio.1 hi)).chart
        (hmove i (mem_Iio.1 hi)).disjoint
  have hPs : ({Λ 0, Λ n} : Set (Set S)) ⊆ Xs := by
    rintro X (rfl | rfl)
    · exact Or.inl ⟨0, mem_Iic.2 (Nat.zero_le n), rfl⟩
    · exact Or.inl ⟨n, mem_Iic.2 le_rfl, rfl⟩
  have hP : ∀ X ∈ ({Λ 0, Λ n} : Set (Set S)), InGeneralPosition M K X := by
    rintro X (rfl | rfl)
    · exact h0
    · exact hn
  have hFfin : F.Finite := by
    refine (Finset.range n).finite_toSet.biUnion fun j hj => ?_
    obtain ⟨a, b, -, hab, -⟩ := (hmove j (Finset.mem_range.1 hj)).arcs
    rw [hab]
    exact toFinite _
  have hFU : F ⊆ Mᶜ := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
    exact hQM (hCQ j (Finset.mem_range.1 hj) hyj.2)
  have hgen : ∀ X ∈ Xs, ∀ x ∈ K, x ∉ Q → IsGeneralAt M K X x := by
    rintro X (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) x hxK hxQ
    · exact (hn.isGeneralAt hxK).of_inter_eq hQc.isClosed.isOpen_compl hxQ
        (inter_compl_eq_of_chain hmove (mem_Iic.1 hi)).symm
    · exact isGeneralAt_of_notMem M K fun hxC => hxQ (hCQ i (mem_Iio.1 hi) hxC)
  obtain ⟨r, κ, hκ0, hκmove, hκP, hκX, hκF⟩ :=
    hsgp hK hXsfin hXss hPs hP hFfin hFU hM.isClosed.isOpen_compl disjoint_compl_left hQc hQM
      hgen
  -- the diagrams of the second chain are simple
  have hκs : ∀ j ≤ r, IsSimpleDiagram M (κ j) := by
    intro j
    induction j with
    | zero => exact fun _ => hκ0 ▸ hK
    | succ j ih =>
      intro hj
      obtain ⟨B', C', hmv, -, -⟩ := hκmove j hj
      exact hmv.isSimpleDiagram (ih (Nat.le_of_succ_le hj))
  -- along the second chain against an end of the first
  have hends : ∀ X ∈ ({Λ 0, Λ n} : Set (Set S)), N (X ∪ K) = N (X ∪ κ r) := by
    intro X hX
    have hXs' : IsSimpleDiagram M X := hXss X (hPs hX)
    have hall : ∀ j ≤ r, N (X ∪ κ 0) = N (X ∪ κ j) := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro hj
        obtain ⟨B', C', hmv, -, hXC⟩ := hκmove j hj
        have hj' : j ≤ r := Nat.le_of_succ_le hj
        exact (ih hj').trans (hdisc hXs' (hκs j hj') (hκs (j + 1) hj) hmv
          (inGeneralPosition_comm.1 (hκP j hj' X hX))
          (inGeneralPosition_comm.1 (hκP (j + 1) hj X hX)) (hXC X hX).1 (hXC X hX).2)
    rw [← hκ0]
    exact hall r le_rfl
  -- along the first chain against the end of the second
  have hmid : ∀ i ≤ n, N (κ r ∪ Λ 0) = N (κ r ∪ Λ i) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      have hi' : i ≤ n := Nat.le_of_succ_le hi
      have hempty : κ r ∩ Λ i ∩ C i = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        exact disjoint_left.1 hκF hy.1.1
          (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, hy.1.2, hy.2⟩)
      exact (ih hi').trans (hdisc (hκs r le_rfl) (hΛs i hi') (hΛs (i + 1) hi) (hmove i hi)
        (hκX _ (Or.inl ⟨i, mem_Iic.2 hi', rfl⟩)) (hκX _ (Or.inl ⟨i + 1, mem_Iic.2 hi, rfl⟩))
        (hκX _ (Or.inr ⟨i, mem_Iio.2 hi, rfl⟩)) hempty)
  calc N (K ∪ Λ 0) = N (Λ 0 ∪ K) := by rw [union_comm]
    _ = N (Λ 0 ∪ κ r) := hends _ (Or.inl rfl)
    _ = N (κ r ∪ Λ 0) := by rw [union_comm]
    _ = N (κ r ∪ Λ n) := hmid n le_rfl
    _ = N (Λ n ∪ κ r) := by rw [union_comm]
    _ = N (Λ n ∪ K) := (hends _ (Or.inr rfl)).symm
    _ = N (K ∪ Λ n) := by rw [union_comm]

end MarkedSurface
