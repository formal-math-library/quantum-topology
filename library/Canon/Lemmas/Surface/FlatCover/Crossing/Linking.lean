/-
A chain from one side of a leaf to the other separates the two ends of the leaf.
-/
import Canon.Lemmas.Surface.FlatCover.SideOrder
import Canon.Lemmas.Surface.FlatCover.Parity.Side
import Canon.Lemmas.Surface.FlatCover.Crossing.Middle
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Linking

A chain of pieces which at its two ends lies on the two sides of a horizontal leaf `l`, and
between two vertical leaves crossing `l`, crosses `l` an odd number of times.  So its side
function differs at the two ends of `l`.  On the half plane beyond either vertical leaf that
function is, up to a sign, the one of a closed finite chain, so it is constant outside a compact
set.  Hence every connected set that reaches far into both half planes meets the chain.

* `Surface.FlatCover.even_ends_of_chain`: a chain is a cycle.
* `Surface.FlatCover.Linked.inter_nonempty`: the linking.
-/

open Filter Topology Set

namespace Surface.FlatCover

variable {X ι : Type*}

/-- In a family in which a bijection carries each end to the next start every point is the end
of an even number of pieces. -/
theorem even_ends_of_chain {g : ι → ℝ → X} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (next : ι ≃ ι)
    (h : ∀ i, g i (a i) = g (next i) 0) (x : X) : Even (ends g a x) := by
  have h1 : {p ∈ passages g a x | p.2 = 0}.ncard = {i | g i 0 = x}.ncard := by
    refine Set.ncard_congr (fun p _ => p.1) (fun p hp => by simpa [← hp.2] using hp.1.2) ?_
      fun i hi => ⟨(i, 0), ⟨⟨⟨le_rfl, ha i⟩, hi⟩, rfl⟩, rfl⟩
    rintro ⟨i, t⟩ ⟨j, s⟩ hp hq (rfl : i = j)
    simp [show t = 0 from hp.2, show s = 0 from hq.2]
  have h2 : {p ∈ passages g a x | p.2 = a p.1}.ncard = {i | g i 0 = x}.ncard := by
    refine Set.ncard_congr (fun p _ => next p.1) (fun p hp => ?_) ?_ fun i hi => ?_
    · show g (next p.1) 0 = x
      rw [← h, ← hp.2, hp.1.2]
    · rintro ⟨i, t⟩ ⟨j, s⟩ hp hq hij
      obtain rfl : i = j := next.injective hij
      simp [show t = a i from hp.2, show s = a i from hq.2]
    · refine ⟨(next.symm i, a (next.symm i)), ⟨⟨⟨ha _, le_rfl⟩, ?_⟩, rfl⟩, by simp⟩
      simpa [h] using hi
  exact ⟨_, by rw [ends, h1, h2]⟩

variable [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X] {D : FlatCover G X}

/-- The configuration: a leaf `l` with sides `U` and `V`, two sets `L₀`, `L₁` with inner sides
`I₀`, `I₁` and outer sides `O₀`, `O₁`, and a chain `g` of pieces. -/
structure Linked (D : FlatCover G X) (l : ℝ → X) (U V L₀ I₀ O₀ L₁ I₁ O₁ : Set X)
    (g : ℤ → ℝ → X) (a : ℤ → ℝ) : Prop where
  continuous : Continuous l
  isHSeg : D.IsHSeg l univ
  sides : IsSidePair (range l) U V
  sides₀ : IsSidePair L₀ I₀ O₀
  sides₁ : IsSidePair L₁ I₁ O₁
  cover : I₀ ∪ I₁ = univ
  isPieces : D.IsPieces g a
  chain : ∀ n, g n (a n) = g (n + 1) 0
  corner : ∀ n, g n 0 ∉ range l
  cross : ∀ n t, t ∈ Icc 0 (a n) → g n t ∈ range l → (g n 0 ∈ U ↔ g n (a n) ∈ V) ∧
    ∀ t' ∈ Icc 0 (a n), g n t' ∈ range l → t' = t
  ends_chain : ∃ N : ℤ, (∀ n ≥ N, g n '' Icc 0 (a n) ⊆ U ∩ (I₀ ∩ I₁)) ∧
    ∀ n < -N, g n '' Icc 0 (a n) ⊆ V ∩ (I₀ ∩ I₁)
  ends_leaf : ∀ C : Set X, IsCompact C →
    ∃ T : ℝ, ∀ t ≥ T, l (-t) ∈ O₀ \ C ∧ l t ∈ O₁ \ C

/-- The facts on side functions used by the linking: the count along a leaf, the constancy far
away of the side of a finite cycle, and paths of pieces in open connected sets. -/
structure ParityFacts (D : FlatCover G X) : Prop where
  count : ∀ (g : ℤ → ℝ → X) (a : ℤ → ℝ) (f : X → ℤˣ) (l : ℝ → X) (T : ℝ), D.IsPieces g a →
    D.IsSideOn g a f univ → D.IsHSeg l univ → 0 ≤ T →
    {p : ℤ × ℝ | p.2 ∈ Icc 0 (a p.1) ∧ g p.1 p.2 ∈ l '' Icc (-T) T}.Finite →
    (∀ n, g n 0 ∉ l '' Icc (-T) T) → (∀ n, g n (a n) ∉ l '' Icc (-T) T) →
    l (-T) ∉ pieceSet g a → l T ∉ pieceSet g a →
    f (l T) =
      (-1) ^ {p : ℤ × ℝ | p.2 ∈ Icc 0 (a p.1) ∧ g p.1 p.2 ∈ l '' Icc (-T) T}.ncard * f (l (-T))
  constant_far : ∀ (k : ℕ) (g : Fin k → ℝ → X) (a : Fin k → ℝ) (f : X → ℤˣ), D.IsPieces g a →
    (∀ x, Even (ends g a x)) → D.IsSideOn g a f univ →
    ∃ (C : Set X) (c : ℤˣ), IsCompact C ∧ pieceSet g a ⊆ C ∧ ∀ x ∉ C, f x = c
  exists_path : ∀ W : Set X, IsOpen W → IsPreconnected W → ∀ y ∈ W, ∀ z ∈ W,
    (∃ e ∈ D.charts, y ∈ e.source) → (∃ e ∈ D.charts, z ∈ e.source) →
    ∃ (m : ℕ) (g : Fin (m + 1) → ℝ → X) (a : Fin (m + 1) → ℝ), D.IsPieces g a ∧
      g 0 0 = y ∧ g (Fin.last m) (a (Fin.last m)) = z ∧
      (∀ i : Fin m, g i.castSucc (a i.castSucc) = g i.succ 0) ∧ pieceSet g a ⊆ W

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  {l : ℝ → X} {U V L₀ I₀ O₀ L₁ I₁ O₁ : Set X} {g : ℤ → ℝ → X} {a : ℤ → ℝ}

omit [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **The chain crosses the leaf oddly.** The side function of the chain differs at the two
distant ends of the leaf. -/
theorem Linked.side_ne (h : D.Linked l U V L₀ I₀ O₀ L₁ I₁ O₁ g a) (B : D.ParityFacts)
    {f : X → ℤˣ} (hf : D.IsSideOn g a f univ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, f (l T) ≠ f (l (-T)) := by
  classical
  obtain ⟨N₁, hpos₁, hneg₁⟩ := h.ends_chain
  set N := max N₁ 0
  have hpos : ∀ n ≥ N, g n '' Icc 0 (a n) ⊆ U ∩ (I₀ ∩ I₁) := fun n hn =>
    hpos₁ n ((le_max_left _ _).trans hn)
  have hneg : ∀ n < -N, g n '' Icc 0 (a n) ⊆ V ∩ (I₀ ∩ I₁) := fun n hn =>
    hneg₁ n (hn.trans_le (neg_le_neg (le_max_left _ _)))
  set C₀ := ⋃ n ∈ Finset.Ico (-N) N, g n '' Icc 0 (a n)
  have hC₀ : IsCompact C₀ := (Finset.Ico (-N) N).isCompact_biUnion fun n _ =>
    isCompact_Icc.image_of_continuousOn (h.isPieces.continuousOn n)
  obtain ⟨T₀, hT₀⟩ := h.ends_leaf C₀ hC₀
  refine ⟨max T₀ 0, fun T hT => ?_⟩
  have hT0 : 0 ≤ T := (le_max_right _ _).trans hT
  have hTl : T₀ ≤ T := (le_max_left _ _).trans hT
  have hzero : ∀ n, (0 : ℝ) ∈ Icc 0 (a n) := fun n => ⟨le_rfl, (h.isPieces.length_pos n).le⟩
  have hlast : ∀ n, a n ∈ Icc (0 : ℝ) (a n) := fun n => ⟨(h.isPieces.length_pos n).le, le_rfl⟩
  -- all the meetings are in the window
  have hwin : ∀ n t, t ∈ Icc 0 (a n) → g n t ∈ range l →
      n ∈ Finset.Ico (-N) N ∧ g n t ∈ l '' Icc (-T) T := by
    intro n t ht hgt
    have hn : n ∈ Finset.Ico (-N) N := by
      simp only [Finset.mem_Ico]
      by_contra hc
      rcases not_and_or.1 hc with hn | hn
      · exact h.sides.symm.notMem_of_mem_left (hneg n (not_le.1 hn) ⟨t, ht, rfl⟩).1 hgt
      · exact h.sides.notMem_of_mem_left (hpos n (not_lt.1 hn) ⟨t, ht, rfl⟩).1 hgt
    refine ⟨hn, ?_⟩
    obtain ⟨s, hs⟩ := hgt
    refine ⟨s, ?_, hs⟩
    have hmem : g n t ∈ C₀ := mem_iUnion₂.2 ⟨n, hn, t, ht, rfl⟩
    by_contra hsT
    rcases not_and_or.1 hsT with hs' | hs'
    · have := (hT₀ (-s) (by linarith [not_le.1 hs'])).1.2
      rw [neg_neg, hs] at this
      exact this hmem
    · have := (hT₀ s (by linarith [not_le.1 hs'])).2.2
      rw [hs] at this
      exact this hmem
  have hoff : l (-T) ∉ pieceSet g a ∧ l T ∉ pieceSet g a := by
    constructor <;> intro hm <;> obtain ⟨n, t, ht, e⟩ := mem_iUnion.1 hm <;>
      obtain ⟨hn, -⟩ := hwin n t ht (e ▸ mem_range_self _)
    · exact (hT₀ T hTl).1.2 (mem_iUnion₂.2 ⟨n, hn, t, ht, e⟩)
    · exact (hT₀ T hTl).2.2 (mem_iUnion₂.2 ⟨n, hn, t, ht, e⟩)
  set H := (Finset.Ico (-N) N).filter fun n => ∃ t ∈ Icc 0 (a n), g n t ∈ range l
  set P := {p : ℤ × ℝ | p.2 ∈ Icc 0 (a p.1) ∧ g p.1 p.2 ∈ l '' Icc (-T) T}
  have hinj : InjOn Prod.fst P := by
    rintro ⟨n, t⟩ hp ⟨n', t'⟩ hq (rfl : n = n')
    rw [(h.cross n t' hq.1 (image_subset_range _ _ hq.2)).2 t hp.1 (image_subset_range _ _ hp.2)]
  have himage : Prod.fst '' P = ↑H := by
    ext n
    simp only [H, mem_image, Finset.coe_filter, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨n, t⟩, hp, rfl⟩
      exact ⟨(hwin n t hp.1 (image_subset_range _ _ hp.2)).1, t, hp.1, image_subset_range _ _ hp.2⟩
    · rintro ⟨-, t, ht, hl⟩
      exact ⟨(n, t), ⟨ht, (hwin n t ht hl).2⟩, rfl⟩
  have hcount := B.count g a f l T h.isPieces hf h.isHSeg hT0
    (Finite.of_finite_image (himage ▸ H.finite_toSet) hinj)
    (fun n hm => h.corner n (image_subset_range _ _ hm))
    (fun n hm => h.corner (n + 1) (h.chain n ▸ image_subset_range _ _ hm)) hoff.1 hoff.2
  have hcard : P.ncard = H.card := by
    rw [← hinj.ncard_image, himage, Set.ncard_coe_finset]
  -- the changes of side along the chain
  let χ : ℤ → ℤˣ := fun n => if g n 0 ∈ U then 1 else -1
  have hflip : ∀ n, χ (n + 1) =
      (if ∃ t ∈ Icc 0 (a n), g n t ∈ range l then -1 else 1) * χ n := fun n => by
    split_ifs with hn
    · obtain ⟨t, ht, htl⟩ := hn
      have h1 := (h.cross n t ht htl).1
      have h2 : g n (a n) ∈ U ∪ V := by
        rw [h.sides.union_eq, h.chain n]
        exact h.corner (n + 1)
      by_cases hU : g n 0 ∈ U
      · have h3 : g (n + 1) 0 ∉ U := fun h' =>
          disjoint_left.1 h.sides.disjoint h' (h.chain n ▸ h1.1 hU)
        simp [χ, hU, h3]
      · have h3 : g (n + 1) 0 ∈ U := h.chain n ▸ h2.resolve_right (mt h1.2 hU)
        simp [χ, hU, h3]
    · push Not at hn
      have hiff : g n 0 ∈ U ↔ g (n + 1) 0 ∈ U := by
        have hC : IsPreconnected (g n '' Icc 0 (a n)) :=
          isPreconnected_Icc.image _ (h.isPieces.continuousOn n)
        have hd : Disjoint (g n '' Icc 0 (a n)) (range l) :=
          disjoint_left.2 fun x ⟨t, ht, e⟩ hx => hn t ht (e ▸ hx)
        rw [← h.chain n]
        exact ⟨fun hu => h.sides.subset_of_mem hC hd ⟨0, hzero n, rfl⟩ hu ⟨a n, hlast n, rfl⟩,
          fun hu => h.sides.subset_of_mem hC hd ⟨a n, hlast n, rfl⟩ hu ⟨0, hzero n, rfl⟩⟩
      simp [χ, hiff]
  have htel : ∀ k : ℕ, χ (-N + k) = (-1) ^ ((Finset.Ico (-N) (-N + k)).filter
      fun n => ∃ t ∈ Icc 0 (a n), g n t ∈ range l).card * χ (-N) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, hflip, ih,
        ← Finset.insert_Ico_right_eq_Ico_add_one (by omega), Finset.filter_insert]
      by_cases hk : ∃ t ∈ Icc 0 (a (-N + k)), g (-N + k) t ∈ range l
      · rw [if_pos hk, if_pos hk, Finset.card_insert_of_notMem (by simp), pow_succ']
        simp only [mul_assoc]
      · rw [if_neg hk, if_neg hk, one_mul]
  have hodd : (-1 : ℤˣ) ^ H.card = -1 := by
    have hN : 0 ≤ N := le_max_right _ _
    have hk := htel (N + N).toNat
    rw [Int.toNat_of_nonneg (by omega), show -N + (N + N) = N by ring] at hk
    have hU : g N 0 ∈ U := (hpos N le_rfl ⟨0, hzero N, rfl⟩).1
    have hV : g (-N) 0 ∉ U := fun h' => disjoint_left.1 h.sides.disjoint h'
      (by
        have := (hneg (-N - 1) (by omega) ⟨a _, hlast _, rfl⟩).1
        rwa [h.chain, sub_add_cancel] at this)
    simp only [χ, if_pos hU, if_neg hV] at hk
    rw [mul_comm, neg_one_mul] at hk
    exact neg_injective (by rw [neg_neg]; exact hk.symm)
  rw [hcount, hcard, hodd, neg_one_mul]
  intro e
  rcases Int.units_eq_one_or (f (l (-T))) with h | h <;> simp [h] at e

/-- **Far on an outer side the side function of the chain is constant.** -/
theorem Linked.exists_const (h : D.Linked l U V L₀ I₀ O₀ L₁ I₁ O₁ g a) (B : D.ParityFacts)
    {f : X → ℤˣ} (hf : D.IsSideOn g a f univ) {O : Set X} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hdisj : Disjoint O (I₀ ∩ I₁)) :
    ∃ (C : Set X) (c : ℤˣ), IsCompact C ∧ ∀ x ∈ O \ C, f x = c := by
  classical
  obtain ⟨N₁, hpos₁, hneg₁⟩ := h.ends_chain
  set N := max N₁ 0
  have hN : 0 ≤ N := le_max_right _ _
  have hzero : ∀ n, (0 : ℝ) ∈ Icc 0 (a n) := fun n => ⟨le_rfl, (h.isPieces.length_pos n).le⟩
  have hinner : ∀ n, N ≤ n ∨ n < -N → g n '' Icc 0 (a n) ⊆ I₀ ∩ I₁ := by
    rintro n (hn | hn)
    · exact (hpos₁ n ((le_max_left _ _).trans hn)).trans inter_subset_right
    · exact (hneg₁ n (hn.trans_le (neg_le_neg (le_max_left _ _)))).trans inter_subset_right
  have hy : g N 0 ∈ I₀ ∩ I₁ := hinner N (.inl le_rfl) ⟨0, hzero N, rfl⟩
  have hz : g (-N) 0 ∈ I₀ ∩ I₁ := by
    have := hinner (-N - 1) (.inr (by omega))
      ⟨a _, ⟨(h.isPieces.length_pos _).le, le_rfl⟩, rfl⟩
    rwa [h.chain, sub_add_cancel] at this
  have hreg : ∀ n, ∃ e ∈ D.charts, g n 0 ∈ e.source := fun n =>
    h.isPieces.exists_chart_of_mem (mem_iUnion.2 ⟨n, 0, hzero n, rfl⟩)
  obtain ⟨m, r, b, hr, hr0, hrm, hrchain, hrsub⟩ := B.exists_path _
    (h.sides₀.isOpen_left.inter h.sides₁.isOpen_left)
    (Separation.isPreconnected_inter_of_union h.sides₀.isOpen_left h.sides₁.isOpen_left
      h.sides₀.isPreconnected_left h.sides₁.isPreconnected_left h.cover)
    _ hy _ hz (hreg N) (hreg (-N))
  -- the closed chain
  set k := (N + N).toNat
  let g' : Fin (k + (m + 1)) → ℝ → X := Fin.append (fun i : Fin k => g (-N + (i : ℕ))) r
  let a' : Fin (k + (m + 1)) → ℝ := Fin.append (fun i : Fin k => a (-N + (i : ℕ))) b
  have hP' : D.IsPieces g' a' :=
    ⟨fun i => Fin.addCases (fun i => by simpa [a'] using h.isPieces.length_pos _)
      (fun i => by simpa [a'] using hr.length_pos i) i,
     fun i => Fin.addCases (fun i => by simpa [g', a'] using h.isPieces.isSeg _)
      (fun i => by simpa [g', a'] using hr.isSeg i) i,
     locallyFinite_of_finite _⟩
  have hnext : ∀ i, g' i (a' i) = g' (finRotate (k + m + 1) i) 0 := by
    intro i
    have hval : ((finRotate (k + m + 1) i : Fin (k + m + 1)) : ℕ) =
        if (i : ℕ) = k + m then 0 else (i : ℕ) + 1 := by
      rw [finRotate_apply, Fin.val_add_one]
      simp only [Fin.ext_iff, Fin.val_last, Nat.add_eq]
    generalize (finRotate (k + m + 1) i : Fin (k + (m + 1))) = j at hval ⊢
    have low : ∀ (i : Fin (k + (m + 1))) (hi : (i : ℕ) < k), g' i = g (-N + (i : ℕ)) ∧
        a' i = a (-N + (i : ℕ)) := fun i hi => by
      exact ⟨Fin.append_left (fun i : Fin k => g (-N + (i : ℕ))) r ⟨i, hi⟩,
        Fin.append_left (fun i : Fin k => a (-N + (i : ℕ))) b ⟨i, hi⟩⟩
    have high : ∀ (i : Fin (k + (m + 1))) (p : Fin (m + 1)), (i : ℕ) = k + p →
        g' i = r p ∧ a' i = b p := fun i p hi => by
      obtain rfl : i = Fin.natAdd k p := Fin.ext hi
      exact ⟨Fin.append_right _ _ _, Fin.append_right _ _ _⟩
    have hi := i.isLt
    by_cases hlast : (i : ℕ) = k + m
    · rw [if_pos hlast] at hval
      rw [(high i (Fin.last m) hlast).1, (high i (Fin.last m) hlast).2, hrm]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · rw [(high j 0 (by simp [hval, hk])).1, hr0]
        exact congrArg (g · 0) (by omega)
      · rw [(low j (by omega)).1, hval, Nat.cast_zero, add_zero]
    rw [if_neg hlast] at hval
    by_cases hik : (i : ℕ) < k
    · rw [(low i hik).1, (low i hik).2, h.chain]
      rcases Nat.lt_or_ge ((i : ℕ) + 1) k with h' | h'
      · rw [(low j (by omega)).1, hval, Nat.cast_succ, add_assoc]
      · rw [(high j 0 (by simp; omega)).1, hr0]
        exact congrArg (g · 0) (by omega)
    · obtain ⟨q, hq⟩ : ∃ q : Fin m, (i : ℕ) = k + q := ⟨⟨(i : ℕ) - k, by omega⟩, by simp; omega⟩
      rw [(high i q.castSucc (by simpa using hq)).1, (high i q.castSucc (by simpa using hq)).2,
        hrchain, (high j q.succ (by simp; omega)).1]
  have hev' : ∀ x, Even (ends g' a' x) :=
    even_ends_of_chain (fun i => (hP'.length_pos i).le) _ hnext
  obtain ⟨F, hF⟩ := hP'.exists_isSide hev'
  obtain ⟨C, c, hC, hCt, hc⟩ := B.constant_far _ g' a' F hP' hev' hF
  -- on `O` the two chains have the same passages
  have hmult : ∀ y ∈ O, multiplicity g' a' y = multiplicity g a y := by
    intro y hyO
    have hyI : y ∉ I₀ ∩ I₁ := disjoint_left.1 hdisj hyO
    have hback : ∀ p ∈ passages g' a' y, ∃ i : Fin k, p.1 = Fin.castAdd (m + 1) i := by
      rintro ⟨p, t⟩ hp
      induction p using Fin.addCases with
      | left i => exact ⟨i, rfl⟩
      | right i =>
        simp only [passages, mem_ofPred_eq, g', a', Fin.append_right] at hp
        exact absurd (hrsub (mem_iUnion.2 ⟨i, t, hp.1, hp.2⟩)) hyI
    refine Set.ncard_congr (fun p _ => (-N + ((p.1 : ℕ) : ℤ), p.2)) (fun p hp => ?_) ?_ ?_
    · obtain ⟨i, hi⟩ := hback p hp
      rw [passages, mem_ofPred_eq, hi] at hp
      simp only [g', a', Fin.append_left] at hp
      simpa [passages, hi] using hp
    · rintro ⟨p, t⟩ ⟨q, s⟩ - - e
      simp only [Prod.mk.injEq, add_right_inj, Nat.cast_inj] at e
      rw [Fin.ext e.1, e.2]
    · rintro ⟨n, t⟩ hp
      have hn : -N ≤ n ∧ n < N := by
        by_contra hn
        exact hyI (hinner n (by omega) ⟨t, hp.1, hp.2⟩)
      obtain ⟨i, rfl⟩ : ∃ i : Fin k, n = -N + ((i : ℕ) : ℤ) :=
        ⟨⟨(n + N).toNat, by omega⟩, by show n = -N + (((n + N).toNat : ℕ) : ℤ); omega⟩
      exact ⟨(Fin.castAdd (m + 1) i, t), by simpa [passages, g', a'] using hp, by simp⟩
  -- so the two sides agree up to one sign
  have hfO : D.IsSideOn g' a' f O := (⟨fun x _ => hf.eventually_eq x trivial,
    fun x _ => hf.flipsIn x trivial⟩ : D.IsSideOn g a f O).congr_family h.isPieces hP' hO hmult
  have hsame : ∀ x ∈ O, Parity.SameSide (pieceSet g' a') F f x := fun x hx =>
    hF.sameSide hP' hfO univ_mem (hO.mem_nhds hx)
  obtain ⟨σ, hσ⟩ := Parity.exists_forall_eq_mul hOc hP'.dense_compl hsame
  refine ⟨C, σ * c, hC, fun x hx => ?_⟩
  rw [← hc x hx.2]
  exact hσ x hx.1 fun hm => hx.2 (hCt hm)

/-- **Linking.** A connected set which reaches far into both outer sides meets the chain. -/
theorem Linked.inter_nonempty (h : D.Linked l U V L₀ I₀ O₀ L₁ I₁ O₁ g a) (B : D.ParityFacts)
    {Λ : Set X} (hΛ : IsPreconnected Λ)
    (hfar : ∀ C : Set X, IsCompact C → ((Λ ∩ O₀) \ C).Nonempty ∧ ((Λ ∩ O₁) \ C).Nonempty) :
    (Λ ∩ pieceSet g a).Nonempty := by
  by_contra hne
  obtain ⟨f, hf⟩ := h.isPieces.exists_isSide
    (even_ends_of_chain (fun n => (h.isPieces.length_pos n).le) (Equiv.addRight 1)
      (fun n => h.chain n))
  have hd₀ : Disjoint O₀ (I₀ ∩ I₁) := h.sides₀.disjoint.symm.mono_right inter_subset_left
  have hd₁ : Disjoint O₁ (I₀ ∩ I₁) := h.sides₁.disjoint.symm.mono_right inter_subset_right
  obtain ⟨C₀, c₀, hC₀, h₀⟩ := h.exists_const B hf h.sides₀.isOpen_right
    h.sides₀.isPreconnected_right hd₀
  obtain ⟨C₁, c₁, hC₁, h₁⟩ := h.exists_const B hf h.sides₁.isOpen_right
    h.sides₁.isPreconnected_right hd₁
  obtain ⟨T₀, hT₀⟩ := h.side_ne B hf
  obtain ⟨T₁, hT₁⟩ := h.ends_leaf _ (hC₀.union hC₁)
  set T := max T₀ T₁
  obtain ⟨hl₀, hl₁⟩ := hT₁ T (le_max_right _ _)
  obtain ⟨⟨p, hp⟩, -⟩ := hfar C₀ hC₀
  obtain ⟨-, ⟨q, hq⟩⟩ := hfar C₁ hC₁
  -- the side is constant on the connected set
  have : PreconnectedSpace Λ := Subtype.preconnectedSpace hΛ
  have hloc : IsLocallyConstant fun x : Λ => f x := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    exact (continuous_subtype_val.tendsto x).eventually
      (hf.eventually_eq x trivial fun hx => hne ⟨x, x.2, hx⟩)
  refine hT₀ T (le_max_left _ _) ?_
  rw [h₁ (l T) ⟨hl₁.1, fun e => hl₁.2 (.inr e)⟩, h₀ (l (-T)) ⟨hl₀.1, fun e => hl₀.2 (.inl e)⟩,
    ← h₁ q ⟨hq.1.2, hq.2⟩, ← h₀ p ⟨hp.1.2, hp.2⟩]
  exact hloc.apply_eq_of_preconnectedSpace ⟨q, hq.1.1⟩ ⟨p, hp.1.1⟩

end Surface.FlatCover
