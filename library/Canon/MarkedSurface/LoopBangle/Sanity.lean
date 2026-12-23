/-
Tests for the bangles of a simple loop on a marked surface.
-/
import Canon.MarkedSurface.LoopBangle
import Canon.MarkedSurface.Lamination.Sanity
import Canon.Lemmas.MarkedSurface.SimpleLoops

/-!
# Tests for the bangles of a simple loop

* the notion unfolded: a first bangle of `L` is a diagram ambient isotopic to `L`, and a
  `(k + 1)`-st bangle is the disjoint union of a `k`-th bangle and of one more copy of `L`, the
  recursion `L ^ (k + 1) = L ^ k * L` of the powers for the product of diagrams;
* the class of a `k`-th bangle of `L` in the skein algebra is the `k`-th power of the class of
  `L`, which is the bangle of the lamination with the single curve `L` of weight `k`;
* a bangle is a curve diagram without crossings; the disjoint union of a `j`-th and an `l`-th
  bangle of `L` is a `(j + l)`-th bangle; a diagram ambient isotopic to a bangle is a bangle;
  the number `k` is the number of the pieces of `K`, so that it is determined by `K`;
* examples: on the torus the `k` parallel loops `Circle × {exp (2 π i j / k)}`, `j < k`, are a
  `k`-th bangle of the loop `Circle × {1}`, and so are the two resolved strands of the doubled
  loop; in the plane with one marked point the circles of radii `1, …, k` around it are a `k`-th
  bangle of the unit circle;
* what is no bangle: nothing is a bangle with `k = 0`; for `k ≥ 2` a bangle is not connected, so
  the loop itself is not its own second bangle; the loop `{1} × Circle` of the torus is a simple
  loop but no bangle of the loop `Circle × {1}`, to which it is not parallel; the loop that runs
  twice around the torus, which has a crossing, is no bangle of any loop; the unit circle of the
  plane, which bounds a disc, and an arc between two marked points are no simple loops and have
  no bangles.
-/

namespace MarkedSurface

open LaminationSanity Set

variable {S : Type*} [TopologicalSpace S]

/-! ### Simple loops -/

/-- The loop `Circle × {1}` of the torus without marked points is a simple loop. -/
theorem isSimpleLoop_torus_loop :
    IsSimpleLoop (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} :=
  simple_torus_loop

/-- The loop `{1} × Circle` of the torus without marked points is a simple loop. -/
theorem isSimpleLoop_torus_loop_swap :
    IsSimpleLoop (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.1 = 1} :=
  simple_torus_loop_swap

/-- The unit circle of the plane without marked points is not a simple loop: it bounds the closed
unit disc. -/
theorem not_isSimpleLoop_plane_circle :
    ¬ IsSimpleLoop (∅ : Set ℂ) (Metric.sphere (0 : ℂ) 1) := fun h =>
  h.2.2.2.2 ⟨_, LaminationSanity.isDisk_closedBall, inter_empty _⟩

/-- With a marked point inside, the unit circle of the plane is a simple loop: it bounds no disc
of the plane without the marked point. -/
theorem isSimpleLoop_plane_circle_punctured :
    IsSimpleLoop ({0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) :=
  simple_plane_circle_punctured

/-! ### The notion unfolded -/

/-- A first bangle of a simple loop `L` is a diagram ambient isotopic to `L`. -/
theorem isBangle_one_iff {M L K : Set S} :
    IsBangle M L 1 K ↔ IsSimpleLoop M L ∧ AmbientIsotopic M L K := by
  constructor
  · rintro ⟨hL, -, P, hP, -, rfl⟩
    have h : ⋃ i, P i = P 0 := by
      ext x
      simp [Fin.exists_fin_one]
    rw [h]
    exact ⟨hL, hP 0⟩
  · rintro ⟨hL, h⟩
    exact ⟨hL, one_pos, fun _ => K, fun _ => h, fun i j hij => absurd (Subsingleton.elim i j) hij,
      (iUnion_const K).symm⟩

/-- A simple loop is a first bangle of itself. -/
theorem IsSimpleLoop.isBangle_one {M L : Set S} (hL : IsSimpleLoop M L) : IsBangle M L 1 L :=
  isBangle_one_iff.2 ⟨hL, ambientIsotopic_refl M L⟩

/-- The disjoint union of a `j`-th and an `l`-th bangle of `L` is a `(j + l)`-th bangle of `L`:
the rule `L ^ j * L ^ l = L ^ (j + l)` for the product of diagrams. -/
theorem IsBangle.union {M L K K' : Set S} {j l : ℕ} (h : IsBangle M L j K)
    (h' : IsBangle M L l K') (hd : Disjoint K K') : IsBangle M L (j + l) (K ∪ K') := by
  obtain ⟨hL, hj, P, hP, hPd, rfl⟩ := h
  obtain ⟨-, -, Q, hQ, hQd, rfl⟩ := h'
  rw [disjoint_iUnion_left] at hd
  have hd' : ∀ i i', Disjoint (P i) (Q i') := fun i i' => (disjoint_iUnion_right.1 (hd i)) i'
  refine ⟨hL, by omega, Fin.append P Q, fun i => ?_, fun i i' hii' => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hP i
    | right i => simpa using hQ i
  · induction i using Fin.addCases with
    | left i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp only [Fin.append_left]
        exact hPd fun h => hii' (by rw [h])
      | right i' => simpa using hd' i i'
    | right i =>
      induction i' using Fin.addCases with
      | left i' => simpa using (hd' i' i).symm
      | right i' =>
        simp only [Fin.append_right]
        exact hQd fun h => hii' (by rw [h])
  · ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨Fin.castAdd l i, by simpa using hi⟩
      · exact ⟨Fin.natAdd j i, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, by simpa using hi⟩
      | right i => exact Or.inr ⟨i, by simpa using hi⟩

/-- The `(k + 1)`-st bangles of `L` are the disjoint unions of a `k`-th bangle of `L` and of one
more diagram ambient isotopic to `L`: the recursion `L ^ (k + 1) = L ^ k * L`. -/
theorem isBangle_succ_iff {M L K : Set S} {k : ℕ} (hk : 0 < k) :
    IsBangle M L (k + 1) K ↔ ∃ K' L' : Set S, IsBangle M L k K' ∧ AmbientIsotopic M L L' ∧
      Disjoint K' L' ∧ K = K' ∪ L' := by
  constructor
  · rintro ⟨hL, -, P, hP, hd, rfl⟩
    refine ⟨⋃ i : Fin k, P i.castSucc, P (Fin.last k), ⟨hL, hk, fun i => P i.castSucc,
      fun i => hP _, fun i j hij => hd fun h => hij (Fin.castSucc_injective k h), rfl⟩, hP _, ?_, ?_⟩
    · rw [disjoint_iUnion_left]
      exact fun i => hd (Fin.castSucc_lt_last i).ne
    · ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl ⟨i, hi⟩
      · rintro (⟨i, hi⟩ | hi)
        exacts [⟨_, hi⟩, ⟨_, hi⟩]
  · rintro ⟨K', L', hK', hL', hdis, rfl⟩
    exact hK'.union (isBangle_one_iff.2 ⟨hK'.1, hL'⟩) hdis

/-! ### The class of a bangle -/

/-- The union of finitely many pairwise disjoint curve diagrams of a Hausdorff space is a curve
diagram, and its class in the skein algebra is the product of their classes. -/
theorem mk_iUnion_of_pairwise_disjoint [T2Space S] {M : Set S} :
    ∀ {k : ℕ} (P : Fin k → Set S), (∀ i, IsCurveDiagram M (P i)) →
      Pairwise (fun i j => Disjoint (P i) (P j)) →
      IsCurveDiagram M (⋃ i, P i) ∧
        SkeinAlgebra.mk M (⋃ i, P i) = ∏ i, SkeinAlgebra.mk M (P i) := by
  intro k
  induction k with
  | zero =>
    intro P _ _
    rw [iUnion_of_empty]
    exact ⟨isCurveDiagram_empty M, by simpa using SkeinAlgebra.mk_empty M⟩
  | succ k ih =>
    intro P hP hd
    have hu : ⋃ i, P i = (⋃ i : Fin k, P i.castSucc) ∪ P (Fin.last k) := by
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl ⟨i, hi⟩
      · rintro (⟨i, hi⟩ | hi)
        exacts [⟨_, hi⟩, ⟨_, hi⟩]
    obtain ⟨h1, h2⟩ := ih (fun i => P i.castSucc) (fun i => hP _)
      fun i j hij => hd fun h => hij (Fin.castSucc_injective k h)
    have hdis : Disjoint (⋃ i : Fin k, P i.castSucc) (P (Fin.last k)) := by
      rw [disjoint_iUnion_left]
      exact fun i => hd (Fin.castSucc_lt_last i).ne
    rw [hu]
    exact ⟨h1.union_of_disjoint (hP _) hdis, by
      rw [mk_union_of_disjoint h1 (hP _) hdis, h2, Fin.prod_univ_castSucc]⟩

/-- A bangle of a loop on a Hausdorff surface is a curve diagram. -/
theorem IsBangle.isCurveDiagram [T2Space S] {M L K : Set S} {k : ℕ} (h : IsBangle M L k K) :
    IsCurveDiagram M K := by
  obtain ⟨hL, -, P, hP, hd, rfl⟩ := h
  exact (mk_iUnion_of_pairwise_disjoint P (fun i => (hP i).isCurveDiagram_iff.1 hL.1) hd).1

/-- The class of a `k`-th bangle of `L` in the skein algebra is the `k`-th power of the class
of `L`. -/
theorem IsBangle.mk_eq_pow [T2Space S] {M L K : Set S} {k : ℕ} (h : IsBangle M L k K) :
    SkeinAlgebra.mk M K = SkeinAlgebra.mk M L ^ k := by
  obtain ⟨hL, -, P, hP, hd, rfl⟩ := h
  have hPc : ∀ i, IsCurveDiagram M (P i) := fun i => (hP i).isCurveDiagram_iff.1 hL.1
  rw [(mk_iUnion_of_pairwise_disjoint P hPc hd).2,
    Finset.prod_congr rfl fun i _ => (SkeinAlgebra.mk_eq_of_ambientIsotopic hL.1 (hPc i)
      (hP i)).symm]
  simp

/-- The class of a `k`-th bangle of `L` is the bangle of the lamination that consists of the
curve `L` with weight `k`. -/
theorem IsBangle.mk_eq_bangle_single [T2Space S] {M L K : Set S} {k : ℕ}
    (h : IsBangle M L k K) : SkeinAlgebra.mk M K = bangle M (Finsupp.single L k) := by
  rw [h.mk_eq_pow, bangle_single]

/-- Two `k`-th bangles of the same loop have the same class in the skein algebra. -/
theorem IsBangle.mk_eq_of_isBangle [T2Space S] {M L K K' : Set S} {k : ℕ}
    (h : IsBangle M L k K) (h' : IsBangle M L k K') :
    SkeinAlgebra.mk M K = SkeinAlgebra.mk M K' := by
  rw [h.mk_eq_pow, h'.mk_eq_pow]

/-! ### Stability under isotopy -/

/-- A subset ambient isotopic to a simple loop is a simple loop. -/
theorem IsSimpleLoop.of_ambientIsotopic {M L L' : Set S} (hL : IsSimpleLoop M L)
    (h : AmbientIsotopic M L L') : IsSimpleLoop M L' := by
  obtain ⟨hd, hc, hM, hcr, hB⟩ := hL
  obtain ⟨g', hg', hiff⟩ := h.exists_isCrossing_iff
  have hd' := h.isCurveDiagram_iff.1 hd
  obtain ⟨g, -, -, hgM, rfl⟩ := h
  refine ⟨hd', hc.image _ (g 1).continuous.continuousOn, ?_, fun p hp => ?_, ?_⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨y, hy, rfl⟩, hx⟩
    have h1 : g 1 (g 1 y) = g 1 y := hgM 1 _ hx
    rw [(g 1).injective h1] at hx
    exact (eq_empty_iff_forall_notMem.1 hM) y ⟨hy, hx⟩
  · have hp : IsCrossing M _ p := hp
    rw [← g'.apply_symm_apply p, hiff] at hp
    exact hcr _ hp
  · rintro ⟨B, ⟨f, hf, rfl, hfC⟩, hBM⟩
    refine hB ⟨(g 1).symm '' range f, ⟨fun z => (g 1).symm (f z), (g 1).symm.isEmbedding.comp hf,
      (range_comp _ _), ?_⟩, ?_⟩
    · rw [← image_image (g 1).symm f, hfC, image_image]
      simp
    · rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨x, hx, rfl⟩, hxM⟩
      have h1 : g 1 ((g 1).symm x) = (g 1).symm x := hgM 1 _ hxM
      rw [(g 1).apply_symm_apply] at h1
      rw [← h1] at hxM
      exact (eq_empty_iff_forall_notMem.1 hBM) x ⟨hx, hxM⟩

/-- A diagram ambient isotopic to a `k`-th bangle of `L` is a `k`-th bangle of `L`. -/
theorem IsBangle.of_ambientIsotopic {M L K K' : Set S} {k : ℕ} (h : IsBangle M L k K)
    (hK : AmbientIsotopic M K K') : IsBangle M L k K' := by
  obtain ⟨hL, hk, P, hP, hd, rfl⟩ := h
  obtain ⟨g, hg, hg0, hgM, rfl⟩ := hK
  refine ⟨hL, hk, fun i => g 1 '' P i, fun i => (hP i).trans ⟨g, hg, hg0, hgM, rfl⟩,
    fun i j hij => ?_, image_iUnion⟩
  exact (disjoint_image_iff (g 1).injective).2 (hd hij)

/-- The bangles of a simple loop are the bangles of every loop ambient isotopic to it. -/
theorem IsBangle.of_ambientIsotopic_loop {M L L' K : Set S} {k : ℕ} (h : IsBangle M L k K)
    (hL : AmbientIsotopic M L L') : IsBangle M L' k K := by
  obtain ⟨hL1, hk, P, hP, hd, rfl⟩ := h
  exact ⟨hL1.of_ambientIsotopic hL, hk, P, fun i => hL.symm.trans (hP i), hd, rfl⟩

/-! ### The pieces of a bangle -/

/-- Every piece of a bangle is a simple loop: a `k`-th bangle of `L` is the union of `k`
pairwise disjoint simple loops. -/
theorem IsBangle.exists_isSimpleLoop {M L K : Set S} {k : ℕ} (h : IsBangle M L k K) :
    ∃ P : Fin k → Set S, (∀ i, IsSimpleLoop M (P i)) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ K = ⋃ i, P i := by
  obtain ⟨hL, -, P, hP, hd, rfl⟩ := h
  exact ⟨P, fun i => hL.of_ambientIsotopic (hP i), hd, rfl⟩

/-- The loop of a bangle on a Hausdorff surface is a simple closed curve: the image of an
embedding of the circle. -/
theorem IsBangle.exists_isEmbedding_circle [T2Space S] {M L K : Set S} {k : ℕ}
    (h : IsBangle M L k K) : ∃ γ : Circle → S, Topology.IsEmbedding γ ∧ range γ = L :=
  h.1.1.exists_isEmbedding_circle h.1.2.2.2.1 h.1.2.2.1 h.1.2.1

/-- A bangle contains no marked point. -/
theorem IsBangle.inter_marked {M L K : Set S} {k : ℕ} (h : IsBangle M L k K) : K ∩ M = ∅ := by
  obtain ⟨P, hP, -, rfl⟩ := h.exists_isSimpleLoop
  rw [iUnion_inter]
  simp only [iUnion_eq_empty]
  exact fun i => (hP i).2.2.1

/-- A bangle is not empty. -/
theorem IsBangle.nonempty {M L K : Set S} {k : ℕ} (h : IsBangle M L k K) : K.Nonempty := by
  obtain ⟨P, hP, -, rfl⟩ := h.exists_isSimpleLoop
  obtain ⟨x, hx⟩ := (hP ⟨0, h.2.1⟩).2.1.nonempty
  exact ⟨x, mem_iUnion.2 ⟨_, hx⟩⟩

/-- A preconnected nonempty subset of a union of finitely many pairwise disjoint closed sets
lies in one of them. -/
theorem exists_subset_of_isPreconnected {ι : Type*} [Finite ι] {Q : ι → Set S} {C : Set S}
    (hQ : ∀ i, IsClosed (Q i)) (hd : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hC : IsPreconnected C) (hne : C.Nonempty) (hsub : C ⊆ ⋃ i, Q i) : ∃ j, C ⊆ Q j := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨j, ?_⟩
  have hv : IsClosed (⋃ i ∈ {i | i ≠ j}, Q i) :=
    (toFinite {i | i ≠ j}).isClosed_biUnion fun i _ => hQ i
  have hdis : Disjoint (Q j) (⋃ i ∈ {i | i ≠ j}, Q i) := by
    rw [disjoint_iUnion₂_right]
    exact fun i hi => hd (Ne.symm hi)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC (Q j) _ (hQ j) hv
    (fun y hy => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hy)
      by_cases hij : i = j
      · exact Or.inl (hij ▸ hi)
      · exact Or.inr (mem_biUnion (show i ∈ {i | i ≠ j} from hij) hi))
    (by rw [hdis.inter_eq, inter_empty]) with h | h
  · exact h
  · exact (disjoint_left.1 hdis hj (h hx)).elim

/-- The number of the loops of a bangle is determined by the bangle: a diagram on a Hausdorff
surface that is a `k`-th bangle of one loop and an `l`-th bangle of another one has `k = l`. -/
theorem IsBangle.eq_of_isBangle [T2Space S] {M L L' K : Set S} {k l : ℕ}
    (h : IsBangle M L k K) (h' : IsBangle M L' l K) : k = l := by
  obtain ⟨P, hP, hPd, hK⟩ := h.exists_isSimpleLoop
  obtain ⟨Q, hQ, hQd, hK'⟩ := h'.exists_isSimpleLoop
  have hPc : ∀ i, IsClosed (P i) := fun i => (hP i).1.isCompact.isClosed
  have hQc : ∀ i, IsClosed (Q i) := fun i => (hQ i).1.isCompact.isClosed
  have hf : ∀ i, ∃ j, P i ⊆ Q j := fun i =>
    exists_subset_of_isPreconnected hQc hQd (hP i).2.1.isPreconnected (hP i).2.1.nonempty
      (by rw [← hK', hK]; exact subset_iUnion P i)
  have hg : ∀ j, ∃ i, Q j ⊆ P i := fun j =>
    exists_subset_of_isPreconnected hPc hPd (hQ j).2.1.isPreconnected (hQ j).2.1.nonempty
      (by rw [← hK, hK']; exact subset_iUnion Q j)
  choose f hf using hf
  choose g hg using hg
  have hgf : ∀ i, g (f i) = i := fun i => by
    by_contra hne
    obtain ⟨x, hx⟩ := (hP i).2.1.nonempty
    exact disjoint_left.1 (hPd hne) (hg _ (hf i hx)) hx
  have hfg : ∀ j, f (g j) = j := fun j => by
    by_contra hne
    obtain ⟨x, hx⟩ := (hQ j).2.1.nonempty
    exact disjoint_left.1 (hQd hne) (hf _ (hg j hx)) hx
  simpa using Fintype.card_congr (⟨f, g, hgf, hfg⟩ : Fin k ≃ Fin l)

/-- A first bangle is connected, and a `k`-th bangle with `k ≥ 2` on a Hausdorff surface is
not: it has more than one piece. -/
theorem IsBangle.isConnected_iff [T2Space S] {M L K : Set S} {k : ℕ} (h : IsBangle M L k K) :
    IsConnected K ↔ k = 1 := by
  constructor
  · intro hK
    obtain ⟨P, hP, hPd, rfl⟩ := h.exists_isSimpleLoop
    have hPc : ∀ i, IsClosed (P i) := fun i => (hP i).1.isCompact.isClosed
    obtain ⟨j, hj⟩ := exists_subset_of_isPreconnected hPc hPd hK.isPreconnected hK.nonempty
      subset_rfl
    have hall : ∀ i, i = j := fun i => by
      by_contra hne
      obtain ⟨x, hx⟩ := (hP i).2.1.nonempty
      exact disjoint_left.1 (hPd hne) hx (hj (mem_iUnion.2 ⟨i, hx⟩))
    have hcard : Fintype.card (Fin k) ≤ 1 :=
      Fintype.card_le_one_iff.2 fun a b => (hall a).trans (hall b).symm
    have hk := h.2.1
    rw [Fintype.card_fin] at hcard
    omega
  · rintro rfl
    exact ((isBangle_one_iff.1 h).1.of_ambientIsotopic (isBangle_one_iff.1 h).2).2.1

/-- A bangle on a Hausdorff surface has no crossing. -/
theorem IsBangle.not_isCrossing [T2Space S] {M L K : Set S} {k : ℕ} (h : IsBangle M L k K)
    (p : S) : ¬ IsCrossing M K p := by
  obtain ⟨P, hP, hPd, rfl⟩ := h.exists_isSimpleLoop
  rintro ⟨hpK, hpM, hcross⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hpK
  have hPc : ∀ i, IsClosed (P i) := fun i => (hP i).1.isCompact.isClosed
  have hv : IsClosed (⋃ i ∈ {i | i ≠ j}, P i) :=
    (toFinite {i | i ≠ j}).isClosed_biUnion fun i _ => hPc i
  have hpv : p ∈ (⋃ i ∈ {i | i ≠ j}, P i)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun i hi hpi => disjoint_left.1 (hPd hi) hpi hj
  refine (hP j).2.2.2.1 p ⟨hj, hpM, hcross.of_inter_eq hv.isOpen_compl hpv ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, mem_compl_iff, not_exists]
  constructor
  · rintro ⟨⟨i, hi⟩, hx⟩
    by_cases hij : i = j
    · exact ⟨hij ▸ hi, hx⟩
    · exact absurd hi (hx i hij)
  · rintro ⟨hxj, hx⟩
    exact ⟨⟨j, hxj⟩, hx⟩

/-! ### Examples -/

/-- On the torus without marked points the `k` loops `Circle × {exp (2 π i j / k)}`, `j < k`,
at the `k`-th roots of unity, form a `k`-th bangle of the loop `Circle × {1}`. -/
theorem isBangle_torus_parallel {k : ℕ} (hk : 0 < k) :
    IsBangle (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} k
      {q : Circle × Circle | ∃ j : Fin k, q.2 = Circle.exp (2 * Real.pi * (j / k))} := by
  refine ⟨isSimpleLoop_torus_loop, hk, fun j => torusGraph fun _ => 2 * Real.pi * (j / k),
    fun j => ?_, fun i j hij => ?_, ?_⟩
  · have h := ambientIsotopic_torusGraph (c := fun _ => 0)
      (c' := fun _ => 2 * Real.pi * ((j : ℕ) / k)) continuous_const continuous_const
    rwa [torusGraph_zero] at h
  · refine disjoint_left.2 ?_
    rintro q (hq : q.2 = _) (hq' : q.2 = _)
    rw [hq, Circle.exp_eq_exp] at hq'
    obtain ⟨m, hm⟩ := hq'
    have hm' : 2 * Real.pi * (((i : ℕ) : ℝ) / k) =
        2 * Real.pi * (((j : ℕ) : ℝ) / k) + m * (2 * Real.pi) := hm
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : ((i : ℕ) : ℝ) = (j : ℕ) + m * k := by
      have h2 : 2 * Real.pi * (((i : ℕ) : ℝ) / k) = 2 * Real.pi * (((j : ℕ) : ℝ) / k + m) := by
        rw [hm']
        ring
      have h3 := mul_left_cancel₀ Real.two_pi_pos.ne' h2
      field_simp at h3
      linarith
    have h4 : ((i : ℕ) : ℤ) = (j : ℕ) + m * k := by exact_mod_cast h1
    have hi := i.2
    have hj := j.2
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h5 | h5
      · have : m * (k : ℤ) ≤ -1 * k := mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · have : 1 * (k : ℤ) ≤ m * k := mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    rw [hm0] at h4
    exact hij (Fin.ext (by omega))
  · ext q
    simp [torusGraph]

/-- The two parallel loops `|y| = max (min |x| 2) 1` of the torus form a second bangle of the
loop `Circle × {1}`; their class is the square of the class of the loop. -/
theorem isBangle_torusDoubleParallel :
    IsBangle (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2 torusDoubleParallel ∧
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) torusDoubleParallel =
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 := by
  have hG : Continuous clampAngle := continuous_clampAngle
  have h1 : AmbientIsotopic (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      (torusGraph clampAngle) := by
    have h := ambientIsotopic_torusGraph (c := fun _ => 0) continuous_const hG
    rwa [torusGraph_zero] at h
  have h2 : AmbientIsotopic (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      (torusGraph fun a => -clampAngle a) := by
    have h := ambientIsotopic_torusGraph (c := fun _ => 0) continuous_const hG.neg
    rwa [torusGraph_zero] at h
  have h : IsBangle (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
      torusDoubleParallel := by
    rw [torusDoubleParallel_eq]
    exact (isBangle_one_iff.2 ⟨isSimpleLoop_torus_loop, h1⟩).union
      (isBangle_one_iff.2 ⟨isSimpleLoop_torus_loop, h2⟩) disjoint_torusGraph_clampAngle
  exact ⟨h, h.mk_eq_pow⟩

/-- In the plane with the marked point `0` the `k` concentric circles of radii `1, …, k` form a
`k`-th bangle of the unit circle. -/
theorem isBangle_plane_circles {k : ℕ} (hk : 0 < k) :
    IsBangle ({0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) k
      {z : ℂ | ∃ j : Fin k, ‖z‖ = (j : ℕ) + 1} := by
  refine ⟨isSimpleLoop_plane_circle_punctured, hk, fun j => Metric.sphere (0 : ℂ) ((j : ℕ) + 1),
    fun j => ?_, fun i j hij => ?_, ?_⟩
  · have hpos : ∀ t : unitInterval, (1 + (t : ℝ) * (j : ℕ) : ℂ) ≠ 0 := fun t => by
      have h1 : (0 : ℝ) < 1 + (t : ℝ) * (j : ℕ) := by
        have := t.2.1
        positivity
      exact_mod_cast h1.ne'
    refine ⟨fun t => Homeomorph.mulLeft₀ (1 + (t : ℝ) * (j : ℕ) : ℂ) (hpos t), ?_, ?_, ?_, ?_⟩
    · change Continuous fun x : unitInterval × ℂ => (1 + ((x.1 : ℝ) : ℂ) * (j : ℕ)) * x.2
      fun_prop
    · ext z
      simp
    · rintro t x rfl
      simp
    · have hone : (1 + (((1 : unitInterval) : ℝ) : ℂ) * ((j : ℕ) : ℂ)) =
          ((((j : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by
        push_cast
        simp [add_comm]
      have h1 : (0 : ℝ) < ((j : ℕ) : ℝ) + 1 := by positivity
      have h1' : ((((j : ℕ) : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
      ext z
      simp only [mem_image, mem_sphere_iff_norm, sub_zero, Homeomorph.coe_mulLeft₀, hone]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1, mul_one]
      · intro hz
        refine ⟨((((j : ℕ) : ℝ) + 1 : ℝ) : ℂ)⁻¹ * z, ?_, ?_⟩
        · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1, hz,
            inv_mul_cancel₀ h1.ne']
        · rw [← mul_assoc, mul_inv_cancel₀ h1', one_mul]
  · refine disjoint_left.2 fun z hz hz' => ?_
    rw [mem_sphere_iff_norm, sub_zero] at hz hz'
    rw [hz] at hz'
    exact hij (Fin.ext (by exact_mod_cast add_right_cancel hz'))
  · ext z
    simp

/-! ### What is not a bangle -/

/-- Nothing is a `0`-th bangle: the number `k` of a bangle is positive. -/
theorem not_isBangle_zero (M L K : Set S) : ¬ IsBangle M L 0 K := fun h => lt_irrefl 0 h.2.1

/-- The loop `Circle × {1}` of the torus is not a second bangle of itself: a second bangle has
two pieces. -/
theorem not_isBangle_two_torus_loop :
    ¬ IsBangle (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
      {q : Circle × Circle | q.2 = 1} := fun h => by
  have h1 := h.isConnected_iff.1 isSimpleLoop_torus_loop.2.1
  omega

/-- The loop `{1} × Circle` of the torus is not a first bangle of the loop `Circle × {1}`, though
both are simple loops: the copies of a bangle are parallel to the loop. -/
theorem not_isBangle_one_torus_axes :
    ¬ IsBangle (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 1
      {q : Circle × Circle | q.1 = 1} := fun h =>
  not_ambientIsotopic_torus_axes (isBangle_one_iff.1 h).2

/-- The loop that runs twice around the torus and crosses itself once is not a bangle of any
loop. -/
theorem not_isBangle_torusDouble (L : Set (Circle × Circle)) (k : ℕ) :
    ¬ IsBangle (∅ : Set (Circle × Circle)) L k torusDouble := fun h =>
  h.not_isCrossing (1, 1) ((isCurveDiagram_torusDouble.2 (1, 1)).2 rfl)

/-- The unit circle of the plane without marked points has no bangles: it bounds a disc and is
not a simple loop. -/
theorem not_isBangle_plane_circle (k : ℕ) (K : Set ℂ) :
    ¬ IsBangle (∅ : Set ℂ) (Metric.sphere (0 : ℂ) 1) k K := fun h =>
  not_isSimpleLoop_plane_circle h.1

/-- The segment between the marked points `0` and `1` of the plane has no bangles: it is an arc
and not a loop. -/
theorem not_isBangle_segment (k : ℕ) (K : Set ℂ) :
    ¬ IsBangle ({0, 1} : Set ℂ) (segment ℝ (0 : ℂ) 1) k K := fun h => by
  have h0 : (0 : ℂ) ∈ segment ℝ (0 : ℂ) 1 ∩ ({0, 1} : Set ℂ) :=
    ⟨left_mem_segment ℝ 0 1, Or.inl rfl⟩
  rw [h.1.2.2.1] at h0
  exact h0

end MarkedSurface
