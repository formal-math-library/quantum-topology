import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Pants

/-!
# The sides of the curves of a pants decomposition

Given disjoint bands about the curves, each side of each curve lies in one component of the
complement, and the ends of a capped component are exactly the sides lying in it. So each
component off a pants decomposition with at least two curves holds exactly three sides, and there
are finitely many components.

## Main definitions

* `Canon.SimpleDiagram.sideRegion P b p`: the component at a side of a band.

## Main results

* `Canon.CappedRegion.exists_sides`: the ends of a component are the sides lying in it;
* `Canon.SimpleDiagram.IsPantsDecomposition.card_sideRegion`: three sides in each component;
* `Canon.SimpleDiagram.IsPantsDecomposition.exists_sideRegion`: every component is at a side.
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A band with the core of another is, near its core, on one side of the other. -/
theorem IsAnnularBand.exists_subset_side [IsManifold (𝓡 2) ∞ F] {e e' : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (he' : IsAnnularBand (𝓡 2) e') {γ : SimpleClosedCurve (𝓡 2) F}
    (hcore : ∀ t, e (t, 0) = γ t) (hcore' : ∀ t, e' (t, 0) = γ t) :
    ∃ δ > 0, ∃ s : Bool,
      e '' (univ ×ˢ Ioo 0 δ) ⊆ e' '' (univ ×ˢ bif s then Ioi 0 else Iio 0) := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (he'.isLocalDiffeomorph.isOpen_range.preimage he.contMDiff.continuous) (by
      rintro ⟨t, s⟩ ⟨-, rfl : s = 0⟩
      exact ⟨(t, 0), (hcore' t).trans (hcore t).symm⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  have hsub : e '' (univ ×ˢ Ioo 0 ε) ⊆
      e' '' (univ ×ˢ Ioi 0) ∪ e' '' (univ ×ˢ Iio 0) := by
    intro y hy
    have hyγ : y ∉ γ.range := he.image_prod_subset_compl hcore (fun h => lt_irrefl _ h.1) hy
    obtain ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ := hy
    have hmem : e (t, r) ∈ Set.range e' := by
      rw [← Int.fract_add_floor t, he.apply_add_int]
      refine huv ⟨hu ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hball ?_⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hr.1]
      exact hr.2
    rcases IsAnnularBand.range_subset_sides hcore' hmem with (h | h) | h
    exacts [.inl h, (hyγ h).elim, .inr h]
  have hopen : ∀ {S : Set ℝ}, IsOpen S → IsOpen (e' '' (univ ×ˢ S)) := fun hS =>
    he'.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod hS)
  rcases (he.isConnected_image_prod (isConnected_Ioo hε)).isPreconnected.subset_or_subset
    (hopen isOpen_Ioi) (hopen isOpen_Iio) (disjoint_left.2 fun y ⟨q, hq, hqy⟩ hy => by
      rw [← hqy, he'.apply_mem_image_prod_iff] at hy
      exact lt_asymm (show 0 < q.2 from hq.2) hy) hsub with h | h
  · exact ⟨ε, hε, true, h⟩
  · exact ⟨ε, hε, false, h⟩

namespace SimpleDiagram

variable (P : SimpleDiagram (𝓡 2) F)

/-- The component of the complement at a side of a band, the upper side for `true`. -/
def sideRegion (b : Fin P.numComponents → ℝ × ℝ → F) (p : Fin P.numComponents × Bool) : Set F :=
  connectedComponentIn P.supportᶜ (b p.1 (0, bif p.2 then 1 else -1))

variable {P} {b : Fin P.numComponents → ℝ × ℝ → F}
  (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
include hb hbd

/-- The sides of the bands are off the diagram. -/
theorem band_notMem_support (i : Fin P.numComponents) {q : ℝ × ℝ} (hq : q.2 ≠ 0) :
    b i q ∉ P.support := by
  intro h
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
  rw [← (hb j).2] at ht
  obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (hbd hne) ⟨_, ht⟩ ⟨q, rfl⟩
  exact hq ((hb j).1.injective_mod _ _ ht).1.symm

/-- A whole side of a band lies in the component at that side. -/
theorem band_mem_sideRegion (i : Fin P.numComponents) (s : Bool) {q : ℝ × ℝ}
    (hq : if s then 0 < q.2 else q.2 < 0) : b i q ∈ P.sideRegion b (i, s) := by
  refine ((hb i).1.isConnected_image_prod (S := bif s then Ioi 0 else Iio 0) ?_).isPreconnected
    |>.subset_connectedComponentIn (x := b i (0, bif s then 1 else -1)) ?_ ?_ ?_
  · cases s
    exacts [isConnected_Iio, isConnected_Ioi]
  · exact ⟨_, ⟨trivial, by cases s <;> simp⟩, rfl⟩
  · rintro _ ⟨r, ⟨-, hr⟩, rfl⟩
    refine band_notMem_support hb hbd i ?_
    cases s
    exacts [(show r.2 < 0 from hr).ne, (show 0 < r.2 from hr).ne']
  · exact ⟨q, ⟨trivial, by cases s <;> simpa using hq⟩, rfl⟩

end SimpleDiagram

namespace CappedRegion

variable {P : SimpleDiagram (𝓡 2) F} {x : F}
  (C : CappedRegion P (connectedComponentIn P.supportᶜ x))

/-- Near a point off the region, the region is in the ends of the bands. -/
theorem exists_nhds_subset [T2Space F] {z : F} (hz : z ∉ connectedComponentIn P.supportᶜ x)
    {δ : Fin C.numEnds → ℝ} (hδ : ∀ l, 0 < δ l) :
    ∃ W ∈ 𝓝 z, W ∩ connectedComponentIn P.supportᶜ x ⊆
      ⋃ l, C.band l '' (univ ×ˢ Ioo 0 (δ l)) := by
  set K := (⋃ l, C.chart l '' ball 0 (δ l))ᶜ
  have hK : IsCompact K := (isOpen_iUnion fun l =>
    (C.isLocalDiffeomorph_chart l).isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hKZ : K ⊆ (Set.range fun l => C.chart l 0)ᶜ := by
    rintro w hw ⟨l, rfl⟩
    exact hw (mem_iUnion.2 ⟨l, 0, mem_ball_self (hδ l), rfl⟩)
  have hKc : IsCompact (C.toRegion '' K) := hK.image_of_continuousOn fun w hw =>
    (C.isLocalDiffeomorphAt_toRegion w fun l hl => hKZ hw ⟨l, hl.symm⟩).contMDiffAt.continuousAt
      |>.continuousWithinAt
  refine ⟨_, hKc.isClosed.isOpen_compl.mem_nhds fun h =>
    hz (((image_mono hKZ).trans C.image_toRegion.le) h), ?_⟩
  rintro y ⟨hyK, hyR⟩
  obtain ⟨w, hw, rfl⟩ := C.image_toRegion.ge hyR
  obtain ⟨l, v, hv, rfl⟩ := mem_iUnion.1 (not_not.1 fun h => hyK ⟨w, h, rfl⟩)
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hw ⟨l, rfl⟩
  rw [C.toRegion_chart l v hv0]
  exact mem_iUnion.2 ⟨l, _, ⟨trivial, norm_pos_iff.2 hv0, mem_ball_zero_iff.1 hv⟩, rfl⟩

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] {b : Fin P.numComponents → ℝ × ℝ → F}
  (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
include hb hbd

/-- The ends of a capped component are the sides of the curves lying in it. -/
theorem exists_sides :
    ∃ τ : Fin C.numEnds → Bool, Injective (fun l => (C.curve l, τ l)) ∧
      Set.range (fun l => (C.curve l, τ l)) =
        {p | P.sideRegion b p = connectedComponentIn P.supportᶜ x} := by
  choose δ hδ τ hτ using fun l =>
    (C.isAnnularBand_band l).exists_subset_side (hb _).1 (C.band_core l) (hb (C.curve l)).2
  have hside : ∀ {i s y}, y ∈ b i '' (univ ×ˢ bif s then Ioi 0 else Iio 0) →
      y ∈ P.sideRegion b (i, s) := by
    rintro i s _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact SimpleDiagram.band_mem_sideRegion hb hbd i s (by cases s <;> simpa using hq)
  have hreg : ∀ l, P.sideRegion b (C.curve l, τ l) = connectedComponentIn P.supportᶜ x := fun l =>
    have hmem : C.band l (0, δ l / 2) ∈ P.sideRegion b (C.curve l, τ l) :=
      hside (hτ l ⟨_, ⟨trivial, half_pos (hδ l), half_lt_self (hδ l)⟩, rfl⟩)
    (connectedComponentIn_eq hmem).trans
      (connectedComponentIn_eq (C.band_mem l (half_pos (hδ l)))).symm
  have hopp : ∀ {i : Fin P.numComponents} {s : Bool} {r : ℝ × ℝ},
      b i r ∈ b i '' (univ ×ˢ bif s then Ioi 0 else Iio 0) →
        r.2 ∉ (bif s then Iio 0 else Ioi 0 : Set ℝ) := by
    intro i s r h
    rw [(hb i).1.apply_mem_image_prod_iff] at h
    cases s <;> simp at h ⊢ <;> exact h.le
  refine ⟨τ, fun k l hkl => by_contra fun hne => ?_, Subset.antisymm (range_subset_iff.2 hreg) ?_⟩
  · -- two ends of one curve are on opposite sides
    obtain ⟨hcur, hs⟩ := Prod.mk.inj hkl
    set ε := min (δ k) (δ l)
    have hε : 0 < ε := lt_min (hδ k) (hδ l)
    obtain ⟨y, hy, r, ⟨-, hr⟩, hry⟩ := mem_closure_iff.1
      ((hb (C.curve k)).1.range_core_subset_closure (hb _).2
        (S := bif τ k then Iio 0 else Ioi 0) (by cases τ k <;> simp) ⟨0, rfl⟩)
      _ ((C.isAnnularBand_band k).isLocalDiffeomorph.isOpenMap _
        (isOpen_univ.prod (isOpen_Ioo (a := -ε) (b := ε))))
      ⟨(0, 0), ⟨trivial, neg_lt_zero.2 hε, hε⟩, C.band_core k 0⟩
    obtain ⟨⟨t, u⟩, ⟨-, hu1, hu2⟩, rfl⟩ := hy
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · refine hopp (hry ▸ (?_ : C.band k (t, u) ∈ _)) hr
      have h := hτ l ⟨(t, -u), ⟨trivial, neg_pos.2 hu,
        by linarith [min_le_right (δ k) (δ l)]⟩, rfl⟩
      rwa [C.band_neg k l hne hcur, neg_neg, ← hcur, ← hs] at h
    · rw [C.band_core, ← (hb _).2] at hry
      have := ((hb _).1.injective_mod _ _ hry).1
      cases h : τ k <;> simp [h, this] at hr
    · exact hopp (hry ▸ hτ k ⟨(t, u), ⟨trivial, hu, hu2.trans_le (min_le_left _ _)⟩, rfl⟩) hr
  · -- each side in the component is at an end
    rintro ⟨i, s⟩ hp
    have hz : P.component i 0 ∉ connectedComponentIn P.supportᶜ x := fun h =>
      connectedComponentIn_subset _ _ h (mem_iUnion.2 ⟨i, 0, rfl⟩)
    obtain ⟨W, hW, hWR⟩ := C.exists_nhds_subset hz hδ
    obtain ⟨_, hyW, hy⟩ := mem_closure_iff_nhds.1
      ((hb i).1.range_core_subset_closure (hb i).2 (S := bif s then Ioi 0 else Iio 0)
        (by cases s <;> simp) ⟨0, rfl⟩) W hW
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hWR ⟨hyW, hp.le (hside hy)⟩)
    obtain ⟨r, hr, rfl⟩ := hy
    obtain ⟨r', hr', hrr⟩ := hτ l hl
    obtain rfl : C.curve l = i := by_contra fun hne =>
      disjoint_left.1 (hbd hne) ⟨_, hrr⟩ ⟨_, rfl⟩
    refine ⟨l, Prod.ext rfl ?_⟩
    have h := ((hb _).1.injective_mod _ _ hrr).1
    have h1 := hr'.2
    have h2 := hr.2
    cases hl' : τ l <;> cases s <;> simp [hl', h] at h1 h2 ⊢ <;> linarith

end CappedRegion

namespace SimpleDiagram.IsPantsDecomposition

variable [CompactSpace F] [T2Space F] [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F]
  {P : SimpleDiagram (𝓡 2) F} (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
  (hn : 1 < P.numComponents) {x : F} (hx : x ∉ P.support)
  {b : Fin P.numComponents → ℝ × ℝ → F}
  (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
include hP o hn hx hb hbd

/-- **Exactly three sides lie in each component** off a pants decomposition with at least two
curves. -/
theorem card_sideRegion :
    Nat.card {p // P.sideRegion b p = connectedComponentIn P.supportᶜ x} = 3 := by
  obtain ⟨C⟩ := P.nonempty_cappedRegion o (by omega) hx
  obtain ⟨τ, hτ, hr⟩ := C.exists_sides hb hbd
  rw [← coe_ofPred, ← hr, Nat.card_range_of_injective hτ, Nat.card_fin,
    C.numEnds_eq_three hP o hn hx]

/-- Every component off a pants decomposition with at least two curves is at a side of a curve,
so there are finitely many. -/
theorem exists_sideRegion : ∃ p, P.sideRegion b p = connectedComponentIn P.supportᶜ x := by
  have h := card_sideRegion hP o hn hx hb hbd
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 (h ▸ three_pos)).1
  exact ⟨p, hp⟩

end SimpleDiagram.IsPantsDecomposition

end Canon

end
