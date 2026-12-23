/-
Long transformations cross anchored ones, and none is long by every length.
-/
import Canon.Lemmas.Surface.FlatCover.LineEnds
import Canon.Lemmas.Surface.FlatCover.Minimal
import Canon.Lemmas.Surface.FlatCover.Crossing.Configuration
import Canon.Lemmas.Surface.FlatCover.Crossing.Generic
import Canon.Lemmas.Surface.FlatCover.Crossing.LinePaths
import Canon.Lemmas.Surface.FlatCover.Crossing.LocallyCompact
import Canon.Lemmas.Surface.FlatCover.Crossing.ParityFacts

/-!
# Crossing in an irreducible structure

The facts on leaves which the bound and the crossing use hold in an irreducible structure.

* `Surface.FlatCover.leafFacts`, `crossFacts`.
* `Surface.FlatCover.exists_inter_nonempty_of_hLong_vAnchor`: a long transformation crosses one
  with a vertical anchor, for every choice of periodic lines.
* `Surface.FlatCover.exists_not_hLong`: no transformation is long by every length.
-/

open Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X]
  {D : FlatCover G X}

/-- The facts on leaves of the bound. -/
theorem leafFacts (P : D.IsIrreducible) : D.LeafFacts where
  sides l m hl hm t u t₁ t₂ e h₁ h₂ := by
    obtain ⟨hp, -, -⟩ := leaf_sides P.rotate (isHSeg_rotate_univ.2 hm) ordConnected_univ
      (isVSeg_rotate.2 hl) (mem_univ t₁) (mem_univ t₂) h₁ h₂ ⟨u, e.symm⟩
    have ht₁ : l t₁ ∈ (range m)ᶜ := fun hm' =>
      h₁.ne ((meet_unique P ordConnected_univ ordConnected_univ hl hm (mem_univ t₁) (mem_univ t)
        (mem_univ hm'.choose) (mem_univ u) hm'.choose_spec.symm e).1)
    have ht₂ : l t₂ ∈ (range m)ᶜ := fun hm' =>
      h₂.ne' ((meet_unique P ordConnected_univ ordConnected_univ hl hm (mem_univ t₂) (mem_univ t)
        (mem_univ hm'.choose) (mem_univ u) hm'.choose_spec.symm e).1)
    exact ⟨hp.disjoint.symm, ⟨ht₁, ht₂⟩, ⟨hp.subset_closure_right, hp.subset_closure_left⟩,
      by rw [union_comm, hp.union_eq]⟩
  range_eq _ _ hm hm' h := hm.range_eq hm' h
  dist_eq _ _ _ _ _ _ _ _ hm hm' hg hg' h₁ h₂ h₁' h₂' :=
    vdist_eq P.rotate (isHSeg_rotate_univ.2 hm) (isHSeg_rotate_univ.2 hm') (isVSeg_rotate.2 hg)
      (isVSeg_rotate.2 hg') h₁ h₂ h₁' h₂'
  finite_meet _ _ _ hγ hm hC := finite_smul_inter_leaf P.rotate (isHSeg_rotate_univ.2 hm) hγ hC
  countable_incomplete l hl :=
    hl.countable_not_complete.mono fun t ht => by simpa using ht

/-- The facts on leaves and paths of the crossing. -/
theorem crossFacts [LocallyCompactSpace X] (P : D.IsIrreducible) : D.CrossFacts where
  sidePair _ hl := exists_isSidePair P hl
  isClosed_range _ hm := (isClosedEmbedding_leaf P.rotate (isHSeg_rotate_univ.2 hm)).isClosed_range
  proper _ hl _ hC := (isClosedEmbedding_leaf P hl).isCompact_preimage hC
  finite_meet _ _ _ hγ hl hC := finite_smul_inter_leaf P hl hγ hC
  hPiece l g a t hl hg ht e :=
    hl.image_subset_range hg isPreconnected_Icc ht e
      (mem_image_of_mem g ⟨le_rfl, ht.1.trans ht.2⟩)
  vPiece l g a t U V hl hUV hg ht e h0 ha := by
    have ht0 : 0 < t := ht.1.lt_of_ne fun h => h0 (h ▸ e)
    have hta : t < a := ht.2.lt_of_ne fun h => ha (h ▸ e)
    have hz : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ht.1.trans ht.2⟩
    have hl' : a ∈ Icc (0 : ℝ) a := ⟨ht.1.trans ht.2, le_rfl⟩
    obtain ⟨hp, hright, hleft⟩ := leaf_sides P hl ordConnected_Icc hg hz hl' ht0 hta e
    have m₂ := hright a hl' hta
    have m₁ := hleft 0 hz ht0
    have hne : connectedComponentIn (range l)ᶜ (g a) ≠ connectedComponentIn (range l)ᶜ (g 0) :=
      fun h => disjoint_left.1 hp.disjoint m₂ (h ▸ m₂)
    constructor
    · have hor : g a ∈ U ∪ V := by rw [hUV.union_eq]; exact ha
      have hor' : g 0 ∈ U ∪ V := by rw [hUV.union_eq]; exact h0
      refine ⟨fun hu => hor.resolve_left fun h => hne ?_, fun hv => hor'.resolve_right fun h => hne ?_⟩
      · rw [hUV.connectedComponentIn_eq h, hUV.connectedComponentIn_eq hu]
      · rw [hUV.symm.connectedComponentIn_eq hv, hUV.symm.connectedComponentIn_eq h]
    · intro t' ht' e'
      obtain ⟨u, hu⟩ := e
      obtain ⟨u', hu'⟩ := e'
      exact (meet_unique P ordConnected_univ ordConnected_Icc hl hg (mem_univ u') (mem_univ u) ht'
        ht hu' hu).2
  exists_point W l hW hne hl hlf :=
    exists_regular_notMem_leaves hW hne hl
      (fun k _ hC => (isClosedEmbedding_leaf P (hl k)).isCompact_preimage hC) hlf
  exists_path W l hW hWc hl hlf y hy z hz hyr hzr hyl hzl :=
    exists_chain_notMem_leaves hW hWc hl
      (fun k _ hC => (isClosedEmbedding_leaf P (hl k)).isCompact_preimage hC) hlf hy hz hyr hzr
      hyl hzl

omit [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [ContinuousConstSMul G X] in
/-- A piece of a horizontal leaf between two parameters, with parameters starting at zero. -/
theorem IsHSeg.exists_normal {g : ℝ → X} {a b : ℝ} (hg : D.IsHSeg g (uIcc a b)) :
    ∃ h, D.IsHSeg h (Icc 0 |b - a|) ∧ h 0 = g a ∧ h |b - a| = g b := by
  obtain ⟨h, hh, h0, h1⟩ := IsVSeg.exists_normal (D := D.rotate) (isVSeg_rotate.2 hg)
  exact ⟨h, isVSeg_rotate.1 hh, h0, h1⟩

omit [ContinuousConstSMul G X] in
/-- **Two leaves at a fixed distance do not run long beside each other.** -/
theorem exists_crossing_width [Nonempty D.Special] (P : D.IsIrreducible) {ε : ℝ} (hε : 0 < ε) :
    ∃ W, ∀ l l' m m' (s t s' t' x y x' y' : ℝ), D.IsHSeg l univ → D.IsHSeg l' univ →
      D.IsVSeg m univ → D.IsVSeg m' univ → l s = m x → l t = m' y → l' s' = m x' →
      l' t' = m' y' → |x' - x| = ε → |t - s| ≤ W := by
  obtain ⟨W, hW⟩ := P.isMinimal.exists_width_bound hε
  refine ⟨max W 0, fun l l' m m' s t s' t' x y x' y' hl hl' hm hm' e₀ e₁ e₂ e₃ hx => ?_⟩
  rcases eq_or_ne s t with rfl | hst
  · simp
  have hy : y ≠ y' := fun h => by
    subst h
    have hr := hl.range_eq hl' ⟨_, ⟨t, rfl⟩, ⟨t', e₃.trans e₁.symm⟩⟩
    obtain ⟨u, hu⟩ : m x' ∈ range l := hr ▸ ⟨s', e₂⟩
    have := (meet_unique P ordConnected_univ ordConnected_univ hl hm (mem_univ s) (mem_univ u)
      (mem_univ x) (mem_univ x') e₀ hu).2
    simp [this] at hx
    exact hε.ne' hx.symm
  have ht : s' ≠ t' := fun h => by
    subst h
    have hr := hm.range_eq hm' ⟨_, ⟨x', rfl⟩, ⟨y', e₃.symm.trans e₂⟩⟩
    obtain ⟨u, hu⟩ : l t ∈ range m := hr ▸ ⟨y, e₁.symm⟩
    exact hst (meet_unique P ordConnected_univ ordConnected_univ hl hm (mem_univ s) (mem_univ t)
      (mem_univ x) (mem_univ u) e₀ hu.symm).1
  obtain ⟨g, hg, g0, g1⟩ := (hl.mono (subset_univ (uIcc s t))).exists_normal
  obtain ⟨g', hg', g0', g1'⟩ := (hl'.mono (subset_univ (uIcc s' t'))).exists_normal
  obtain ⟨n, hn, n0, n1⟩ := (hm.mono (subset_univ (uIcc x x'))).exists_normal
  obtain ⟨n', hn', n0', n1'⟩ := (hm'.mono (subset_univ (uIcc y y'))).exists_normal
  obtain ⟨-, -, c, f, hc, hf, -⟩ := exists_rectangle P (abs_pos.2 (sub_ne_zero.2 hst.symm))
    (hx ▸ hε) (abs_pos.2 (sub_ne_zero.2 ht.symm)) (abs_pos.2 (sub_ne_zero.2 hy.symm)) hg hn' hn hg'
    (by rw [g0, n0, e₀]) (by rw [g1, n0', e₁]) (by rw [n1, g0', e₂]) (by rw [g1', n1', e₃])
  have := hW f |t - s| c (by rcases hc with rfl | rfl <;> simp [hx, abs_of_pos hε]) hf
  rw [abs_abs] at this
  exact this.le.trans (le_max_left _ _)

/-- **Crossing.** In an irreducible structure a transformation which is long enough crosses, for
every choice of periodic lines, a translate of every transformation with an anchor of length
`ε`. -/
theorem exists_inter_nonempty_of_hLong_vAnchor (P : D.IsIrreducible) {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀, ∀ α β, D.HLong α H₀ → D.VAnchor β ε → ∀ L L' : ℝ → X, Continuous L → Continuous L' →
      (∀ t, L (t + 1) = α • L t) → (∀ t, L' (t + 1) = β • L' t) →
      ∃ a : G, (range L ∩ (a • ·) '' range L').Nonempty :=
  have := D.locallyCompactSpace
  exists_inter_nonempty_of_long (leafFacts P) (crossFacts P) (parityFacts P.noInvariantLeaf)
    P.isMinimal (fun _ _ hc h => h.exists_leaf hc) hε

/-- **The bound.** In an irreducible structure with a special point no transformation is long by
every length. -/
theorem exists_not_hLong [Nonempty D.Special] (P : D.IsIrreducible) (γ : G) :
    ∃ H, ¬ D.HLong γ H :=
  exists_not_long (leafFacts P) (exists_band (D := D) γ).some P.noInvariantLeaf
    (fun _ _ hl hl' h => hl.range_eq hl' h)
    (fun _ _ _ _ _ _ _ _ hl hl' hg hg' h₁ h₂ h₁' h₂' =>
      vdist_eq P hl hl' hg hg' h₁ h₂ h₁' h₂')
    (fun _ hε => exists_crossing_width P hε) fun _ hH h => h.exists_leaf hH

end Surface.FlatCover
