/-
A field for the structure of a generator, explicit outside small balls about the saddles.
-/
import Canon.Lemmas.Sutured.CountedSpinc.Bubble
import Canon.Lemmas.Sutured.CountedSpinc.Clearing
import Canon.Lemmas.Sutured.CountedSpinc.Readout
import Canon.Lemmas.Sutured.GeneratorSpinc.StandardEnd

/-!
# An explicit field of a generator

About the trajectory of every crossing of a generator the pole is turned over in the flow
coordinates along a disc of the surface.  This makes a zero near each of its two saddles, of
opposite sign, which cancel in small balls about the saddles.  So the structure of the generator
is that of a field which is explicit outside these balls.

## Main definitions

* `Sutured.CountedSpinc.coordDomain`, `Sutured.CountedSpinc.window`,
  `Sutured.CountedSpinc.discSum`.
* `Sutured.CountedSpinc.saddle`, `Sutured.CountedSpinc.IsSaddleBalls`,
  `Sutured.CountedSpinc.IsDisc`.

## Main result

* `Sutured.CountedSpinc.exists_isGeneratorSpinc_of_discs`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Topology Metric

noncomputable section

namespace Sutured.CountedSpinc

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The window that is one on `[-T, T]` and zero outside `(-T - 2, T + 2)`. -/
def window (T t : ℝ) : ℝ :=
  max 0 (min 1 ((T + 2 - |t|) / 2))

theorem window_mem (T t : ℝ) : window T t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_window (T : ℝ) : Continuous (window T) := by
  unfold window; fun_prop

theorem window_of_abs_le {T t : ℝ} (h : |t| ≤ T) : window T t = 1 := by
  rw [window, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem window_of_le_abs {T t : ℝ} (h : T + 2 ≤ |t|) : window T t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem window_eq_half {T t : ℝ} (h : window T t = 1 / 2) : |t| = T + 1 := by
  rcases le_or_gt |t| T with h1 | h1
  · rw [window_of_abs_le h1] at h; norm_num at h
  rcases le_or_gt (T + 2) |t| with h2 | h2
  · rw [window_of_le_abs h2] at h; norm_num at h
  rw [window, min_eq_right (by linarith), max_eq_right (by linarith)] at h
  linarith

theorem hasDerivAt_window {T : ℝ} (hT : 0 ≤ T) :
    (HasDerivAt (window T) (1 / 2) (-(T + 1)) ∧ window T (-(T + 1)) = 1 / 2) ∧
      HasDerivAt (window T) (-(1 / 2)) (T + 1) ∧ window T (T + 1) = 1 / 2 := by
  have e : ∀ t, T < |t| → |t| < T + 2 → window T t = (T + 2 - |t|) / 2 := fun t h1 h2 => by
    rw [window, min_eq_right (by linarith), max_eq_right (by linarith)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have hd : HasDerivAt (fun t : ℝ => (T + 2 + t) / 2) (1 / 2) (-(T + 1)) :=
      ((hasDerivAt_id _).const_add (T + 2)).div_const 2
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show -(T + 2) < -(T + 1) by linarith)
      (show -(T + 1) < -T by linarith)] with t ht
    rw [e t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
      (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1]), abs_of_neg (by linarith [ht.2]),
      sub_neg_eq_add]
  · rw [e _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), abs_neg, abs_of_pos (by linarith)]
    ring
  · have hd : HasDerivAt (fun t : ℝ => (T + 2 - t) / 2) (-(1 / 2)) (T + 1) := by
      have := ((hasDerivAt_id (T + 1)).const_sub (T + 2)).div_const 2
      simpa [neg_div] using this
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show T < T + 1 by linarith)
      (show T + 1 < T + 2 by linarith)] with t ht
    rw [e t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)
      (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.2), abs_of_pos (by linarith [ht.1])]
  · rw [e _ (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
    ring

/-- `U` is a disc about `z`, with a bump `b` which is one near `z`. -/
structure IsDisc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (z : S) (U : Set S)
    (b : S → ℝ) : Prop where
  /-- The disc is open. -/
  isOpen : IsOpen U
  /-- It holds the point. -/
  mem : z ∈ U
  /-- It lies in the chart at the point. -/
  subset_source : U ⊆ (chartAt ℂ z).source
  /-- The bump is continuous. -/
  continuous : Continuous b
  /-- The bump is one near the point. -/
  eventually_one : ∀ᶠ w in 𝓝 z, b w = 1
  /-- The bump lives in the disc. -/
  tsupport_subset : tsupport b ⊆ U
  /-- The bump has compact support. -/
  hasCompactSupport : HasCompactSupport b

/-- The sum of the bumps at the points. -/
def discSum {S : Type*} {d : ℕ} (b : S → S → ℝ) (p : Fin d → S) (w : S) : ℝ :=
  ∑ k, b (p k) w

theorem discSum_of_mem {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {b : S → S → ℝ} {U : S → Set S} {p : Fin d → S} (hd : ∀ k, IsDisc (p k) (U (p k)) (b (p k)))
    (hdis : ∀ k l, k ≠ l → Disjoint (U (p k)) (U (p l))) {k : Fin d} {w : S} (hw : w ∈ U (p k)) :
    discSum b p w = b (p k) w := by
  refine Finset.sum_eq_single k (fun l _ hlk => ?_) (by simp)
  by_contra h
  exact disjoint_left.1 (hdis l k hlk) ((hd l).tsupport_subset (subset_tsupport _ h)) hw

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The coordinates over `W` between the levels `-s` and `s`. -/
def coordDomain (Θ : ℝ → M → M) (W : Set D.Surface) (s : ℝ) : Set (ℝ × D.Surface) :=
  {x | x.2 ∈ W ∧ |D.height (flowMap D Θ x)| < s}

/-- The saddles, the lower ones first. -/
def saddle : Fin D.size ⊕ Fin D.size → M :=
  Sum.elim D.lowerZero D.upperZero

/-- The flat charts `Φ` carry disjoint closed balls of the radii `r` about the saddles. -/
structure IsSaddleBalls
    (Φ : Fin D.size ⊕ Fin D.size → PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞)
    (r : Fin D.size ⊕ Fin D.size → ℝ) : Prop where
  /-- The radii are positive. -/
  pos : ∀ i, 0 < r i
  /-- The saddle lies in its chart. -/
  mem_source : ∀ i, saddle D i ∈ (Φ i).source
  /-- The balls lie in the targets. -/
  subset_target : ∀ i, closedBall (Φ i (saddle D i)) (r i) ⊆ (Φ i).target
  /-- The balls are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint ((Φ i).symm '' closedBall (Φ i (saddle D i)) (r i))
    ((Φ j).symm '' closedBall (Φ j (saddle D j)) (r j))

/-- The ball about a saddle. -/
def saddleBall (Φ : Fin D.size ⊕ Fin D.size → PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞)
    (r : Fin D.size ⊕ Fin D.size → ℝ) (i : Fin D.size ⊕ Fin D.size) : Set M :=
  (Φ i).symm '' closedBall (Φ i (saddle D i)) (r i)

/-- The small open ball about a saddle. -/
def saddleCore (Φ : Fin D.size ⊕ Fin D.size → PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞)
    (r : Fin D.size ⊕ Fin D.size → ℝ) (i : Fin D.size ⊕ Fin D.size) : Set M :=
  (Φ i).symm '' ball (Φ i (saddle D i)) (r i / 7)

variable {D} {Φ : Fin D.size ⊕ Fin D.size → PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞}
  {r : Fin D.size ⊕ Fin D.size → ℝ}

theorem IsSaddleBalls.saddleCore_subset_interior (hS : IsSaddleBalls D Φ r)
    (i : Fin D.size ⊕ Fin D.size) : saddleCore D Φ r i ⊆ interior (saddleBall D Φ r i) := by
  have hlt : ball (Φ i (saddle D i)) (r i / 7) ⊆ closedBall (Φ i (saddle D i)) (r i) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hS.pos i]))
  exact interior_maximal (image_mono hlt)
    ((Φ i).symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      (hlt.trans (hS.subset_target i)))

/-- **An explicit field of a generator.**  If the pole turns over on discs about the points of a
generator, through the zeros of a function `a` of positive sign, then the structure of the
generator is that of a field which is, outside the balls about the saddles, the pole so turned. -/
theorem exists_isGeneratorSpinc_of_discs {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M}
    {s : ℝ} (h : IsDiagramFlow D v Θ s) {W : Set D.Surface} {ξ : D.Surface → ℂ}
    (hξ : ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W)
    (hξ0 : ∀ p ∈ W, ξ p ≠ 0) (hW : IsOpen W) (hS : IsSaddleBalls D Φ r) {T : ℝ} (hT : 1 ≤ T)
    {x : D.Generator} {p : Fin D.size → D.Surface}
    (hp : SymmetricProductSpace.mk p = (x : D.SymProduct)) (hlow : ∀ k, p k ∈ range (D.lower k))
    (σ : Equiv.Perm (Fin D.size)) (hup : ∀ k, p k ∈ range (D.upper (σ k))) {B : Fin D.size → Set M}
    (hBi : ∀ k, BalancedDiagram.IsInteriorBall (B k))
    (hBd : Pairwise fun k l => Disjoint (B k) (B l))
    (hBc : ∀ k, closure (range fun t => flowMap D Θ (t, p k)) ⊆ interior (B k))
    (hBl : ∀ k, saddleBall D Φ r (Sum.inl k) ⊆ B k)
    (hBu : ∀ k, saddleBall D Φ r (Sum.inr (σ k)) ⊆ B k)
    {U : D.Surface → Set D.Surface} {b : D.Surface → D.Surface → ℝ}
    (hdisc : ∀ k, IsDisc (p k) (U (p k)) (b (p k)))
    (hUd : ∀ k l, k ≠ l → Disjoint (U (p k)) (U (p l)))
    (hbox : ∀ k, ∀ t ∈ Icc (-T - 2) (T + 2), ∀ w ∈ U (p k),
      (t, w) ∈ coordDomain D Θ W s ∧ flowMap D Θ (t, w) ∈ B k)
    (hearly : ∀ k, ∀ t ∈ Icc (-T - 2) (-T), ∀ w ∈ U (p k),
      flowMap D Θ (t, w) ∈ saddleCore D Φ r (Sum.inl k))
    (hlate : ∀ k, ∀ t ∈ Icc T (T + 2), ∀ w ∈ U (p k),
      flowMap D Θ (t, w) ∈ saddleCore D Φ r (Sum.inr (σ k)))
    {a : ℝ × D.Surface → ℂ} (hac : ∀ k, ContinuousOn a (univ ×ˢ U (p k)))
    (ha0 : ∀ k, ∀ t, ∀ w ∈ U (p k), a (t, w) = 0 → w = p k)
    (had : ∀ k, ∀ t : ℝ, |t| = T + 1 → a (t, p k) = 0 ∧ ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧
      HasFDerivAt (fun u : ℝ × ℂ => a (u.1, (chartAt ℂ (p k)).symm u.2))
        (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, chartAt ℂ (p k) (p k))) :
    ∃ (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (hu : γ.IsBoundaryCompatible u),
      D.IsGeneratorSpinc x (SuturedManifold.Spinc.mk γ u hu) ∧
      ∀ q ∉ ⋃ i, interior (saddleBall D Φ r i),
        u q = patch D Θ ξ (coordDomain D Θ W s)
          (fun y => bubbleField (window T y.1) (a y) (discSum b p y.2)) q := by
  classical
  have := D.t2Space_surface
  set O := coordDomain D Θ W s with hOdef
  have hOo : IsOpen O := (hW.preimage continuous_snd).inter
    ((D.isGradientLike.2.1.continuous.comp h.continuous_flowMap).abs.isOpen_preimage _ isOpen_Iio)
  set g : ℝ × D.Surface → ℝ × ℂ :=
    fun y => bubbleField (window T y.1) (a y) (discSum b p y.2) with hg
  set C : Set (ℝ × D.Surface) := Icc (-T - 2) (T + 2) ×ˢ ⋃ k, tsupport (b (p k)) with hC
  have hCc : IsCompact C :=
    isCompact_Icc.prod (isCompact_iUnion fun k => (hdisc k).hasCompactSupport)
  have hCk : ∀ y ∈ C, ∃ k, y.2 ∈ U (p k) ∧ y ∈ O ∧ flowMap D Θ y ∈ B k := fun y hy => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy.2
    exact ⟨k, (hdisc k).tsupport_subset hk, hbox k y.1 hy.1 y.2 ((hdisc k).tsupport_subset hk)⟩
  have hCO : C ⊆ O := fun y hy => by obtain ⟨k, -, h1, -⟩ := hCk y hy; exact h1
  have hsum0 : ∀ w, w ∉ ⋃ k, tsupport (b (p k)) → discSum b p w = 0 := fun w hw =>
    Finset.sum_eq_zero fun k _ => image_eq_zero_of_notMem_tsupport fun hk => hw (mem_iUnion.2 ⟨k, hk⟩)
  have hg1 : ∀ y, y ∉ C → g y = (1, 0) := fun y hy => by
    by_cases h1 : y.1 ∈ Icc (-T - 2) (T + 2)
    · simp only [hg, hsum0 y.2 fun h2 => hy ⟨h1, h2⟩, bubbleField_of_zero]
    · have h2 : T + 2 ≤ |y.1| := le_of_lt (not_le.1 fun hle => h1 ⟨by linarith [(abs_le.1 hle).1],
        (abs_le.1 hle).2⟩)
      simp [hg, bubbleField, window_of_le_abs h2]
  have hsumc : Continuous (discSum b p) := continuous_finsetSum _ fun k _ => (hdisc k).continuous
  have hab : ∀ k t, ∀ w ∈ U (p k), a (t, w) ≠ 0 ∨ discSum b p w ≠ 0 := fun k t w hw => by
    by_cases ha : a (t, w) = 0
    · right
      rw [discSum_of_mem hdisc hUd hw, ha0 k t w hw ha, (hdisc k).eventually_one.self_of_nhds]
      exact one_ne_zero
    · exact Or.inl ha
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y.2 ∈ ⋃ k, tsupport (b (p k))
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      have hU : IsOpen (univ ×ˢ U (p k) : Set (ℝ × D.Surface)) := isOpen_univ.prod (hdisc k).isOpen
      exact (continuousOn_bubbleField ((continuous_window T).comp continuous_fst).continuousOn
        (hac k) (hsumc.comp continuous_snd).continuousOn fun z hz => hab k z.1 z.2 hz.2).continuousAt
        (hU.mem_nhds ⟨mem_univ _, (hdisc k).tsupport_subset hk⟩)
    · refine (continuousAt_const (y := ((1 : ℝ), (0 : ℂ)))).congr ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isClosed_iUnion_of_finite fun k => isClosed_tsupport _).isOpen_compl.mem_nhds hy)]
        with z hz
      simp only [hg, hsum0 z.2 hz, bubbleField_of_zero]
  have hgzero : ∀ y, g y = 0 → ∃ k, y.2 = p k ∧ |y.1| = T + 1 := fun y hy => by
    obtain ⟨hb, ha, hc⟩ := bubbleField_eq_zero_iff.1 hy
    have hyU : y.2 ∈ ⋃ k, tsupport (b (p k)) := by_contra fun hn => hb (hsum0 y.2 hn)
    obtain ⟨k, hk⟩ := mem_iUnion.1 hyU
    exact ⟨k, ha0 k y.1 y.2 ((hdisc k).tsupport_subset hk) ha, window_eq_half hc⟩
  set F := patch D Θ ξ O g with hF
  have hFc : Continuous fun q => (⟨q, F q⟩ : TangentBundle (𝓡∂ 3) M) := by
    have hc := continuousOn_patch (A := univ) (I := univ) (G := fun _ => g) h hξ hOo
      (fun y hy => hy.1) (fun y hy => hy.2.le) hCc hCO
      ((hgc.comp continuous_snd).continuousOn) fun _ _ y _ _ hyC => hg1 y hyC
    exact hc.comp_continuous (continuous_const (y := (0 : ℝ)) |>.prodMk continuous_id)
      fun q => ⟨mem_univ _, mem_univ _⟩
  -- the saddles
  have hzero : ∀ i, D.field (saddle D i) = 0 := fun i =>
    (D.isGradientLike.2.2.2.1 _).2 (by cases i; exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩])
  have hsad : ∀ i y, flowMap D Θ y ≠ saddle D i := fun i y e => by
    have h1 := h.field_flowMap_ne_zero y
    rw [e] at h1
    exact h1 ((h.eq_zero_iff _).2 (Or.inr (hzero i)))
  have hFfield : ∀ q, q ∉ flowMap D Θ '' C → F q = D.field q := fun q hq => by
    by_cases hqO : q ∈ flowMap D Θ '' O
    · obtain ⟨y, hy, rfl⟩ := hqO
      exact (patch_flowMap h hy).trans ((congrArg (readout D Θ ξ y)
        (hg1 y fun hc => hq ⟨y, hc, rfl⟩)).trans ((readout_north h y).trans (h.eq_field _ hy.2.le)))
    · exact patch_of_notMem hqO
  -- the other zeros
  set idx : Fin D.size ⊕ Fin D.size → Fin D.size := Sum.elim id σ.symm with hidx
  set tt : Fin D.size ⊕ Fin D.size → ℝ := Sum.elim (fun _ => -(T + 1)) (fun _ => T + 1) with htt
  set Q : Fin D.size ⊕ Fin D.size → M := fun i => flowMap D Θ (tt i, p (idx i)) with hQ
  have hQO : ∀ i, (tt i, p (idx i)) ∈ O := fun i =>
    (hbox _ _ (by rcases i with k | j <;> simp only [htt, Sum.elim_inl, Sum.elim_inr, mem_Icc] <;>
      constructor <;> linarith) _ (hdisc _).mem).1
  have hQcore : ∀ i, Q i ∈ saddleCore D Φ r i := by
    rintro (k | j)
    · exact hearly k (-(T + 1)) ⟨by linarith, by linarith⟩ _ (hdisc k).mem
    · have := hlate (σ.symm j) (T + 1) ⟨by linarith, by linarith⟩ _ (hdisc _).mem
      rwa [σ.apply_symm_apply] at this
  have habs : ∀ i, |tt i| = T + 1 := by
    rintro (k | j) <;> simp only [htt, Sum.elim_inl, Sum.elim_inr, abs_neg]
    all_goals exact abs_of_pos (by linarith)
  have hgQ : ∀ i, g (tt i, p (idx i)) = 0 := fun i => by
    refine bubbleField_eq_zero_iff.2 ⟨?_, (had _ _ (habs i)).1, ?_⟩
    · rw [discSum_of_mem hdisc hUd (hdisc _).mem, (hdisc _).eventually_one.self_of_nhds]
      exact one_ne_zero
    · rcases i with k | j
      exacts [(hasDerivAt_window (by linarith)).1.2, (hasDerivAt_window (by linarith)).2.2]
  set cA : Fin D.size ⊕ Fin D.size → E3 := fun i => Φ i (saddle D i) with hcA
  set cQ : Fin D.size ⊕ Fin D.size → E3 := fun i => Φ i (Q i) with hcQ
  have hQsrc : ∀ i, Q i ∈ (Φ i).source ∧ dist (cQ i) (cA i) < r i / 7 := fun i => by
    obtain ⟨z, hz, hzQ⟩ := hQcore i
    have hzt : z ∈ (Φ i).target := hS.subset_target i
      (closedBall_subset_closedBall (by linarith [hS.pos i]) (ball_subset_closedBall hz))
    refine ⟨hzQ ▸ (Φ i).map_target' hzt, ?_⟩
    simp only [hcQ, ← hzQ]
    rwa [show Φ i ((Φ i).symm z) = z from (Φ i).right_inv' hzt]
  set m : Fin D.size ⊕ Fin D.size → E3 := fun i => (2 : ℝ)⁻¹ • (cA i + cQ i) with hm
  set n : Fin D.size ⊕ Fin D.size → E3 := fun i => (2 : ℝ)⁻¹ • (cA i - cQ i) with hn
  have hmn : ∀ i, m i + n i = cA i ∧ m i - n i = cQ i := fun i => by
    simp only [hm, hn]; constructor <;> module
  have hn0 : ∀ i, n i ≠ 0 := fun i h0 => by
    obtain ⟨h1, h2⟩ := hmn i
    rw [h0, add_zero] at h1
    rw [h0, sub_zero, h1] at h2
    exact hsad i _ ((Φ i).injOn (hS.mem_source i) (hQsrc i).1 h2).symm
  have hsmall : ∀ i, closedBall (m i) (3 * ‖n i‖) ⊆ ball (cA i) (r i) := fun i z hz => by
    have h1 : ‖n i‖ ≤ r i / 14 := by
      rw [hn, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← dist_eq_norm, dist_comm]
      linarith [(hQsrc i).2]
    have h2 : dist (m i) (cA i) = ‖n i‖ := by
      rw [dist_eq_norm, ← (hmn i).1, sub_add_cancel_left, norm_neg]
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith [dist_triangle z (m i) (cA i), hS.pos i]
  have hsub : ∀ i, closedBall (m i) (3 * ‖n i‖) ⊆ closedBall (cA i) (r i) := fun i =>
    (hsmall i).trans ball_subset_closedBall
  have hsymA : ∀ i, (Φ i).symm (m i + n i) = saddle D i := fun i => by
    rw [(hmn i).1]; exact (Φ i).left_inv' (hS.mem_source i)
  have hsymQ : ∀ i, (Φ i).symm (m i - n i) = Q i := fun i => by
    rw [(hmn i).2]; exact (Φ i).left_inv' (hQsrc i).1
  have hFsad : ∀ i, ∀ᶠ q in 𝓝 (saddle D i), F q = D.field q := fun i => by
    filter_upwards [(hCc.image h.continuous_flowMap).isClosed.isOpen_compl.mem_nhds
      fun ⟨y, _, e⟩ => hsad i y e] with q hq
    exact hFfield q hq
  -- the derivatives
  have hdA : ∀ i, ∃ G : E3 →L[ℝ] E3, HasFDerivAt (flatRead (Φ i) F) G (cA i) ∧
      G.det = Sum.elim (fun _ => (-1 : ℝ)) (fun _ => 1) i := fun i => by
    have hev : flatRead (Φ i) F =ᶠ[𝓝 (cA i)] flatRead (Φ i) D.field := by
      have ht : Tendsto (Φ i).symm (𝓝 (cA i)) (𝓝 (saddle D i)) := by
        have := (Φ i).symm.toOpenPartialHomeomorph.continuousAt
          ((Φ i).map_source' (hS.mem_source i))
        have e : (Φ i).symm.toOpenPartialHomeomorph (Φ i (saddle D i)) = saddle D i :=
          (Φ i).left_inv' (hS.mem_source i)
        rw [ContinuousAt, e] at this
        exact this
      filter_upwards [ht.eventually (hFsad i)] with z hz
      simp only [flatRead, hz]
      rfl
    rcases i with k | j
    · obtain ⟨G, hG, hdet⟩ := (D.isGradientLike.2.2.2.2.1 k).1.exists_hasFDerivAt_flatRead
        (by norm_num) (Φ (Sum.inl k)) (hS.mem_source (Sum.inl k))
      exact ⟨G, hG.congr_of_eventuallyEq hev, by simpa using hdet⟩
    · obtain ⟨G, hG, hdet⟩ := (D.isGradientLike.2.2.2.2.2.1 j).1.exists_hasFDerivAt_flatRead
        (by norm_num) (Φ (Sum.inr j)) (hS.mem_source (Sum.inr j))
      exact ⟨G, hG.congr_of_eventuallyEq hev, by simpa using hdet⟩
  have hdQ : ∀ i, ∃ G : E3 →L[ℝ] E3, HasFDerivAt (flatRead (Φ i) F) G (cQ i) ∧
      0 < Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) i * G.det := fun i => by
    obtain ⟨ha, L, hL, hd⟩ := had (idx i) (tt i) (habs i)
    set k := idx i
    set φ := chartAt ℂ (p k)
    have hsymm : φ.symm (φ (p k)) = p k := φ.left_inv (mem_chart_source ℂ _)
    have hb1 : ∀ᶠ u in 𝓝 (tt i, φ (p k)), discSum b p (φ.symm u.2) = 1 := by
      have hev : ∀ᶠ w in 𝓝 (p k), discSum b p w = 1 := by
        filter_upwards [(hdisc k).eventually_one, (hdisc k).isOpen.mem_nhds (hdisc k).mem]
          with w hw hwU
        rw [discSum_of_mem hdisc hUd hwU, hw]
      exact (continuous_snd.tendsto (tt i, φ (p k))).eventually
        ((φ.tendsto_symm (mem_chart_source ℂ _)).eventually hev)
    obtain ⟨c', hc', hc0, hpos⟩ : ∃ c', HasDerivAt (window T) c' (tt i) ∧
        window T (tt i) = 1 / 2 ∧ 0 < Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) i * c' := by
      rcases i with k | j
      · exact ⟨_, (hasDerivAt_window (by linarith)).1.1, (hasDerivAt_window (by linarith)).1.2,
          by norm_num⟩
      · exact ⟨_, (hasDerivAt_window (by linarith)).2.1, (hasDerivAt_window (by linarith)).2.2,
          by norm_num⟩
    obtain ⟨L', hL', hdet⟩ := exists_hasFDerivAt_bubbleField (u₀ := (tt i, φ (p k)))
      (a := fun u : ℝ × ℂ => a (u.1, φ.symm u.2)) (b := fun u => discSum b p (φ.symm u.2))
      hc' hc0 hd (by simp only [hsymm]; exact ha) hb1
    obtain ⟨G, c, hc, hG, hGdet⟩ := exists_hasFDerivAt_flatRead_patch (g := g) h hξ hξ0 hW hOo
      (hQO i).1 (hQO i) (hgQ i) hL' (Φ i) (hQsrc i).1
    refine ⟨G, hG, ?_⟩
    rw [hGdet, hdet]
    have : 0 < c * (2 * (Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) i * c') * L.det) := by positivity
    linarith
  choose GA hGA hGAd using hdA
  choose GQ hGQ hGQd using hdQ
  obtain ⟨u, hu, hagree⟩ := exists_isBoundaryCompatible_eqOn D.tori_eq_empty hFc
    (isBoundaryVector_patch h) hn0 (fun i => (hsub i).trans (hS.subset_target i))
    (fun i j hij => (hS.disjoint hij).mono (image_mono (hsub i)) (image_mono (hsub j)))
    (fun q hq => by
      by_cases hqO : q ∈ flowMap D Θ '' O
      · obtain ⟨y, hy, rfl⟩ := hqO
        have hgy : g y = 0 := by
          by_contra hne
          exact readout_ne_zero h (hξ0 _ hy.1) hne ((patch_flowMap h hy).symm.trans hq)
        obtain ⟨k, hk, hkt⟩ := hgzero y hgy
        rcases (abs_eq (by linarith)).1 hkt with e | e
        · refine ⟨Sum.inr (σ k), Or.inr ?_⟩
          rw [hsymQ]
          simp only [hQ, htt, hidx, Sum.elim_inr, σ.symm_apply_apply, ← e, ← hk]
        · refine ⟨Sum.inl k, Or.inr ?_⟩
          rw [hsymQ]
          simp only [hQ, htt, hidx, Sum.elim_inl, id, ← e, ← hk]
      · rw [hF, patch_of_notMem hqO] at hq
        rcases (D.isGradientLike.2.2.2.1 q).1 hq with ⟨k, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨Sum.inl k, Or.inl (hsymA (Sum.inl k)).symm⟩
        · exact ⟨Sum.inr j, Or.inl (hsymA (Sum.inr j)).symm⟩)
    (fun i => by rw [hsymA]; exact (hFsad i).self_of_nhds.trans (hzero i))
    (fun i => by
      rw [hsymQ]
      exact (patch_flowMap h (hQO i)).trans (by
        rw [hgQ i]
        simp only [readout]
        have e : ((0 : ℝ × ℂ).1, (0 : ℝ × ℂ).2 * ξ (p (idx i))) = (0 : ℝ × ℂ) :=
          Prod.ext rfl (zero_mul _)
        exact (congrArg (fun w : ℝ × ℂ =>
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) (flowMap D Θ) (tt i, p (idx i)) w) e).trans
          (ContinuousLinearMap.map_zero _)))
    (G₁ := GA) (G₂ := GQ) (fun i => (hmn i).1.symm ▸ hGA i) (fun i => (hmn i).2.symm ▸ hGQ i)
    (fun i => by
      have h1 := hGQd i
      rw [hGAd i]
      rcases i with k | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;> linarith)
  have hopen : ∀ i, (Φ i).symm '' ball (m i) (3 * ‖n i‖) ⊆ interior (saddleBall D Φ r i) :=
    fun i => interior_maximal (image_mono (ball_subset_closedBall.trans (hsub i)))
      ((Φ i).symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans ((hsub i).trans (hS.subset_target i))))
  have houtB : ∀ q ∉ ⋃ i, interior (saddleBall D Φ r i), u q = F q := fun q hq =>
    hagree q fun hm => hq (iUnion_mono hopen hm)
  refine ⟨u, hu, ⟨p, B, fun k t => flowMap D Θ (t, p k), hp, hBi, hBd, fun k =>
    ⟨h.isMIntegralCurve_flowMap (hlow k) (hup k), by simp [flowMap, h.flow.map_zero], hBc k⟩,
    u, hu, fun q hq => ?_, rfl⟩, houtB⟩
  rw [houtB q fun hm => hq ?_]
  · refine hFfield q fun ⟨y, hy, e⟩ => hq ?_
    obtain ⟨k, -, -, hk⟩ := hCk y hy
    exact mem_iUnion.2 ⟨k, e ▸ hk⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases i with k | j
    · exact mem_iUnion.2 ⟨k, hBl k (interior_subset hi)⟩
    · refine mem_iUnion.2 ⟨σ.symm j, hBu _ ?_⟩
      rw [σ.apply_symm_apply]
      exact interior_subset hi

end Sutured.CountedSpinc
