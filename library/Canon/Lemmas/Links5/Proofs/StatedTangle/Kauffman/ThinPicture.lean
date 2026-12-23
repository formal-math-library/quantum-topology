/-
Thin bands of the standard pictures in a column.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.Column
import Canon.Lemmas.Skein.Bridge.Chart

/-!
# Thin bands in a column

A stated tangle of framed curves with a standard picture in a column has thin bands whose
transversals depend on the framed points alone.  In the box of the column these bands are upright
ribbons over the picture; outside they do not depend on the picture.

## Main definitions

* `Links5.pointBands`: bands whose transversals depend on the framed points alone.
* `Links5.thinPicture`: upright ribbons over a standard picture.

## Main results

* `Links5.eventually_forall_pointBands_notMem`: thin bands are near their cores.
* `Links5.inter_crossBox_eq`: the bands in the box.
* `Links5.diff_crossBox_subset`: the bands outside the box.
-/

open Set Function Filter Skein
open Canon.Skein (FramedPoint modelBox planePoint AgreesInColumn IsColumn IsPlaneChartMap)
open Skein.MarkedBridge (crossStrip cubeMap)
open scoped Manifold ContDiff Topology

namespace Links5

/-- Near the middle line a band over a compact set of parameters avoids a closed set which its
middle line avoids. -/
theorem eventually_forall_notMem {X : Type*} [TopologicalSpace X] {f : ℝ × ℝ → X} {D : Set ℝ}
    (hD : IsCompact D) (hf : ContinuousOn f (D ×ˢ Icc (-1) 1)) {B : Set X} (hB : IsClosed B)
    (h : ∀ t ∈ D, f (t, 0) ∉ B) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ t ∈ D, ∀ s, |s| ≤ w → f (t, s) ∉ B := by
  have hc : IsCompact (D ×ˢ Icc (-1 : ℝ) 1) := hD.prod isCompact_Icc
  have hZ : IsCompact ((fun p : ℝ × ℝ => |p.2|) '' (D ×ˢ Icc (-1) 1 ∩ f ⁻¹' B)) :=
    (hc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hc.isClosed hB)
      inter_subset_left).image (by fun_prop)
  have h0 : (0 : ℝ) ∈ ((fun p : ℝ × ℝ => |p.2|) '' (D ×ˢ Icc (-1) 1 ∩ f ⁻¹' B))ᶜ := by
    rintro ⟨⟨t, s⟩, ⟨⟨ht, -⟩, hs⟩, e⟩
    obtain rfl : s = 0 := abs_eq_zero.1 e
    exact h t ht hs
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hZ.isClosed.isOpen_compl 0 h0
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with w hw t ht s hs hB'
  have hs1 : |s| ≤ 1 := hs.trans (hw.2.le.trans (min_le_right _ _))
  have hmem : |s| ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_abs]
    exact hs.trans_lt (hw.2.trans_le (min_le_left _ _))
  exact hball hmem ⟨(t, s), ⟨⟨ht, abs_le.1 hs1⟩, hB'⟩, rfl⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

section Column

variable {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r l : ℝ} {K : Set (FramedPoint F)}
  {E : Set ((F × ℝ) × ℤˣ)} {k : Fin 3} {γ : Canon.Skein.StatedTangle F}

/-- The framed points of a tangle over the chart of a column are those of the picture there. -/
theorem mem_pictureCores_of_mem_support (hψ : IsPlaneChartMap ψ) (hl : 1 / 8 ≤ l) (hl' : l ≤ 1 / 2)
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    (hγ : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (cubePicture l k) ∅ γ)
    {x : FramedPoint F} (hx : x ∈ γ.support) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ i, |p i| < 1 / l) (e : x.proj = cubeChart ψ c r l p) :
    p ∈ pictureCores k ∧ x = ⟨cubeChart ψ c r l p, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ := by
  have hbox := (cubeMap_mem_modelBox hl hl').2 hp
  rcases hγ.1.subset hx with h | ⟨q, ⟨⟨p', hp', rfl⟩, -⟩, rfl⟩
  · exact absurd ⟨x, h, e⟩ fun h' => Set.disjoint_left.1 hK.2.2.2 h' ⟨_, hbox, rfl⟩
  · obtain rfl : p' = p := (isOpenEmbedding_cubeChart hψ hK.1.ne' hl).injective e
    exact ⟨hp', rfl⟩

/-- The points of the picture are framed points of the tangle. -/
theorem mem_support_of_mem_pictureCores (hl : 1 / 8 ≤ l) (hl' : l ≤ 1 / 2)
    (hγ : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (cubePicture l k) ∅ γ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ pictureCores k) (hp' : ∀ i, |p i| < 1 / l) :
    (⟨cubeChart ψ c r l p, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ : FramedPoint F) ∈ γ.support :=
  hγ.1.superset (.inr ⟨_, ⟨⟨p, hp, rfl⟩, (cubeMap_mem_modelBox hl hl').2 hp'⟩, rfl⟩)

end Column

/-! ### Bands which depend only on the framed points -/

/-- The bands through the framed points of the curves `γ`, of half width `w`, when the transversal
through the framed point `x` is `R x`. -/
def pointBands (R : FramedPoint F → ℝ → F × ℝ) (w : ℝ) {n : ℕ} (γ : Fin n → ℝ → FramedPoint F)
    (i : Fin n) (p : ℝ × ℝ) : F × ℝ := R (γ i p.1) (w * p.2)

variable {R : FramedPoint F → ℝ → F × ℝ} {w : ℝ}

/-- The points of the bands of a tangle. -/
theorem bandSystemSet_pointBands (γ : Canon.Skein.StatedTangle F) :
    bandSystemSet (pointBands R w γ.loop) (pointBands R w γ.arc) =
      {y | ∃ x ∈ γ.support, ∃ s ∈ Icc (-1 : ℝ) 1, R x (w * s) = y} := by
  ext y
  constructor
  · rintro (⟨i, t, s, hs, rfl⟩ | h)
    · exact ⟨_, .inl (mem_iUnion.2 ⟨i, t, rfl⟩), s, abs_le.1 hs, rfl⟩
    · obtain ⟨j, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, .inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩), s, hs, rfl⟩
  · rintro ⟨x, hx | hx, s, hs, rfl⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact .inl ⟨i, t, s, abs_le.2 hs, rfl⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨j, (t, s), ⟨ht, hs⟩, rfl⟩)

/-- The labelled ends of the bands of a tangle. -/
theorem bandEnds_pointBands (γ : Canon.Skein.StatedTangle F) (ε : ℤˣ) :
    bandEnds (pointBands R w γ.arc) (fun j b => γ.state (j, b)) ε =
      {y | ∃ x ∈ γ.support, (x.proj, ε) ∈ γ.statedEnds ∧
        ∃ s ∈ Icc (-1 : ℝ) 1, R x (w * s) = y} := by
  ext y
  constructor
  · rintro ⟨j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩
    · exact ⟨_, γ.endPoint_mem_support (j, false), ⟨(j, false), Prod.ext rfl hσ⟩, s, hs, rfl⟩
    · exact ⟨_, γ.endPoint_mem_support (j, true), ⟨(j, true), Prod.ext rfl hσ⟩, s, hs, rfl⟩
  · rintro ⟨x, hx, ⟨⟨j, b⟩, e⟩, s, hs, rfl⟩
    obtain rfl := γ.eq_of_mem_support (γ.endPoint_mem_support (j, b)) hx (congrArg Prod.fst e)
    have hσ : γ.state (j, b) = ε := congrArg Prod.snd e
    cases b
    · exact ⟨j, s, hs, .inl ⟨hσ, rfl⟩⟩
    · exact ⟨j, s, hs, .inr ⟨hσ, rfl⟩⟩

/-- Thin bands through framed points off an open set avoid a compact part of that set. -/
theorem eventually_forall_pointBands_notMem [T2Space F] {γ : Canon.Skein.StatedTangle F} {w₀ : ℝ}
    (hw₀ : 0 < w₀) (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (pointBands R w₀ γ.loop)
      (pointBands R w₀ γ.arc)) (h0 : ∀ x ∈ γ.support, R x 0 = x.proj) {A B : Set (F × ℝ)}
    (hA : IsOpen A) (hB : IsCompact B) (hBA : B ⊆ A) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ x ∈ γ.support, x.proj ∉ A → ∀ s, |s| ≤ w → R x s ∉ B := by
  have ht : Tendsto (fun w : ℝ => w / w₀) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun w : ℝ => w / w₀) (𝓝 0) (𝓝 (0 / w₀)) := tendsto_id.div_const w₀
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact div_pos hw hw₀
  have key : ∀ {g : ℝ → FramedPoint F}, (∀ t ∈ Icc (0 : ℝ) 1, g t ∈ γ.support) →
      ContinuousOn (fun p : ℝ × ℝ => R (g p.1) (w₀ * p.2)) (Icc 0 1 ×ˢ Icc (-1) 1) →
      ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, (g t).proj ∉ A → ∀ s, |s| ≤ w →
        R (g t) s ∉ B := by
    intro g hg hc
    have hcore : ContinuousOn (fun t => (g t).proj) (Icc 0 1) :=
      (hc.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop) fun t ht =>
        ⟨ht, by norm_num, by norm_num⟩).congr fun t ht => by simp [h0 _ (hg t ht)]
    have hD : IsCompact (Icc (0 : ℝ) 1 ∩ (fun t => (g t).proj) ⁻¹' Aᶜ) :=
      isCompact_Icc.of_isClosed_subset
        (hcore.preimage_isClosed_of_isClosed isClosed_Icc hA.isClosed_compl) inter_subset_left
    have h := eventually_forall_notMem hD
      (hc.mono (prod_mono inter_subset_left subset_rfl)) hB.isClosed fun t ht => by
        rw [mul_zero, h0 _ (hg t ht.1)]
        exact fun h' => ht.2 (hBA h')
    filter_upwards [ht.eventually h] with w hw t ht htA s hs
    have := hw t ⟨ht, htA⟩ (s / w₀) (by
      rw [abs_div, abs_of_pos hw₀]
      exact div_le_div_of_nonneg_right hs hw₀.le)
    rwa [mul_div_cancel₀ _ hw₀.ne'] at this
  have hloop := fun i => key (g := γ.loop i) (fun t _ => .inl (mem_iUnion.2 ⟨i, t, rfl⟩))
    (hp.1.1.1 i).continuous.continuousOn
  have harc := fun j => key (g := γ.arc j) (fun t ht => .inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩))
    (hp.1.2.1 j).continuousOn
  filter_upwards [eventually_all.2 hloop, eventually_all.2 harc] with w hl ha x hx hxA s hs
  rcases hx with hx | hx
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    have e : γ.loop i (t - ⌊t⌋ * 1) = γ.loop i t :=
      (γ.isTangleBand.loops.periodic i).sub_int_mul_eq ⌊t⌋
    rw [mul_one] at e
    rw [← e] at hxA ⊢
    exact hl i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ hxA s hs
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact ha j t ht hxA s hs

/-! ### Thin pictures in a column -/

/-- The upright ribbons of half width `w / 4` over the middle lines of a standard picture. -/
def thinPicture (w : ℝ) (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ q ∈ pictureCores k, q 0 = p 0 ∧ q 1 = p 1 ∧ |p 2 - q 2| ≤ w / 4}

theorem thinPicture_zero (w : ℝ) : thinPicture w 0 = Bridge.thinCrossing w := by
  ext p
  constructor
  · rintro ⟨_, ⟨v, X, rfl⟩, h0, h1, h2⟩
    fin_cases v
    · have e0 : X = p 0 := h0
      have e1 : (0 : ℝ) / 4 = p 1 := h1
      subst e0
      exact .inl ⟨by rw [← e1, zero_div], h2⟩
    · have e0 : (0 : ℝ) / 4 = p 0 := h0
      have e1 : X = p 1 := h1
      subst e1
      refine .inr ⟨by rw [← e0, zero_div], ?_⟩
      have h2 : |p 2 - -hill (p 1)| ≤ w / 4 := h2
      rwa [sub_neg_eq_add] at h2
  · rintro (⟨h1, h2⟩ | ⟨h0, h2⟩)
    · exact ⟨_, ⟨0, p 0, rfl⟩, rfl, (zero_div _).trans h1.symm, h2⟩
    · refine ⟨_, ⟨1, p 1, rfl⟩, (zero_div _).trans h0.symm, rfl, ?_⟩
      show |p 2 - -hill (p 1)| ≤ w / 4
      rwa [sub_neg_eq_add]

theorem thinRibbon_smoothingCores (w κ : ℝ) :
    {p | ∃ q ∈ OtherBridge.smoothingCores κ, q 0 = p 0 ∧ q 1 = p 1 ∧ |p 2 - q 2| ≤ w / 4} =
      Bridge.thinRibbon w (OtherBridge.smoothingCores κ) := by
  ext p
  constructor
  · rintro ⟨q, ⟨hz, hq⟩, h0, h1, h2⟩
    rw [hz, sub_zero] at h2
    exact ⟨h2, rfl, by simpa [← h0, ← h1] using hq⟩
  · rintro ⟨h2, hz, hq⟩
    exact ⟨_, ⟨hz, hq⟩, rfl, rfl, by simpa using h2⟩

theorem thinPicture_one (w : ℝ) :
    thinPicture w 1 = Bridge.thinRibbon w KauffmanSphere.zeroArcs := by
  rw [OtherBridge.zeroArcs_eq]
  exact thinRibbon_smoothingCores w 1

theorem thinPicture_two (w : ℝ) :
    thinPicture w 2 = Bridge.thinRibbon w KauffmanSphere.inftyArcs := by
  rw [OtherBridge.inftyArcs_eq]
  exact thinRibbon_smoothingCores w (-1)

/-- Far from the middle the middle lines of the pictures are the coordinate axes. -/
theorem mem_pictureCores_of_far {k k' : Fin 3} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ pictureCores k) (h : 2 < |p 0| ∨ 2 < |p 1|) : p ∈ pictureCores k' := by
  have hhill : ∀ X : ℝ, 2 < |X| → hill X = 0 := fun X hX => hill_of_one_le (by linarith)
  -- on an axis at height zero
  have hax : p 2 = 0 ∧ ((p 1 = 0 ∧ 2 < |p 0|) ∨ (p 0 = 0 ∧ 2 < |p 1|)) := by
    fin_cases k
    · obtain ⟨v, X, rfl⟩ := hp
      fin_cases v
      · have h1 : crossStrip 0 (X, 0) 1 = 0 := zero_div 4
        have h' : 2 < |X| := h.resolve_right fun h' => by
          rw [show crossStrip ((fun i => i) ⟨0, by norm_num⟩) (X, 0) 1 = 0 from h1] at h'
          norm_num at h'
        exact ⟨hhill X h', .inl ⟨h1, h'⟩⟩
      · have h1 : crossStrip 1 (X, 0) 0 = 0 := zero_div 4
        have h' : 2 < |X| := h.resolve_left fun h' => by
          rw [show crossStrip ((fun i => i) ⟨1, by norm_num⟩) (X, 0) 0 = 0 from h1] at h'
          norm_num at h'
        exact ⟨(congrArg Neg.neg (hhill X h')).trans neg_zero, .inr ⟨h1, h'⟩⟩
    · have hp : p ∈ KauffmanSphere.zeroArcs := OtherBridge.zeroArcs_eq.superset hp
      refine ⟨hp.1, (Bridge.zeroArc_cases hp.2).resolve_left fun h' => ?_⟩
      rcases h with h | h <;> linarith [h'.1, h'.2]
    · have hp : p ∈ KauffmanSphere.inftyArcs := OtherBridge.inftyArcs_eq.superset hp
      refine ⟨hp.1, (Bridge.inftyArc_cases hp.2).resolve_left fun h' => ?_⟩
      rcases h with h | h <;> linarith [h'.1, h'.2]
  obtain ⟨h2, hax⟩ := hax
  fin_cases k'
  · rcases hax with ⟨h1, h0⟩ | ⟨h0, h1⟩
    · refine ⟨0, p 0, ?_⟩
      ext i
      fin_cases i
      · rfl
      · exact h1.trans (zero_div 4).symm
      · exact h2.trans (hhill _ h0).symm
    · refine ⟨1, p 1, ?_⟩
      ext i
      fin_cases i
      · exact h0.trans (zero_div 4).symm
      · rfl
      · exact h2.trans ((congrArg Neg.neg (hhill _ h1)).trans neg_zero).symm
  · exact OtherBridge.zeroArcs_eq.subset ⟨h2, Bridge.zeroArc_of_axis hax⟩
  · exact OtherBridge.inftyArcs_eq.subset ⟨h2, Bridge.inftyArc_of_axis hax⟩

section Thin

variable {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ} {K : Set (FramedPoint F)}
  {E : Set ((F × ℝ) × ℤˣ)} {k k' : Fin 3} {γ γ' : Canon.Skein.StatedTangle F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The upright transversal through a point of a middle line. -/
theorem apply_columnPoint
    (hR : ∀ x : FramedPoint F, x.vector.1 = 0 → ∀ s, R x s = (x.proj.1, x.proj.2 + s * x.vector.2))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ pictureCores k) {s : ℝ} (hs : |32 * s| ≤ 1 / 4) :
    R ⟨cubeChart ψ c r (1 / 4) p, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ s =
      cubeChart ψ c r (1 / 4) !₂[p 0, p 1, p 2 + 32 * s] := by
  have h2 := abs_two_le_of_mem_pictureCores hp
  rw [cubeChart_add_vertical (h2.trans (by norm_num)) ((abs_add_le _ _).trans (by linarith)),
    hR _ rfl]
  refine Prod.ext rfl ?_
  show (cubeChart ψ c r (1 / 4) p).2 + s * r = (cubeChart ψ c r (1 / 4) p).2 + 32 * s / 32 * r
  ring

variable (hψ : IsPlaneChartMap ψ) (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
  (hR : ∀ x : FramedPoint F, x.vector.1 = 0 → ∀ s, R x s = (x.proj.1, x.proj.2 + s * x.vector.2))
  (hw : 0 < w) (hw' : 128 * w ≤ 1)
  (hγ : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (cubePicture (1 / 4) k) ∅ γ)
include hR hw hw' hγ

/-- Outside the box the thin bands of a tangle are those of any tangle with another picture. -/
theorem diff_crossBox_subset
    (hγ' : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (cubePicture (1 / 4) k') ∅ γ') :
    {y | ∃ x ∈ γ.support, ∃ s ∈ Icc (-1 : ℝ) 1, R x (w * s) = y} \
        cubeChart ψ c r (1 / 4) '' KauffmanSphere.crossBox ⊆
      {y | ∃ x ∈ γ'.support, ∃ s ∈ Icc (-1 : ℝ) 1, R x (w * s) = y} := by
  rintro _ ⟨⟨x, hx, s, hs, rfl⟩, hy⟩
  refine ⟨x, ?_, s, hs, rfl⟩
  rcases hγ.1.subset hx with h | ⟨q, ⟨⟨p, hp, rfl⟩, hbox⟩, rfl⟩
  · exact hγ'.1.superset (.inl h)
  · have hp4 := (cubeMap_mem_modelBox (by norm_num) (by norm_num)).1 hbox
    refine mem_support_of_mem_pictureCores (by norm_num) (by norm_num) hγ'
      (mem_pictureCores_of_far hp ?_) hp4
    by_contra hn
    obtain ⟨h0, h1⟩ := not_or.1 hn
    have hs' : |32 * (w * s)| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hw, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
      have := abs_le.2 hs
      nlinarith
    refine hy ⟨_, fun i => ?_, (apply_columnPoint hR hp hs').symm⟩
    have h2 := abs_two_le_of_mem_pictureCores hp
    fin_cases i
    · exact (not_lt.1 h0).trans (by norm_num)
    · exact (not_lt.1 h1).trans (by norm_num)
    · exact (abs_add_le _ _).trans (by linarith)

include hψ hK

/-- In the box the thin bands of a tangle are the ribbons of its picture. -/
theorem inter_crossBox_eq
    (hoff : ∀ x ∈ γ.support, x.proj ∉ cubeChart ψ c r (1 / 4) '' {p | ∀ i, |p i| < 3} →
      ∀ s, |s| ≤ w → R x s ∉ cubeChart ψ c r (1 / 4) '' KauffmanSphere.crossBox) :
    {y | ∃ x ∈ γ.support, ∃ s ∈ Icc (-1 : ℝ) 1, R x (w * s) = y} ∩
        cubeChart ψ c r (1 / 4) '' KauffmanSphere.crossBox =
      cubeChart ψ c r (1 / 4) '' (thinPicture (128 * w) k ∩ KauffmanSphere.crossBox) := by
  have hinj := (isOpenEmbedding_cubeChart (c := c) hψ hK.1.ne'
    (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4)).injective
  have hws : ∀ {s : ℝ}, |s| ≤ 1 → |w * s| ≤ w := fun {s} hs => by
    rw [abs_mul, abs_of_pos hw]
    nlinarith
  have hs32 : ∀ {s : ℝ}, |s| ≤ 1 → |32 * (w * s)| ≤ 1 / 4 := fun hs => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith [hws hs]
  ext y
  constructor
  · rintro ⟨⟨x, hx, s, hs, rfl⟩, hy⟩
    have hs1 := abs_le.2 hs
    obtain ⟨p, hp, e⟩ := not_not.1 fun h => hoff x hx h _ (hws hs1) hy
    obtain ⟨hpc, rfl⟩ := mem_pictureCores_of_mem_support hψ (by norm_num) (by norm_num) hK hγ hx
      (fun i => (hp i).trans (by norm_num)) e.symm
    rw [apply_columnPoint hR hpc (hs32 hs1)] at hy ⊢
    obtain ⟨p', hp', e'⟩ := hy
    obtain rfl := hinj e'
    refine ⟨!₂[p 0, p 1, p 2 + 32 * (w * s)], ⟨⟨p, hpc, rfl, rfl, ?_⟩, hp'⟩, rfl⟩
    show |p 2 + 32 * (w * s) - p 2| ≤ 128 * w / 4
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith [hws hs1]
  · rintro ⟨p, ⟨⟨q, hq, h0, h1, h2⟩, hp⟩, rfl⟩
    refine ⟨?_, p, hp, rfl⟩
    have hq4 : ∀ i, |q i| < 1 / (1 / 4) := fun i => by
      fin_cases i
      · exact (congrArg abs h0).trans_lt ((hp 0).trans_lt (by norm_num))
      · exact (congrArg abs h1).trans_lt ((hp 1).trans_lt (by norm_num))
      · exact (abs_two_le_of_mem_pictureCores hq).trans_lt (by norm_num)
    have hs : |(p 2 - q 2) / (32 * w)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 32 * w), div_le_one (by positivity)]
      linarith
    refine ⟨_, mem_support_of_mem_pictureCores (by norm_num) (by norm_num) hγ hq hq4, _,
      abs_le.1 hs, ?_⟩
    rw [apply_columnPoint hR hq (hs32 hs)]
    congr 1
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · show q 2 + 32 * (w * ((p 2 - q 2) / (32 * w))) = p 2
      field_simp
      ring

end Thin

end Links5
