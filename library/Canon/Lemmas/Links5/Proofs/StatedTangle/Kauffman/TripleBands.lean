/-
The bands of a skein triple of stated tangles.
-/
import Canon.Bridge.Proofs.Skein.CrossingModels
import Canon.Bridge.Proofs.Skein.Marked.Windows
import Canon.Lemmas.Links5.Proofs.StatedTangle.Inner
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Skein.BigonStrip.Sign
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.Wall.ParamDiffeo
import Canon.Lemmas.Skein.Wall.WallBoxes
import Canon.Lemmas.Skein.Wall.WallTransverse

/-!
# The bands of a skein triple of stated tangles

The three members of a skein triple are swept out by bands which stand upright over the middle
lines of the standard pictures in the ball of the triple and run along each other outside.

## Main definitions

* `Links5.pictureCores`: the middle lines of the three pictures.
* `Links5.IsTripleBands`: bands in this position.
* `Links5.IsInnerMove`: an isotopy of the thickened surface with compact support in the interior.

## Main results

* `Links5.exists_isTripleBands`: the bands of a skein triple.
* `Links5.IsInnerMove.isTangleParam`, `Links5.IsInnerMove.areJoined`: the bands moved by an isotopy.
-/

noncomputable section

open Set Function Filter Skein
open Canon.Skein (endTime thickeningModel)
open Skein.KRel (IsTangleGerm RunsAlongAt clampArc coreDom core)
open Skein.MarkedBridge (crossStrip)
open Skein.OtherBridge (smoothingCores)
open scoped Manifold ContDiff Topology

namespace Links5

/-! ### The middle lines of the pictures -/

/-- The middle lines of the standard crossing of ribbons and of its two smoothings. -/
def pictureCores : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) :=
  ![{p | ∃ w X, p = crossStrip w (X, 0)}, smoothingCores 1, smoothingCores (-1)]

theorem mem_pictureCores_zero {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ pictureCores 0 ↔ p 1 = 0 ∧ p 2 = hill (p 0) ∨ p 0 = 0 ∧ p 2 = -hill (p 1) := by
  constructor
  · rintro ⟨w, X, rfl⟩
    fin_cases w
    · exact Or.inl ⟨by simp [crossStrip, overStrip], by simp [crossStrip, overStrip]⟩
    · exact Or.inr ⟨by simp [crossStrip, underStrip], by simp [crossStrip, underStrip]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨0, p 0, OtherBridge.space_ext ?_ ?_ ?_⟩ <;> simp [overStrip, h1, h2]
    · refine ⟨1, p 1, OtherBridge.space_ext ?_ ?_ ?_⟩ <;> simp [underStrip, h1, h2]

theorem mem_pictureCores_one {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ pictureCores 1 ↔ p 2 = 0 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1) := by
  change p ∈ smoothingCores 1 ↔ _
  rw [← OtherBridge.zeroArcs_eq]
  rfl

theorem mem_pictureCores_two {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ pictureCores 2 ↔ p 2 = 0 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0) := by
  change p ∈ smoothingCores (-1) ↔ _
  rw [← OtherBridge.inftyArcs_eq]
  rfl

/-- The middle lines of the pictures consist of the points which are the middle of a standing
segment of length `1/2` in the ribbons. -/
theorem mem_pictureCores_iff {k : Fin 3} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ pictureCores k ↔
      ∀ t ∈ Icc (-1 : ℝ) 1, !₂[p 0, p 1, p 2 + t / 4] ∈ Bigon.stdRibbon k := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h1' : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have key : ∀ {x y : ℝ}, x = y ↔ |x + 1 / 4 - y| ≤ 1 / 4 ∧ |x + -1 / 4 - y| ≤ 1 / 4 := by
    intro x y
    rw [abs_le, abs_le]
    exact ⟨by rintro rfl; norm_num, fun h => by linarith [h.1.2, h.2.1]⟩
  have key' : ∀ {x y t : ℝ}, x = y → t ∈ Icc (-1 : ℝ) 1 → |x + t / 4 - y| ≤ 1 / 4 := by
    rintro x _ t rfl ht
    rw [abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  fin_cases k
  · have e : ∀ t : ℝ, !₂[p 0, p 1, p 2 + t / 4] ∈ Bigon.stdRibbon 0 ↔
        p 1 = 0 ∧ |p 2 + t / 4 - hill (p 0)| ≤ 1 / 4 ∨
          p 0 = 0 ∧ |p 2 + t / 4 - -hill (p 1)| ≤ 1 / 4 := fun t => by
      rw [sub_neg_eq_add]
      rfl
    refine mem_pictureCores_zero.trans ⟨fun h t ht => (e t).2 ?_, fun h => ?_⟩
    · exact h.imp (And.imp_right fun h => key' h ht) (And.imp_right fun h => key' h ht)
    · rcases (e 1).1 (h 1 h1) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
        rcases (e (-1)).1 (h (-1) h1') with ⟨b, b'⟩ | ⟨b, b'⟩
      · exact Or.inl ⟨a, key.2 ⟨a', b'⟩⟩
      · rw [b, hill_zero, abs_le] at a'
        rw [a, hill_zero, abs_le] at b'
        linarith
      · rw [b, hill_zero, abs_le] at a'
        rw [a, hill_zero, abs_le] at b'
        linarith
      · exact Or.inr ⟨a, key.2 ⟨a', b'⟩⟩
  · have e : ∀ t : ℝ, !₂[p 0, p 1, p 2 + t / 4] ∈ Bigon.stdRibbon 1 ↔
        |p 2 + t / 4 - 0| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1) := fun t => by
      rw [sub_zero]
      rfl
    exact mem_pictureCores_one.trans ⟨fun h t ht => (e t).2 ⟨key' h.1 ht, h.2⟩, fun h =>
      ⟨key.2 ⟨((e 1).1 (h 1 h1)).1, ((e (-1)).1 (h (-1) h1')).1⟩, ((e 1).1 (h 1 h1)).2⟩⟩
  · have e : ∀ t : ℝ, !₂[p 0, p 1, p 2 + t / 4] ∈ Bigon.stdRibbon 2 ↔
        |p 2 + t / 4 - 0| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0) := fun t => by
      rw [sub_zero]
      rfl
    exact mem_pictureCores_two.trans ⟨fun h t ht => (e t).2 ⟨key' h.1 ht, h.2⟩, fun h =>
      ⟨key.2 ⟨((e 1).1 (h 1 h1)).1, ((e (-1)).1 (h (-1) h1')).1⟩, ((e 1).1 (h 1 h1)).2⟩⟩

/-- The standing segments of length `1/2` in the ribbons have different middles only if they are
over different points of the plane or far from each other. -/
theorem eq_of_mem_pictureCores {k : Fin 3} {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ pictureCores k) (hq : q ∈ pictureCores k) (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : |p 2 - q 2| ≤ 1 / 4) : p = q := by
  refine OtherBridge.space_ext h0 h1 ?_
  fin_cases k
  · rcases mem_pictureCores_zero.1 hp with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases mem_pictureCores_zero.1 hq with ⟨b, b'⟩ | ⟨b, b'⟩
    · rw [a', b', h0]
    · rw [a', b', h0, b, ← h1, a, hill_zero] at h2
      norm_num at h2
    · rw [a', b', h1, b, ← h0, a, hill_zero] at h2
      norm_num at h2
    · rw [a', b', h1]
  · exact (mem_pictureCores_one.1 hp).1.trans (mem_pictureCores_one.1 hq).1.symm
  · exact (mem_pictureCores_two.1 hp).1.trans (mem_pictureCores_two.1 hq).1.symm

/-- The standing segments of length `1/2` in the middle of which there is a point of the ribbons in
the standard ball lie in the standard ball. -/
theorem segment_mem_standardBall {k : Fin 3} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Bigon.stdRibbon k ∩ standardBall) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    !₂[p 0, p 1, p 2 + t / 4] ∈ standardBall := by
  have hle : |p 2| ≤ 5 / 4 := by
    obtain ⟨hp, -⟩ := hp
    fin_cases k
    · have h := fun x => And.intro (hill_nonneg x) (hill_le_one x)
      rw [abs_le]
      rcases hp with ⟨-, h'⟩ | ⟨-, h'⟩
      · obtain ⟨h1, h2⟩ := abs_le.1 (show |p 2 - hill (p 0)| ≤ 1 / 4 from h')
        exact ⟨by linarith [(h (p 0)).1], by linarith [(h (p 0)).2]⟩
      · obtain ⟨h1, h2⟩ := abs_le.1 (show |p 2 + hill (p 1)| ≤ 1 / 4 from h')
        exact ⟨by linarith [(h (p 1)).2], by linarith [(h (p 1)).1]⟩
    all_goals exact (show |p 2| ≤ 1 / 4 from hp.1).trans (by norm_num)
  obtain ⟨h1, h2⟩ := abs_le.1 hle
  intro i
  fin_cases i
  · exact hp.2 0
  · exact hp.2 1
  · show |p 2 + t / 4| ≤ 3
    exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-! ### The bands of a skein triple -/

/-- The ends of the cores of the bands `a`, with their states. -/
def coreEnds {m : ℕ} (a : Fin m → ℝ × ℝ → F × ℝ) (σ : Fin m × Bool → ℤˣ) : Set ((F × ℝ) × ℤˣ) :=
  range fun p : Fin m × Bool => (a p.1 (endTime p.2, 0), σ p)

/-- The bands `c k`, `a k` of three tangles are a crossing and its two smoothings in the ball of
`φ`, and run along each other outside. -/
structure IsTripleBands (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) {n m : Fin 3 → ℕ}
    (c : ∀ k, Fin (n k) → ℝ × ℝ → F × ℝ) (a : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ)
    (σ : ∀ k, Fin (m k) × Bool → ℤˣ) : Prop where
  isTangleParam : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (c k) (a k)
  runsAlong : ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
    core (c k) (a k) x s ∉ φ '' standardBall →
    (core (c k) (a k) x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt (c k) (a k) (c l) (a l) x s
  standing : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
    core (c k) (a k) x s ∈ φ '' standardBall → ∃ q ∈ pictureCores k ∩ standardBall,
      ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t) = φ !₂[q 0, q 1, q 2 + t / 4]
  exists_core : ∀ k, ∀ q ∈ pictureCores k ∩ standardBall,
    ∃ x, ∃ s ∈ coreDom (n := n k) (m := m k) x, core (c k) (a k) x s = φ q
  ends : ∀ k l, coreEnds (a k) (σ k) = coreEnds (a l) (σ l)

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Bands which run along each other near the ends, outside a closed set of inner points, have the
same ends of cores, if they have the same ends. -/
theorem coreEnds_subset {n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}
    (hc : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hc' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') {K : Set (F × ℝ)} (hK : IsClosed K)
    (hKb : Disjoint K (thickeningModel.boundary (F × ℝ)))
    (hrun : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ K →
      (core c a x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt c a c' a' x s)
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ} (he : bandEnds a σ = bandEnds a' σ') :
    coreEnds a (fun p => σ p.1 p.2) ⊆ coreEnds a' fun p => σ' p.1 p.2 := by
  rintro _ ⟨⟨j, b⟩, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hb := Canon.Skein.endTime_mem b
  have hbd := (hc.1.2.2.2.2.1 j (endTime b, 0) ⟨hb, h0⟩).2 (by cases b <;> simp [endTime])
  have hg' := hc'.isTangleGerm_clampArc
  -- the end is a point of the other cores
  obtain ⟨x, s, hs, hx⟩ : ∃ x, ∃ s ∈ Icc (0 : ℝ) 1, core c' a' x s = a j (endTime b, 0) := by
    have hcl : IsClosed (⋃ x, core c' a' x '' Icc (0 : ℝ) 1) :=
      (isCompact_iUnion fun x => by
        rw [← KRel.core_clampArc]
        exact hg'.isCompact_core_image x).isClosed
    have hcont : Tendsto (fun t => a j (t, 0)) (𝓝[Ioo 0 1] endTime b) (𝓝 (a j (endTime b, 0))) := by
      have h := hc.isTangleGerm_clampArc.continuousOn_core (Sum.inr j)
      rw [KRel.core_clampArc] at h
      exact (h _ hb).mono Ioo_subset_Icc_self
    have hev : ∀ᶠ t in 𝓝[Ioo 0 1] endTime b, a j (t, 0) ∈ ⋃ x, core c' a' x '' Icc (0 : ℝ) 1 := by
      filter_upwards [hcont.eventually (hK.isOpen_compl.mem_nhds (hKb.notMem_of_mem_right hbd)),
        self_mem_nhdsWithin] with t ht ht'
      have ht1 := Ioo_subset_Icc_self ht'
      obtain ⟨k, s, hs, w, -, hw⟩ := hrun (Sum.inr j) t ht1 ht fun h => by
        have := (hc.1.2.2.2.2.1 j (t, 0) ⟨ht1, h0⟩).1
          (by rw [ModelWithCorners.boundary_of_boundaryless_right]; exact ⟨h, mem_univ _⟩)
        exact this.elim ht'.1.ne' ht'.2.ne
      have hpt : core c' a' k s = a j (t, 0) := by
        rw [RibbonSurgery.core_eq_elim]
        simpa using hw.self_of_nhds 0 h0
      have h := hg'.core_mem_image_Icc k (interior_subset hs)
      rw [KRel.core_clampArc, hpt] at h
      exact mem_iUnion.2 ⟨k, h⟩
    have : (𝓝[Ioo 0 1] endTime b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rwa [closure_Ioo zero_ne_one]
    simpa using hcl.mem_of_tendsto hcont hev
  -- the end is a point of the other ends
  obtain ⟨j', b', s', hs', hσ, he'⟩ : ∃ j' b', ∃ s' ∈ Icc (-1 : ℝ) 1, σ' j' b' = σ j b ∧
      a' j' (endTime b', s') = a j (endTime b, 0) := by
    have h : a j (endTime b, 0) ∈ bandEnds a σ (σ j b) := ⟨j, 0, h0, by cases b <;> simp [endTime]⟩
    rw [he] at h
    obtain ⟨j', s', hs', h | h⟩ := h
    exacts [⟨j', false, s', hs', h⟩, ⟨j', true, s', hs', h⟩]
  have hz := (hc'.1.elim_eq_iff (k := x) (k' := Sum.inr j') (KRel.Icc_subset_coreDom x hs)
    (Canon.Skein.endTime_mem b') h0 hs').1
    ((RibbonSurgery.core_eq_elim (c := c') (a := a') x s).symm.trans (hx.trans he'.symm))
  rw [← hz.2] at he'
  exact ⟨(j', b'), Prod.ext he' hσ⟩

omit [T2Space F] in
/-- The standing transversals of the bands of a skein triple point upwards, after a half turn of the
ball if necessary. -/
theorem exists_standing {o : Manifold.Orientation (𝓡∂ 2) F} {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ) {e : ℝ} (he : |e| = 1) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ, IsOrientedBall (thickenedOrientation o) ψ ∧
      ψ '' standardBall = φ '' standardBall ∧
      (∀ k, ψ '' (Bigon.stdRibbon k ∩ standardBall) = φ '' (Bigon.stdRibbon k ∩ standardBall)) ∧
      ∀ q ∈ standardBall, ∃ q' ∈ standardBall, ∀ t : ℝ,
        φ !₂[q 0, q 1, q 2 + e * t / 4] = ψ !₂[q' 0, q' 1, q' 2 + t / 4] := by
  rcases (abs_eq zero_le_one).1 he with rfl | rfl
  · exact ⟨φ, hφ, rfl, fun _ => rfl, fun q hq => ⟨q, hq, fun t => by rw [one_mul]⟩⟩
  · refine ⟨φ ∘ KCF.crossingSwap, hφ.comp_euclidean KCF.isOrientedBall_crossingSwap
      KCF.image_crossingSwap_standardBall.subset, ?_, fun k => ?_, fun q hq =>
      ⟨KCF.crossingSwap q, KCF.crossingSwap_mem_standardBall hq, fun t => congrArg φ ?_⟩⟩
    · rw [image_comp, KCF.image_crossingSwap_standardBall]
    · rw [image_comp, Bigon.image_crossingSwap_stdRibbon_inter]
    · refine OtherBridge.space_ext ?_ ?_ ?_ <;> simp
      ring

/-- **The bands of a skein triple.**  The members of a skein triple are swept out by bands which are
a crossing and its smoothings in a ball and run along each other outside. -/
theorem exists_isTripleBands {o : Manifold.Orientation (𝓡∂ 2) F}
    {T : Fin 3 → StatedSurfaceTangle (𝓡∂ 2) F}
    (h : StatedTangle.IsSkeinTriple o (T 0) (T 1) (T 2)) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (n m : Fin 3 → ℕ)
      (c : ∀ k, Fin (n k) → ℝ × ℝ → F × ℝ) (a : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ)
      (σ : ∀ k, Fin (m k) × Bool → ℤˣ), IsOrientedBall (thickenedOrientation o) φ ∧
      IsTripleBands φ c a σ ∧
      ∀ k, (T k).1 = (bandSystemSet (c k) (a k), bandEnds (a k) fun j b => σ k (j, b)) := by
  obtain ⟨φ, hφ, hpar, hp, hA, hB, houtA, houtB, heA, heB⟩ := h
  obtain ⟨n, m, c, a, σ, hc, h0, h1, h2, -, -, htr, hrun, e, he, hst⟩ :=
    StatedTangle.exists_param_runsAlong_standing_of_isSkeinTriple hφ hpar hp hA hB houtA houtB
      heA heB
  obtain ⟨ψ, hψ, hball, hrib, hup⟩ := exists_standing hφ he
  have hT : ∀ k, (T k).1 = (bandSystemSet (c k) (a k), bandEnds (a k) (σ k)) := by
    intro k
    fin_cases k
    exacts [congrArg Subtype.val h0, congrArg Subtype.val h1, congrArg Subtype.val h2]
  have hset : ∀ k, (T k).1.1 ∩ ψ '' standardBall = ψ '' (Bigon.stdRibbon k ∩ standardBall) := by
    intro k
    rw [hball, hrib]
    fin_cases k
    exacts [hp, hA, hB]
  have hends : ∀ k l, (T k).1.2 = (T l).1.2 := by
    have h : ∀ k, (T 0).1.2 = (T k).1.2 := by
      intro k
      fin_cases k
      exacts [rfl, heA, heB]
    exact fun k l => (h k).symm.trans (h l)
  simp only [← hball] at htr hrun hst
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hz : ∀ q : EuclideanSpace ℝ (Fin 3), !₂[q 0, q 1, q 2 + 0 / 4] = q := fun q => by
    refine OtherBridge.space_ext ?_ ?_ ?_ <;> simp
  -- the transversals in the ball
  have hstand : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
      core (c k) (a k) x s ∈ ψ '' standardBall → ∃ q ∈ pictureCores k ∩ standardBall,
        ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t) = ψ !₂[q 0, q 1, q 2 + t / 4] := by
    intro k x s hs hcore
    obtain ⟨q', hq', -, hqt'⟩ := hst k x s hs hcore
    obtain ⟨q, hq, hqt⟩ := hup q' hq'
    have hseg := fun t ht => (hqt' t ht).trans (hqt t)
    have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, !₂[q 0, q 1, q 2 + t / 4] ∈ standardBall →
        !₂[q 0, q 1, q 2 + t / 4] ∈ Bigon.stdRibbon k := by
      intro t ht hqt
      have h : ψ !₂[q 0, q 1, q 2 + t / 4] ∈ ψ '' (Bigon.stdRibbon k ∩ standardBall) := by
        rw [RibbonSurgery.core_eq_elim] at hcore
        rw [← hset, ← hseg t ht, hT]
        exact ⟨RibbonSurgery.elim_mem_bandSystemSet hs ht, htr k x s hs 0 h0 hcore t ht⟩
      obtain ⟨p, hp, hpq⟩ := h
      exact hψ.2.2 hp.2 hqt hpq ▸ hp.1
    have hq0 := hmem 0 h0 (by rwa [hz])
    rw [hz] at hq0
    exact ⟨q, ⟨mem_pictureCores_iff.2 fun t ht =>
      hmem t ht (segment_mem_standardBall ⟨hq0, hq⟩ ht), hq⟩, hseg⟩
  refine ⟨ψ, n, m, c, a, fun k p => σ k p.1 p.2, hψ, ⟨hc, hrun, hstand, fun k q hq => ?_,
    fun k l => ?_⟩, hT⟩
  · have hrib : ∀ q ∈ pictureCores k, q ∈ Bigon.stdRibbon k := fun q hq => by
      simpa only [hz] using mem_pictureCores_iff.1 hq 0 h0
    have h : ψ q ∈ (T k).1.1 ∩ ψ '' standardBall := by
      rw [hset]
      exact ⟨q, ⟨hrib q hq.1, hq.2⟩, rfl⟩
    rw [hT] at h
    obtain ⟨x, s, hs, t, ht, hx⟩ := KRel.mem_bandSystemSet_iff_elim.1 h.1
    have hcore : core (c k) (a k) x s ∈ ψ '' standardBall := by
      rw [RibbonSurgery.core_eq_elim]
      exact htr k x s hs t ht (hx ▸ h.2) 0 h0
    obtain ⟨q', hq', hqt'⟩ := hstand k x s hs hcore
    have hqq := hψ.2.2 hq.2 (segment_mem_standardBall ⟨hrib q' hq'.1, hq'.2⟩ ht)
      (hx.symm.trans (hqt' t ht))
    have he : q = q' := by
      refine eq_of_mem_pictureCores hq.1 hq'.1 (by rw [hqq]; rfl) (by rw [hqq]; rfl) ?_
      rw [hqq, abs_le]
      show -(1 / 4) ≤ q' 2 + t / 4 - q' 2 ∧ q' 2 + t / 4 - q' 2 ≤ 1 / 4
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨x, s, hs, by rw [RibbonSurgery.core_eq_elim, hqt' 0 h0, hz, he]⟩
  · have h : ∀ k l, coreEnds (a k) (fun p => σ k p.1 p.2) ⊆ coreEnds (a l) fun p => σ l p.1 p.2 :=
      fun k l => coreEnds_subset (hc k) (hc l)
        (isCompact_standardBall.image hψ.1.continuous).isClosed
        (hψ.disjoint_boundary.mono_left (image_subset_range _ _)) (hrun k l)
        (by simpa only [hT] using hends k l)
    exact (h k l).antisymm (h l k)

/-! ### Bands moved by an isotopy of the thickened surface -/

/-- The maps `Ψ u` are diffeomorphisms which fix everything outside a compact part of the interior,
the first being the identity. -/
structure IsInnerMove (Ψ : ℝ → F × ℝ → F × ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
    fun q : ℝ × F × ℝ => Ψ q.1 q.2
  bijective : ∀ u, Bijective (Ψ u)
  bijective_mfderiv : ∀ u x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x)
  zero : ∀ x, Ψ 0 x = x
  exists_compact : ∃ C, IsCompact C ∧ (∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1) ∧
    ∀ u, ∀ x ∉ C, Ψ u x = x

theorem IsInnerMove.exists_diffeomorph {Ψ : ℝ → F × ℝ → F × ℝ} (h : IsInnerMove Ψ) :
    ∃ Θ : ℝ → (F × ℝ) ≃ₘ⟮thickeningModel, thickeningModel⟯ (F × ℝ), (∀ u x, Θ u x = Ψ u x) ∧
      ∀ u x, x.1 ∈ (𝓡∂ 2).boundary F → Θ u x = x := by
  obtain ⟨C, hC, hCi, hfix⟩ := h.exists_compact
  have hs : ∀ u, ContMDiff thickeningModel thickeningModel ∞ (Ψ u) := fun u =>
    h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hcl : ∀ u, IsClosedMap (Ψ u) := by
    intro u A hA
    have hid : closure Cᶜ ⊆ {x | Ψ u x = x} :=
      closure_minimal (hfix u) (isClosed_eq (hs u).continuous continuous_id)
    have e : Ψ u '' A = Ψ u '' (A ∩ C) ∪ A ∩ closure Cᶜ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxC : x ∈ C
        · exact Or.inl ⟨x, ⟨hx, hxC⟩, rfl⟩
        · rw [hfix u x hxC]
          exact Or.inr ⟨hx, subset_closure hxC⟩
      · rintro (⟨x, hx, rfl⟩ | hy)
        exacts [⟨x, hx.1, rfl⟩, ⟨y, hy.1, hid hy.2⟩]
    rw [e]
    exact ((hC.inter_left hA).image (hs u).continuous).isClosed.union (hA.inter isClosed_closure)
  choose Θ hΘ using fun u => Manifold.exists_diffeomorph_eq_of_isClosedMap (hs u) (h.bijective u)
    (hcl u) (h.bijective_mfderiv u)
  refine ⟨Θ, fun u x => congrFun (hΘ u) x, fun u x hx => ?_⟩
  rw [hΘ]
  exact hfix u x fun hxC =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hCi x hxC) hx

/-- An inner move carries bands of a tangle to bands of a tangle. -/
theorem IsInnerMove.isTangleParam {Ψ : ℝ → F × ℝ → F × ℝ} (h : IsInnerMove Ψ)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (u : ℝ) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i q => Ψ u (c i q)) fun j q => Ψ u (a j q) := by
  obtain ⟨Θ, hΘ, hfix⟩ := h.exists_diffeomorph
  simpa only [hΘ] using hp.comp_diffeomorph (Θ u) (hfix u)

/-- Bands are joined to the bands at the end of an inner move. -/
theorem IsInnerMove.areJoined {Ψ : ℝ → F × ℝ → F × ℝ} (h : IsInnerMove Ψ)
    (hg : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) :
    AreJoined c (fun i q => Ψ 1 (c i q)) a fun j q => Ψ 1 (a j q) := by
  obtain ⟨Θ, hΘ, hfix⟩ := h.exists_diffeomorph
  have := (hg.isTangleGermFamily_diffeomorph (Ψ := Θ) (by simpa only [hΘ] using h.contMDiff)
    hfix).areJoined
  simpa only [hΘ, h.zero] using this

end Links5
