/-
The product of a manifold with an interval, pinched along the boundary of the manifold.
-/
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.CollarFunction
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar

/-!
# The pinched product

If the intervals over the boundary of a compact manifold `S` are shrunk to points, the product of
`S` with an interval stays what it was: the sides of the product become a part of the upper face.

## Main results

* `Manifold3.exists_pinchedProduct`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

open Manifold

/-- A function of the collar coordinate is continuous. -/
theorem continuous_collarFun {N W : Type*} [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace W] [T2Space W] {c : EuclideanHalfSpace 1 × N → W} (hc : IsOpenEmbedding c)
    {θ : ℝ → ℝ} (hθ : Continuous θ) {R : ℝ} (hR : ∀ t, R ≤ t → θ t = 0) :
    Continuous (collarFun c θ) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    rw [← hc.continuousAt_iff]
    refine (hθ.comp (continuous_halfLineCoord.comp continuous_fst)).continuousAt.congr
      (.of_forall fun q => (collarFun_apply hc.injective θ q).symm)
  · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [(isClosed_image_halfLineCoord_le hc.continuous R).isOpen_compl.mem_nhds
      (x := w) (by rintro ⟨q, -, rfl⟩; exact hw ⟨q, rfl⟩)] with v hv
    exact (collarFun_of_notMem_image hc.injective hR hv).symm

/-- The depth in the collar that the pinched product gives to the point of depth `r` at the height
`t`. -/
private def depth (t r : ℝ) : ℝ := r - t * max 0 (min r (1 - r))

/-- The height that the pinched product gives to the point of depth `r` at the height `t`. -/
private def height (t r : ℝ) : ℝ := t * min 1 (2 * r)

private theorem depth_height_of_le {t r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1 / 2) :
    depth t r = r - t * r ∧ height t r = 2 * (t * r) := by
  rw [depth, height, min_eq_left (by linarith), max_eq_right hr, min_eq_right (by linarith)]
  exact ⟨rfl, by ring⟩

private theorem depth_height_of_ge {t r : ℝ} (h : 1 / 2 ≤ r) (h1 : r ≤ 1) :
    depth t r = r - t * (1 - r) ∧ height t r = t := by
  rw [depth, height, min_eq_right (by linarith), max_eq_right (by linarith),
    min_eq_left (by linarith), mul_one]
  exact ⟨rfl, rfl⟩

private theorem depth_height_of_one_le {t r : ℝ} (h : 1 ≤ r) :
    depth t r = r ∧ height t r = t := by
  rw [depth, height, min_eq_right (by linarith), max_eq_left (by linarith),
    min_eq_left (by linarith), mul_one, mul_zero, sub_zero]
  exact ⟨rfl, rfl⟩

private theorem depth_nonneg {t r : ℝ} (ht : t ≤ 1) (hr : 0 ≤ r) : 0 ≤ depth t r := by
  have h1 : max 0 (min r (1 - r)) ≤ r := max_le hr (min_le_left _ _)
  have h2 := mul_le_of_le_one_left (le_max_left 0 (min r (1 - r))) ht
  rw [depth]
  linarith

private theorem eq_of_depth_height_eq {t t' r r' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (h1 : depth t r = depth t' r') (h2 : height t r = height t' r') :
    r = r' ∧ (r = 0 ∨ t = t') := by
  wlog h : r ≤ r' generalizing r r' t t'
  · obtain ⟨h3, h4⟩ := this ht' ht hr' hr h1.symm h2.symm (le_of_not_ge h)
    exact ⟨h3.symm, h4.imp (fun h => h3 ▸ h) Eq.symm⟩
  rcases le_total r (1 / 2) with ha | ha
  · obtain ⟨e1, e2⟩ := depth_height_of_le (t := t) hr ha
    rcases le_total r' (1 / 2) with hb | hb
    · obtain ⟨e3, e4⟩ := depth_height_of_le (t := t') hr' hb
      have h3 : r = r' := by linarith
      subst h3
      refine ⟨rfl, ?_⟩
      have h4 : (t - t') * r = 0 := by linarith
      exact (mul_eq_zero.1 h4).symm.imp_right sub_eq_zero.1
    · rcases le_total r' 1 with hc | hc
      · obtain ⟨e3, e4⟩ := depth_height_of_ge (t := t') hb hc
        have h3 : 0 ≤ t' * (r' - 1 / 2) := mul_nonneg ht' (by linarith)
        have h4 : r = r' := le_antisymm h (by linarith)
        have h5 : r = 1 / 2 := le_antisymm ha (h4 ▸ hb)
        refine ⟨h4, .inr ?_⟩
        rw [e2, e4, h5] at h2
        linarith
      · obtain ⟨e3, -⟩ := depth_height_of_one_le (t := t') hc
        have h3 := mul_nonneg ht hr
        linarith
  · rcases le_total r' 1 with hc | hc
    · obtain ⟨e1, e2⟩ := depth_height_of_ge (t := t) ha (h.trans hc)
      obtain ⟨e3, e4⟩ := depth_height_of_ge (t := t') (ha.trans h) hc
      have h3 : t = t' := by linarith
      subst h3
      have h4 : (1 + t) * (r - r') = 0 := by linarith
      exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (by linarith)), .inr rfl⟩
    · obtain ⟨e3, e4⟩ := depth_height_of_one_le (t := t') hc
      rcases le_total r 1 with hd | hd
      · obtain ⟨e1, e2⟩ := depth_height_of_ge (t := t) ha hd
        have h3 := mul_nonneg ht (sub_nonneg.2 hd)
        exact ⟨by linarith, .inr (by linarith)⟩
      · obtain ⟨e1, e2⟩ := depth_height_of_one_le (t := t) hd
        exact ⟨by linarith, .inr (by linarith)⟩

private theorem exists_depth_height_eq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ t q, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ q ∧ depth t q = r ∧ height t q = s := by
  rcases le_total 1 r with h | h
  · exact ⟨s, r, hs, hs1, hr, depth_height_of_one_le h⟩
  rcases le_total (r + s / 2) (1 / 2) with h' | h'
  · rcases (show 0 ≤ r + s / 2 by positivity).eq_or_lt with h0 | h0
    · exact ⟨0, 0, le_rfl, zero_le_one, le_rfl, by simp [depth]; linarith,
        by simp [height]; linarith⟩
    · have h1 : s / (2 * (r + s / 2)) * (r + s / 2) = s / 2 := by
        rw [← div_div, div_mul_cancel₀ _ h0.ne']
      obtain ⟨e1, e2⟩ := depth_height_of_le (t := s / (2 * (r + s / 2))) h0.le h'
      exact ⟨s / (2 * (r + s / 2)), r + s / 2, by positivity,
        div_le_one_of_le₀ (by linarith) (by positivity), h0.le, by linarith, by linarith⟩
  · have h1 : (r + s) / (1 + s) * (1 + s) = r + s := div_mul_cancel₀ _ (by positivity)
    obtain ⟨e1, e2⟩ := depth_height_of_ge (t := s) (r := (r + s) / (1 + s))
      ((le_div_iff₀ (by positivity)).2 (by linarith))
      (div_le_one_of_le₀ (by linarith) (by positivity))
    exact ⟨s, (r + s) / (1 + s), hs, hs1, by positivity, by linarith, e2⟩

private theorem depth_height_one {r : ℝ} (hr : 0 ≤ r) : depth 1 r = 0 ∨ height 1 r = 1 := by
  rcases le_total r (1 / 2) with h | h
  · exact .inl (by rw [(depth_height_of_le hr h).1]; ring)
  rcases le_total r 1 with h' | h'
  · exact .inr (depth_height_of_ge h h').2
  · exact .inr (depth_height_of_one_le h').2

private theorem depth_height_boundary {t r : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hr : 0 ≤ r) :
    depth t r = 0 ∨ height t r = 0 ∨ height t r = 1 ↔ r = 0 ∨ t = 0 ∨ t = 1 := by
  constructor
  · rcases le_total r (1 / 2) with h | h
    · obtain ⟨e1, e2⟩ := depth_height_of_le (t := t) hr h
      rw [e1, e2]
      rintro (h1 | h1 | h1)
      · have h2 : r * (1 - t) = 0 := by linarith
        exact (mul_eq_zero.1 h2).imp_right fun h => .inr (by linarith)
      · have h2 : t * r = 0 := by linarith
        exact (mul_eq_zero.1 h2).symm.imp_right .inl
      · have h2 := mul_nonneg (sub_nonneg.2 ht1) hr
        exact .inr (.inr (by nlinarith))
    rcases le_total r 1 with h' | h'
    · obtain ⟨e1, e2⟩ := depth_height_of_ge (t := t) h h'
      rw [e1, e2]
      rintro (h1 | h1)
      · have h2 := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h')
        exact .inr (.inr (by nlinarith))
      · exact .inr h1
    · obtain ⟨e1, e2⟩ := depth_height_of_one_le (t := t) h'
      rw [e1, e2]
      exact Or.imp_right id
  · rintro (rfl | rfl | rfl)
    · exact .inl (by simp [depth])
    · exact .inr (.inl (by simp [height]))
    · exact (depth_height_one hr).imp_right .inr

/-- **The pinched product.**  For a compact manifold `S` with boundary, a map of `[0, 1] × S` onto
`S × [0, 1]` that shrinks the intervals over the boundary to points and is injective otherwise.  The
face at `0` is kept; the sides of the product are covered by the face at `1`. -/
theorem exists_pinchedProduct (m : ℕ) (S : Type*) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) S] [IsManifold (𝓡∂ (m + 1)) ∞ S] :
    ∃ p : unitInterval × S → S × unitInterval, Continuous p ∧ Surjective p ∧
      (∀ x, p (0, x) = (x, 0)) ∧
      (∀ u v, p u = p v ↔ u.2 = v.2 ∧ ((𝓡∂ (m + 1)).IsBoundaryPoint u.2 ∨ u.1 = v.1)) ∧
      (∀ u, (𝓡∂ (m + 1)).IsBoundaryPoint (p u).1 ∨ (p u).2 = 0 ∨ (p u).2 = 1 ↔
        (𝓡∂ (m + 1)).IsBoundaryPoint u.2 ∨ u.1 = 0 ∨ u.1 = 1) ∧
      ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint (p (1, x)).1 ∨ (p (1, x)).2 = 1 := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary S) :=
    BoundaryChart.boundaryChartedSpace (m + 1) S
  have : CompactSpace ((𝓡∂ (m + 1)).boundary S) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := S) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hco, hc0, hint⟩ := exists_collar_boundary_halfSpace (m := m) (M := S)
  have hci := hco.injective
  let θ : ℝ → ℝ := fun r => max 0 (1 - 2 * r)
  have hθ : ∀ r, 1 - θ r = min 1 (2 * r) := fun r => by
    rcases le_total 1 (2 * r) with h | h
    · simp [θ, min_eq_left h, max_eq_left (sub_nonpos.2 h)]
    · simp [θ, min_eq_right h, max_eq_right (sub_nonneg.2 h)]
  have hθI : ∀ x, 1 - collarFun c θ x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [collarFun_apply hci, hθ]
      exact ⟨le_min zero_le_one (mul_nonneg zero_le_two (halfLineCoord_nonneg _)), min_le_left _ _⟩
    · simp [collarFun_of_notMem_range hx]
  let p : unitInterval × S → S × unitInterval := fun q => (collarTwist c (depth q.1) q.2,
    q.1 * ⟨1 - collarFun c θ q.2, hθI q.2⟩)
  have hpc : Continuous p := by
    refine (continuous_collarTwist_family hco (φ := fun t : unitInterval => depth t) ?_ (R := 1)
      fun t r hr => (depth_height_of_one_le hr).1).prodMk (continuous_fst.mul ?_)
    · unfold depth uncurry
      fun_prop
    · refine Continuous.subtype_mk (continuous_const.sub
        ((continuous_collarFun hco (by fun_prop) (R := 1) fun r hr => ?_).comp continuous_snd)) _
      exact max_eq_left (by linarith)
  have hpo : ∀ t x, x ∉ range c → p (t, x) = (x, t) := fun t x hx => by
    refine Prod.ext (collarTwist_of_notMem_range hx _) (Subtype.ext ?_)
    simp [p, collarFun_of_notMem_range hx]
  have hp1 : ∀ t q, (p (t, c q)).1 = c (halfLineMap (depth t) q.1, q.2) := fun t q =>
    collarTwist_apply hci _ _
  have hp2 : ∀ t q, ((p (t, c q)).2 : ℝ) = height t (halfLineCoord q.1) := fun t q => by
    show (t : ℝ) * (1 - collarFun c θ (c q)) = _
    rw [collarFun_apply hci, hθ, height]
  have hb : ∀ q, (𝓡∂ (m + 1)).IsBoundaryPoint (c q) ↔ halfLineCoord q.1 = 0 := fun q => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h0
      exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hint q.1 q.2 ((halfLineCoord_nonneg _).lt_of_ne' h0)) h
    · have h1 : q.1 = halfLineMk 0 := halfLine_ext (by simp [h])
      rw [show q = (halfLineMk 0, q.2) from Prod.ext h1 rfl, hc0]
      exact q.2.2
  have hbo : ∀ x, x ∉ range c → ¬ (𝓡∂ (m + 1)).IsBoundaryPoint x := fun x hx h =>
    hx ⟨_, hc0 ⟨x, h⟩⟩
  have hbp : ∀ (t : unitInterval) q, (𝓡∂ (m + 1)).IsBoundaryPoint (p (t, c q)).1 ↔
      depth t (halfLineCoord q.1) = 0 := fun t q => by
    rw [hp1, hb, halfLineCoord_map (depth_nonneg t.2.2 (halfLineCoord_nonneg _))]
  refine ⟨p, hpc, fun ⟨y, s⟩ => ?_, fun x => ?_, fun u v => ?_, fun ⟨t, x⟩ => ?_, fun x => ?_⟩
  · by_cases hy : y ∈ range c
    · obtain ⟨q, rfl⟩ := hy
      obtain ⟨t, r, ht, ht1, hr, h1, h2⟩ :=
        exists_depth_height_eq (halfLineCoord_nonneg q.1) s.2.1 s.2.2
      refine ⟨(⟨t, ht, ht1⟩, c (halfLineMk r, q.2)), Prod.ext ?_ (Subtype.ext ?_)⟩
      · rw [hp1, halfLineMap_mk _ hr, h1, halfLineMk_coord]
      · rw [hp2, halfLineCoord_mk_of_nonneg hr, h2]
    · exact ⟨(s, y), hpo s y hy⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      refine Prod.ext ?_ (Subtype.ext ?_)
      · rw [hp1, halfLineMap_eq_self (by simp [depth])]
      · rw [hp2]
        simp [height]
    · exact hpo 0 x hx
  · obtain ⟨t, x⟩ := u
    obtain ⟨t', x'⟩ := v
    by_cases hx : x ∈ range c <;> by_cases hx' : x' ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      obtain ⟨q', rfl⟩ := hx'
      have h0 : ∀ (t : unitInterval) {q : EuclideanHalfSpace 1 × (𝓡∂ (m + 1)).boundary S},
          0 ≤ depth t (halfLineCoord q.1) := fun t q => depth_nonneg t.2.2 (halfLineCoord_nonneg _)
      constructor
      · intro h
        have h1 := congrArg Prod.fst h
        rw [hp1, hp1] at h1
        obtain ⟨h2, h3⟩ := Prod.mk.inj (hci h1)
        have h4 := congrArg halfLineCoord h2
        rw [halfLineCoord_map (h0 t), halfLineCoord_map (h0 t')] at h4
        have h5 := congrArg (fun v => (v.2 : ℝ)) h
        simp only [hp2] at h5
        obtain ⟨h6, h7⟩ := eq_of_depth_height_eq t.2.1 t'.2.1 (halfLineCoord_nonneg _)
          (halfLineCoord_nonneg _) h4 h5
        exact ⟨congrArg c (Prod.ext (halfLine_ext h6) h3), h7.imp (hb q).2 Subtype.ext⟩
      · rintro ⟨h1, h2⟩
        obtain rfl := hci h1
        rcases h2 with h2 | h2
        · have h3 := (hb q).1 h2
          refine Prod.ext ?_ (Subtype.ext ?_)
          · rw [hp1, hp1, halfLineMap_congr (ψ := depth t') (by simp [h3, depth])]
          · simp [hp2, h3, height]
        · exact congrArg (fun t => p (t, c q)) h2
    · obtain ⟨q, rfl⟩ := hx
      refine ⟨fun h => (hx' ?_).elim, fun h => (hx' ⟨q, h.1⟩).elim⟩
      rw [hpo t' x' hx'] at h
      exact ⟨_, (hp1 t q).symm.trans (congrArg Prod.fst h)⟩
    · obtain ⟨q, rfl⟩ := hx'
      refine ⟨fun h => (hx ?_).elim, fun h => (hx ⟨q, h.1.symm⟩).elim⟩
      rw [hpo t x hx] at h
      exact ⟨_, (hp1 t' q).symm.trans (congrArg Prod.fst h.symm)⟩
    · rw [hpo t x hx, hpo t' x' hx', Prod.mk.injEq]
      exact and_congr_right fun _ => (or_iff_right (hbo x hx)).symm
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      have h0 : ∀ s : unitInterval, s = 0 ↔ (s : ℝ) = 0 := fun s => Subtype.ext_iff
      have h1 : ∀ s : unitInterval, s = 1 ↔ (s : ℝ) = 1 := fun s => Subtype.ext_iff
      rw [hbp, hb, h0, h1, h0, h1, hp2]
      exact depth_height_boundary t.2.1 t.2.2 (halfLineCoord_nonneg q.1)
    · rw [hpo t x hx]
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [hbp, ← Subtype.coe_inj, hp2]
      exact depth_height_one (halfLineCoord_nonneg _)
    · exact .inr (by rw [hpo 1 x hx])

end Manifold3
