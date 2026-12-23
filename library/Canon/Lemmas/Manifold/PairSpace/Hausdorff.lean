/-
The compactified space of pairs is a Hausdorff space.
-/
import Canon.Lemmas.Manifold.PairSpace.FaceChange

/-!
# The compactified space of pairs is a Hausdorff space

Two points of the compactified space that are limits of the same pairs of distinct finite points are
equal: the limits of the directions in which points run together, or tend to infinity, determine
the coordinates of a piece.

## Main results

* `Manifold.PairSpace.t2Space`: the compactified space of pairs is Hausdorff.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

universe u

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The direction of a map that is a positive multiple of a continuous map. -/
theorem tendsto_direction_map {X Y V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {p : X → Y} {K : Set X} {z : X} {Φ : Y → V} {a : X → V}
    (ha : ContinuousAt a z) (ha0 : a z ≠ 0)
    (h : ∀ᶠ x in 𝓝[K] z, ∃ r : ℝ, 0 < r ∧ Φ (p x) = r • a x) :
    Tendsto (fun y => ‖Φ y‖⁻¹ • Φ y) (map p (𝓝[K] z)) (𝓝 (‖a z‖⁻¹ • a z)) := by
  refine tendsto_map'_iff.2 ((((ha.norm.inv₀ (norm_ne_zero_iff.2 ha0)).smul ha).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [h] with x ⟨r, hr, hx⟩
  rw [Function.comp_apply, hx, norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
  rfl

/-- **Directions have one limit.**  If a map is along two filters a positive multiple of continuous
maps, and the filters have a common refinement, then the limits are positive multiples. -/
theorem exists_pos_smul_eq_of_map {X X' Y V : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : X → Y} {p' : X' → Y} {K : Set X} {K' : Set X'}
    {z : X} {w : X'} (hlim : (map p (𝓝[K] z) ⊓ map p' (𝓝[K'] w)).NeBot) (Φ : Y → V) {a : X → V}
    {b : X' → V} (ha : ContinuousAt a z) (hb : ContinuousAt b w) (ha0 : a z ≠ 0) (hb0 : b w ≠ 0)
    (h1 : ∀ᶠ x in 𝓝[K] z, ∃ r : ℝ, 0 < r ∧ Φ (p x) = r • a x)
    (h2 : ∀ᶠ x in 𝓝[K'] w, ∃ r : ℝ, 0 < r ∧ Φ (p' x) = r • b x) :
    ∃ r : ℝ, 0 < r ∧ a z = r • b w := by
  have h := tendsto_nhds_unique ((tendsto_direction_map ha ha0 h1).mono_left inf_le_left)
    ((tendsto_direction_map hb hb0 h2).mono_left (inf_le_right (a := map p (𝓝[K] z))))
  have ha' := norm_pos_iff.2 ha0
  refine ⟨‖a z‖ * ‖b w‖⁻¹, mul_pos ha' (inv_pos.2 (norm_pos_iff.2 hb0)), ?_⟩
  rw [mul_smul, ← h, smul_inv_smul₀ ha'.ne']

namespace PairPiece

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} (he : IsEndParametrisation o e)

/-- A smooth map between the coordinates of two pieces that preserves the two points. -/
theorem carries_of {i j : PairPiece M} {z w : PairModel} (hz : z ∈ i.domain he.chart)
    (hw : w ∈ j.domain he.chart) (hzw : i.pair he.chart z = j.pair he.chart w)
    {G : E₃ × E₃ → E₃ × E₃} (hG : ∀ᶠ v in 𝓝 (pairModel z), ContDiffAt ℝ ∞ G v)
    (hGz : G (pairModel z) = pairModel w) (hr : ∀ᶠ x in 𝓝 z, G (pairModel x) ∈ range pairModel)
    (hp : ∀ᶠ x in 𝓝 z, j.coords (G (pairModel x)) = j.chartPair he.chart (i.pair he.chart x)) :
    (pairPieces he).Carries pairModel i j G z := by
  have hc : ContinuousAt (fun x => pairModel.symm (G (pairModel x))) z :=
    pairModel.continuous_symm.continuousAt.comp (hG.self_of_nhds.continuousAt.comp
      pairModel.continuous.continuousAt)
  have hw' : pairModel.symm (G (pairModel z)) = w := by rw [hGz, pairModel.left_inv]
  have hdom : ∀ᶠ x in 𝓝 z, pairModel.symm (G (pairModel x)) ∈ j.domain he.chart :=
    hc.eventually (j.isOpen_domain.mem_nhds (by beta_reduce; rw [hw']; exact hw))
  have hsrc : ∀ᶠ x in 𝓝 z, i.pair he.chart x ∈
      (j.charts he.chart).1.source ×ˢ (j.charts he.chart).2.source := by
    refine (i.continuousOn_pair.continuousAt (i.isOpen_seen.mem_nhds hz.1)).eventually
      (((j.charts he.chart).1.open_source.prod (j.charts he.chart).2.open_source).mem_nhds ?_)
    rw [hzw]
    exact ⟨(j.charts he.chart).1.map_target hw.1.2.1, (j.charts he.chart).2.map_target hw.1.2.2⟩
  filter_upwards [pairModel.continuous.continuousAt.eventually hG, hr, hp, hdom, hsrc]
    with x h1 h2 h3 h4 h5
  refine ⟨h1.contDiffWithinAt, h2, fun hx => ?_⟩
  have h6 : j.pair he.chart (pairModel.symm (G (pairModel x))) = i.pair he.chart x := by
    have h7 : pairModel (pairModel.symm (G (pairModel x))) = G (pairModel x) :=
      pairModel.right_inv h2
    refine Prod.ext ?_ ?_
    · show (j.charts he.chart).1.symm (j.coords (pairModel (pairModel.symm _))).1 = _
      rw [h7, h3]
      exact (j.charts he.chart).1.left_inv h5.1
    · show (j.charts he.chart).2.symm (j.coords (pairModel (pairModel.symm _))).2 = _
      rw [h7, h3]
      exact (j.charts he.chart).2.left_inv h5.2
  exact ⟨⟨h4, by rw [h6]; exact hx.2⟩, h6⟩

/-- What a pair of points on a face means for the pair. -/
def OnFace (e : E₃ → M) : PairFace → M × M → Prop
  | .diagonal, y => y.1 = y.2
  | .first, y => y.1 = e 0
  | .second, y => y.2 = e 0

variable {he}

omit [T2Space M] in
/-- Coordinates of a point of the boundary that is not over the pair at infinity. -/
theorem toPolar_of_notMem {i : PairPiece M} {s : PairFace} (hi : i.IsAt s) {z : PairModel}
    (hz : z ∈ i.domain he.chart) (hf : i.pair he.chart z ∉ finitePairs e)
    (h0 : i.pair he.chart z ≠ (e 0, e 0)) :
    (i.toPolar (pairModel z)).1 = 0 ∧ i.IsPartlyFinite (pairModel z) ∧
      OnFace e s (i.pair he.chart z) := by
  have hsep := (pair_mem_finitePairs_iff he.zero_mem_chart_target hz).not.1 hf
  have hfin : i.IsPartlyFinite (pairModel z) := by
    cases i with
    | apart => trivial
    | single => trivial
    | double s' k ε' l ε =>
      refine lt_of_le_of_ne z.2.2 fun h => h0 ?_
      have h' : (pairModel z).2 0 = 0 := h.symm
      have hc : (double s' k ε' l ε : PairPiece M).coords (pairModel z) = 0 := by
        show s'.place ((pairModel z).2 0 • _, (pairModel z).2 0 • _) = 0
        rw [h', zero_smul, zero_smul]
        cases s' <;> simp [PairFace.place]
      refine Prod.ext ?_ ?_
      · show he.chart.symm ((double s' k ε' l ε : PairPiece M).coords (pairModel z)).1 = e 0
        rw [hc]
        rfl
      · show he.chart.symm ((double s' k ε' l ε : PairPiece M).coords (pairModel z)).2 = e 0
        rw [hc]
        rfl
  have ht : (i.toPolar (pairModel z)).1 = 0 := by
    cases i with
    | apart => exact hi.elim
    | single => exact of_not_not hsep
    | double =>
      by_contra h
      exact hsep ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
  refine ⟨ht, hfin, ?_⟩
  have hc := coords_eq_place hi (pairModel z)
  rw [ht, zero_smul] at hc
  obtain ⟨d, f, s'⟩ := charts_of_isAt (ψ := he.chart) hi
  cases s with
  | diagonal =>
    show (i.charts he.chart).1.symm (i.coords (pairModel z)).1 =
      (i.charts he.chart).2.symm (i.coords (pairModel z)).2
    rw [hc, d rfl]
    simp [PairFace.place]
  | first =>
    show (i.charts he.chart).1.symm (i.coords (pairModel z)).1 = e 0
    rw [hc, f rfl]
    rfl
  | second =>
    show (i.charts he.chart).2.symm (i.coords (pairModel z)).2 = e 0
    rw [hc, s' rfl]
    rfl

omit [T2Space M] in
/-- The scale of the coordinates of distinct finite points is positive. -/
theorem toPolar_pos {i : PairPiece M} {s : PairFace} (hi : i.IsAt s) {x : PairModel}
    (hx : x ∈ i.core he.chart) : 0 < (i.toPolar (pairModel x)).1 := by
  have hsep := (pair_mem_finitePairs_iff he.zero_mem_chart_target hx.1).1 hx.2
  cases i with
  | apart => exact hi.elim
  | single => exact lt_of_le_of_ne x.1.2 (Ne.symm hsep)
  | double =>
    exact mul_pos (lt_of_le_of_ne x.2.2 (Ne.symm hsep.2)) (lt_of_le_of_ne x.1.2 (Ne.symm hsep.1))

/-- Points of the boundary, not over the pair at infinity, that are limits of the same pairs are
joined by a smooth map. -/
theorem exists_carries_of_ne {i j : PairPiece M} {z w : PairModel} (hz : z ∈ i.domain he.chart)
    (hw : w ∈ j.domain he.chart) (hzw : i.pair he.chart z = j.pair he.chart w)
    (hf : i.pair he.chart z ∉ finitePairs e) (h0 : i.pair he.chart z ≠ (e 0, e 0))
    (hlim : (map (i.pair he.chart) (𝓝[i.core he.chart] z) ⊓
      map (j.pair he.chart) (𝓝[j.core he.chart] w)).NeBot) :
    ∃ G : E₃ × E₃ → E₃ × E₃, (pairPieces he).Carries pairModel i j G z ∧
      G (pairModel z) = pairModel w := by
  obtain ⟨x₀, y₀, c, rfl⟩ | ⟨s, hi⟩ := i.exists_isAt
  · exact absurd hz.2 hf
  obtain ⟨x₀, y₀, c, rfl⟩ | ⟨s', hj⟩ := j.exists_isAt
  · exact (hf (by rw [hzw]; exact hw.2)).elim
  obtain ⟨ti, -, fi⟩ := toPolar_of_notMem hi hz hf h0
  obtain ⟨tj, nj, fj⟩ := toPolar_of_notMem hj hw (hzw ▸ hf) (hzw ▸ h0)
  rw [← hzw] at fj
  obtain rfl : s = s' := by
    by_contra hne
    apply h0
    cases s <;> cases s' <;> first | exact absurd rfl hne | skip
    all_goals simp only [OnFace] at fi fj
    · exact Prod.ext fj (fi ▸ fj)
    · exact Prod.ext (fi.trans fj) fj
    · exact Prod.ext fi (fj ▸ fi)
    · exact Prod.ext fi fj
    · exact Prod.ext (fj.trans fi) fi
    · exact Prod.ext fj fi
  -- the polar parameters of the two points
  set w₀ := (i.toPolar (pairModel z)).2.1 with hw₀
  set v₀ := (i.toPolar (pairModel z)).2.2 with hv₀
  have hzP : i.toPolar (pairModel z) = (0, w₀, v₀) := Prod.ext ti rfl
  have hne : ∀ {i : PairPiece M} (_ : i.IsAt s) x, (i.toPolar x).2.1 ≠ 0 := fun {i} hi x => by
    cases i with
    | apart => exact hi.elim
    | single => exact normalVector_ne_zero _ _ _
    | double => exact normalVector_ne_zero _ _ _
  have hci : i.coords (pairModel z) = s.place (0, v₀) := by
    rw [coords_eq_place hi, ti, zero_smul]
  have hcj : j.coords (pairModel w) = s.place (0, (j.toPolar (pairModel w)).2.2) := by
    rw [coords_eq_place hj, tj, zero_smul]
  have hsrc := chartPair_pair hw
  rw [← hzw] at hsrc
  obtain ⟨c, w', v', V, hV, hmem, hc, hw', hv', hq⟩ := exists_faceChange
    he.chart_mem_maximalAtlas hi hj (hne hi (pairModel z)) (v₀ := v₀) (hci ▸ hz.1.2.1)
    (hci ▸ hz.1.2.2)
    (by
      rw [← hci, show (i.charts he.chart).1.symm (i.coords (pairModel z)).1 = _ from
        congrArg Prod.fst hzw]
      exact (j.charts he.chart).1.map_target hw.1.2.1)
    (by
      rw [← hci, show (i.charts he.chart).2.symm (i.coords (pairModel z)).2 = _ from
        congrArg Prod.snd hzw]
      exact (j.charts he.chart).2.map_target hw.1.2.2)
  have hP := (contDiff_toPolar i).continuous.comp pairModel.continuous
  have hPz : Tendsto (fun x => i.toPolar (pairModel x)) (𝓝 z) (𝓝 (0, w₀, v₀)) :=
    hzP ▸ hP.tendsto z
  -- the two points in the charts of the second piece
  have hpl : ∀ᶠ x in 𝓝 z, 0 < c (i.toPolar (pairModel x)) ∧ w' (i.toPolar (pairModel x)) ≠ 0 ∧
      s.place (((i.toPolar (pairModel x)).1 * c (i.toPolar (pairModel x))) •
        w' (i.toPolar (pairModel x)), v' (i.toPolar (pairModel x))) =
          j.chartPair he.chart (i.pair he.chart x) := by
    filter_upwards [hPz.eventually (hV.mem_nhds hmem)] with x hx
    obtain ⟨h1, h2, h3⟩ := hq _ hx
    refine ⟨h1, h2, h3.trans ?_⟩
    rw [← coords_eq_place hi]
    rfl
  have hvz : v' (0, w₀, v₀) = (j.toPolar (pairModel w)).2.2 := by
    have h := hpl.self_of_nhds.2.2
    rw [hsrc, hcj, hzP, zero_mul, zero_smul] at h
    exact congrArg Prod.snd (s.place_injective h)
  -- the direction
  obtain ⟨r, hr, hrw⟩ := exists_pos_smul_eq_of_map hlim
    (fun y => (s.unplace (j.chartPair he.chart y)).1)
    (a := fun x => w' (i.toPolar (pairModel x))) (b := fun x => (j.toPolar (pairModel x)).2.1)
    ((hw'.continuousOn.continuousAt (hV.mem_nhds (hzP ▸ hmem))).comp hP.continuousAt)
    (((contDiff_toPolar j).continuous.comp pairModel.continuous).snd.fst.continuousAt)
    hpl.self_of_nhds.2.1 (hne hj _)
    (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hpl] with x hx hx'
      refine ⟨_, mul_pos (toPolar_pos hi hx) hx'.1, ?_⟩
      show (s.unplace (j.chartPair he.chart (i.pair he.chart x))).1 = _
      rw [← hx'.2.2, PairFace.unplace_place])
    (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      refine ⟨_, toPolar_pos hj hx, ?_⟩
      show (s.unplace (j.chartPair he.chart (j.pair he.chart x))).1 = _
      rw [chartPair_pair hx.1, coords_eq_place hj, PairFace.unplace_place])
  obtain ⟨hjm, hjw⟩ := ofPolar_toPolar hj hr (t := 0) (by rw [zero_mul, tj]) nj
  set R : E₃ × E₃ → ℝ × ℝ × E₃ × E₃ := fun x =>
    (1, (i.toPolar x).1 * c (i.toPolar x), w' (i.toPolar x), v' (i.toPolar x)) with hR
  have hRz : R (pairModel z) =
      (1, 0, r • (j.toPolar (pairModel w)).2.1, (j.toPolar (pairModel w)).2.2) := by
    show (1, (i.toPolar (pairModel z)).1 * _, w' (i.toPolar (pairModel z)), _) = _
    rw [ti, zero_mul, hrw, hzP, hvz]
  have hRV : ContDiffOn ℝ ∞ R (i.toPolar ⁻¹' V) := by
    have hm : MapsTo i.toPolar (i.toPolar ⁻¹' V) V := fun _ h => h
    have hT := (contDiff_toPolar i).contDiffOn (s := i.toPolar ⁻¹' V)
    exact contDiffOn_const.prodMk ((hT.fst.mul (hc.comp hT hm)).prodMk
      ((hw'.comp hT hm).prodMk (hv'.comp hT hm)))
  have hVo : IsOpen (i.toPolar ⁻¹' V) := hV.preimage (contDiff_toPolar i).continuous
  have hzV : pairModel z ∈ i.toPolar ⁻¹' V := by
    rw [mem_preimage, hzP]
    exact hmem
  have hev : ∀ᶠ x in 𝓝 (pairModel z), x ∈ i.toPolar ⁻¹' V ∧ R x ∈ j.polarSet ∧
      j.IsPositivePolar (R x) := by
    refine Eventually.and (hVo.mem_nhds hzV)
      ((hRV.continuousOn.continuousAt (hVo.mem_nhds hzV)).eventually
        ((j.isOpen_polarSet.inter j.isOpen_isPositivePolar).mem_nhds ?_))
    rw [hRz]
    exact ⟨hjm, isPositivePolar_toPolar hw.1.1 _ _ _⟩
  have hev' := pairModel.continuous.continuousAt.eventually hev
  refine ⟨j.ofPolar ∘ R, carries_of he hz hw hzw ?_ ?_ ?_ ?_, ?_⟩
  · filter_upwards [hev] with x hx
    exact (j.contDiffOn_ofPolar.contDiffAt (j.isOpen_polarSet.mem_nhds hx.2.1)).comp x
      (hRV.contDiffAt (hVo.mem_nhds hx.1))
  · rw [Function.comp_apply, hRz, hjw]
  · filter_upwards [hev', hpl] with x hx hx'
    have hx0 : 0 ≤ (i.toPolar (pairModel x)).1 := by
      cases i with
      | apart => exact hi.elim
      | single => exact x.1.2
      | double => exact mul_nonneg x.2.2 x.1.2
    obtain ⟨y, hy, -⟩ := exists_pairModel_eq_ofPolar hx.2.1 zero_le_one
      (mul_nonneg hx0 hx'.1.le) hx.2.2
    exact ⟨y, hy⟩
  · filter_upwards [hev', hpl] with x hx hx'
    exact (coords_ofPolar hj hx.2.1).trans hx'.2.2
  · rw [Function.comp_apply, hRz, hjw]

/-- The two points near infinity, divided by their common scale. -/
def ratio (s : PairFace) (k : Fin 3) (ε' : ℤˣ) (l : Fin 3) (ε : ℤˣ) (x : E₃ × E₃) : E₃ × E₃ :=
  s.place (polarVector l ε x.1, normalVector k ε' x.2)

theorem contDiff_ratio (s : PairFace) (k : Fin 3) (ε' : ℤˣ) (l : Fin 3) (ε : ℤˣ) :
    ContDiff ℝ ∞ (ratio s k ε' l ε) :=
  s.contDiff_place.comp (((contDiff_polarVector l ε).comp contDiff_fst).prodMk
    ((contDiff_normalVector k ε').comp contDiff_snd))

theorem place_smul (s : PairFace) (r : ℝ) (v : E₃ × E₃) : s.place (r • v) = r • s.place v := by
  obtain ⟨a, b⟩ := v
  cases s <;> simp [PairFace.place]

omit [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem coords_double (s : PairFace) (k : Fin 3) (ε' : ℤˣ) (l : Fin 3) (ε : ℤˣ) (x : E₃ × E₃) :
    (double s k ε' l ε : PairPiece M).coords x = x.2 0 • ratio s k ε' l ε x :=
  place_smul s (x.2 0) (polarVector l ε x.1, normalVector k ε' x.2)

/-- Two points are distinct and finite. -/
def IsSpread (a : E₃ × E₃) : Prop := a.1 ≠ a.2 ∧ a.1 ≠ 0 ∧ a.2 ≠ 0

theorem isSpread_smul_iff {a : E₃ × E₃} {r : ℝ} (hr : 0 < r) : IsSpread (r • a) ↔ IsSpread a := by
  simp [IsSpread, hr.ne']

omit [T2Space M] in
theorem isSpread_ratio_iff {s : PairFace} {k : Fin 3} {ε' : ℤˣ} {l : Fin 3} {ε : ℤˣ} {x : PairModel}
    (hx : x ∈ (double s k ε' l ε : PairPiece M).domain he.chart) :
    IsSpread (ratio s k ε' l ε (pairModel x)) ↔ (pairModel x).1 0 ≠ 0 := by
  have h := hx.2
  have hN := normalVector_ne_zero k ε' x.2.1
  refine Iff.trans ?_ (polarVector_eq_zero_iff (l := l) (ε := ε)).not
  cases s with
  | diagonal =>
    have h' : normalVector k ε' x.2.1 + polarVector l ε x.1.1 ≠ 0 := h
    simp [IsSpread, ratio, PairFace.place, hN, h']
  | first =>
    have h' : normalVector k ε' x.2.1 ≠ polarVector l ε x.1.1 := h
    simp [IsSpread, ratio, PairFace.place, hN, h'.symm]
  | second =>
    have h' : normalVector k ε' x.2.1 ≠ polarVector l ε x.1.1 := h
    simp [IsSpread, ratio, PairFace.place, hN, h']

omit [T2Space M] in
/-- The points over the pair at infinity are seen by the pieces near infinity, at scale zero. -/
theorem eq_double_of_pair_eq {i : PairPiece M} {z : PairModel} (hz : z ∈ i.domain he.chart)
    (h : i.pair he.chart z = (e 0, e 0)) :
    ∃ s k ε' l ε, i = double s k ε' l ε ∧ (pairModel z).2 0 = 0 := by
  have h1 : (i.pair he.chart z).1 = e 0 := congrArg Prod.fst h
  have h2 : (i.pair he.chart z).2 = e 0 := congrArg Prod.snd h
  cases i with
  | apart => exact (hz.2.1 (h1.trans h2.symm)).elim
  | single s =>
    cases s with
    | diagonal => exact (hz.2.1 h1).elim
    | first => exact (hz.2.1 (h1.trans h2.symm)).elim
    | second => exact (hz.2.1 (h1.trans h2.symm)).elim
  | double s k ε' l ε =>
    refine ⟨s, k, ε', l, ε, rfl, ?_⟩
    have hc : (double s k ε' l ε : PairPiece M).coords (pairModel z) = s.place (0, 0) := by
      have e0 : s.place (0, 0) = 0 := by cases s <;> simp [PairFace.place]
      rw [e0]
      exact Prod.ext (he.chart.symm.injOn hz.1.2.1 he.zero_mem_chart_target h1)
        (he.chart.symm.injOn hz.1.2.2 he.zero_mem_chart_target h2)
    exact polarVector_eq_zero_iff.1 (congrArg Prod.snd (s.place_injective hc))

omit [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The coordinates of a piece near infinity are determined by polar parameters, up to a change of
the lengths of the vectors. -/
theorem ofPolar_double (s : PairFace) (k : Fin 3) (ε' : ℤˣ) (l : Fin 3) (ε : ℤˣ) {x : E₃ × E₃}
    {r t a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : r * b = x.2 0) (h2 : t * a = b * x.1 0) :
    (r, t, a • normalVector l ε x.1, b • normalVector k ε' x.2) ∈
        (double s k ε' l ε : PairPiece M).polarSet ∧
      (double s k ε' l ε : PairPiece M).ofPolar
        (r, t, a • normalVector l ε x.1, b • normalVector k ε' x.2) = x := by
  have key : ∀ (r : ℝ) l (ε : ℤˣ) (p : E₃), ((ε : ℤ) : ℝ) * (r • normalVector l ε p) l = r :=
    fun r l ε p => by
      rw [PiLp.smul_apply, normalVector_apply_same, smul_eq_mul, mul_left_comm, sign_mul_self,
        mul_one]
  refine ⟨⟨(key a l ε x.1).symm.subst (motive := fun a => 0 < a) ha,
    (key b k ε' x.2).symm.subst (motive := fun a => 0 < a) hb⟩, Prod.ext ?_ ?_⟩
  · show polarCoords l ε (t / ((ε' : ℤ) * (b • normalVector k ε' x.2) k))
      (a • normalVector l ε x.1) = _
    refine polarCoords_smul_normalVector ha.ne' ?_
    rw [key, div_mul_eq_mul_div, h2, mul_div_cancel_left₀ _ hb.ne']
  · exact polarCoords_smul_normalVector hb.ne' h1

/-- Coordinates near infinity from polar parameters that depend smoothly on those of another
piece. -/
theorem exists_carries_of_polar {s s' : PairFace} {k k' l l' : Fin 3} {ε₁ ε₂ ε₃ ε₄ : ℤˣ}
    {z w : PairModel} (hz : z ∈ (double s k ε₁ l ε₂ : PairPiece M).domain he.chart)
    (hw : w ∈ (double s' k' ε₃ l' ε₄ : PairPiece M).domain he.chart)
    (hzw : (double s k ε₁ l ε₂ : PairPiece M).pair he.chart z =
      (double s' k' ε₃ l' ε₄ : PairPiece M).pair he.chart w)
    {T : E₃ × E₃ → ℝ} {W V : E₃ × E₃ → E₃} (hT : ContDiff ℝ ∞ T) (hW : ContDiff ℝ ∞ W)
    (hV : ContDiff ℝ ∞ V) (hT0 : ∀ x : PairModel, 0 ≤ T (pairModel x))
    (hp : ∀ x, s'.place (T x • W x, V x) = ratio s k ε₁ l ε₂ x) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hWz : W (pairModel z) = a • normalVector l' ε₄ (pairModel w).1)
    (hVz : V (pairModel z) = b • normalVector k' ε₃ (pairModel w).2)
    (hTz : T (pairModel z) * a = b * (pairModel w).1 0) (hz0 : (pairModel z).2 0 = 0)
    (hw0 : (pairModel w).2 0 = 0) :
    ∃ G : E₃ × E₃ → E₃ × E₃, (pairPieces he).Carries pairModel (double s k ε₁ l ε₂)
      (double s' k' ε₃ l' ε₄) G z ∧ G (pairModel z) = pairModel w := by
  set j : PairPiece M := double s' k' ε₃ l' ε₄ with hj
  set R : E₃ × E₃ → ℝ × ℝ × E₃ × E₃ := fun x => (x.2 0, T x, W x, V x) with hR
  have h2 : ContDiff ℝ ∞ fun x : E₃ × E₃ => x.2 0 := by fun_prop
  have hRc : ContDiff ℝ ∞ R := h2.prodMk (hT.prodMk (hW.prodMk hV))
  obtain ⟨h3, h4⟩ := ofPolar_double (M := M) s' k' ε₃ l' ε₄ (x := pairModel w) (r := 0) ha hb
    (by rw [zero_mul, hw0]) hTz
  have hRz : R (pairModel z) = (0, T (pairModel z), a • normalVector l' ε₄ (pairModel w).1,
      b • normalVector k' ε₃ (pairModel w).2) := by
    rw [hR, ← hWz, ← hVz, ← hz0]
  have hev : ∀ᶠ x in 𝓝 (pairModel z), R x ∈ j.polarSet :=
    hRc.continuous.continuousAt.eventually (j.isOpen_polarSet.mem_nhds (hRz ▸ h3))
  have hev' := pairModel.continuous.continuousAt.eventually hev
  refine ⟨j.ofPolar ∘ R, carries_of he hz hw hzw ?_ ?_ ?_ ?_, ?_⟩
  · filter_upwards [hev] with x hx
    exact (j.contDiffOn_ofPolar.contDiffAt (j.isOpen_polarSet.mem_nhds hx)).comp x hRc.contDiffAt
  · rw [Function.comp_apply, hRz, h4]
  · filter_upwards [hev'] with x hx
    obtain ⟨y, hy, -⟩ := exists_pairModel_eq_ofPolar hx x.2.2 (hT0 x) trivial
    exact ⟨y, hy⟩
  · filter_upwards [hev', (isOpen_domain _).mem_nhds hz] with x hx hx'
    have h5 := chartPair_pair hx'
    refine (coords_double_ofPolar hx).trans (Eq.trans ?_ h5.symm)
    rw [coords_double, ← hp, ← place_smul]
    rfl
  · rw [Function.comp_apply, hRz, h4]

/-- Points over the pair at infinity that are limits of the same pairs are joined by a smooth
map. -/
theorem exists_carries_of_eq {i j : PairPiece M} {z w : PairModel} (hz : z ∈ i.domain he.chart)
    (hw : w ∈ j.domain he.chart) (hzw : i.pair he.chart z = j.pair he.chart w)
    (h0 : i.pair he.chart z = (e 0, e 0))
    (hlim : (map (i.pair he.chart) (𝓝[i.core he.chart] z) ⊓
      map (j.pair he.chart) (𝓝[j.core he.chart] w)).NeBot) :
    ∃ G : E₃ × E₃ → E₃ × E₃, (pairPieces he).Carries pairModel i j G z ∧
      G (pairModel z) = pairModel w := by
  obtain ⟨s, k, ε₁, l, ε₂, rfl, hz0⟩ := eq_double_of_pair_eq hz h0
  obtain ⟨s', k', ε₃, l', ε₄, rfl, hw0⟩ := eq_double_of_pair_eq hw (hzw ▸ h0)
  have hpl : ∀ s k ε₁ l ε₂ x, (s : PairFace).place (x.1 0 • normalVector l ε₂ x.1,
      normalVector k ε₁ x.2) = ratio s k ε₁ l ε₂ x := fun _ _ _ _ _ _ => rfl
  -- the ratio of the two points
  have hcore : ∀ {s k ε₁ l ε₂} {x : PairModel},
      x ∈ (double s k ε₁ l ε₂ : PairPiece M).core he.chart →
        0 < (pairModel x).1 0 ∧ 0 < (pairModel x).2 0 := fun {s k ε₁ l ε₂ x} hx => by
    have h := (pair_mem_finitePairs_iff he.zero_mem_chart_target hx.1).1 hx.2
    exact ⟨lt_of_le_of_ne x.1.2 (Ne.symm h.1), lt_of_le_of_ne x.2.2 (Ne.symm h.2)⟩
  have hne : ∀ s k ε₁ l ε₂ x, ratio s k ε₁ l ε₂ x ≠ 0 := fun s k ε₁ l ε₂ x h => by
    have h1 := congrArg (fun a => (s.unplace a).2) h
    rw [ratio, PairFace.unplace_place] at h1
    refine normalVector_ne_zero k ε₁ x.2 (h1.trans ?_)
    cases s <;> rfl
  have hrat : ∀ {s k ε₁ l ε₂} {x : PairModel},
      x ∈ (double s k ε₁ l ε₂ : PairPiece M).core he.chart →
        (double s k ε₁ l ε₂ : PairPiece M).chartPair he.chart
          ((double s k ε₁ l ε₂ : PairPiece M).pair he.chart x) =
            (pairModel x).2 0 • ratio s k ε₁ l ε₂ (pairModel x) := fun {s k ε₁ l ε₂ x} hx => by
    rw [chartPair_pair hx.1, coords_double]
  obtain ⟨r, hr, hrr⟩ := exists_pos_smul_eq_of_map hlim
    (fun y => (he.chart y.1, he.chart y.2)) (a := fun x => ratio s k ε₁ l ε₂ (pairModel x))
    (b := fun x => ratio s' k' ε₃ l' ε₄ (pairModel x))
    ((contDiff_ratio _ _ _ _ _).continuous.comp pairModel.continuous).continuousAt
    ((contDiff_ratio _ _ _ _ _).continuous.comp pairModel.continuous).continuousAt
    (hne _ _ _ _ _ _) (hne _ _ _ _ _ _)
    (eventually_of_mem self_mem_nhdsWithin fun x hx => ⟨_, (hcore hx).2, hrat hx⟩)
    (eventually_of_mem self_mem_nhdsWithin fun x hx => ⟨_, (hcore hx).2, hrat hx⟩)
  have hsp : (pairModel z).1 0 ≠ 0 ↔ (pairModel w).1 0 ≠ 0 := by
    rw [← isSpread_ratio_iff hz, ← isSpread_ratio_iff hw, hrr, isSpread_smul_iff hr]
  have hunp : ∀ (s' : PairFace) r v, s'.unplace (r • s'.place v) = r • v := fun s' r v => by
    rw [← place_smul, PairFace.unplace_place]
  by_cases hz1 : (pairModel z).1 0 = 0
  · -- the same face
    have hw1 : (pairModel w).1 0 = 0 := not_not.1 fun h => hsp.2 h hz1
    have hN := normalVector_ne_zero k ε₁ (pairModel z).2
    have hN' := normalVector_ne_zero k' ε₃ (pairModel w).2
    have hrr' := hrr
    rw [← hpl, ← hpl, hz1, hw1, zero_smul, zero_smul] at hrr'
    obtain rfl : s = s' := by
      cases s <;> cases s' <;> first | rfl | skip
      all_goals
        simp only [PairFace.place, Prod.smul_mk, Prod.mk.injEq, add_zero, smul_zero] at hrr'
      · exact (hN hrr'.1).elim
      · exact (hN hrr'.2).elim
      · exact (smul_ne_zero hr.ne' hN' hrr'.1.symm).elim
      · exact (hN hrr'.2).elim
      · exact (smul_ne_zero hr.ne' hN' hrr'.2.symm).elim
      · exact (hN hrr'.1).elim
    rw [← place_smul] at hrr'
    obtain ⟨a, ha, haw⟩ := exists_pos_smul_eq_of_map hlim
      (fun y => (s.unplace (he.chart y.1, he.chart y.2)).1)
      (a := fun x => normalVector l ε₂ (pairModel x).1)
      (b := fun x => normalVector l' ε₄ (pairModel x).1)
      ((contDiff_normalVector _ _).continuous.comp pairModel.continuous.fst).continuousAt
      ((contDiff_normalVector _ _).continuous.comp pairModel.continuous.fst).continuousAt
      (normalVector_ne_zero _ _ _) (normalVector_ne_zero _ _ _)
      (eventually_of_mem self_mem_nhdsWithin fun x hx =>
        ⟨_, mul_pos (hcore hx).2 (hcore hx).1, by
          refine (congrArg (fun v => (s.unplace v).1) (hrat hx)).trans ?_
          rw [← hpl, hunp, mul_smul]
          rfl⟩)
      (eventually_of_mem self_mem_nhdsWithin fun x hx =>
        ⟨_, mul_pos (hcore hx).2 (hcore hx).1, by
          refine (congrArg (fun v => (s.unplace v).1) (hrat hx)).trans ?_
          rw [← hpl, hunp, mul_smul]
          rfl⟩)
    exact exists_carries_of_polar hz hw hzw (T := fun x => x.1 0)
      (W := fun x => normalVector l ε₂ x.1) (V := fun x => normalVector k ε₁ x.2) (by fun_prop)
      ((contDiff_normalVector _ _).comp contDiff_fst)
      ((contDiff_normalVector _ _).comp contDiff_snd) (fun x => x.1.2) (hpl _ _ _ _ _) ha hr haw
      (congrArg Prod.snd (s.place_injective hrr')) (by rw [hz1, hw1, zero_mul, mul_zero]) hz0 hw0
  · -- no further face
    have hw1 : 0 < (pairModel w).1 0 := lt_of_le_of_ne w.1.2 (Ne.symm (hsp.1 hz1))
    have hU : ContDiff ℝ ∞ fun x => s'.unplace (ratio s k ε₁ l ε₂ x) :=
      s'.contDiff_unplace.comp (contDiff_ratio _ _ _ _ _)
    have hz' := congrArg s'.unplace hrr
    rw [← hpl s', hunp] at hz'
    refine exists_carries_of_polar hz hw hzw (T := fun _ => 1) (a := r * (pairModel w).1 0)
      (W := fun x => (s'.unplace (ratio s k ε₁ l ε₂ x)).1)
      (V := fun x => (s'.unplace (ratio s k ε₁ l ε₂ x)).2) contDiff_const hU.fst hU.snd
      (fun _ => zero_le_one) (fun x => ?_) (mul_pos hr hw1) hr ?_ (congrArg Prod.snd hz')
      (one_mul _) hz0 hw0
    · rw [one_smul]
      exact s'.place_unplace _
    · rw [mul_smul]
      exact congrArg Prod.fst hz'

end PairPiece

namespace PairSpace

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} (he : IsEndParametrisation o e)

/-- **The compactified space of pairs is Hausdorff.** -/
instance t2Space : T2Space (PairSpace he) := by
  refine GluingPieces.t2Space_of_glued fun i j z w hlim => ?_
  have hpt : (i : PairPiece M).pair he.chart z = (j : PairPiece M).pair he.chart w := by
    have h : ∀ (i : PairPiece M) {z}, z ∈ i.domain he.chart →
        map (i.pair he.chart) (𝓝[i.core he.chart] z) ≤ 𝓝 (i.pair he.chart z) := fun i z hz =>
      ((i.continuousOn_pair z hz.1).mono fun y hy => hy.1.1).tendsto
    exact eq_of_nhds_neBot (hlim.mono (inf_le_inf (h i z.2) (h j w.2)))
  by_cases hf : (i : PairPiece M).pair he.chart z ∈ finitePairs e
  · exact PairPiece.glued_of_pair_eq he ⟨z.2, hf⟩ w.2 hpt
  · have hlim' := hlim
    rw [inf_comm] at hlim'
    by_cases h0 : (i : PairPiece M).pair he.chart z = (e 0, e 0)
    · obtain ⟨G, hG, hGz⟩ := PairPiece.exists_carries_of_eq z.2 w.2 hpt h0 hlim
      obtain ⟨G', hG', hGw⟩ := PairPiece.exists_carries_of_eq w.2 z.2 hpt.symm (hpt ▸ h0) hlim'
      exact GluingPieces.glued_of_contDiff hG hG' hGz hGw
    · obtain ⟨G, hG, hGz⟩ := PairPiece.exists_carries_of_ne z.2 w.2 hpt hf h0 hlim
      obtain ⟨G', hG', hGw⟩ := PairPiece.exists_carries_of_ne w.2 z.2 hpt.symm (hpt ▸ hf)
        (hpt ▸ h0) hlim'
      exact GluingPieces.glued_of_contDiff hG hG' hGz hGw

end PairSpace

end Manifold
