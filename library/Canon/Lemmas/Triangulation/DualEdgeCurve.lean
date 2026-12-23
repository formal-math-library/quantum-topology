/-
Smooth curves across the edges of a `C¹` triangulated surface.
-/
import Canon.Lemmas.Manifold.CurveSmoothing
import Canon.Lemmas.Triangulation.SurfaceEdgeSides

/-!
# Curves dual to edges

Across each edge of a `C¹` triangulated surface a regular embedded smooth curve runs from the
middle of one triangle at the edge through the middle of the edge to the middle of the other one,
with velocities at both ends close to those of straight lines.  Strictly between its ends it stays
in the region of the edge, where the two coordinates of the edge are the greatest, and regions of
different edges are disjoint.

## Main definitions

* `TriangulationB.edgeRegion T i j`: where the coordinates at `i` and `j` exceed all others.

## Main results

* `TriangulationB.exists_dualBaseCurve`: the `C¹` curve.
* `TriangulationB.exists_dualEdgeCurve`: the smooth curve.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M)

/-- The points whose coordinates at `i` and `j` are positive and exceed all others. -/
def edgeRegion (i j : Fin T.numVertices) : Set M :=
  {x | 0 < T.coord x i ∧ 0 < T.coord x j ∧
    ∀ l, l ≠ i → l ≠ j → T.coord x l < T.coord x i ∧ T.coord x l < T.coord x j}

/-- The region of an edge is open. -/
theorem isOpen_edgeRegion (i j : Fin T.numVertices) : IsOpen (T.edgeRegion i j) := by
  refine (isOpen_lt continuous_const (T.continuous_coord i)).inter
    ((isOpen_lt continuous_const (T.continuous_coord j)).inter ?_)
  have h : {x | ∀ l, l ≠ i → l ≠ j → T.coord x l < T.coord x i ∧ T.coord x l < T.coord x j} =
      ⋂ l ∈ {l | l ≠ i ∧ l ≠ j},
        {x | T.coord x l < T.coord x i ∧ T.coord x l < T.coord x j} := by
    ext
    simp
  change IsOpen {x | ∀ l, l ≠ i → l ≠ j → T.coord x l < T.coord x i ∧ T.coord x l < T.coord x j}
  rw [h]
  exact (Set.toFinite _).isOpen_biInter fun l _ =>
    (isOpen_lt (T.continuous_coord l) (T.continuous_coord i)).inter
      (isOpen_lt (T.continuous_coord l) (T.continuous_coord j))

variable {T}

/-- The regions of different edges are disjoint. -/
theorem eq_of_mem_edgeRegion {i j i' j' : Fin T.numVertices} (hij : i < j) (hij' : i' < j') {x : M}
    (h : x ∈ T.edgeRegion i j) (h' : x ∈ T.edgeRegion i' j') : i = i' ∧ j = j' := by
  obtain ⟨-, -, h⟩ := h
  obtain ⟨-, -, h'⟩ := h'
  have key : i' = i ∨ i' = j := by
    by_contra! hc
    obtain ⟨h1, h2⟩ := h i' hc.1 hc.2
    by_cases hi : i = j'
    · subst hi
      have := (h' j (fun e => hc.2 e.symm) hij.ne').1
      linarith
    · have := (h' i (fun e => hc.1 e.symm) hi).1
      linarith
  have key' : j' = i ∨ j' = j := by
    by_contra! hc
    obtain ⟨h1, h2⟩ := h j' hc.1 hc.2
    by_cases hi : j = i'
    · subst hi
      have := (h' i hij.ne (fun e => hc.1 e.symm)).2
      linarith
    · have := (h' j hi (fun e => hc.2 e.symm)).2
      linarith
  rcases key with rfl | rfl <;> rcases key' with rfl | rfl
  · exact absurd hij' (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (hij.trans hij') (lt_irrefl _)
  · exact absurd hij' (lt_irrefl _)

/-- Functions with which a curve can leave an edge in any direction into a triangle and turn to
the middle of it without leaving the region of the edge. -/
theorem exists_bend {β : ℝ} (hβ : 0 < β) (τ : ℝ) :
    ∃ f fd g gd : ℝ → ℝ, (∀ v ∈ Icc (0 : ℝ) 1, HasDerivAt f (fd v) v ∧ 0 < fd v) ∧
      (∀ v, HasDerivAt g (gd v) v) ∧ ContinuousOn fd (Icc 0 1) ∧ Continuous gd ∧
      f 0 = 0 ∧ f 1 = 1 ∧ g 0 = 0 ∧ g 1 = 0 ∧ fd 0 = β ∧ gd 0 = τ ∧ gd 1 = 0 ∧
      StrictMonoOn f (Icc 0 1) ∧ ∀ v ∈ Ico (0 : ℝ) 1, |g v| < (1 - f v) / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |τ| * (1 + β))
  set den : ℝ → ℝ := fun v => 1 + (β - 1) * v with hden
  have hden0 : ∀ v ∈ Icc (0 : ℝ) 1, 0 < den v := fun v hv => by
    rcases hv.1.eq_or_lt with h0 | h0
    · simp [hden, ← h0]
    · simp only [hden]
      nlinarith [hv.2, mul_pos hβ h0]
  have hfD : ∀ v ∈ Icc (0 : ℝ) 1, HasDerivAt (fun v => β * v / den v) (β / den v ^ 2) v :=
    fun v hv => by
    refine (((hasDerivAt_id v).const_mul β).div
      (((hasDerivAt_id v).const_mul (β - 1)).const_add 1) (hden0 v hv).ne').congr_deriv ?_
    simp only [hden, id_eq]
    ring
  have hfd : ∀ v ∈ Icc (0 : ℝ) 1, 0 < β / den v ^ 2 := fun v hv =>
    div_pos hβ (pow_pos (hden0 v hv) 2)
  refine ⟨_, fun v => β / den v ^ 2, fun v => τ * (v * (1 - v) ^ (n + 2)),
    fun v => τ * ((1 - v) ^ (n + 2) - v * ((n + 2) * (1 - v) ^ (n + 1))),
    fun v hv => ⟨hfD v hv, hfd v hv⟩, fun v => ?_, ?_, by fun_prop, by simp, ?_, by simp, by simp,
    by simp [hden], by simp, by simp, ?_, fun v hv => ?_⟩
  · refine (((hasDerivAt_id v).mul (((hasDerivAt_id v).const_sub 1).pow (n + 2))).const_mul
      τ).congr_deriv ?_
    simp only [id_eq, Pi.pow_apply, show n + 2 - 1 = n + 1 from rfl]
    push_cast
    ring
  · refine continuousOn_const.div ?_ fun v hv => (pow_pos (hden0 v hv) 2).ne'
    simp only [hden]
    fun_prop
  · simp [hden, hβ.ne']
  · refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun v => β / den v ^ 2) (convex_Icc 0 1)
      (fun v hv => (hfD v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hfD v (interior_subset hv)).hasDerivWithinAt)
      fun v hv => hfd v (interior_subset hv)
  · have hv' : v ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hv
    have hd := hden0 v hv'
    have h1v : 0 < 1 - v := by linarith [hv.2]
    have hp := pow_pos h1v (n + 1)
    have h1 : 1 - β * v / den v = (1 - v) / den v := by
      field_simp
      simp only [hden]
      ring
    have hpow : v * (1 - v) ^ (n + 1) * (n + 1) ≤ 1 := by
      have hB : (1 - v) ^ (n + 1) * (1 + (n + 1) * v) ≤ 1 := by
        have h2 := one_add_mul_le_pow (a := v) (by linarith [hv.1]) (n + 1)
        push_cast at h2
        calc (1 - v) ^ (n + 1) * (1 + (n + 1) * v)
            ≤ (1 - v) ^ (n + 1) * (1 + v) ^ (n + 1) := mul_le_mul_of_nonneg_left h2 hp.le
          _ = ((1 - v) * (1 + v)) ^ (n + 1) := (mul_pow _ _ _).symm
          _ ≤ 1 := pow_le_one₀ (mul_nonneg h1v.le (by linarith [hv.1])) (by nlinarith [hv.1])
      linarith [mul_nonneg hp.le hv.1]
    have hdle : den v ≤ 1 + β := by
      simp only [hden]
      nlinarith [hv.1, hv.2]
    set X := v * (1 - v) ^ (n + 1)
    have hX : 0 ≤ X := mul_nonneg hv.1 hp.le
    have hlt : |τ| * X * den v * 2 < 1 := by
      have h2 : |τ| * X * den v * 2 ≤ 2 * |τ| * (1 + β) * X := by
        nlinarith [mul_nonneg (abs_nonneg τ) hX]
      rcases hX.eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · have h3 := mul_lt_mul_of_pos_right hn h0
        nlinarith
    rw [abs_mul, abs_of_nonneg (mul_nonneg hv.1 (pow_nonneg h1v.le _)), h1, div_div,
      lt_div_iff₀ (by positivity)]
    calc |τ| * (v * (1 - v) ^ (n + 2)) * (den v * 2) = (|τ| * X * den v * 2) * (1 - v) := by
          simp only [X]
          ring
      _ < 1 - v := mul_lt_of_lt_one_left h1v hlt

/-- The path in the coordinates of the second triangle at an edge: from the middle of the edge,
with the velocity given by `w`, to the middle of the triangle, within the region of the edge. -/
theorem exists_headPath (w : EuclideanSpace ℝ (Fin 2)) (hw : w 1 < 0) :
    ∃ (y yd : ℝ → EuclideanSpace ℝ (Fin 2)) (l : ℝ), 0 < l ∧
      (∀ s ∈ Icc (1 / 2 : ℝ) 1, HasDerivAt y (yd s) s ∧ y s ∈ cornerTriangle ∧ 0 < yd s 1) ∧
      ContinuousOn yd (Icc (1 / 2) 1) ∧ y (1 / 2) = !₂[1 / 2, 0] ∧ y 1 = !₂[1 / 3, 1 / 3] ∧
      yd (1 / 2) 0 + yd (1 / 2) 1 * w 0 = 1 / 3 ∧ yd (1 / 2) 1 * w 1 = -(2 / 3) ∧
      yd 1 = l • !₂[-(1 / 6), 1 / 3] ∧ StrictMonoOn (fun s => y s 1) (Icc (1 / 2) 1) ∧
      ∀ s ∈ Ico (1 / 2 : ℝ) 1, y s 1 < y s 0 ∧ y s 1 < 1 - y s 0 - y s 1 := by
  obtain ⟨b, hb⟩ : ∃ b, b = -2 / (3 * w 1) := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hbw : b * w 1 = -(2 / 3) := by
    have := hw.ne
    rw [hb]
    field_simp
  obtain ⟨f, fd, g, gd, hfD, hgD, hfdc, hgdc, hf0, hf1, hg0, hg1, hfd0, hgd0, hgd1, hmono, hbend⟩ :=
    exists_bend (by positivity : 0 < 3 * b / 2) ((1 / 3 - b * w 0) / 2 + 3 * b / 2 / 6)
  obtain ⟨y, hy⟩ : ∃ y : ℝ → EuclideanSpace ℝ (Fin 2), y = fun s =>
    !₂[1 / 2, 0] + f (2 * s - 1) • !₂[-(1 / 6), 1 / 3] + g (2 * s - 1) • !₂[1, 0] := ⟨_, rfl⟩
  obtain ⟨yd, hyd⟩ : ∃ yd : ℝ → EuclideanSpace ℝ (Fin 2), yd = fun s =>
    (2 * fd (2 * s - 1)) • !₂[-(1 / 6), 1 / 3] + (2 * gd (2 * s - 1)) • !₂[1, 0] := ⟨_, rfl⟩
  have hy0 : ∀ s, y s 0 = 1 / 2 - f (2 * s - 1) / 6 + g (2 * s - 1) := fun s => by
    simp [hy]
    ring
  have hy1 : ∀ s, y s 1 = f (2 * s - 1) / 3 := fun s => by
    simp [hy]
    ring
  have hyd0 : ∀ s, yd s 0 = -(fd (2 * s - 1)) / 3 + 2 * gd (2 * s - 1) := fun s => by
    simp [hyd]
    ring
  have hyd1 : ∀ s, yd s 1 = 2 * fd (2 * s - 1) / 3 := fun s => by
    simp [hyd]
    ring
  have hv : ∀ s ∈ Icc (1 / 2 : ℝ) 1, 2 * s - 1 ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmonoy : StrictMonoOn (fun s => y s 1) (Icc (1 / 2) 1) := fun s hs t ht hst => by
    simp only [hy1]
    linarith [hmono (hv s hs) (hv t ht) (by linarith)]
  have hf0le : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ f v := fun v hv => by
    simpa [hf0] using hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hv hv.1
  refine ⟨y, yd, 2 * fd 1, mul_pos two_pos (hfD 1 (right_mem_Icc.2 zero_le_one)).2,
    fun s hs => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, hmonoy, fun s hs => ?_⟩
  · have h2 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
    rw [hy]
    refine ((((hfD _ (hv s hs)).1.comp s h2).smul_const _).const_add _ |>.add
      (((hgD _).comp s h2).smul_const _)).congr_deriv ?_
    simp only [hyd, mul_comm (2 : ℝ)]
  · have h0 := hf0le _ (hv s hs)
    have hle : |g (2 * s - 1)| ≤ (1 - f (2 * s - 1)) / 2 := by
      rcases hs.2.eq_or_lt with rfl | h1
      · norm_num [hg1, hf1]
      · exact (hbend _ ⟨(hv s hs).1, by linarith⟩).le
    rw [abs_le] at hle
    exact ⟨by rw [hy0]; linarith, by rw [hy1]; linarith, by rw [hy0, hy1]; linarith⟩
  · rw [hyd1]
    linarith [(hfD _ (hv s hs)).2]
  · have hc : ContinuousOn (fun s : ℝ => 2 * s - 1) (Icc (1 / 2) 1) := by fun_prop
    rw [hyd]
    exact ((continuousOn_const.mul (hfdc.comp hc hv)).smul continuousOn_const).add
      ((continuousOn_const.mul (hgdc.comp_continuousOn hc)).smul continuousOn_const)
  · refine PiLp.ext fun l => ?_
    fin_cases l
    · simp [hy0, hf0, hg0]
    · simp [hy1, hf0]
  · refine PiLp.ext fun l => ?_
    fin_cases l
    · simp [hy0]; norm_num [hf1, hg1]
    · simp [hy1]; norm_num [hf1]
  · rw [hyd0, hyd1]
    norm_num [hfd0, hgd0]
    ring
  · rw [hyd1, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, hfd0, ← hbw]
    ring
  · refine PiLp.ext fun l => ?_
    fin_cases l
    · simp [hyd0]; norm_num [hgd1]; ring
    · simp [hyd1]; norm_num; ring
  · have h1 := abs_lt.1 (hbend (2 * s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [hy0, hy1]
    constructor <;> linarith

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {i j k k' : Fin T.numVertices} {N : ℕ}
  {ι : M → EuclideanSpace ℝ (Fin N)} {U : Set (EuclideanSpace ℝ (Fin N))}
  {r : EuclideanSpace ℝ (Fin N) → M}
  {D D' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- A curve that runs straight in one triangle at an edge and in the other along a path in the
region of the edge is injective and stays in that region. -/
theorem dualCurve_properties (h : T.IsTriangle i j k) (h' : T.IsTriangle i j k') (hne : k ≠ k')
    {c : ℝ → M} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcl : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      c s = T.triangleMap i j k (!₂[1 / 3, 1 / 3] + s • !₂[1 / 3, -(2 / 3)]))
    (hcr : ∀ s ∈ Icc (1 / 2 : ℝ) 1, c s = T.triangleMap i j k' (y s) ∧ y s ∈ cornerTriangle)
    (hy : y (1 / 2) = !₂[1 / 2, 0]) (hmono : StrictMonoOn (fun s => y s 1) (Icc (1 / 2) 1))
    (hreg : ∀ s ∈ Ico (1 / 2 : ℝ) 1, y s 1 < y s 0 ∧ y s 1 < 1 - y s 0 - y s 1) :
    InjOn c (Icc 0 1) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ T.edgeRegion i j) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 / 2 → ∃ u, u ≠ i ∧ u ≠ j ∧ 0 < T.coord (c s) u := by
  have hL : ∀ s ∈ Icc (0 : ℝ) (1 / 2), T.coord (c s) i = 1 / 3 + s / 3 ∧
      T.coord (c s) j = 1 / 3 + s / 3 ∧ T.coord (c s) k = 1 / 3 - 2 * s / 3 ∧
      ∀ u, u ≠ i → u ≠ j → u ≠ k → T.coord (c s) u = 0 := fun s hs => by
    obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ (Fin 2),
        q = !₂[1 / 3, 1 / 3] + s • !₂[1 / 3, -(2 / 3)] := ⟨_, rfl⟩
    have e0 : q 0 = 1 / 3 + s / 3 := by simp [hq]; ring
    have e1 : q 1 = 1 / 3 - 2 * s / 3 := by simp [hq]; ring
    have hmem : q ∈ cornerTriangle :=
      ⟨by linarith [hs.1], by linarith [hs.2], by linarith [hs.1, hs.2]⟩
    obtain ⟨ha, hb, hc, ho⟩ := trianglePoint_apply h q
    simp only [hcl s hs, ← hq, coord_triangleMap h hmem]
    exact ⟨by rw [ha]; linarith, by rw [hb, e0], by rw [hc, e1],
      fun u h1 h2 h3 => ho u (by simp [h1, h2, h3])⟩
  have hR : ∀ s ∈ Icc (1 / 2 : ℝ) 1, T.coord (c s) i = 1 - y s 0 - y s 1 ∧
      T.coord (c s) j = y s 0 ∧ T.coord (c s) k' = y s 1 ∧
      ∀ u, u ≠ i → u ≠ j → u ≠ k' → T.coord (c s) u = 0 := fun s hs => by
    obtain ⟨ha, hb, hc, ho⟩ := trianglePoint_apply h' (y s)
    simp only [(hcr s hs).1, coord_triangleMap h' (hcr s hs).2]
    exact ⟨ha, hb, hc, fun u h1 h2 h3 => ho u (by simp [h1, h2, h3])⟩
  have hR0 : ∀ s ∈ Icc (1 / 2 : ℝ) 1, T.coord (c s) k = 0 := fun s hs =>
    (hR s hs).2.2.2 k h.ne_ac.symm h.ne_bc.symm hne
  have hy0 : y (1 / 2) 1 = 0 := by
    rw [hy]
    simp
  have hh : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by norm_num
  refine ⟨fun s hs t ht hst => ?_, fun s hs => ?_, fun s hs hne' => ?_⟩
  · have e := congrArg (fun x => T.coord x k) hst
    have e' := congrArg (fun x => T.coord x k') hst
    have hmid : ∀ {u t : ℝ}, u ∈ Icc (0 : ℝ) (1 / 2) → t ∈ Icc (1 / 2 : ℝ) 1 →
        T.coord (c u) k = T.coord (c t) k → T.coord (c u) k' = T.coord (c t) k' → u = t := by
      intro u t hu ht e e'
      rw [(hL u hu).2.2.1, hR0 t ht] at e
      obtain rfl : u = 1 / 2 := by linarith
      rw [(hR _ hh).2.2.1, (hR t ht).2.2.1] at e'
      exact hmono.injOn hh ht e'
    rcases le_total s (1 / 2) with hs1 | hs1 <;> rcases le_total t (1 / 2) with ht1 | ht1
    · rw [(hL s ⟨hs.1, hs1⟩).2.2.1, (hL t ⟨ht.1, ht1⟩).2.2.1] at e
      linarith
    · exact hmid ⟨hs.1, hs1⟩ ⟨ht1, ht.2⟩ e e'
    · exact (hmid ⟨ht.1, ht1⟩ ⟨hs1, hs.2⟩ e.symm e'.symm).symm
    · rw [(hR s ⟨hs1, hs.2⟩).2.2.1, (hR t ⟨ht1, ht.2⟩).2.2.1] at e'
      exact hmono.injOn ⟨hs1, hs.2⟩ ⟨ht1, ht.2⟩ e'
  · rcases le_total s (1 / 2) with h0 | h0
    · obtain ⟨e1, e2, e3, e4⟩ := hL s ⟨hs.1.le, h0⟩
      refine ⟨by linarith [hs.1], by linarith [hs.1], fun u hu1 hu2 => ?_⟩
      rcases eq_or_ne u k with rfl | hu
      · constructor <;> linarith [hs.1]
      · rw [e4 u hu1 hu2 hu]
        constructor <;> linarith [hs.1]
    · obtain ⟨e1, e2, e3, e4⟩ := hR s ⟨h0, hs.2.le⟩
      obtain ⟨r1, r2⟩ := hreg s ⟨h0, hs.2⟩
      have h1 : 0 ≤ y s 1 := (hcr s ⟨h0, hs.2.le⟩).2.2.1
      refine ⟨by linarith, by linarith, fun u hu1 hu2 => ?_⟩
      rcases eq_or_ne u k' with rfl | hu
      · constructor <;> linarith
      · rw [e4 u hu1 hu2 hu]
        constructor <;> linarith
  · rcases lt_or_gt_of_ne hne' with h0 | h0
    · exact ⟨k, h.ne_ac.symm, h.ne_bc.symm, by rw [(hL s ⟨hs.1, h0.le⟩).2.2.1]; linarith⟩
    · refine ⟨k', h'.ne_ac.symm, h'.ne_bc.symm, ?_⟩
      rw [(hR s ⟨h0.le, hs.2⟩).2.2.1, ← hy0]
      exact hmono hh ⟨h0.le, hs.2⟩ h0

/-- The `C¹` curve from the middle of a triangle through the middle of an edge to the middle of
the other triangle at the edge: straight in the first, and in the second bent near the edge. -/
theorem exists_dualBaseCurve (hι : ContMDiff (𝓡 2) (𝓡 N) 1 ι) (hU : IsOpen U)
    (hr : ContMDiffOn (𝓡 N) (𝓡 2) 1 r U) (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x)
    (h : T.IsTriangle i j k) (h' : T.IsTriangle i j k') (hne : k ≠ k')
    (hDc : ContinuousOn D cornerTriangle) (hD'c : ContinuousOn D' cornerTriangle)
    (hD : ∀ q ∈ cornerTriangle, HasFDerivWithinAt (ι ∘ T.triangleMap i j k) (D q) cornerTriangle q ∧
      Function.Injective (D q))
    (hD' : ∀ q ∈ cornerTriangle,
      HasFDerivWithinAt (ι ∘ T.triangleMap i j k') (D' q) cornerTriangle q ∧
        Function.Injective (D' q)) :
    ∃ (c : ℝ → M) (f' : ℝ → EuclideanSpace ℝ (Fin N)) (l : ℝ), 0 < l ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (ι ∘ c) (f' s) (Icc 0 1) s ∧ f' s ≠ 0) ∧
      ContinuousOn f' (Icc 0 1) ∧
      c 0 = T.triangleMap i j k !₂[1 / 3, 1 / 3] ∧ c (1 / 2) = T.triangleMap i j k !₂[1 / 2, 0] ∧
      c 1 = T.triangleMap i j k' !₂[1 / 3, 1 / 3] ∧
      f' 0 = D !₂[1 / 3, 1 / 3] !₂[1 / 3, -(2 / 3)] ∧
      f' (1 / 2) = D !₂[1 / 2, 0] !₂[1 / 3, -(2 / 3)] ∧
      f' 1 = D' !₂[1 / 3, 1 / 3] (l • !₂[-(1 / 6), 1 / 3]) ∧
      InjOn c (Icc 0 1) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ T.edgeRegion i j) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 / 2 → ∃ u, u ≠ i ∧ u ≠ j ∧ 0 < T.coord (c s) u := by
  have hq₀ := mem_cornerTriangle_half
  obtain ⟨he, w, hw, hw'⟩ := exists_opposite_side hι hU hr hmem hinv h h' hne (hD _ hq₀).1
    (hD' _ hq₀).1 (hD _ hq₀).2 (hD' _ hq₀).2
  obtain ⟨y, yd, l, hl, hyD, hydc, hyh, hy1, hm0, hm1, hyd1, hmono, hreg⟩ := exists_headPath w hw
  have hmatch : D' !₂[1 / 2, 0] (yd (1 / 2)) = D !₂[1 / 2, 0] !₂[1 / 3, -(2 / 3)] := by
    have h1 : yd (1 / 2) = yd (1 / 2) 0 • !₂[1, 0] + yd (1 / 2) 1 • !₂[0, 1] := by
      refine PiLp.ext fun l => ?_
      fin_cases l <;> simp
    rw [h1, map_add, map_smul, map_smul, he, hw', ← map_smul, ← map_smul, ← map_add]
    refine congrArg _ (PiLp.ext fun l => ?_)
    fin_cases l
    · simpa using hm0
    · simpa using hm1
  obtain ⟨line, hline⟩ : ∃ line : ℝ → EuclideanSpace ℝ (Fin 2),
      line = fun s => !₂[1 / 3, 1 / 3] + s • !₂[1 / 3, -(2 / 3)] := ⟨_, rfl⟩
  have hlD : ∀ s, HasDerivAt line !₂[1 / 3, -(2 / 3)] s := fun s => by
    rw [hline]
    simpa using ((hasDerivAt_id s).smul_const (!₂[1 / 3, -(2 / 3)] : EuclideanSpace ℝ (Fin 2))).const_add
      !₂[1 / 3, 1 / 3]
  have hlmem : ∀ s ∈ Icc (0 : ℝ) (1 / 2), line s ∈ cornerTriangle := fun s hs => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hline] <;> linarith [hs.1, hs.2]
  have hymem : ∀ s ∈ Icc (1 / 2 : ℝ) 1, y s ∈ cornerTriangle := fun s hs => (hyD s hs).2.1
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have hhalf' : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by norm_num
  have hlh : line (1 / 2) = !₂[1 / 2, 0] := by
    refine PiLp.ext fun l => ?_
    fin_cases l <;> simp [hline] <;> norm_num
  have hl0 : line 0 = !₂[1 / 3, 1 / 3] := by simp [hline]
  have hmid : T.triangleMap i j k' !₂[1 / 2, 0] = T.triangleMap i j k !₂[1 / 2, 0] := by
    have h1 : ((1 / 2 : ℝ) • !₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[1 / 2, 0] := by
      refine PiLp.ext fun l => ?_
      fin_cases l <;> simp
    rw [← h1]
    exact triangleMap_edge_eq h h' (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ → M, c = fun s =>
    if s ≤ 1 / 2 then T.triangleMap i j k (line s) else T.triangleMap i j k' (y s) := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ℝ → EuclideanSpace ℝ (Fin N), f' = fun s =>
    if s ≤ 1 / 2 then D (line s) !₂[1 / 3, -(2 / 3)] else D' (y s) (yd s) := ⟨_, rfl⟩
  have hcl : EqOn c (T.triangleMap i j k ∘ line) (Icc 0 (1 / 2)) := fun s hs => by
    simp only [hc, hs.2, if_true, Function.comp_apply]
  have hcr : EqOn c (T.triangleMap i j k' ∘ y) (Icc (1 / 2) 1) := fun s hs => by
    rcases hs.1.eq_or_lt with h0 | h0
    · simp only [hc, Function.comp_apply, ← h0, le_refl, if_true, hlh, hyh, hmid]
    · simp only [hc, h0.not_ge, if_false, Function.comp_apply]
  have hf'l : EqOn f' (fun s => D (line s) !₂[1 / 3, -(2 / 3)]) (Icc 0 (1 / 2)) := fun s hs => by
    simp only [hf', hs.2, if_true]
  have hf'r : EqOn f' (fun s => D' (y s) (yd s)) (Icc (1 / 2) 1) := fun s hs => by
    rcases hs.1.eq_or_lt with h0 | h0
    · simp only [hf', ← h0, le_refl, if_true, hlh, hyh, hmatch]
    · simp only [hf', h0.not_ge, if_false]
  have hIcc : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have hdl : ∀ s ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt (ι ∘ c) (f' s) (Icc 0 (1 / 2)) s :=
    fun s hs => by
    rw [hf'l hs]
    exact ((hD _ (hlmem s hs)).1.comp_hasDerivWithinAt s (hlD s).hasDerivWithinAt hlmem).congr
      (fun t ht => congrArg ι (hcl ht)) (congrArg ι (hcl hs))
  have hdr : ∀ s ∈ Icc (1 / 2 : ℝ) 1, HasDerivWithinAt (ι ∘ c) (f' s) (Icc (1 / 2) 1) s :=
    fun s hs => by
    rw [hf'r hs]
    exact ((hD' _ (hymem s hs)).1.comp_hasDerivWithinAt s (hyD s hs).1.hasDerivWithinAt hymem).congr
      (fun t ht => congrArg ι (hcr ht)) (congrArg ι (hcr hs))
  obtain ⟨hinjc, hregc, hpos⟩ := dualCurve_properties h h' hne (c := c) (y := y)
    (fun s hs => by rw [hcl hs, hline]; rfl) (fun s hs => ⟨hcr hs, hymem s hs⟩) hyh hmono hreg
  refine ⟨c, f', l, hl, fun s hs => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinjc, hregc, hpos⟩
  · rw [hIcc]
    rcases lt_trichotomy s (1 / 2) with h0 | rfl | h0
    · refine (hdl s ⟨hs.1, h0.le⟩).mono_of_mem_nhdsWithin ?_
      rw [← hIcc]
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h0)] with t ht ht'
      exact ⟨ht.1, le_of_lt ht'⟩
    · exact (hdl _ hhalf).union (hdr _ hhalf')
    · refine (hdr s ⟨h0.le, hs.2⟩).mono_of_mem_nhdsWithin ?_
      rw [← hIcc]
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0)] with t ht ht'
      exact ⟨le_of_lt ht', ht.2⟩
  · rcases le_total s (1 / 2) with h0 | h0
    · rw [hf'l ⟨hs.1, h0⟩]
      intro hz
      have := (hD _ (hlmem s ⟨hs.1, h0⟩)).2 (hz.trans (map_zero _).symm)
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) this
    · rw [hf'r ⟨h0, hs.2⟩]
      intro hz
      have h1 := (hD' _ (hymem s ⟨h0, hs.2⟩)).2 (hz.trans (map_zero _).symm)
      have h2 := (hyD s ⟨h0, hs.2⟩).2.2
      simp [h1] at h2
  · rw [hIcc]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact ((hDc.comp (fun s _ => (hlD s).continuousAt.continuousWithinAt) hlmem).clm_apply
        continuousOn_const).congr hf'l
    · exact ((hD'c.comp (fun s hs => (hyD s hs).1.continuousAt.continuousWithinAt) hymem).clm_apply
        hydc).congr hf'r
  · rw [hcl (left_mem_Icc.2 (by norm_num)), Function.comp_apply, hl0]
  · rw [hcl hhalf, Function.comp_apply, hlh]
  · rw [hcr (right_mem_Icc.2 (by norm_num)), Function.comp_apply, hy1]
  · simp only [hf'l (left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)), hl0]
  · simp only [hf'l hhalf, hlh]
  · simp only [hf'r (right_mem_Icc.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)), hy1, hyd1]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- The parameters of curves through a point of a triangle have the slopes that the curves have
in a Euclidean space. -/
theorem tendsto_coord_slope (h : T.IsTriangle i j k) {q₀ : EuclideanSpace ℝ (Fin 2)}
    (hq₀ : q₀ ∈ cornerTriangle) {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hL : HasFDerivWithinAt (ι ∘ T.triangleMap i j k) L cornerTriangle q₀)
    (hLi : Function.Injective L) {u : EuclideanSpace ℝ (Fin 2)} {p : ℕ → ℝ → M} {s₀ : ℝ}
    (hval : ∀ n, p n s₀ = T.triangleMap i j k q₀)
    (hlim : Tendsto (fun z : ℕ × ℝ => p z.1 z.2) (atTop ×ˢ 𝓝 s₀) (𝓝 (T.triangleMap i j k q₀)))
    (hslope : Tendsto (fun z : ℕ × ℝ => slope (ι ∘ p z.1) s₀ z.2) (atTop ×ˢ 𝓝[≠] s₀) (𝓝 (L u)))
    {fl : Filter (ℕ × ℝ)} (hfl : fl ≤ atTop ×ˢ 𝓝[≠] s₀)
    (hin : ∀ᶠ z in fl, ∀ v, v ∉ ({i, j, k} : Finset _) → T.coord (p z.1 z.2) v = 0) :
    Tendsto (fun z : ℕ × ℝ =>
      (z.2 - s₀)⁻¹ • (!₂[T.coord (p z.1 z.2) j, T.coord (p z.1 z.2) k] - q₀)) fl (𝓝 u) := by
  obtain ⟨Λ₀, hΛ₀⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.2 hLi)
  have hΛ : ∀ v, Λ₀.toContinuousLinearMap (L v) = v := fun v => LinearMap.congr_fun hΛ₀ v
  have hev : ∀ᶠ z in fl,
      (!₂[T.coord (p z.1 z.2) j, T.coord (p z.1 z.2) k] : EuclideanSpace ℝ (Fin 2)) ∈
        cornerTriangle ∧
      T.triangleMap i j k !₂[T.coord (p z.1 z.2) j, T.coord (p z.1 z.2) k] = p z.1 z.2 :=
    hin.mono fun z hz => exists_triangleMap_eq h hz
  have hq : Tendsto (fun z : ℕ × ℝ =>
      (!₂[T.coord (p z.1 z.2) j, T.coord (p z.1 z.2) k] : EuclideanSpace ℝ (Fin 2))) fl
      (𝓝[cornerTriangle] q₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun _ hz => hz.1⟩
    have hc : Continuous fun y : M =>
        (!₂[T.coord y j, T.coord y k] : EuclideanSpace ℝ (Fin 2)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => by
        fin_cases a <;> exact T.continuous_coord _)
    rw [eq_of_triangleMap_eq h hq₀ rfl]
    exact ((hc.tendsto _).comp hlim).mono_left
      (hfl.trans (Filter.prod_mono le_rfl nhdsWithin_le_nhds))
  have hν : Tendsto (fun z : ℕ × ℝ => (z.2 - s₀)⁻¹ •
      ((ι ∘ T.triangleMap i j k) !₂[T.coord (p z.1 z.2) j, T.coord (p z.1 z.2) k] -
        (ι ∘ T.triangleMap i j k) q₀)) fl (𝓝 (L u)) := by
    refine (hslope.mono_left hfl).congr' (hev.mono fun z hz => ?_)
    simp [slope_def_module, hz.2, hval]
  simpa only [hΛ] using (hL.tendsto_smul_sub hΛ hq hν).1

/-- What holds for late indices near a parameter within a set holds near it on that set. -/
theorem eventually_prod_imp_of_nhdsWithin {α Y : Type*} [TopologicalSpace Y] {l : Filter α}
    {A : Set Y} {s : Y} {P : α × Y → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝[A] s, P z) :
    ∀ᶠ z in l ×ˢ 𝓝 s, z.2 ∈ A → P z := by
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 h
  exact eventually_prod_iff.2 ⟨pa, hpa, fun y => y ∈ A → pb y, eventually_nhdsWithin_iff.1 hpb,
    fun ha _ hb hy => hP ha (hb hy)⟩

/-- Curves whose derivatives converge continuously at a parameter to a nonzero vector are
injective near it for late indices. -/
theorem eventually_eq_of_tendsto_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℕ → ℝ → F} {s : ℝ} {v : F} (hp : ∀ n, Differentiable ℝ (p n)) (hv : v ≠ 0)
    (h : Tendsto (fun z : ℕ × ℝ => deriv (p z.1) z.2) (atTop ×ˢ 𝓝 s) (𝓝 v)) :
    ∀ᶠ z : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 (s, s), p z.1 z.2.1 = p z.1 z.2.2 → z.2.1 = z.2.2 := by
  obtain ⟨pn, hpn, ps, hps, hq⟩ := eventually_prod_iff.1
    (Metric.tendsto_nhds.1 h (‖v‖ / 2) (half_pos (norm_pos_iff.2 hv)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hps
  refine eventually_prod_iff.2 ⟨pn, hpn, fun z => z ∈ Metric.ball s δ ×ˢ Metric.ball s δ, ?_,
    fun {n} hn {z} hz he => ?_⟩
  · exact prod_mem_nhds (Metric.ball_mem_nhds s hδ) (Metric.ball_mem_nhds s hδ)
  · have hd : ∀ y ∈ Metric.ball s δ, HasDerivWithinAt (fun y => p n y - y • v)
        (deriv (p n) y - v) (Metric.ball s δ) y := fun y _ => by
      simpa using ((hp n y).hasDerivAt.fun_sub ((hasDerivAt_id y).smul_const v)).hasDerivWithinAt
    have hmv := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun y hy => by rw [← dist_eq_norm]; exact (hq hn (hball y hy)).le) hz.2 hz.1
    rw [← he, show p n z.1 - z.1 • v - (p n z.1 - z.2 • v) = (z.2 - z.1) • v by module,
      norm_smul] at hmv
    by_contra hne'
    have h1 : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
    rw [norm_sub_rev z.2 z.1] at hmv
    nlinarith [norm_pos_iff.2 hv]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- The middle of a triangle in the coordinates of the plane. -/
theorem mem_cornerTriangle_third :
    (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) ∈ cornerTriangle := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Curves through the middle of a triangle at an edge with velocities that raise both coordinates
of the edge over the third enter the region of the edge for late indices. -/
theorem eventually_mem_edgeRegion_end [IsManifold (𝓡 2) 1 M] (hT : T.IsOfClass (𝓡 2) 1)
    {k₁ : Fin T.numVertices} (hk : T.IsTriangle i j k₁)
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hL : HasFDerivWithinAt (ι ∘ T.triangleMap i j k₁) L cornerTriangle !₂[1 / 3, 1 / 3])
    (hLi : Function.Injective L) {u : EuclideanSpace ℝ (Fin 2)} {p : ℕ → ℝ → M} {s₀ : ℝ}
    (hval : ∀ n, p n s₀ = T.triangleMap i j k₁ !₂[1 / 3, 1 / 3])
    (hlim : Tendsto (fun z : ℕ × ℝ => p z.1 z.2) (atTop ×ˢ 𝓝 s₀)
      (𝓝 (T.triangleMap i j k₁ !₂[1 / 3, 1 / 3])))
    (hslope : Tendsto (fun z : ℕ × ℝ => slope (ι ∘ p z.1) s₀ z.2) (atTop ×ˢ 𝓝[≠] s₀) (𝓝 (L u)))
    (A : Set ℝ) (hA : A ⊆ {s₀}ᶜ) (hne₁ : -u 0 - 2 * u 1 ≠ 0) (hne₂ : u 0 - u 1 ≠ 0)
    (hsign : ∀ x ∈ A, 0 < (x - s₀) * (-u 0 - 2 * u 1) ∧ 0 < (x - s₀) * (u 0 - u 1)) :
    ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s₀, z.2 ∈ A → p z.1 z.2 ∈ T.edgeRegion i j := by
  have hC := mem_cornerTriangle_third
  refine eventually_prod_imp_of_nhdsWithin ?_
  obtain ⟨ha, hb, hc', -⟩ := trianglePoint_apply hk !₂[1 / 3, 1 / 3]
  have hlim₀ := hlim
  have hle : (atTop ×ˢ 𝓝[A] s₀ : Filter (ℕ × ℝ)) ≤ atTop ×ˢ 𝓝[≠] s₀ :=
    Filter.prod_mono le_rfl (nhdsWithin_mono _ hA)
  have hle' := hle.trans (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  have hco : ∀ v, Tendsto (fun z : ℕ × ℝ => T.coord (p z.1 z.2) v) (atTop ×ˢ 𝓝[A] s₀)
      (𝓝 (T.trianglePoint i j k₁ !₂[1 / 3, 1 / 3] v)) := fun v => by
    rw [← coord_triangleMap hk hC]
    exact (((T.continuous_coord v).tendsto _).comp hlim₀).mono_left hle'
  have hpi := (hco i).eventually_const_lt (show (0 : ℝ) < _ by rw [ha]; simp; norm_num)
  have hpj := (hco j).eventually_const_lt (show (0 : ℝ) < _ by rw [hb]; simp)
  have hpk := (hco k₁).eventually_const_lt (show (0 : ℝ) < _ by rw [hc']; simp)
  have hin : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝[A] s₀,
      ∀ v, v ∉ ({i, j, k₁} : Finset _) → T.coord (p z.1 z.2) v = 0 := by
    filter_upwards [hpi, hpj, hpk] with z zi zj zk
    exact (support_subset_triangle hT hk.ne_ab hk.ne_ac hk.ne_bc zi zj zk).2
  have hlimu := tendsto_coord_slope hk hC hL hLi hval hlim₀ hslope hle hin
  have hu : ∀ a : Fin 2, Tendsto (fun z : ℕ × ℝ => ((z.2 - s₀)⁻¹ •
      (!₂[T.coord (p z.1 z.2) j, T.coord (p z.1 z.2) k₁] - !₂[(1 : ℝ) / 3, 1 / 3])) a)
      (atTop ×ˢ 𝓝[A] s₀) (𝓝 (u a)) := fun a =>
    ((PiLp.continuous_apply 2 _ a).tendsto _).comp hlimu
  have hl₁ := ((hu 0).neg.sub ((hu 1).const_mul 2)).eventually
    (p := fun y => 0 < y * (-u 0 - 2 * u 1))
    ((continuous_id.mul continuous_const).continuousAt.eventually_const_lt
      (show (0 : ℝ) < id (-u 0 - 2 * u 1) * (-u 0 - 2 * u 1) from
        mul_self_pos.2 hne₁))
  have hl₂ := ((hu 0).sub (hu 1)).eventually (p := fun y => 0 < y * (u 0 - u 1))
    ((continuous_id.mul continuous_const).continuousAt.eventually_const_lt
      (show (0 : ℝ) < id (u 0 - u 1) * (u 0 - u 1) from mul_self_pos.2 hne₂))
  filter_upwards [hpi, hpj, hin, hl₁, hl₂, eventually_mem_nhdsWithin.prod_inr atTop]
    with z zi zj zin z1 z2 zA
  obtain ⟨hs1, hs2⟩ := hsign z.2 zA
  have hsum : T.coord (p z.1 z.2) i =
      1 - T.coord (p z.1 z.2) j - T.coord (p z.1 z.2) k₁ := by
    obtain ⟨hm, he⟩ := exists_triangleMap_eq hk zin
    have := coord_triangleMap hk hm i
    rw [he, (trianglePoint_apply hk _).1] at this
    simpa using this
  have key : ∀ {X Y e : ℝ}, 0 < X⁻¹ * Y * e → 0 < X * e → 0 < Y := fun {X Y e} h1 h2 => by
    have hX : X ≠ 0 := left_ne_zero_of_mul h2.ne'
    have h3 := mul_pos h1 h2
    rw [show X⁻¹ * Y * e * (X * e) = (X⁻¹ * X) * (Y * e ^ 2) by ring, inv_mul_cancel₀ hX,
      one_mul] at h3
    exact pos_of_mul_pos_left h3 (sq_nonneg e)
  simp at z1 z2
  have d1 : 0 < T.coord (p z.1 z.2) i - T.coord (p z.1 z.2) k₁ :=
    key (by rw [hsum]; ring_nf; ring_nf at z1; linarith) hs1
  have d2 : 0 < T.coord (p z.1 z.2) j - T.coord (p z.1 z.2) k₁ :=
    key (by ring_nf; ring_nf at z2; linarith) hs2
  refine ⟨zi, zj, fun v hv1 hv2 => ?_⟩
  rcases eq_or_ne v k₁ with rfl | hv3
  · constructor <;> linarith
  · rw [zin v (by simp [hv1, hv2, hv3])]
    exact ⟨zi, zj⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- Curves through the middle of an edge with a velocity out of it leave it at once for late
indices. -/
theorem eventually_off_edge (h : T.IsTriangle i j k)
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hL : HasFDerivWithinAt (ι ∘ T.triangleMap i j k) L cornerTriangle !₂[1 / 2, 0])
    (hLi : Function.Injective L) {u : EuclideanSpace ℝ (Fin 2)} (hu : u 1 ≠ 0)
    {p : ℕ → ℝ → M} {s₀ : ℝ} (hval : ∀ n, p n s₀ = T.triangleMap i j k !₂[1 / 2, 0])
    (hlim : Tendsto (fun z : ℕ × ℝ => p z.1 z.2) (atTop ×ˢ 𝓝 s₀)
      (𝓝 (T.triangleMap i j k !₂[1 / 2, 0])))
    (hslope : Tendsto (fun z : ℕ × ℝ => slope (ι ∘ p z.1) s₀ z.2) (atTop ×ˢ 𝓝[≠] s₀) (𝓝 (L u))) :
    ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s₀,
      z.2 ∈ ({s₀}ᶜ : Set ℝ) → ∃ v, v ≠ i ∧ v ≠ j ∧ 0 < T.coord (p z.1 z.2) v := by
  refine eventually_prod_imp_of_nhdsWithin ?_
  by_contra hcon
  set fl := (atTop ×ˢ 𝓝[≠] s₀ : Filter (ℕ × ℝ)) ⊓
    𝓟 {z | ∀ v, v ≠ i → v ≠ j → T.coord (p z.1 z.2) v = 0}
  have : fl.NeBot := frequently_mem_iff_neBot.1 ((not_eventually.1 hcon).mono fun z hz => by
    push Not at hz
    exact fun v hv1 hv2 => le_antisymm (hz v hv1 hv2) (T.coord_nonneg _ _))
  have hon : ∀ᶠ z in fl, ∀ v, v ≠ i → v ≠ j → T.coord (p z.1 z.2) v = 0 :=
    mem_inf_of_right fun z hz => hz
  have hlimu := tendsto_coord_slope h mem_cornerTriangle_half hL hLi hval hlim hslope (fl := fl)
    inf_le_left (hon.mono fun z hz v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hz v hv.1 hv.2.1)
  exact hu (tendsto_nhds_unique (((PiLp.continuous_apply 2 _ (1 : Fin 2)).tendsto _).comp hlimu)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr' (hon.mono fun z hz => by
      simp [hz k h.ne_ac.symm h.ne_bc.symm])))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- Curves converging with their derivatives to an embedded curve are embeddings of the interval
for late indices. -/
theorem eventually_injOn [T2Space M] {p : ℕ → ℝ → M} {c : ℝ → M}
    {f' : ℝ → EuclideanSpace ℝ (Fin N)} (hd : ∀ n, Differentiable ℝ (ι ∘ p n))
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun z : ℕ × ℝ => p z.1 z.2) (atTop ×ˢ 𝓝 s) (𝓝 (c s)))
    (hder : ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun z : ℕ × ℝ => deriv (ι ∘ p z.1) z.2) (atTop ×ˢ 𝓝 s) (𝓝 (f' s)))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, f' s ≠ 0) (hinj : InjOn c (Icc 0 1)) :
    ∀ᶠ n in atTop, InjOn (p n) (Icc 0 1) := by
  have hinjp : ∀ st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ᶠ z : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 st,
      p z.1 z.2.1 = p z.1 z.2.2 → z.2.1 = z.2.2 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rcases eq_or_ne s t with rfl | hst
    · exact (eventually_eq_of_tendsto_deriv hd (hne s hs) (hder s hs)).mono
        fun z hz he => hz (congrArg ι he)
    · have ha : Tendsto (fun z : ℕ × ℝ × ℝ => p z.1 z.2.1) (atTop ×ˢ 𝓝 (s, t)) (𝓝 (c s)) :=
        (hlim s hs).comp (tendsto_fst.prodMk ((continuous_fst.tendsto (s, t)).comp tendsto_snd))
      have hb : Tendsto (fun z : ℕ × ℝ × ℝ => p z.1 z.2.2) (atTop ×ˢ 𝓝 (s, t)) (𝓝 (c t)) :=
        (hlim t ht).comp (tendsto_fst.prodMk ((continuous_snd.tendsto (s, t)).comp tendsto_snd))
      exact ((ha.prodMk_nhds hb).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (c s, c t) ∈ (diagonal M)ᶜ from fun he => hst (hinj hs ht he)))).mono
          fun z hz he => absurd he hz
  exact ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_prod
    (P := fun n (z : ℝ × ℝ) => p n z.1 = p n z.2 → z.1 = z.2) hinjp).mono
      fun n hn s hs t ht he => hn (s, t) ⟨hs, ht⟩ he

/-- **The curve dual to an edge**: a regular embedded smooth curve from the middle of a triangle
at an edge through the middle of the edge to the middle of the other one, with velocities at both
ends close to those of straight lines, strictly between inside the region of the edge and meeting
the edge once. -/
theorem exists_dualEdgeCurve [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]
    (hT : T.IsOfClass (𝓡 2) 1) (hι : ContMDiff (𝓡 2) (𝓡 N) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn (𝓡 N) (𝓡 2) ∞ r U) (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x)
    (h : T.IsTriangle i j k) (h' : T.IsTriangle i j k') (hne : k ≠ k')
    (hDc : ContinuousOn D cornerTriangle) (hD'c : ContinuousOn D' cornerTriangle)
    (hD : ∀ q ∈ cornerTriangle, HasFDerivWithinAt (ι ∘ T.triangleMap i j k) (D q) cornerTriangle q ∧
      Function.Injective (D q))
    (hD' : ∀ q ∈ cornerTriangle,
      HasFDerivWithinAt (ι ∘ T.triangleMap i j k') (D' q) cornerTriangle q ∧
        Function.Injective (D' q)) :
    ∃ l : ℝ, 0 < l ∧ ∀ W ∈ 𝓝 (D !₂[1 / 3, 1 / 3] !₂[1 / 3, -(2 / 3)]),
      ∀ W' ∈ 𝓝 (D' !₂[1 / 3, 1 / 3] (l • !₂[-(1 / 6), 1 / 3])), ∃ γ : ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧ InjOn γ (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, deriv (ι ∘ γ) s ≠ 0) ∧
        γ 0 = T.triangleMap i j k !₂[1 / 3, 1 / 3] ∧ γ (1 / 2) = T.triangleMap i j k !₂[1 / 2, 0] ∧
        γ 1 = T.triangleMap i j k' !₂[1 / 3, 1 / 3] ∧
        deriv (ι ∘ γ) 0 ∈ W ∧ deriv (ι ∘ γ) 1 ∈ W' ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ T.edgeRegion i j) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 / 2 → ∃ u, u ≠ i ∧ u ≠ j ∧ 0 < T.coord (γ s) u := by
  obtain ⟨c, f', l, hl, hc, hf'c, hc0, hch, hc1, hf0, hfh, hf1, hinj, hreg, hpos⟩ :=
    exists_dualBaseCurve (hι.of_le (by simp)) hU (hr.of_le (by simp)) hmem hinv h h' hne hDc hD'c
      hD hD'
  obtain ⟨p, hp, hval, hlim, hder⟩ :=
    Canon.exists_contMDiff_seq_interpolating hι hU hr hmem hinv (fun s hs => (hc s hs).1) hf'c
  have hd : ∀ n, Differentiable ℝ (ι ∘ p n) := fun n =>
    (contMDiff_iff_contDiff.1 (hι.comp (hp n))).differentiable (by simp)
  have hslope : ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun z : ℕ × ℝ => slope (ι ∘ p z.1) s z.2) (atTop ×ˢ 𝓝[≠] s) (𝓝 (f' s)) :=
    fun s hs => Canon.tendsto_slope_of_tendsto_deriv (p := fun n => ι ∘ p n) hd (hder s hs)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  -- everywhere the curves stay in the region, and off the middle away from the edge
  have hmain : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s, z.2 ∈ Icc (0 : ℝ) 1 →
      (z.2 ∈ Ioo (0 : ℝ) 1 → p z.1 z.2 ∈ T.edgeRegion i j) ∧
        (z.2 ≠ 1 / 2 → ∃ v, v ≠ i ∧ v ≠ j ∧ 0 < T.coord (p z.1 z.2) v) := by
    intro s hs
    have hA : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s,
        z.2 ∈ Ioo (0 : ℝ) 1 → p z.1 z.2 ∈ T.edgeRegion i j := by
      by_cases hs' : s ∈ Ioo (0 : ℝ) 1
      · exact ((hlim s hs).eventually ((T.isOpen_edgeRegion i j).mem_nhds (hreg s hs'))).mono
          fun _ hz _ => hz
      · rcases (show s = 0 ∨ s = 1 by
          by_contra! hcon
          exact hs' ⟨lt_of_le_of_ne hs.1 hcon.1.symm, lt_of_le_of_ne hs.2 hcon.2⟩) with rfl | rfl
        · refine eventually_mem_edgeRegion_end hT h (hD _ mem_cornerTriangle_third).1
            (hD _ mem_cornerTriangle_third).2 (fun n => (hval n).1.trans hc0) (hc0 ▸ hlim _ h0)
            (hf0 ▸ hslope _ h0) (Ioo 0 1) (fun x hx => ne_of_gt hx.1) ?_ ?_ fun x hx => ?_
          · norm_num
          · norm_num
          · norm_num
            exact hx.1
        · refine eventually_mem_edgeRegion_end hT h' (hD' _ mem_cornerTriangle_third).1
            (hD' _ mem_cornerTriangle_third).2 (fun n => (hval n).2.2.trans hc1) (hc1 ▸ hlim _ h1)
            (hf1 ▸ hslope _ h1) (Ioo 0 1) (fun x hx => ne_of_lt hx.2) ?_ ?_ fun x hx => ?_
          · simp
            linarith
          · simp
            linarith
          · simp
            constructor <;> nlinarith [mul_pos hl (sub_pos.2 hx.2)]
    have hB : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 s,
        z.2 ∈ ({1 / 2}ᶜ : Set ℝ) → ∃ v, v ≠ i ∧ v ≠ j ∧ 0 < T.coord (p z.1 z.2) v := by
      rcases eq_or_ne s (1 / 2) with rfl | hs'
      · exact eventually_off_edge h (hD _ mem_cornerTriangle_half).1
          (hD _ mem_cornerTriangle_half).2 (by simp) (fun n => (hval n).2.1.trans hch)
          (hch ▸ hlim _ hh) (hfh ▸ hslope _ hh)
      · obtain ⟨v, hv1, hv2, hv⟩ := hpos s hs hs'
        exact ((((T.continuous_coord v).tendsto _).comp (hlim s hs)).eventually_const_lt hv).mono
          fun z hz _ => ⟨v, hv1, hv2, hz⟩
    filter_upwards [hA, hB] with z za zb _ using ⟨za, zb⟩
  refine ⟨l, hl, fun W hW W' hW' => ?_⟩
  have hnz : ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) 1, deriv (ι ∘ p n) s ≠ 0 :=
    IsCompact.eventually_forall_of_forall_prod (P := fun n s => deriv (ι ∘ p n) s ≠ 0)
      isCompact_Icc fun s hs =>
      (hder s hs).eventually_ne (hc s hs).2
  have hderat : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      Tendsto (fun n => deriv (ι ∘ p n) s) atTop (𝓝 (f' s)) := fun {s} hs =>
    (hder s hs).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hall : ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 →
      (s ∈ Ioo (0 : ℝ) 1 → p n s ∈ T.edgeRegion i j) ∧
        (s ≠ 1 / 2 → ∃ v, v ≠ i ∧ v ≠ j ∧ 0 < T.coord (p n s) v) :=
    IsCompact.eventually_forall_of_forall_prod (P := fun n s => s ∈ Icc (0 : ℝ) 1 →
      (s ∈ Ioo (0 : ℝ) 1 → p n s ∈ T.edgeRegion i j) ∧
        (s ≠ 1 / 2 → ∃ v, v ≠ i ∧ v ≠ j ∧ 0 < T.coord (p n s) v)) isCompact_Icc hmain
  have hinjall : ∀ᶠ n in atTop, InjOn (p n) (Icc (0 : ℝ) 1) :=
    eventually_injOn hd hlim hder (fun s hs => (hc s hs).2) hinj
  obtain ⟨n, hn⟩ := ((hall.and hinjall).and
    (hnz.and (((hderat h0).eventually_mem (hf0 ▸ hW)).and
      ((hderat h1).eventually_mem (hf1 ▸ hW'))))).exists
  obtain ⟨⟨hreg', hinj'⟩, hnz', hW0, hW1⟩ := hn
  exact ⟨p n, hp n, hinj', hnz', (hval n).1.trans hc0,
    (hval n).2.1.trans hch, (hval n).2.2.trans hc1, hW0, hW1,
    fun s hs => (hreg' s (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs)).1 hs,
    fun s hs hne' => (hreg' s hs hs).2 hne'⟩

end TriangulationB

end
