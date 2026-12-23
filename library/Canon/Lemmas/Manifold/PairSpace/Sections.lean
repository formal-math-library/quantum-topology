/-
Polar coordinates near the boundary of the compactified space of pairs.
-/
import Canon.Lemmas.Manifold.PairSpace.PolarMaps

/-!
# Polar coordinates near the boundary of the compactified space of pairs

Near every boundary point of the compactified space of pairs of distinct finite points one of the
standard polar coordinates depends smoothly on the point.

## Main results

* `Manifold.PairSpace.exists_hasSection`: this statement.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [IsManifold (𝓡 3) ∞ M] in
theorem mem_extChartAt_target_iff {x₀ : M} {z : E₃} :
    z ∈ (extChartAt (𝓡 3) x₀).target ↔ z ∈ (chartAt E₃ x₀).target := by
  simp [mfld_simps]

theorem contDiff_apply_zero_fst : ContDiff ℝ ∞ fun z : E₃ × E₃ => z.1 0 := by fun_prop

theorem contDiff_apply_zero_snd : ContDiff ℝ ∞ fun z : E₃ × E₃ => z.2 0 := by fun_prop

namespace PairPolar

/-- Near the point with coordinates `w` in the piece `i` the polar coordinates `p` depend smoothly
on those of the piece. -/
def IsSeen (he : IsEndParametrisation o e) (p : PairPolar M P) (i : PairPiece M) (w : PairModel) :
    Prop :=
  ∃ U : Set (E₃ × E₃), IsOpen U ∧ pairModel w ∈ U ∧ ∃ σ : E₃ × E₃ → P, ContDiffOn ℝ ∞ σ U ∧
    ∀ x ∈ i.domain he.chart, pairModel x ∈ U →
      σ (pairModel x) ∈ p.domain ∧ p.pair (σ (pairModel x)) = i.pair he.chart x

/-- If the exchanged points are seen in the piece `j` as the points are in `i`, so are the polar
coordinates. -/
theorem IsSeen.swap {he : IsEndParametrisation o e} {p : PairPolar M P} {i j : PairPiece M}
    {w : PairModel} (h : p.IsSeen he i w) (hij : ∀ x ∈ j.domain he.chart,
      x ∈ i.domain he.chart ∧ j.pair he.chart x = (i.pair he.chart x).swap) :
    p.swap.IsSeen he j w := by
  obtain ⟨U, hU, hw, σ, hσ, h⟩ := h
  refine ⟨U, hU, hw, σ, hσ, fun x hx hxU => ?_⟩
  obtain ⟨h1, h2⟩ := hij x hx
  obtain ⟨h3, h4⟩ := h x h1 hxU
  exact ⟨h3, h2.symm ▸ h4 ▸ rfl⟩

variable (he : IsEndParametrisation o e)

variable (τ) in
/-- In a piece near the diagonal the polar coordinates near the diagonal are seen. -/
theorem isSeen_diagonal (x₀ : M) (l ε c) (w : PairModel) :
    (diagonal e τ x₀).IsSeen he (.single .diagonal x₀ l ε c) w := by
  refine ⟨univ, isOpen_univ, mem_univ _, fun z => (z.2 - PairPiece.shift c, z.1 0,
    normalVector l ε z.1), ?_, ?_⟩
  · exact ((contDiff_snd.sub contDiff_const).prodMk (contDiff_apply_zero_fst.prodMk
      ((contDiff_normalVector l ε).comp contDiff_fst))).contDiffOn
  · rintro x ⟨⟨-, h1, h2⟩, h3, h4⟩ -
    exact ⟨⟨⟨mem_extChartAt_target_iff.2 h1, mem_extChartAt_target_iff.2 h2, x.1.2,
      normalVector_ne_zero l ε _⟩, h3, h4⟩, rfl⟩

/-- In a piece with the first point near infinity those with the first point there are seen. -/
theorem isSeen_first (x₀ : M) {l ε} (c) {w : PairModel} (hw : ‖polarVector l ε w.1.1‖ < r) :
    (first e r x₀).IsSeen he (.single .first x₀ l ε c) w := by
  refine ⟨{z | ‖polarVector l ε z.1‖ < r}, isOpen_lt ((contDiff_polarVector l ε).continuous.comp
    continuous_fst).norm continuous_const, hw, fun z => (z.1 0, normalVector l ε z.1,
      z.2 - PairPiece.shift c), ?_, ?_⟩
  · exact (contDiff_apply_zero_fst.prodMk (((contDiff_normalVector l ε).comp contDiff_fst).prodMk
      (contDiff_snd.sub contDiff_const))).contDiffOn
  · rintro x ⟨⟨-, h1, h2⟩, h3, h4⟩ hx
    exact ⟨⟨x.1.2, normalVector_ne_zero l ε _, hx, mem_extChartAt_target_iff.2 h2, h4, h3.symm⟩,
      rfl⟩

/-- The polar coordinates of a piece at infinity. -/
private theorem contDiff_double (k ε' l ε) : ContDiff ℝ ∞ fun z : E₃ × E₃ =>
    (z.2 0, z.1 0, normalVector k ε' z.2, normalVector l ε z.1) :=
  contDiff_apply_zero_snd.prodMk (contDiff_apply_zero_fst.prodMk
    (((contDiff_normalVector k ε').comp contDiff_snd).prodMk
      ((contDiff_normalVector l ε).comp contDiff_fst)))

omit [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] in
private theorem isOpen_double (s : PairFace) (k ε' l ε) : IsOpen {z : E₃ × E₃ |
    ‖((PairPiece.double s k ε' l ε : PairPiece M).coords z).1‖ < r ∧
      ‖((PairPiece.double s k ε' l ε : PairPiece M).coords z).2‖ < r} :=
  have h := (PairPiece.double s k ε' l ε : PairPiece M).contDiff_coords.continuous
  (isOpen_lt h.fst.norm continuous_const).inter (isOpen_lt h.snd.norm continuous_const)

/-- Where both points tend to infinity, in a piece with the points closer to each other. -/
theorem isSeen_both {k ε' l ε} {w : PairModel}
    (hw : ‖((PairPiece.double .diagonal k ε' l ε : PairPiece M).coords (pairModel w)).1‖ < r ∧
      ‖((PairPiece.double .diagonal k ε' l ε : PairPiece M).coords (pairModel w)).2‖ < r) :
    (both e r).IsSeen he (.double .diagonal k ε' l ε) w := by
  have e1 : ∀ z : E₃ × E₃, (PairPiece.double .diagonal k ε' l ε : PairPiece M).coords z =
      (z.2 0 • normalVector k ε' z.2,
        z.2 0 • (normalVector k ε' z.2 + z.1 0 • normalVector l ε z.1)) := fun z =>
    Prod.ext rfl (smul_add _ _ _).symm
  refine ⟨_, isOpen_double _ k ε' l ε, hw, _, (contDiff_double k ε' l ε).contDiffOn, ?_⟩
  rintro x ⟨-, h3⟩ hx
  rw [mem_ofPred_eq, e1] at hx
  exact ⟨⟨x.2.2, x.1.2, normalVector_ne_zero _ _ _, normalVector_ne_zero _ _ _, h3, hx⟩,
    by rw [PairPiece.pair, e1]; rfl⟩

/-- Where both points tend to infinity, in a piece with the first point closer to it. -/
theorem isSeen_faster {k ε' l ε} {w : PairModel}
    (hw : ‖((PairPiece.double .first k ε' l ε : PairPiece M).coords (pairModel w)).1‖ < r ∧
      ‖((PairPiece.double .first k ε' l ε : PairPiece M).coords (pairModel w)).2‖ < r) :
    (faster e r).IsSeen he (.double .first k ε' l ε) w := by
  have e1 : ∀ z : E₃ × E₃, (PairPiece.double .first k ε' l ε : PairPiece M).coords z =
      ((z.2 0 * z.1 0) • normalVector l ε z.1, z.2 0 • normalVector k ε' z.2) := fun z =>
    Prod.ext (smul_smul _ _ _) rfl
  refine ⟨_, isOpen_double _ k ε' l ε, hw, fun z =>
    (z.2 0, z.1 0, normalVector l ε z.1, normalVector k ε' z.2),
    (contDiff_apply_zero_snd.prodMk (contDiff_apply_zero_fst.prodMk
    (((contDiff_normalVector l ε).comp contDiff_fst).prodMk
      ((contDiff_normalVector k ε').comp contDiff_snd)))).contDiffOn, ?_⟩
  rintro x ⟨-, h3⟩ hx
  rw [mem_ofPred_eq, e1] at hx
  exact ⟨⟨x.2.2, x.1.2, normalVector_ne_zero _ _ _, normalVector_ne_zero _ _ _, Ne.symm h3, hx⟩,
    by rw [PairPiece.pair, e1]; rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The change of charts is smooth. -/
private theorem contDiffOn_transition {φ φ' : OpenPartialHomeomorph M E₃}
    (h : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (h' : φ' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) :
    ContDiffOn ℝ ∞ (φ.symm.trans φ') (φ.symm.trans φ').source := by
  refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas h').comp
    ((contMDiffOn_symm_of_mem_maximalAtlas h).mono fun x hx => ?_) fun x hx => ?_)
  · rw [OpenPartialHomeomorph.trans_source] at hx
    exact hx.1
  · rw [OpenPartialHomeomorph.trans_source] at hx
    exact hx.2

/-- Where the first point tends to infinity, in a piece in which the second may. -/
theorem isSeen_first_of_double (hr : 0 < r) {k ε' l ε} {w : PairModel}
    (hw : w ∈ (PairPiece.double .first k ε' l ε : PairPiece M).domain he.chart)
    (hs : w.2.1 0 ≠ 0) (ht : w.1.1 0 = 0) :
    (first e r (e (polarVector k ε' w.2.1))).IsSeen he (.double .first k ε' l ε) w := by
  set x₀ := e (polarVector k ε' w.2.1)
  set φ := chartAt E₃ x₀
  set ψ := he.chart.symm.trans φ with hψ
  have hψs : ContDiffOn ℝ ∞ ψ ψ.source := contDiffOn_transition he.chart_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas _)
  have hb : Continuous fun z : E₃ × E₃ => polarVector k ε' z.2 :=
    (contDiff_polarVector k ε').continuous.comp continuous_snd
  have ha : Continuous fun z : E₃ × E₃ => (z.2 0 * z.1 0) • normalVector l ε z.1 :=
    (contDiff_apply_zero_snd.continuous.mul contDiff_apply_zero_fst.continuous).smul
      ((contDiff_normalVector l ε).continuous.comp continuous_fst)
  refine ⟨{z | polarVector k ε' z.2 ∈ ψ.source ∧ z.2 0 ≠ 0 ∧
    ‖(z.2 0 * z.1 0) • normalVector l ε z.1‖ < r}, (ψ.open_source.preimage hb).inter
      ((isOpen_ne_fun contDiff_apply_zero_snd.continuous continuous_const).inter
      (isOpen_lt ha.norm continuous_const)), ⟨⟨hw.1.2.2, mem_chart_source E₃ x₀⟩, hs, ?_⟩, fun z =>
      (z.2 0 * z.1 0, normalVector l ε z.1, ψ (polarVector k ε' z.2)), ?_, ?_⟩
  · show ‖(w.2.1 0 * w.1.1 0) • normalVector l ε w.1.1‖ < r
    simpa [ht] using hr
  · exact (contDiff_apply_zero_snd.mul contDiff_apply_zero_fst).contDiffOn.prodMk
      (((contDiff_normalVector l ε).comp contDiff_fst).contDiffOn.prodMk
        (hψs.comp ((contDiff_polarVector k ε').comp contDiff_snd).contDiffOn fun z hz => hz.1))
  · rintro x ⟨⟨-, h1, h2⟩, h3⟩ ⟨hx1, hx2, hx3⟩
    have e1 : φ.symm (ψ (polarVector k ε' x.2.1)) = e (polarVector k ε' x.2.1) := φ.left_inv hx1.2
    have e2 : x.2.1 0 • polarVector l ε x.1.1 = (x.2.1 0 * x.1.1 0) • normalVector l ε x.1.1 :=
      smul_smul _ _ _
    refine ⟨⟨mul_nonneg x.2.2 x.1.2, normalVector_ne_zero _ _ _, hx3,
      mem_extChartAt_target_iff.2 (ψ.map_source hx1).1, ?_, ?_⟩, Prod.ext ?_ ?_⟩
    · show φ.symm (ψ (polarVector k ε' x.2.1)) ≠ e 0
      rw [e1]
      exact fun h => hx2 (polarVector_eq_zero_iff.1 (he.2.1 h2 he.zero_mem_chart_target h))
    · show φ.symm (ψ (polarVector k ε' x.2.1)) ≠
        e ((x.2.1 0 * x.1.1 0) • normalVector l ε x.1.1)
      rw [e1, ← e2]
      exact fun h => h3 (smul_right_injective E₃ hx2 (he.2.1 h2 h1 h))
    · exact congrArg e e2.symm
    · exact e1

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a change of charts is injective. -/
private theorem fderiv_transition_ne_zero {φ φ' : OpenPartialHomeomorph M E₃}
    (h : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (h' : φ' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {v : E₃} (hv : v ∈ (φ.symm.trans φ').source) {u : E₃} (hu : u ≠ 0) :
    fderiv ℝ (φ.symm.trans φ') v u ≠ 0 := by
  intro h0
  set ψ := φ.symm.trans φ' with hψ
  have h1 : DifferentiableAt ℝ ψ v := ((contDiffOn_transition h h').contDiffAt
    (ψ.open_source.mem_nhds hv)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ ψ.symm (ψ v) := ((contDiffOn_transition h' h).contDiffAt
    (ψ.open_target.mem_nhds (ψ.map_source hv))).differentiableAt (by simp)
  have h3 : ψ.symm ∘ ψ =ᶠ[𝓝 v] id :=
    eventually_of_mem (ψ.open_source.mem_nhds hv) fun x hx => ψ.left_inv hx
  have h4 := fderiv_comp v h2 h1
  rw [h3.fderiv_eq, fderiv_id] at h4
  have h5 := DFunLike.congr_fun h4 u
  rw [ContinuousLinearMap.comp_apply, h0, map_zero] at h5
  exact hu h5

variable (τ) in
/-- At a finite point of the diagonal, in a piece in which the points may tend to infinity. -/
theorem isSeen_diagonal_of_double {k ε' l ε} {w : PairModel}
    (hw : w ∈ (PairPiece.double .diagonal k ε' l ε : PairPiece M).domain he.chart)
    (hs : w.2.1 0 ≠ 0) (ht : w.1.1 0 = 0) :
    (diagonal e τ (e (polarVector k ε' w.2.1))).IsSeen he (.double .diagonal k ε' l ε) w := by
  set v₀ := polarVector k ε' w.2.1 with hv₀
  set x₀ := e v₀
  set φ := chartAt E₃ x₀
  set ψ := he.chart.symm.trans φ with hψ
  have hψs : ContDiffOn ℝ ∞ ψ ψ.source := contDiffOn_transition he.chart_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas _)
  have hv₀s : v₀ ∈ ψ.source := ⟨hw.1.2.1, mem_chart_source E₃ x₀⟩
  obtain ⟨H, W, hH, hWo, haW, hHW, hH0⟩ := Hadamard.exists_twoPointQuotient (a := v₀)
    (g := fun q : E₃ × E₃ => ψ q.2)
    (eventually_of_mem ((ψ.open_source.preimage continuous_snd).mem_nhds hv₀s) fun x hx =>
      (hψs.contDiffAt (ψ.open_source.mem_nhds hx)).comp x contDiffAt_snd)
  have hb : ContDiff ℝ ∞ fun z : E₃ × E₃ => polarVector k ε' z.2 :=
    (contDiff_polarVector k ε').comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun z : E₃ × E₃ => z.2 0 • normalVector l ε z.1 :=
    contDiff_apply_zero_snd.smul ((contDiff_normalVector l ε).comp contDiff_fst)
  have hbu : ContDiff ℝ ∞ fun z : E₃ × E₃ => polarVector k ε' z.2 +
      z.1 0 • z.2 0 • normalVector l ε z.1 := hb.add (contDiff_apply_zero_fst.smul hu)
  have hT : ContDiff ℝ ∞ fun z : E₃ × E₃ =>
      H (polarVector k ε' z.2, z.1 0, z.2 0 • normalVector l ε z.1) :=
    hH.comp (hb.prodMk (contDiff_apply_zero_fst.prodMk hu))
  refine ⟨{z | (polarVector k ε' z.2 ∈ ψ.source ∧
    polarVector k ε' z.2 + z.1 0 • z.2 0 • normalVector l ε z.1 ∈ ψ.source) ∧ z.2 0 ≠ 0 ∧
    H (polarVector k ε' z.2, z.1 0, z.2 0 • normalVector l ε z.1) ≠ 0 ∧
    (polarVector k ε' z.2, polarVector k ε' z.2) ∈ W ∧
    (polarVector k ε' z.2, polarVector k ε' z.2 + z.1 0 • z.2 0 • normalVector l ε z.1) ∈ W},
    ((ψ.open_source.preimage hb.continuous).inter (ψ.open_source.preimage hbu.continuous)).inter
      ((isOpen_ne_fun contDiff_apply_zero_snd.continuous continuous_const).inter
      ((isOpen_ne_fun hT.continuous continuous_const).inter
      ((hWo.preimage (hb.continuous.prodMk hb.continuous)).inter
      (hWo.preimage (hb.continuous.prodMk hbu.continuous))))), ?_, fun z =>
      (ψ (polarVector k ε' z.2), z.1 0,
        H (polarVector k ε' z.2, z.1 0, z.2 0 • normalVector l ε z.1)), ?_, ?_⟩
  · have e1 : polarVector k ε' (pairModel w).2 +
        (pairModel w).1 0 • (pairModel w).2 0 • normalVector l ε (pairModel w).1 = v₀ := by
      show v₀ + w.1.1 0 • w.2.1 0 • normalVector l ε w.1.1 = v₀
      rw [ht, zero_smul, add_zero]
    refine ⟨⟨hv₀s, ?_⟩, hs, ?_, haW, ?_⟩
    · rw [e1]
      exact hv₀s
    · show H (v₀, w.1.1 0, w.2.1 0 • normalVector l ε w.1.1) ≠ 0
      rw [ht, hH0 _ _ haW]
      exact fderiv_transition_ne_zero he.chart_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas _) hv₀s (smul_ne_zero hs (normalVector_ne_zero _ _ _))
    · rw [e1]
      exact haW
  · exact (hψs.comp hb.contDiffOn fun z hz => hz.1.1).prodMk
      (contDiff_apply_zero_fst.contDiffOn.prodMk hT.contDiffOn)
  · rintro x ⟨⟨-, h1, h2⟩, h3⟩ ⟨⟨hx1, hx2⟩, hx3, hx4, hx5, hx6⟩
    have e1 : φ.symm (ψ (polarVector k ε' x.2.1)) = e (polarVector k ε' x.2.1) := φ.left_inv hx1.2
    have e2 := hHW _ _ _ hx5 hx6
    have e3 : x.1.1 0 • x.2.1 0 • normalVector l ε x.1.1 = x.2.1 0 • polarVector l ε x.1.1 :=
      smul_comm _ _ _
    have e4 : ψ (polarVector k ε' x.2.1) + x.1.1 0 •
        H (polarVector k ε' x.2.1, x.1.1 0, x.2.1 0 • normalVector l ε x.1.1) =
        ψ (polarVector k ε' x.2.1 + x.2.1 0 • polarVector l ε x.1.1) := by
      refine (congrArg (_ + ·) e2).trans ?_
      rw [← e3]
      exact add_sub_cancel _ _
    have hx2' : polarVector k ε' x.2.1 + x.2.1 0 • polarVector l ε x.1.1 ∈ ψ.source := by
      rw [← e3]
      exact hx2
    have e5 : φ.symm (ψ (polarVector k ε' x.2.1 + x.2.1 0 • polarVector l ε x.1.1)) =
      e (polarVector k ε' x.2.1 + x.2.1 0 • polarVector l ε x.1.1) := φ.left_inv hx2'.2
    refine ⟨⟨⟨mem_extChartAt_target_iff.2 (ψ.map_source hx1).1, mem_extChartAt_target_iff.2 ?_,
      x.1.2, hx4⟩, ?_, ?_⟩, Prod.ext e1 ?_⟩
    · show ψ (polarVector k ε' x.2.1) + x.1.1 0 •
        H (polarVector k ε' x.2.1, x.1.1 0, x.2.1 0 • normalVector l ε x.1.1) ∈ _
      rw [e4]
      exact (ψ.map_source hx2').1
    · show φ.symm (ψ (polarVector k ε' x.2.1)) ≠ e 0
      rw [e1]
      exact fun h => hx3 (polarVector_eq_zero_iff.1 (he.2.1 h1 he.zero_mem_chart_target h))
    · show φ.symm (ψ (polarVector k ε' x.2.1) + x.1.1 0 •
        H (polarVector k ε' x.2.1, x.1.1 0, x.2.1 0 • normalVector l ε x.1.1)) ≠ e 0
      rw [e4, e5]
      intro h
      have h5 : x.2.1 0 • normalVector k ε' x.2.1 + x.2.1 0 • polarVector l ε x.1.1 = 0 :=
        he.2.1 h2 he.zero_mem_chart_target h
      rw [← smul_add] at h5
      exact smul_ne_zero hx3 h3 h5
    · show φ.symm (ψ (polarVector k ε' x.2.1) + x.1.1 0 •
        H (polarVector k ε' x.2.1, x.1.1 0, x.2.1 0 • normalVector l ε x.1.1)) = _
      rw [e4, e5]
      rfl

variable (τ) in
/-- At a boundary point seen in a piece one of the standard polar coordinates is seen. -/
theorem exists_isSeen (hr : 0 < r) {i : PairPiece M} {w : PairModel} (hw : w ∈ i.domain he.chart)
    (hf : i.pair he.chart w ∉ finitePairs e) :
    ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (p : PairPolar M P),
      p.IsStandard e r τ ∧ p.IsSeen he i w := by
  have hs := (PairPiece.pair_mem_finitePairs_iff he.zero_mem_chart_target hw).not.1 hf
  have hswap : ∀ {x₀ : M} {l ε c} {x : PairModel},
      x ∈ (PairPiece.single .second x₀ l ε c).domain he.chart →
      x ∈ (PairPiece.single .first x₀ l ε c).domain he.chart := fun hx =>
    ⟨⟨hx.1.1, hx.1.2.2, hx.1.2.1⟩, hx.2.1.symm, hx.2.2⟩
  have hswap' : ∀ {k ε' l ε} {x : PairModel},
      x ∈ (PairPiece.double .second k ε' l ε : PairPiece M).domain he.chart →
      x ∈ (PairPiece.double .first k ε' l ε : PairPiece M).domain he.chart := fun hx =>
    ⟨⟨trivial, hx.1.2.2, hx.1.2.1⟩, hx.2⟩
  cases i with
  | apart => exact absurd trivial hs
  | single s x₀ l ε c =>
    have h0 : ‖polarVector l ε w.1.1‖ < r := by
      rwa [polarVector_eq_zero_iff.2 (not_ne_iff.1 hs), norm_zero]
    cases s with
    | diagonal => exact ⟨_, _, _, _, .diagonal x₀, isSeen_diagonal τ he x₀ l ε c w⟩
    | first => exact ⟨_, _, _, _, .first x₀, isSeen_first he x₀ c h0⟩
    | second => exact ⟨_, _, _, _, .second x₀, (isSeen_first he x₀ c h0).swap fun x hx =>
        ⟨hswap hx, rfl⟩⟩
  | double s k ε' l ε =>
    by_cases hw2 : w.2.1 0 = 0
    · have h1 : w.2.1 0 • polarVector l ε w.1.1 = 0 := by rw [hw2, zero_smul]
      have h2 : polarVector k ε' w.2.1 = 0 := polarVector_eq_zero_iff.2 hw2
      cases s with
      | diagonal =>
        refine ⟨_, _, _, _, .both, isSeen_both he ⟨?_, ?_⟩⟩
        · show ‖polarVector k ε' w.2.1‖ < r
          rwa [h2, norm_zero]
        · show ‖polarVector k ε' w.2.1 + w.2.1 0 • polarVector l ε w.1.1‖ < r
          rwa [h1, h2, add_zero, norm_zero]
      | first =>
        refine ⟨_, _, _, _, .faster, isSeen_faster he ⟨?_, ?_⟩⟩
        · show ‖w.2.1 0 • polarVector l ε w.1.1‖ < r
          rwa [h1, norm_zero]
        · show ‖polarVector k ε' w.2.1‖ < r
          rwa [h2, norm_zero]
      | second =>
        refine ⟨_, _, _, _, .slower, (isSeen_faster he ⟨?_, ?_⟩).swap fun x hx =>
          ⟨hswap' hx, rfl⟩⟩
        · show ‖w.2.1 0 • polarVector l ε w.1.1‖ < r
          rwa [h1, norm_zero]
        · show ‖polarVector k ε' w.2.1‖ < r
          rwa [h2, norm_zero]
    · have hw1 : w.1.1 0 = 0 := by
        by_contra h
        exact hs ⟨h, hw2⟩
      cases s with
      | diagonal => exact ⟨_, _, _, _, .diagonal _, isSeen_diagonal_of_double τ he hw hw2 hw1⟩
      | first => exact ⟨_, _, _, _, .first _, isSeen_first_of_double he hr hw hw2 hw1⟩
      | second => exact ⟨_, _, _, _, .second _,
          (isSeen_first_of_double he hr (hswap' hw) hw2 hw1).swap fun x hx => ⟨hswap' hx, rfl⟩⟩

/-- Near the point `c` of the compactified space the polar coordinates `p` of the points depend
smoothly on the point of the space. -/
def HasSection (p : PairPolar M P) [T2Space M] (c : PairSpace he) : Prop :=
  ∃ U : Set (E₃ × E₃), IsOpen U ∧ extChartAt pairModel c c ∈ U ∧ ∃ σ : E₃ × E₃ → P,
    ContDiffOn ℝ ∞ σ U ∧ ∀ z ∈ U, z ∈ (extChartAt pairModel c).target →
      σ z ∈ p.domain ∧ p.pair (σ z) = PairSpace.blowDown he ((extChartAt pairModel c).symm z)

end PairPolar

variable (τ) in
/-- **Polar coordinates near the boundary.** -/
theorem PairSpace.exists_hasSection [T2Space M] (he : IsEndParametrisation o e) (hr : 0 < r)
    {c : PairSpace he} (hc : blowDown he c ∉ finitePairs e) :
    ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (p : PairPolar M P),
      p.IsStandard e r τ ∧ p.HasSection he c := by
  obtain ⟨w, hw, hwc⟩ := GluingPieces.exists_extChartAt_symm_eq (mem_extChartAt_target c)
  rw [extChartAt_to_inv] at hwc
  obtain ⟨P, _, _, p, hp, U, hU, hwU, σ, hσ, h⟩ := PairPolar.exists_isSeen τ he hr w.2
    (i := (pairPieces he).pieceAt pairModel c) (by rw [hwc] at hc; exact hc)
  refine ⟨P, _, _, p, hp, U, hU, hw ▸ hwU, σ, hσ, fun z hz hzt => ?_⟩
  obtain ⟨x, rfl, hx⟩ := GluingPieces.exists_extChartAt_symm_eq hzt
  rw [hx]
  exact h x x.2 hz

end Manifold
