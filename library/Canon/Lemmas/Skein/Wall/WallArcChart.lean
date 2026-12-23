/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.WallDisc
import Canon.Lemmas.Skein.Wall.HeightShear
import Canon.Lemmas.Skein.Fibred.AmbientPush
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.IsotopyExtension.Ambient

/-!
# Two points of one component of a wall curve lie in one wall chart

Let `W` be a wall curve of an oriented surface (`Skein.IsWallCurve`).  A wall chart
(`Skein.KRel.IsWallChart`) is a chart of the surface onto the plane in which `W` is the line where
the first coordinate vanishes, so its domain meets `W` in an arc.  Here it is shown that any two
points of one connected component of `W` lie on such an arc.

The points of `W` which share a wall chart with a given point `x` form an open subset of `W`.
They also form a closed subset: a point `w` in their closure has a wall chart `e₁` of its own,
not containing `x`; a point `w'` of the wall near `w` shares a wall chart `e₂` with `x`; a
diffeomorphism `Φ` of the surface which is a small shear along the wall in the chart `e₁` and
the identity outside its domain preserves the wall, fixes `x` and slides `w'` to `w`; and
`e₂ ∘ Φ⁻¹` is the base chart of a wall chart containing `x` and `w`.

## Main statements

* `Skein.KRel.IsWallChart.exists_diffeomorph_slide`: the slides along the wall in a wall chart.
* `Skein.KRel.IsWallChart.exists_isWallChart_image`: the image of a wall chart under a
  diffeomorphism of the surface which preserves the wall and the interior.
* `Skein.IsWallCurve.exists_isWallChart_of_mem_connectedComponentIn`: two points of one connected
  component of a wall curve lie in the domain of one wall chart.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **Slides along the wall.**  In a wall chart, every point of the wall which is close enough
to the centre of the chart is carried to the centre by a diffeomorphism of the surface which
preserves the wall and the domain of the chart and is the identity outside this domain. -/
theorem IsWallChart.exists_diffeomorph_slide [T2Space S] (hψ : IsWallChart o W e ψ) :
    ∃ ε > 0, ∀ z ∈ e.source, z ∈ W → ‖e z‖ < ε →
      ∃ Φ : S ≃ₘ⟮I, I⟯ S, Φ z = e.symm 0 ∧ (∀ x, x ∉ e.source → Φ x = x) ∧
        (∀ x, x ∈ e.source → Φ x ∈ e.source) ∧ ∀ x, Φ x ∈ W ↔ x ∈ W := by
  -- a bump function of the plane and the shears along the second axis
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with hv
  set G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p => (p.1 * b p.2) • v with hG_def
  have hG : ContDiff ℝ ∞ G :=
    (contDiff_fst.mul (b.contDiff.comp contDiff_snd)).smul contDiff_const
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    isCompact_closedBall 0 2
  have hsupp : ∀ (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)),
      q ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 → G (a, q) = 0 := by
    intro a q hq
    have hb : b q = 0 := b.zero_of_le_dist (le_of_lt (by simpa [Metric.mem_closedBall] using hq))
    simp [hG_def, hb]
  have h0 : ∀ q, G ((0 : ℝ), q) = 0 := fun q => by simp [hG_def]
  obtain ⟨ε, hε, hlip⟩ := Fibred.exists_pos_forall_lipschitzWith hG hK hsupp h0
    (c := (1 / 2 : ℝ≥0)) (by norm_num)
  refine ⟨min ε 1, lt_min hε one_pos, fun z hz hzW hnorm => ?_⟩
  set d : ℝ := e z 1 with hd
  have hz0 : e z 0 = 0 := (hψ.mem_wall_iff z hz).1 hzW
  have hdε : ‖-d‖ < ε := by
    rw [norm_neg]
    exact lt_of_le_of_lt (PiLp.norm_apply_le (e z) 1) (lt_of_lt_of_le hnorm (min_le_left _ _))
  have hbz : b (e z) = 1 := by
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff]
    exact (lt_of_lt_of_le hnorm (min_le_right _ _)).le
  -- the shear
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q => G (-d, q) with hg_def
  have hg : ContDiff ℝ ∞ g := hG.comp (contDiff_const.prodMk contDiff_id)
  have hg' : ∀ q, ‖fderiv ℝ g q‖₊ ≤ (1 / 2 : ℝ≥0) := fun q =>
    norm_fderiv_le_of_lipschitz ℝ (hlip (-d) hdε)
  obtain ⟨K, hKs, hKl, hKr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add
    (n := ∞) (by simp) hg (c := (1 / 2 : ℝ≥0)) (by norm_num) hg'
  have hg0 : ∀ q, (g q) 0 = 0 := fun q => by simp [hg_def, hG_def, hv]
  have hK0 : ∀ q, (K q) 0 = q 0 := by
    intro q
    have h1 : K q + g (K q) = q := hKr q
    have h2 : (K q + g (K q)) 0 = q 0 := by rw [h1]
    simpa [hg0] using h2
  -- implanted in the surface
  have hrange : range e.symm = e.source := by
    rw [← image_univ, ← hψ.isFibreChart.target_eq]
    exact e.symm_image_target_eq_source
  have hr : IsOpen (range e.symm) := hrange ▸ e.open_source
  have hgs : ∀ x ∈ range e.symm, ContMDiffAt I (𝓡 2) ∞ e x := fun x hx =>
    hψ.contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (hrange ▸ hx))
  obtain ⟨φ, -, hφ⟩ := Manifold.exists_diffeomorph_implant (I := I) (V := ℝ)
    hψ.contMDiff_symm hr hψ.apply_symm hgs hK
    (h := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 + g p.2)
    (contDiff_snd.add (hg.comp contDiff_snd))
    (fun _ q hq => by
      show q + g q = q
      rw [hg_def]
      simp [hsupp (-d) q hq])
    (fun _ => ⟨K, hKs, hKl, hKr⟩)
  have hmem : ∀ x ∈ e.source, φ 0 x = e.symm (e x + g (e x)) := fun x hx => by
    rw [hφ]
    exact Manifold.implant_of_mem _ (hrange ▸ hx)
  have hnot : ∀ x, x ∉ e.source → φ 0 x = x := fun x hx => by
    rw [hφ]
    exact Manifold.implant_of_notMem _ (hrange ▸ hx)
  refine ⟨φ 0, ?_, hnot, fun x hx => ?_, fun x => ?_⟩
  · rw [hmem z hz]
    congr 1
    ext i
    fin_cases i
    · simp [hg0, hz0]
    · simp [hg_def, hG_def, hv, hbz, hd]
  · rw [hmem x hx]
    exact hψ.symm_mem_source _
  · by_cases hx : x ∈ e.source
    · rw [hmem x hx, hψ.symm_mem_wall_iff, hψ.mem_wall_iff x hx]
      simp [hg0]
    · rw [hnot x hx]

/-- **The image of a wall chart under a diffeomorphism preserving the wall.**  Let `Φ` be a
diffeomorphism of the surface which preserves the wall and maps the domain of the wall chart
`e` into the interior of the surface.  Then the image of the domain of `e` is the domain of a
wall chart. -/
theorem IsWallChart.exists_isWallChart_image [T2Space S] (hE : Module.finrank ℝ E = 2)
    (hψ : IsWallChart o W e ψ) (Φ : S ≃ₘ⟮I, I⟯ S) (hΦW : ∀ x, Φ x ∈ W ↔ x ∈ W)
    (hΦi : ∀ x ∈ e.source, I.IsInteriorPoint (Φ x)) :
    ∃ e' ψ', IsWallChart o W e' ψ' ∧ e'.source = Φ '' e.source := by
  set e₀ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) :=
    Φ.symm.toHomeomorph.transOpenPartialHomeomorph e with he₀
  have hsrc : e₀.source = Φ '' e.source := by
    ext x
    constructor
    · intro hx
      exact ⟨Φ.symm x, hx, Φ.apply_symm_apply x⟩
    · rintro ⟨x', hx', rfl⟩
      show Φ.symm (Φ x') ∈ e.source
      rwa [Φ.symm_apply_apply]
  have het : e₀.target = univ := hψ.isFibreChart.target_eq
  have hes : ContMDiffOn I (𝓡 2) ∞ e₀ e₀.source :=
    hψ.contMDiffOn_chart.comp Φ.symm.contMDiff.contMDiffOn fun x hx => hx
  have hesymm : ContMDiff (𝓡 2) I ∞ e₀.symm := Φ.contMDiff.comp hψ.contMDiff_symm
  have heint : ∀ x ∈ e₀.source, I.IsInteriorPoint x := by
    intro x hx
    rw [hsrc] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    exact hΦi x' hx'
  have hwall : ∀ x ∈ e₀.source, (x ∈ W ↔ e₀ x 0 = 0) := by
    intro x hx
    have h1 : Φ.symm x ∈ W ↔ x ∈ W := by
      rw [← hΦW (Φ.symm x), Φ.apply_symm_apply]
    rw [← h1]
    exact hψ.mem_wall_iff (Φ.symm x) hx
  rcases Fibred.isFibreChart_fst_or_isFibreChart_mirror hE o het hes hesymm heint with h | h
  · exact ⟨e₀, _, ⟨h, fun q => rfl, hwall⟩, hsrc⟩
  · refine ⟨_, _, ⟨h, fun q => ?_, fun x hx => ?_⟩, hsrc⟩
    · show (crossingMirror q) 2 = q 2
      rw [crossingMirror_apply]
      simp
    · have h1 : (e₀.transHomeomorph Fibred.planeMirror) x 0 = -e₀ x 0 := by
        show (Fibred.planeMirror (e₀ x)) 0 = -e₀ x 0
        simp [Fibred.planeMirror]
      rw [h1, neg_eq_zero]
      exact hwall x hx

end Skein.KRel

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

open KRel in
/-- **Two points of one component of the wall in one wall chart.**  Two points of one connected
component of a wall curve lie in the domain of one wall chart: the domain of a wall chart meets
the wall in an arc, and every two points of a component are joined by such an arc. -/
theorem IsWallCurve.exists_isWallChart_of_mem_connectedComponentIn [T2Space S]
    {W : Set S} (hW : IsWallCurve I W) (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {x y : S} (hx : x ∈ W) (hy : y ∈ connectedComponentIn W x) :
    ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source ∧ y ∈ e.source := by
  -- the points of the wall which share a wall chart with `x`
  set A : Set W := {w | ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source ∧ (w : S) ∈ e.source} with hA
  have hxA : (⟨x, hx⟩ : W) ∈ A := by
    obtain ⟨e, ψ, hψ, hxe⟩ := hW.exists_isWallChart hE o x hx
    exact ⟨e, ψ, hψ, hxe, hxe⟩
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨e, ψ, hψ, hxe, hwe⟩
    have h1 : (Subtype.val : W → S) ⁻¹' e.source ∈ 𝓝 w :=
      (e.open_source.preimage continuous_subtype_val).mem_nhds hwe
    exact Filter.mem_of_superset h1 fun w' hw' => ⟨e, ψ, hψ, hxe, hw'⟩
  have hclosed : IsClosed A := by
    refine isClosed_of_closure_subset fun w hw => ?_
    by_cases hwx : (w : S) = x
    · obtain ⟨e, ψ, hψ, hxe, -⟩ := hxA
      exact ⟨e, ψ, hψ, hxe, hwx ▸ hxe⟩
    -- a wall chart at `w` whose domain does not contain `x`
    obtain ⟨e₁, ψ₁, hψ₁, hwe₁, he₁w, he₁U⟩ := KRel.exists_isWallChart hE o hW w.2
      (isOpen_compl_singleton.mem_nhds hwx : ({x}ᶜ : Set S) ∈ 𝓝 (w : S))
    have hxe₁ : x ∉ e₁.source := fun h => he₁U h rfl
    obtain ⟨ε, hε, hslide⟩ := hψ₁.exists_diffeomorph_slide
    -- a point of the wall near `w` which shares a wall chart with `x`
    have hopen₁ : IsOpen (e₁.symm '' Metric.ball 0 ε) :=
      e₁.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by
        rw [OpenPartialHomeomorph.symm_source, hψ₁.isFibreChart.target_eq]
        exact subset_univ _)
    have hw₁ : (w : S) ∈ e₁.symm '' Metric.ball 0 ε :=
      ⟨0, Metric.mem_ball_self hε, by rw [← he₁w, e₁.left_inv hwe₁]⟩
    have hN : (Subtype.val : W → S) ⁻¹' (e₁.symm '' Metric.ball 0 ε) ∈ 𝓝 w :=
      (hopen₁.preimage continuous_subtype_val).mem_nhds hw₁
    obtain ⟨w', ⟨q, hq, hqw'⟩, e₂, ψ₂, hψ₂, hxe₂, hw'e₂⟩ := mem_closure_iff_nhds.1 hw _ hN
    have hw'e₁ : (w' : S) ∈ e₁.source := hqw' ▸ hψ₁.symm_mem_source q
    have hnorm : ‖e₁ (w' : S)‖ < ε := by
      rw [← hqw', hψ₁.apply_symm]
      exact mem_ball_zero_iff.1 hq
    -- the slide of this point to `w`
    obtain ⟨Φ, hΦw, hΦid, hΦsrc, hΦW⟩ := hslide (w' : S) hw'e₁ w'.2 hnorm
    have hΦw' : Φ (w' : S) = w := by rw [hΦw, ← he₁w, e₁.left_inv hwe₁]
    obtain ⟨e, ψ, hψ, hsrc⟩ := hψ₂.exists_isWallChart_image hE Φ hΦW fun z hz => by
      by_cases hz₁ : z ∈ e₁.source
      · exact hψ₁.isInteriorPoint (hΦsrc z hz₁)
      · rw [hΦid z hz₁]
        exact hψ₂.isInteriorPoint hz
    refine ⟨e, ψ, hψ, ?_, ?_⟩
    · rw [hsrc]
      exact ⟨x, hxe₂, hΦid x hxe₁⟩
    · rw [hsrc]
      exact ⟨w', hw'e₂, hΦw'⟩
  have hsub : connectedComponent (⟨x, hx⟩ : W) ⊆ A :=
    IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ hxA
  rw [connectedComponentIn_eq_image hx] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨e, ψ, hψ, hxe, hwe⟩ := hsub hw
  exact ⟨e, ψ, hψ, hxe, hwe⟩

end Skein
