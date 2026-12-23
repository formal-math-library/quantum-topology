/-
The pairs of distinct finite points in the compactified space of pairs.
-/
import Canon.Lemmas.Manifold.CornerGluing.Maps
import Canon.Lemmas.Manifold.PairSpace.Coordinates

/-!
# The pairs of distinct finite points in the compactified space of pairs

The points of the compactified space over the pairs of distinct points other than infinity form a
dense open part, and the blow-down map is injective there and has smooth local inverses.

## Main results

* `Manifold.PairPiece.glued_of_pair_eq`: two pieces are glued at the pairs of distinct finite
  points.
* `Manifold.PairSpace.dense_blowDown_preimage`: the dense part.
* `Manifold.PairSpace.injOn_blowDown`, `Manifold.PairSpace.exists_blowDown_inverse`: the blow-down
  map over it.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

universe u

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

namespace PairFace

/-- The inverse of `PairFace.place`. -/
def unplace : PairFace → E₃ × E₃ → E₃ × E₃
  | diagonal, (a, b) => (b - a, a)
  | first, (a, b) => (a, b)
  | second, (a, b) => (b, a)

@[simp] theorem place_unplace (s : PairFace) (v : E₃ × E₃) : s.place (s.unplace v) = v := by
  cases s <;> simp [place, unplace]

@[simp] theorem unplace_place (s : PairFace) (v : E₃ × E₃) : s.unplace (s.place v) = v := by
  cases s <;> simp [place, unplace]

theorem contDiff_unplace (s : PairFace) : ContDiff ℝ ∞ s.unplace := by
  cases s with
  | diagonal => exact (contDiff_snd.sub contDiff_fst).prodMk contDiff_fst
  | first => exact contDiff_fst.prodMk contDiff_snd
  | second => exact contDiff_snd.prodMk contDiff_fst

end PairFace

namespace PairPiece

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {ψ : OpenPartialHomeomorph M E₃}

/-- The two points in the charts of a piece. -/
def chartPair (ψ : OpenPartialHomeomorph M E₃) (i : PairPiece M) (y : M × M) : E₃ × E₃ :=
  ((i.charts ψ).1 y.1, (i.charts ψ).2 y.2)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem chartPair_pair {i : PairPiece M} {x : PairModel} (hx : x ∈ i.domain ψ) :
    i.chartPair ψ (i.pair ψ x) = i.coords (pairModel x) :=
  Prod.ext ((i.charts ψ).1.right_inv hx.1.2.1) ((i.charts ψ).2.right_inv hx.1.2.2)

/-- A smooth inverse of the coordinates of two points gives one of the map of a piece to the pairs
of points. -/
theorem exists_inverse_of (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {i : PairPiece M}
    {x : PairModel} (hx : x ∈ i.domain ψ) {S : E₃ × E₃ → E₃ × E₃}
    (hS : ∀ᶠ v in 𝓝 (i.coords (pairModel x)),
      ContDiffAt ℝ ∞ S v ∧ S v ∈ range pairModel ∧ i.coords (S v) = v)
    (hSx : S (i.coords (pairModel x)) = pairModel x) :
    ∃ σ : M × M → PairModel, ∀ᶠ y in 𝓝 (i.pair ψ x),
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) pairModel ∞ σ y ∧ σ y ∈ i.domain ψ ∧ i.pair ψ (σ y) = y := by
  obtain ⟨h1, h2⟩ := charts_mem_maximalAtlas hψ i
  set N : Set (M × M) := (i.charts ψ).1.source ×ˢ (i.charts ψ).2.source
  have hN : N ∈ 𝓝 (i.pair ψ x) :=
    ((i.charts ψ).1.open_source.prod (i.charts ψ).2.open_source).mem_nhds
      ⟨(i.charts ψ).1.map_target hx.1.2.1, (i.charts ψ).2.map_target hx.1.2.2⟩
  have hΦ : ∀ y ∈ N, ContMDiffAt ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃ × E₃) ∞ (i.chartPair ψ) y :=
    fun y hy => by
      have e1 := ((contMDiffOn_of_mem_maximalAtlas h1).contMDiffAt
        ((i.charts ψ).1.open_source.mem_nhds hy.1)).comp y
          (contMDiffAt_fst (I := 𝓡 3) (J := 𝓡 3))
      have e2 := ((contMDiffOn_of_mem_maximalAtlas h2).contMDiffAt
        ((i.charts ψ).2.open_source.mem_nhds hy.2)).comp y
          (contMDiffAt_snd (I := 𝓡 3) (J := 𝓡 3))
      exact e1.prodMk_space e2
  have hΦx := chartPair_pair hx
  set σ : M × M → PairModel := fun y => pairModel.symm (S (i.chartPair ψ y)) with hσ
  have hev : ∀ᶠ y in 𝓝 (i.pair ψ x), (ContDiffAt ℝ ∞ S (i.chartPair ψ y) ∧
      S (i.chartPair ψ y) ∈ range pairModel ∧
        i.coords (S (i.chartPair ψ y)) = i.chartPair ψ y) ∧ y ∈ N := by
    refine Eventually.and ?_ hN
    have := (hΦ _ (mem_of_mem_nhds hN)).continuousAt
    exact this.eventually (hΦx.symm ▸ hS)
  have hsm : ∀ᶠ y in 𝓝 (i.pair ψ x), ContMDiffAt ((𝓡 3).prod (𝓡 3)) pairModel ∞ σ y := by
    filter_upwards [hev.eventually_nhds] with y hy
    obtain ⟨⟨h1, h2, -⟩, h3⟩ := hy.self_of_nhds
    exact ((pairModel.contMDiffOn_symm _ h2).comp (t := range pairModel) y
      (h1.contMDiffAt.comp y (hΦ y h3)).contMDiffWithinAt (mapsTo_preimage _ _)).contMDiffAt
        (hy.mono fun _ h => h.1.2.1)
  have hσx : σ (i.pair ψ x) = x := by
    show pairModel.symm (S (i.chartPair ψ (i.pair ψ x))) = x
    rw [hΦx, hSx, pairModel.left_inv]
  have hdom : ∀ᶠ y in 𝓝 (i.pair ψ x), σ y ∈ i.domain ψ :=
    hsm.self_of_nhds.continuousAt.eventually (i.isOpen_domain.mem_nhds (by rw [hσx]; exact hx))
  refine ⟨σ, ?_⟩
  filter_upwards [hev, hsm, hdom] with y hy h1 h2
  refine ⟨h1, h2, ?_⟩
  have h3 : i.coords (pairModel (σ y)) = i.chartPair ψ y := by
    rw [show pairModel (σ y) = S (i.chartPair ψ y) from pairModel.right_inv hy.1.2.1, hy.1.2.2]
  refine Prod.ext ?_ ?_
  · show (i.charts ψ).1.symm (i.coords (pairModel (σ y))).1 = y.1
    rw [h3]
    exact (i.charts ψ).1.left_inv hy.2.1
  · show (i.charts ψ).2.symm (i.coords (pairModel (σ y))).2 = y.2
    rw [h3]
    exact (i.charts ψ).2.left_inv hy.2.2

omit [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A piece sees distinct points or a face. -/
theorem exists_isAt (i : PairPiece M) : (∃ x₀ y₀ c, i = apart x₀ y₀ c) ∨ ∃ s, i.IsAt s := by
  cases i with
  | apart x₀ y₀ c => exact Or.inl ⟨x₀, y₀, c, rfl⟩
  | single s => exact Or.inr ⟨s, rfl⟩
  | double s => exact Or.inr ⟨s, rfl⟩

/-- **Near a pair of distinct finite points** their coordinates in a piece depend smoothly on
them. -/
theorem exists_inverse (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hψ0 : (0 : E₃) ∈ ψ.target)
    (i : PairPiece M) {x : PairModel} (hx : x ∈ i.core ψ) :
    ∃ σ : M × M → PairModel, ∀ᶠ y in 𝓝 (i.pair ψ x),
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) pairModel ∞ σ y ∧ σ y ∈ i.domain ψ ∧ i.pair ψ (σ y) = y := by
  have hsep := (pair_mem_finitePairs_iff hψ0 hx.1).1 hx.2
  obtain ⟨x₀, y₀, c, rfl⟩ | ⟨s, hs⟩ := i.exists_isAt
  · refine exists_inverse_of hψ hx.1 (S := fun v => (v.1 + shift c, v.2 + shift c)) ?_ ?_
    · have h1 : ∀ᶠ v : E₃ × E₃ in 𝓝 ((apart x₀ y₀ c).coords (pairModel x)),
          0 < (v.1 + shift c) 0 ∧ 0 < (v.2 + shift c) 0 := by
        have c1 : Continuous fun v : E₃ × E₃ => (v.1 + shift c) 0 := by fun_prop
        have c2 : Continuous fun v : E₃ × E₃ => (v.2 + shift c) 0 := by fun_prop
        refine ((isOpen_lt continuous_const c1).inter
          (isOpen_lt continuous_const c2)).mem_nhds ⟨?_, ?_⟩
        · show 0 < ((pairModel x).1 - shift c + shift c) 0
          rw [sub_add_cancel]
          exact hx.1.1.1.1
        · show 0 < ((pairModel x).2 - shift c + shift c) 0
          rw [sub_add_cancel]
          exact hx.1.1.1.2
      filter_upwards [h1] with v hv
      refine ⟨(contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const)
        |>.contDiffAt, ⟨(⟨_, hv.1.le⟩, ⟨_, hv.2.le⟩), rfl⟩, ?_⟩
      exact Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)
    · exact Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
  · have ht : 0 < (i.toPolar (pairModel x)).1 := by
      cases i with
      | apart => exact hs.elim
      | single => exact lt_of_le_of_ne x.1.2 (Ne.symm hsep)
      | double =>
        exact mul_pos (lt_of_le_of_ne x.2.2 (Ne.symm hsep.2))
          (lt_of_le_of_ne x.1.2 (Ne.symm hsep.1))
    have hfin : i.IsPartlyFinite (pairModel x) := by
      cases i with
      | apart => trivial
      | single => trivial
      | double => exact lt_of_le_of_ne x.2.2 (Ne.symm hsep.2)
    obtain ⟨h1, h2⟩ := ofPolar_toPolar hs ht (one_mul _) hfin
    have e1 : s.unplace (i.coords (pairModel x)) =
        ((i.toPolar (pairModel x)).1 • (i.toPolar (pairModel x)).2.1,
          (i.toPolar (pairModel x)).2.2) := by
      rw [coords_eq_place hs, PairFace.unplace_place]
    have hc : ContDiff ℝ ∞ fun v : E₃ × E₃ => ((1, 1, s.unplace v) : ℝ × ℝ × E₃ × E₃) :=
      contDiff_const.prodMk (contDiff_const.prodMk s.contDiff_unplace)
    refine exists_inverse_of hψ hx.1 (S := fun v => i.ofPolar (1, 1, s.unplace v)) ?_ ?_
    · have h3 : ∀ᶠ v : E₃ × E₃ in 𝓝 (i.coords (pairModel x)),
          (1, 1, s.unplace v) ∈ i.polarSet ∧ i.IsPositivePolar (1, 1, s.unplace v) := by
        refine hc.continuous.continuousAt.eventually
          ((i.isOpen_polarSet.inter i.isOpen_isPositivePolar).mem_nhds ?_)
        show (1, 1, s.unplace (i.coords (pairModel x))) ∈ _
        rw [e1]
        exact ⟨h1, isPositivePolar_toPolar hx.1.1.1 _ _ _⟩
      filter_upwards [h3] with v hv
      obtain ⟨y, hy, -⟩ := exists_pairModel_eq_ofPolar hv.1 zero_le_one zero_le_one hv.2
      refine ⟨ContDiffAt.comp (g := i.ofPolar) (f := fun v => (1, 1, s.unplace v)) v
        ((contDiffOn_ofPolar i).contDiffAt (i.isOpen_polarSet.mem_nhds hv.1)) hc.contDiffAt,
        ⟨y, hy⟩, ?_⟩
      rw [coords_ofPolar hs hv.1, one_smul]
      exact s.place_unplace v
    · show i.ofPolar (1, 1, s.unplace (i.coords (pairModel x))) = _
      rw [e1]
      exact h2

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Distinct finite points lie in a piece. -/
theorem exists_pair_eq {z : M × M} (hz : z ∈ finitePairs ψ.symm) :
    ∃ (i : PairPiece M), ∃ x ∈ i.core ψ, i.pair ψ x = z := by
  set φ₁ := chartAt E₃ z.1
  set φ₂ := chartAt E₃ z.2
  set c : ℝ := 1 + ‖φ₁ z.1‖ + ‖φ₂ z.2‖ with hc
  have hpos : ∀ {v : E₃}, ‖v‖ ≤ ‖φ₁ z.1‖ + ‖φ₂ z.2‖ → 0 < (v + shift c) 0 := fun {v} hv => by
    have h1 := (PiLp.norm_apply_le v 0).trans hv
    rw [Real.norm_eq_abs, abs_le] at h1
    have h2 : (v + shift c) 0 = v 0 + c := by simp [shift]
    rw [h2]
    linarith [h1.1]
  have h1 := hpos (v := φ₁ z.1) (by linarith [norm_nonneg (φ₂ z.2)])
  have h2 := hpos (v := φ₂ z.2) (by linarith [norm_nonneg (φ₁ z.1)])
  set x : PairModel := (⟨_, h1.le⟩, ⟨_, h2.le⟩) with hx
  have hxc : (apart z.1 z.2 c : PairPiece M).coords (pairModel x) = (φ₁ z.1, φ₂ z.2) :=
    Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)
  have hpair : (apart z.1 z.2 c : PairPiece M).pair ψ x = z := by
    refine Prod.ext ?_ ?_
    · show φ₁.symm ((apart z.1 z.2 c : PairPiece M).coords (pairModel x)).1 = _
      rw [hxc]
      exact φ₁.left_inv (mem_chart_source _ _)
    · show φ₂.symm ((apart z.1 z.2 c : PairPiece M).coords (pairModel x)).2 = _
      rw [hxc]
      exact φ₂.left_inv (mem_chart_source _ _)
  refine ⟨apart z.1 z.2 c, x, ⟨⟨⟨⟨h1, h2⟩, ?_, ?_⟩, ?_⟩, ?_⟩, hpair⟩
  · rw [hxc]
    exact φ₁.map_source (mem_chart_source _ _)
  · rw [hxc]
    exact φ₂.map_source (mem_chart_source _ _)
  · show (apart z.1 z.2 c : PairPiece M).pair ψ x ∈ _
    rwa [hpair]
  · rwa [hpair]

end PairPiece

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} (he : IsEndParametrisation o e)

/-- **Two pieces are glued at the pairs of distinct finite points.** -/
theorem PairPiece.glued_of_pair_eq {i j : PairPiece M} {z : PairModel} (hz : z ∈ i.core he.chart)
    {w : PairModel} (hw : w ∈ j.domain he.chart) (h : i.pair he.chart z = j.pair he.chart w) :
    (pairPieces he).Glued pairModel ⟨i, z, hz.1⟩ ⟨j, w, hw⟩ :=
  GluingPieces.glued_of_param_eq (P := pairPieces he) (D := finitePairs e)
    (z := ⟨z, hz.1⟩) (w := ⟨w, hw⟩) (contMDiffOn_pair he.chart_mem_maximalAtlas)
    (fun _ _ hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
    (fun i _ _ hx => i.exists_inverse he.chart_mem_maximalAtlas he.zero_mem_chart_target hx) hz h

namespace PairSpace

/-- The points over the pairs of distinct finite points are dense. -/
theorem dense_blowDown_preimage : Dense (blowDown he ⁻¹' finitePairs e) :=
  GluingPieces.dense_desc_preimage _ fun _ _ _ h => h.2

/-- Over a pair of distinct finite points there is one point. -/
theorem injOn_blowDown : InjOn (blowDown he) (blowDown he ⁻¹' finitePairs e) := by
  intro x hx y _ hxy
  obtain ⟨i, z, rfl⟩ := GluingPieces.exists_incl_eq x
  obtain ⟨j, w, rfl⟩ := GluingPieces.exists_incl_eq y
  exact GluingPieces.incl_eq_incl_iff.2 (PairPiece.glued_of_pair_eq he ⟨z.2, hx⟩ w.2 hxy)

/-- The blow-down map has smooth local inverses over the pairs of distinct finite points. -/
theorem exists_blowDown_inverse {z : M × M} (hz : z ∈ finitePairs e) :
    ∃ ℓ : M × M → PairSpace he, ∀ᶠ y in 𝓝 z,
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) pairModel ∞ ℓ y ∧ blowDown he (ℓ y) = y := by
  obtain ⟨i, x, hx, rfl⟩ := PairPiece.exists_pair_eq (ψ := he.chart) hz
  obtain ⟨σ, hσ⟩ := i.exists_inverse he.chart_mem_maximalAtlas he.zero_mem_chart_target hx
  exact GluingPieces.exists_desc_inverse _ (i := i) hσ

end PairSpace

end Manifold
