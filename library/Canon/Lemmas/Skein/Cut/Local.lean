/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.WallCut
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Surface.HalfPlanesGluing
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.HalfSpaceInverse
import Canon.Lemmas.Skein.Projections

/-!
# The local structure of a cut at the wall

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`) and let
`ψ : ℝ² → S` be a chart of `S` in which the wall is the line `x₀ = 0`
(`Skein.IsOrientedWallDisc`).  Off the wall `j` is injective, so the two open half-planes lift
to `S₁` in one way.  Here it is shown that each lift extends continuously to the closed
half-plane and that the two extensions take different values at every point of the line: the
cut surface has two sheets along the wall, one on each side.  The two extensions, the second
one after the half turn `x ↦ -x` of the plane, are charts of `S₁` at its boundary.

The argument is topological.  A point of `S₁` over the wall has a neighbourhood whose points off
the boundary lie on one side of the wall, because these points form a connected set that does not
meet the wall.  A cut map is proper, so the lift of a half-plane accumulates somewhere over each
point of the line; it can do so only at a point of its own side, and two points over one point
of the wall cannot lie on the same side, since then the other side would accumulate at a point
of the wrong side.  Smoothness of the lifts follows from their continuity
(`Skein.contMDiffOn_of_comp`).

## Main results

* `Skein.IsCutMap.isProperMap`: a cut map is proper.
* `Skein.IsOrientedWallDisc.comp_neg`: the half turn of a wall chart is a wall chart.
* `Skein.IsCutMap.exists_tendsto_of_wall`: at a point of the line the lifts of the two open
  half-planes converge, to two different points.
* `Skein.IsCutMap.exists_halfDisc_lifts`, `Skein.IsWallCut.exists_halfDisc_lifts`: the two
  halves of a wall chart lift to half-disc charts of the cut surface, which are disjoint over the
  standard square and cover everything that lies over the chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Skein

/-! ### Wall charts -/

section WallDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {ψ : EuclideanSpace ℝ (Fin 2) → S}

/-- The half turn of a wall chart is a wall chart. -/
theorem IsOrientedWallDisc.comp_neg (hψ : IsOrientedWallDisc o W ψ) :
    IsOrientedWallDisc o W fun x => ψ (-x) := by
  obtain ⟨hψs, hψo, hψi, hψw⟩ := hψ
  have hneg : ContMDiff (𝓡 2) (𝓡 2) ∞ fun x : EuclideanSpace ℝ (Fin 2) => -x :=
    (contDiff_neg (n := ∞)).contMDiff
  refine ⟨hψs.comp hneg, fun x => ?_, fun x hx y hy hxy => ?_, fun x => ?_⟩
  · exact (hψo (-x)).comp (Surface.HalfPlanes.preserves_neg _ x)
      (hψs.mdifferentiableAt (by simp)) (hneg.mdifferentiableAt (by simp))
  · have hx' : -x ∈ wallDisc := fun k => by simpa using hx k
    have hy' : -y ∈ wallDisc := fun k => by simpa using hy k
    exact neg_injective (hψi hx' hy' hxy)
  · rw [hψw]
    simp

/-- A wall chart takes its values in the interior of the surface. -/
theorem IsOrientedWallDisc.isInteriorPoint (hψ : IsOrientedWallDisc o W ψ)
    (x : EuclideanSpace ℝ (Fin 2)) : I.IsInteriorPoint (ψ x) :=
  (hψ.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (surjective_mfderiv_of_preservesAt (hψ.2.1 x)) BoundarylessManifold.isInteriorPoint

/-- A wall chart has a continuous inverse near each point: an open neighbourhood `D` of the point
whose image is open, and a map `ρ`, continuous on this image, with `ρ (ψ b) = b` on `D`. -/
theorem IsOrientedWallDisc.exists_local_inverse [CompleteSpace E]
    (hψ : IsOrientedWallDisc o W ψ) (b : EuclideanSpace ℝ (Fin 2)) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 2))) (ρ : S → EuclideanSpace ℝ (Fin 2)), IsOpen D ∧
      b ∈ D ∧ IsOpen (ψ '' D) ∧ ContinuousOn ρ (ψ '' D) ∧ ∀ b' ∈ D, ρ (ψ b') = b' := by
  have hbij : Function.Bijective (mfderiv (𝓡 2) I ψ b) :=
    ⟨injective_mfderiv_of_preservesAt (hψ.2.1 b), surjective_mfderiv_of_preservesAt (hψ.2.1 b)⟩
  obtain ⟨Φ, hbΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (BoundarylessManifold.isInteriorPoint (x := b)) (Eventually.of_forall fun y => hψ.1 y) hbij
  have himg : ψ '' Φ.source = Φ.target := by
    rw [← Φ.toPartialEquiv.image_source_eq_target]
    exact image_congr fun x hx => hΦ hx
  refine ⟨Φ.source, Φ.symm, Φ.open_source, hbΦ, himg ▸ Φ.open_target,
    himg ▸ Φ.contMDiffOn_invFun.continuousOn, fun b' hb' => ?_⟩
  rw [hΦ hb']
  exact Φ.toPartialEquiv.left_inv hb'

end WallDisc

/-! ### Cut maps -/

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₁ → S} {W : Set S}
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ : EuclideanSpace ℝ (Fin 2) → S}

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A cut map is proper: it is closed and its fibres are finite. -/
theorem IsCutMap.isProperMap (hj : IsCutMap j W) : IsProperMap j :=
  isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hj.continuous, hj.isClosedMap, fun y => (hj.finite_preimage y).isCompact⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **A point of the cut surface sees one side of the wall.**  Let `κ` be a continuous function
on an open set `N` of `S` that vanishes only on the wall.  Every point of the cut surface over
`N` has an open neighbourhood over `N` on whose points off the boundary `κ ∘ j` has one sign. -/
theorem IsCutMap.exists_isOpen_sign (hj : IsCutMap j W) {N : Set S} (hN : IsOpen N) {κ : S → ℝ}
    (hκ : ContinuousOn κ N) (hκ0 : ∀ z ∈ N, κ z = 0 → z ∈ W) {y : S₁} (hy : j y ∈ N) :
    ∃ B : Set S₁, IsOpen B ∧ y ∈ B ∧ B ⊆ j ⁻¹' N ∧
      ((∀ y' ∈ B, y' ∉ (𝓡∂ 2).boundary S₁ → 0 < κ (j y')) ∨
        ∀ y' ∈ B, y' ∉ (𝓡∂ 2).boundary S₁ → κ (j y') < 0) := by
  obtain ⟨B, hBN, hBo, hyB, hpre⟩ := exists_isOpen_isPreconnected_diff_boundary y
    ((hN.preimage hj.continuous).mem_nhds hy)
  refine ⟨B, hBo, hyB, hBN, ?_⟩
  have hcont : ContinuousOn (fun y' => κ (j y')) (B \ (𝓡∂ 2).boundary S₁) :=
    hκ.comp hj.continuous.continuousOn fun y' hy' => hBN hy'.1
  have hne : ∀ y' ∈ B \ (𝓡∂ 2).boundary S₁, κ (j y') ≠ 0 := fun y' hy' h0 =>
    hy'.2 ((hj.mem_wall_iff y').1 (hκ0 _ (hBN hy'.1) h0)).1
  have himg := hpre.image _ hcont
  by_cases hpos : ∃ y₁ ∈ B \ (𝓡∂ 2).boundary S₁, 0 < κ (j y₁)
  · obtain ⟨y₁, hy₁, h1⟩ := hpos
    refine Or.inl fun y' hy'B hy'b => ?_
    by_contra hcon
    have h2 : κ (j y') ≤ 0 := not_lt.1 hcon
    obtain ⟨y₀, hy₀, h0⟩ := himg.Icc_subset (mem_image_of_mem _ ⟨hy'B, hy'b⟩)
      (mem_image_of_mem _ hy₁) ⟨h2, h1.le⟩
    exact hne y₀ hy₀ h0
  · refine Or.inr fun y' hy'B hy'b => ?_
    have h2 : κ (j y') ≤ 0 := not_lt.1 fun h => hpos ⟨y', ⟨hy'B, hy'b⟩, h⟩
    exact lt_of_le_of_ne h2 (hne y' ⟨hy'B, hy'b⟩)

/-- A point of the plane on the closed side `σ x₀ ≥ 0` of the line `x₀ = 0` is a limit of points
of the open side `σ x₀ > 0`. -/
theorem mem_closure_setOf_pos_mul {σ : ℝ} (hσ : σ ≠ 0) {b : EuclideanSpace ℝ (Fin 2)}
    (hb : 0 ≤ σ * b 0) : b ∈ closure {b' : EuclideanSpace ℝ (Fin 2) | 0 < σ * b' 0} := by
  set c : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t => b + (t * σ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hc
  have hcont : Continuous c := by
    rw [hc]
    fun_prop
  have h0 : c 0 = b := by simp [hc]
  have hmem : c 0 ∈ closure (c '' Ioi 0) :=
    hcont.continuousWithinAt.mem_closure_image (by rw [closure_Ioi]; exact mem_Ici.2 le_rfl)
  rw [h0] at hmem
  refine closure_mono ?_ hmem
  rintro _ ⟨t, ht, rfl⟩
  have h1 : (b + (t * σ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = b 0 + t * σ := by
    simp
  change 0 < σ * (b + (t * σ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
  rw [h1]
  have h2 : 0 < t * σ ^ 2 := mul_pos ht (sq_pos_of_ne_zero hσ)
  nlinarith

/-- **The two sheets of a cut at the wall.**  Let `g` send the points off the wall to their
preimages under the cut map.  At a point `b` of the line `x₀ = 0` of a wall chart `ψ`, the lift
`g ∘ ψ` of the open half-plane `x₀ > 0` converges, and so does the lift of the open half-plane
`x₀ < 0`; the two limits are different points over `ψ b`. -/
theorem IsCutMap.exists_tendsto_of_wall (hj : IsCutMap j W) (hψ : IsOrientedWallDisc o W ψ)
    {g : S → S₁} (hg : ∀ x, j x ∉ W → g (j x) = x) {b : EuclideanSpace ℝ (Fin 2)}
    (hb : b 0 = 0) :
    ∃ y₁ y₂ : S₁, y₁ ≠ y₂ ∧ j y₁ = ψ b ∧ j y₂ = ψ b ∧
      Tendsto (fun b' => g (ψ b')) (𝓝[{b' | 0 < b' 0}] b) (𝓝 y₁) ∧
      Tendsto (fun b' => g (ψ b')) (𝓝[{b' | b' 0 < 0}] b) (𝓝 y₂) := by
  obtain ⟨D, ρ, hDo, hbD, hNo, hρ, hρψ⟩ := hψ.exists_local_inverse b
  -- the coordinate `x₀` of the chart, as a function near `ψ b`
  have hκ : ContinuousOn (fun z => ρ z 0) (ψ '' D) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hρ
  have hκψ : ∀ b' ∈ D, ρ (ψ b') 0 = b' 0 := fun b' hb' => by rw [hρψ b' hb']
  have hκ0 : ∀ z ∈ ψ '' D, ρ z 0 = 0 → z ∈ W := by
    rintro _ ⟨b', hb', rfl⟩ h0
    rw [hκψ b' hb'] at h0
    exact (hψ.2.2.2 b').2 h0
  have hproper := hj.isProperMap
  have hjg : ∀ z, z ∉ W → j (g z) = z := by
    intro z hz
    obtain ⟨x, rfl⟩ := hj.surjective z
    rw [hg x hz]
  -- the two open half-planes and the filters of their lifts at `b`
  let P : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun σ => {b' | 0 < σ * b' 0}
  let F : ℝ → Filter S₁ := fun σ => map (fun b' => g (ψ b')) (𝓝[P σ] b)
  have hPW : ∀ σ, ∀ b' ∈ P σ, ψ b' ∉ W := fun σ b' hb' hW => by
    have h0 := (hψ.2.2.2 b').1 hW
    have h1 : 0 < σ * b' 0 := hb'
    rw [h0, mul_zero] at h1
    exact lt_irrefl _ h1
  have hne : ∀ σ : ℝ, σ ≠ 0 → (𝓝[P σ] b).NeBot := fun σ hσ =>
    mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_setOf_pos_mul hσ (by rw [hb, mul_zero]))
  have htend : ∀ σ, Tendsto j (F σ) (𝓝 (ψ b)) := by
    intro σ
    refine tendsto_map'_iff.2 ?_
    refine (hψ.1.continuous.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b' hb'
    exact (hjg _ (hPW σ b' hb')).symm
  -- the side of the wall that a point over `ψ b` sees
  let Side : ℝ → S₁ → Prop := fun σ y => ∃ B : Set S₁, IsOpen B ∧ y ∈ B ∧ B ⊆ j ⁻¹' (ψ '' D) ∧
    ∀ y' ∈ B, y' ∉ (𝓡∂ 2).boundary S₁ → 0 < σ * ρ (j y') 0
  have hS1 : ∀ y, j y = ψ b → Side 1 y ∨ Side (-1) y := by
    intro y hy
    have hyN : j y ∈ ψ '' D := hy ▸ mem_image_of_mem ψ hbD
    obtain ⟨B, hBo, hyB, hBN, h | h⟩ := hj.exists_isOpen_sign hNo hκ hκ0 hyN
    · exact Or.inl ⟨B, hBo, hyB, hBN, fun y' h1 h2 => by simpa using h y' h1 h2⟩
    · exact Or.inr ⟨B, hBo, hyB, hBN, fun y' h1 h2 => by simpa using h y' h1 h2⟩
  have hS2 : ∀ y, ¬ (Side 1 y ∧ Side (-1) y) := by
    rintro y ⟨⟨B, hBo, hyB, -, hB⟩, ⟨B', hB'o, hyB', -, hB'⟩⟩
    obtain ⟨y', hy'i, hy'B⟩ := ((𝓡∂ 2).dense_interior (M := S₁)).exists_mem_open
      (hBo.inter hB'o) ⟨y, hyB, hyB'⟩
    have hnb : y' ∉ (𝓡∂ 2).boundary S₁ :=
      Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hy'i
    have h1 := hB y' hy'B.1 hnb
    have h2 := hB' y' hy'B.2 hnb
    linarith
  have hS3 : ∀ σ y, ClusterPt y (F σ) → ¬ Side (-σ) y := by
    rintro σ y hcl ⟨B, hBo, hyB, -, hB⟩
    have hmemF : (fun b' => g (ψ b')) '' (P σ ∩ D) ∈ F σ :=
      image_mem_map (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hDo.mem_nhds hbD)))
    obtain ⟨_, hy'B, b', ⟨hb'P, hb'D⟩, rfl⟩ :=
      clusterPt_iff_nonempty.1 hcl (hBo.mem_nhds hyB) hmemF
    have hjy' : j (g (ψ b')) = ψ b' := hjg _ (hPW σ b' hb'P)
    have hnb : g (ψ b') ∉ (𝓡∂ 2).boundary S₁ := by
      intro hbd
      have hW : j (g (ψ b')) ∈ W := by
        refine (hj.mem_wall_iff _).2 ⟨hbd, ?_⟩
        rw [hjy']
        exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hψ.isInteriorPoint b')
      rw [hjy'] at hW
      exact hPW σ b' hb'P hW
    have h1 := hB _ hy'B hnb
    rw [hjy', hκψ b' hb'D] at h1
    have h2 : 0 < σ * b' 0 := hb'P
    linarith
  have hE : ∀ σ : ℝ, σ ≠ 0 → ∃ y, j y = ψ b ∧ ClusterPt y (F σ) := by
    intro σ hσ
    have := hne σ hσ
    exact ((isProperMap_iff_clusterPt j).1 hproper).2 (htend σ).mapClusterPt
  obtain ⟨y₁, hy₁, hc₁⟩ := hE 1 one_ne_zero
  obtain ⟨y₂, hy₂, hc₂⟩ := hE (-1) (by norm_num)
  have hs₁ : Side 1 y₁ := (hS1 y₁ hy₁).resolve_right (hS3 1 y₁ hc₁)
  have hs₂ : Side (-1) y₂ := (hS1 y₂ hy₂).resolve_left (by simpa using hS3 (-1) y₂ hc₂)
  have hne' : y₁ ≠ y₂ := fun h => hS2 y₁ ⟨hs₁, h ▸ hs₂⟩
  have conv : ∀ σ : ℝ, ∀ ya yb : S₁, ya ≠ yb → j ya = ψ b → j yb = ψ b → Side (-σ) yb →
      F σ ≤ 𝓝 ya := by
    intro σ ya yb hab hya hyb hside
    refine le_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
    obtain ⟨y, hy, hle⟩ := hproper.ultrafilter_le_nhds_of_tendsto ((htend σ).mono_left h𝒰)
    have hcl : ClusterPt y (F σ) := Filter.NeBot.mono 𝒰.neBot (le_inf hle h𝒰)
    have hyne : y ≠ yb := fun h => hS3 σ y hcl (h ▸ hside)
    rcases hj.fibre_le_two y ya yb (hy.trans hya.symm) (hya.trans hyb.symm) with h | h | h
    · exact h ▸ hle
    · exact absurd h hab
    · exact absurd h hyne
  refine ⟨y₁, y₂, hne', hy₁, hy₂, ?_, ?_⟩
  · have h := conv 1 y₁ y₂ hne' hy₁ hy₂ hs₂
    simpa [F, P, Tendsto] using h
  · have h := conv (-1) y₂ y₁ hne'.symm hy₂ hy₁ (by simpa using hs₁)
    simpa [F, P, Tendsto] using h

/-- **The lift of a closed half-plane of a wall chart.**  The half `x₀ ≥ 0` of a wall chart `ψ`
lifts to the cut surface: there is a map `Ψ`, continuous on the closed half-plane, with
`j ∘ Ψ = ψ` there. -/
theorem IsCutMap.exists_continuousOn_lift [T2Space S₁] (hj : IsCutMap j W)
    (hψ : IsOrientedWallDisc o W ψ) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 2) → S₁, ContinuousOn Ψ {b | 0 ≤ b 0} ∧
      ∀ b, 0 ≤ b 0 → j (Ψ b) = ψ b := by
  obtain ⟨g, hgs, hg⟩ := hj.exists_leftInverse
  have hjg : ∀ z, z ∉ W → j (g z) = z := by
    intro z hz
    obtain ⟨x, rfl⟩ := hj.surjective z
    rw [hg x hz]
  have hcl : {b : EuclideanSpace ℝ (Fin 2) | 0 ≤ b 0} ⊆
      closure {b : EuclideanSpace ℝ (Fin 2) | 0 < b 0} := by
    intro b hb
    have h := mem_closure_setOf_pos_mul (σ := 1) one_ne_zero (b := b)
      (by rw [one_mul]; exact hb)
    simpa using h
  have hlim : ∀ b : EuclideanSpace ℝ (Fin 2), 0 ≤ b 0 → ∃ y, j y = ψ b ∧
      Tendsto (fun b' => g (ψ b')) (𝓝[{b' | 0 < b' 0}] b) (𝓝 y) := by
    intro b hb
    rcases hb.eq_or_lt with h0 | hpos
    · obtain ⟨y₁, -, -, hy₁, -, ht, -⟩ := hj.exists_tendsto_of_wall hψ hg h0.symm
      exact ⟨y₁, hy₁, ht⟩
    · have hW : ψ b ∉ W := fun h => hpos.ne' ((hψ.2.2.2 b).1 h)
      have hgc : ContinuousAt g (ψ b) :=
        hgs.continuousOn.continuousAt (hj.isClosed_wall.isOpen_compl.mem_nhds hW)
      exact ⟨g (ψ b), hjg _ hW,
        (hgc.comp hψ.1.continuous.continuousAt).mono_left nhdsWithin_le_nhds⟩
  have : LocallyCompactSpace (EuclideanHalfSpace 2) :=
    Manifold.HalfSpace.locallyCompactSpace_euclideanHalfSpace 2
  have : LocallyCompactSpace S₁ := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) S₁
  refine ⟨extendFrom {b | 0 < b 0} fun b' => g (ψ b'),
    continuousOn_extendFrom hcl fun b hb => (hlim b hb).imp fun y h => h.2, fun b hb => ?_⟩
  obtain ⟨y, hy, ht⟩ := hlim b hb
  rw [extendFrom_eq (hcl hb) ht, hy]

/-- **The two lifts differ on the wall.**  A lift of the half `x₀ ≥ 0` of a wall chart and a
lift of the half `x₀ ≤ 0` take different values at every point of the line `x₀ = 0`. -/
theorem IsCutMap.lift_ne_lift [T2Space S₁] (hj : IsCutMap j W) (hψ : IsOrientedWallDisc o W ψ)
    {Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin 2) → S₁} (h₁c : ContinuousOn Ψ₁ {b | 0 ≤ b 0})
    (h₁ : ∀ b, 0 ≤ b 0 → j (Ψ₁ b) = ψ b) (h₂c : ContinuousOn Ψ₂ {b | b 0 ≤ 0})
    (h₂ : ∀ b, b 0 ≤ 0 → j (Ψ₂ b) = ψ b) {b : EuclideanSpace ℝ (Fin 2)} (hb : b 0 = 0) :
    Ψ₁ b ≠ Ψ₂ b := by
  obtain ⟨g, -, hg⟩ := hj.exists_leftInverse
  obtain ⟨y₁, y₂, hne, -, -, ht₁, ht₂⟩ := hj.exists_tendsto_of_wall hψ hg hb
  have hW : ∀ b' : EuclideanSpace ℝ (Fin 2), b' 0 ≠ 0 → ψ b' ∉ W := fun b' hb' h =>
    hb' ((hψ.2.2.2 b').1 h)
  have e₁ : Ψ₁ b = y₁ := by
    have hnb : (𝓝[{b' : EuclideanSpace ℝ (Fin 2) | 0 < b' 0}] b).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h := mem_closure_setOf_pos_mul (σ := 1) one_ne_zero (b := b) (by rw [hb, mul_zero])
      simpa using h
    have hc : Tendsto Ψ₁ (𝓝[{b' | 0 < b' 0}] b) (𝓝 (Ψ₁ b)) :=
      (h₁c b hb.ge).mono_left
        (nhdsWithin_mono _ fun b' (hb' : 0 < b' 0) => show 0 ≤ b' 0 from hb'.le)
    refine tendsto_nhds_unique hc (ht₁.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with b' hb'
    have h := h₁ b' (le_of_lt hb')
    rw [← h]
    exact hg _ (by rw [h]; exact hW b' (ne_of_gt hb'))
  have e₂ : Ψ₂ b = y₂ := by
    have hnb : (𝓝[{b' : EuclideanSpace ℝ (Fin 2) | b' 0 < 0}] b).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h := mem_closure_setOf_pos_mul (σ := -1) (by norm_num) (b := b) (by rw [hb, mul_zero])
      simpa using h
    have hc : Tendsto Ψ₂ (𝓝[{b' | b' 0 < 0}] b) (𝓝 (Ψ₂ b)) :=
      (h₂c b hb.le).mono_left
        (nhdsWithin_mono _ fun b' (hb' : b' 0 < 0) => show b' 0 ≤ 0 from hb'.le)
    refine tendsto_nhds_unique hc (ht₂.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with b' hb'
    have h := h₂ b' (le_of_lt hb')
    rw [← h]
    exact hg _ (by rw [h]; exact hW b' (ne_of_lt hb'))
  rw [e₁, e₂]
  exact hne

/-- **A lift of a half of a wall chart is a half-disc chart.**  If `Ψ` is continuous on the
closed half-plane `x₀ ≥ 0` and lifts the wall chart `ψ` there, then `Ψ`, as a map on the
half-plane, is an orientation-preserving chart of the cut surface at its boundary. -/
theorem IsCutMap.isOrientedHalfDisc_lift (hj : IsCutMap j W) (ho : o₁.Preserves o j)
    (hψ : IsOrientedWallDisc o W ψ) {Ψ : EuclideanSpace ℝ (Fin 2) → S₁}
    (hc : ContinuousOn Ψ {b | 0 ≤ b 0}) (hΨ : ∀ b, 0 ≤ b 0 → j (Ψ b) = ψ b) :
    IsOrientedHalfDisc o₁ fun x : EuclideanHalfSpace 2 => Ψ x.1 := by
  have hcont : Continuous fun x : EuclideanHalfSpace 2 => Ψ x.1 :=
    hc.comp_continuous continuous_subtype_val fun x => x.2
  have hcomp : (j ∘ fun x : EuclideanHalfSpace 2 => Ψ x.1) =
      fun x => ψ (Surface.HalfPlanes.incl 2 x) := funext fun x => hΨ x.1 x.2
  have hincl := Surface.HalfPlanes.contMDiff_incl 2
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : EuclideanHalfSpace 2 => Ψ x.1 := by
    rw [← contMDiffOn_univ]
    refine contMDiffOn_of_comp hj.contMDiff hj.injective_mfderiv hcont.continuousOn ?_
    rw [hcomp]
    exact (hψ.1.comp hincl).contMDiffOn
  refine ⟨hsm, fun x => ?_, fun x hx y hy hxy => ?_, fun x => ?_⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (g := j) (ho _) ?_
      (hj.contMDiff.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
    rw [hcomp]
    exact (hψ.2.1 _).comp (Surface.HalfPlanes.preserves_incl 2 _ x)
      (hψ.1.mdifferentiableAt (by simp)) (hincl.mdifferentiableAt (by simp))
  · have h : ψ x.1 = ψ y.1 := by
      rw [← hΨ x.1 x.2, ← hΨ y.1 y.2]
      exact congrArg j hxy
    exact Subtype.ext (hψ.2.2.1 hx hy h)
  · rw [hj.mem_boundary_iff, hΨ x.1 x.2, ← hψ.2.2.2]
    refine ⟨fun h => h.resolve_left fun hb => ?_, Or.inr⟩
    exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hψ.isInteriorPoint x.1) hb

/-- **The two halves of a wall chart lift to half-disc charts of the cut surface.**  Let `j` cut
the oriented surface `S` along the wall `W`, preserving orientation, and let `ψ` be a chart of
`S` in which the wall is the line `x₀ = 0`.  The half `x₀ ≥ 0` of the chart, as it is, and the
half `x₀ ≤ 0`, after the half turn `x ↦ -x`, lift to orientation-preserving charts `ψ₁`, `ψ₂` of
the cut surface at its boundary.  Over the standard square the two lifts are disjoint, also on
the wall; and every point of the cut surface over the chart lies on one of the two lifts, so
that a point of the wall in the chart has exactly two preimages, one on each side. -/
theorem IsCutMap.exists_halfDisc_lifts [T2Space S₁] (hj : IsCutMap j W) (ho : o₁.Preserves o j)
    (hψ : IsOrientedWallDisc o W ψ) :
    ∃ ψ₁ ψ₂ : EuclideanHalfSpace 2 → S₁, IsOrientedHalfDisc o₁ ψ₁ ∧ IsOrientedHalfDisc o₁ ψ₂ ∧
      (∀ x, j (ψ₁ x) = ψ x.1) ∧ (∀ x, j (ψ₂ x) = ψ (-x.1)) ∧
      (∀ x ∈ standardHalfDisc, ∀ y ∈ standardHalfDisc, ψ₁ x ≠ ψ₂ y) ∧
      ∀ (w : S₁) (x : EuclideanSpace ℝ (Fin 2)), j w = ψ x →
        (∃ hx : 0 ≤ x 0, w = ψ₁ ⟨x, hx⟩) ∨ ∃ hx : 0 ≤ (-x) 0, w = ψ₂ ⟨-x, hx⟩ := by
  obtain ⟨Ψ₁, h₁c, h₁⟩ := hj.exists_continuousOn_lift hψ
  obtain ⟨Ψ₂, h₂c, h₂⟩ := hj.exists_continuousOn_lift hψ.comp_neg
  -- the second lift, turned back, lifts the half `x₀ ≤ 0` of the chart
  have h₂c' : ContinuousOn (fun b => Ψ₂ (-b)) {b : EuclideanSpace ℝ (Fin 2) | b 0 ≤ 0} :=
    h₂c.comp continuous_neg.continuousOn fun b hb => by
      change 0 ≤ (-b) 0
      simpa using hb
  have h₂' : ∀ b : EuclideanSpace ℝ (Fin 2), b 0 ≤ 0 → j (Ψ₂ (-b)) = ψ b := fun b hb => by
    have h := h₂ (-b) (by simpa using hb)
    rwa [neg_neg] at h
  have hne : ∀ b : EuclideanSpace ℝ (Fin 2), b 0 = 0 → Ψ₁ b ≠ Ψ₂ (-b) := fun b hb =>
    hj.lift_ne_lift hψ h₁c h₁ h₂c' h₂' hb
  refine ⟨fun x => Ψ₁ x.1, fun x => Ψ₂ x.1, hj.isOrientedHalfDisc_lift ho hψ h₁c h₁,
    hj.isOrientedHalfDisc_lift ho hψ.comp_neg h₂c h₂, fun x => h₁ x.1 x.2, fun x => h₂ x.1 x.2,
    fun x hx y hy hxy => ?_, fun w x hw => ?_⟩
  · have h : ψ x.1 = ψ (-y.1) := by
      rw [← h₁ x.1 x.2, ← h₂ y.1 y.2]
      exact congrArg j hxy
    have hy' : -y.1 ∈ wallDisc := fun k => by simpa using hy k
    have hxy' : x.1 = -y.1 := hψ.2.2.1 hx hy' h
    have hx0 : x.1 0 = 0 := by
      have h1 : x.1 0 = -(y.1 0) := by rw [hxy']; rfl
      have h2 := x.2
      have h3 := y.2
      linarith
    refine hne x.1 hx0 ?_
    have hxy₀ : Ψ₁ x.1 = Ψ₂ y.1 := hxy
    rw [hxy₀, hxy', neg_neg]
  · rcases lt_trichotomy (x 0) 0 with hx | hx | hx
    · have hx' : 0 ≤ (-x) 0 := by
        have : (-x) 0 = -(x 0) := rfl
        linarith
      refine Or.inr ⟨hx', hj.eq_of_notMem_wall ?_ ?_⟩
      · rw [hw, h₂ (-x) hx', neg_neg]
      · rw [hw]
        exact fun h => hx.ne ((hψ.2.2.2 x).1 h)
    · have hx' : 0 ≤ (-x) 0 := by
        have : (-x) 0 = -(x 0) := rfl
        linarith
      rcases hj.fibre_le_two w (Ψ₁ x) (Ψ₂ (-x)) (by rw [hw, h₁ x hx.ge])
        (by rw [h₁ x hx.ge, h₂ (-x) hx', neg_neg]) with h | h | h
      · exact Or.inl ⟨hx.ge, h⟩
      · exact absurd h (hne x hx)
      · exact Or.inr ⟨hx', h⟩
    · refine Or.inl ⟨hx.le, hj.eq_of_notMem_wall ?_ ?_⟩
      · rw [hw, h₁ x hx.le]
      · rw [hw]
        exact fun h => hx.ne' ((hψ.2.2.2 x).1 h)

/-- The two halves of a wall chart lift to half-disc charts of the surface cut along the wall,
disjoint over the standard square, and every point of the cut surface over the chart lies on one
of them: `Skein.IsCutMap.exists_halfDisc_lifts` for a cut of an oriented surface. -/
theorem IsWallCut.exists_halfDisc_lifts [T2Space S₁] (h : IsWallCut o₁ o j W)
    (hψ : IsOrientedWallDisc o W ψ) :
    ∃ ψ₁ ψ₂ : EuclideanHalfSpace 2 → S₁, IsOrientedHalfDisc o₁ ψ₁ ∧ IsOrientedHalfDisc o₁ ψ₂ ∧
      (∀ x, j (ψ₁ x) = ψ x.1) ∧ (∀ x, j (ψ₂ x) = ψ (-x.1)) ∧
      (∀ x ∈ standardHalfDisc, ∀ y ∈ standardHalfDisc, ψ₁ x ≠ ψ₂ y) ∧
      ∀ (w : S₁) (x : EuclideanSpace ℝ (Fin 2)), j w = ψ x →
        (∃ hx : 0 ≤ x 0, w = ψ₁ ⟨x, hx⟩) ∨ ∃ hx : 0 ≤ (-x) 0, w = ψ₂ ⟨-x, hx⟩ :=
  h.isCutMap.exists_halfDisc_lifts h.preserves hψ

end Skein
