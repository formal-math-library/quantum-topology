/-
The sides of the levels between the saddles.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.LowerSide
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SurfaceConnected

/-!
# The sides of the levels between the saddles

For a small parameter every level of the height strictly between the saddle values is connected
and the open parts above and below it are path connected with free groups of rank two. A basis
above is a pair of loops round the two upper cores, which are fixed by an isotopy of the manifold
that carries the middle level and its sides to the given one.

## Main results

* `Manifold3.SeifertBlocks.IsSweep.isConnected_level_between`
* `Manifold3.SeifertBlocks.IsSweep.exists_freeBasis_above`,
  `Manifold3.SeifertBlocks.IsSweep.exists_freeBasis_below`
* `Manifold3.SeifertBlocks.IsSweep.exists_coreBasis_above`: seen in the manifold, the basis
  above is carried by the two upper cores.
* `Manifold3.SeifertBlocks.exists_sideGroups`: all of it for every small parameter.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b} {ε t : ℝ}

namespace IsSweep

variable (hB : B.IsSweep ε) (hε : ε ≤ 1 / 1000) (hg : IsSaddleProfile (Sweep.profile ε))
  (ht : t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε))
include hB hε hg ht

/-- Every level between the saddles is path connected. -/
theorem isPathConnected_level_between : IsPathConnected {x : M | B.height ε x = t} := by
  obtain ⟨Φ, -, hΦ, -⟩ := hB.exists_middle_eq ht
  obtain ⟨e, -⟩ := B.exists_homeomorph_middle hB.pos.le (hε.trans (by norm_num)) hg
  have := isPathConnected_iff_pathConnectedSpace.1 hg.isPathConnected_saddleSurface
  have he : IsPathConnected {x : M | B.height ε x = Sweep.potential Sweep.saddle} :=
    isPathConnected_iff_pathConnectedSpace.2 (e.surjective.pathConnectedSpace e.continuous)
  have hL : {x : M | B.height ε x = t} =
      Φ '' {x : M | B.height ε x = Sweep.potential Sweep.saddle} := by
    refine Subset.antisymm (fun x hx => ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩)
      (image_subset_iff.2 fun x hx => (hΦ x).2.2 hx)
    exact (hΦ (Φ.symm x)).2.1 (by rwa [Φ.apply_symm_apply])
  rw [hL]
  exact he.image Φ.continuous

/-- Every level between the saddles is connected. -/
theorem isConnected_level_between : IsConnected {x : M | B.height ε x = t} :=
  (hB.isPathConnected_level_between hε hg ht).isConnected

/-- **Above a level between the saddles** the group is free on the two upper cores. -/
theorem exists_freeBasis_above :
    IsPathConnected {y | t < B.height ε y} ∧ ∀ x : {y | t < B.height ε y},
      ∃ f : FundamentalGroup {y | t < B.height ε y} x ≃* FreeGroup (Fin 2),
        ∀ i : Fin 2, ∃ σ : C(Circle, {y | t < B.height ε y}),
          (∀ c, (σ c : M) = B.openTorus i.succ (0, c)) ∧
            RepresentsLoop (f.symm (.of i)) σ := by
  obtain ⟨Φ, -, hΦ, hfix⟩ := hB.exists_middle_eq ht
  have hup : ∀ y, t < B.height ε (Φ.toHomeomorph y) ↔
      Sweep.potential Sweep.saddle < B.height ε y := fun y => by
    show t < B.height ε (Φ y) ↔ _
    simpa only [not_le] using not_congr (hΦ y).1
  obtain ⟨hc, hfree⟩ := B.exists_freeBasis_upperSide hB.pos hε hg
  let e : {y | Sweep.potential Sweep.saddle < B.height ε y} ≃ₜ {y | t < B.height ε y} :=
    Φ.toHomeomorph.subtype fun y => (hup y).symm
  refine ⟨?_, fun x => ?_⟩
  · have := isPathConnected_iff_pathConnectedSpace.1 hc
    exact isPathConnected_iff_pathConnectedSpace.2 (e.surjective.pathConnectedSpace e.continuous)
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨f, hf⟩ := hfree y
  refine ⟨(MulEquiv.ofBijective _ (map_homeomorph_bijective e y)).symm.trans f, fun i => ?_⟩
  obtain ⟨σ, hσ, hr⟩ := hf i
  refine ⟨ContinuousMap.comp ⟨e, e.continuous⟩ σ, fun c => ?_, ?_⟩
  · refine (congrArg Φ (hσ c)).trans ?_
    rw [B.openTorus_zero]
    exact hfix _ _
  show RepresentsLoop (FundamentalGroup.map (⟨e, e.continuous⟩ : C(_, _)) y (f.symm (.of i))) _
  exact hr.map _

/-- **Below a level between the saddles** the group is free of rank two. -/
theorem exists_freeBasis_below :
    IsPathConnected {y | B.height ε y < t} ∧ ∀ x : {y | B.height ε y < t},
      Nonempty (FundamentalGroup {y | B.height ε y < t} x ≃* FreeGroup (Fin 2)) := by
  obtain ⟨Φ, -, hΦ, -⟩ := hB.exists_middle_eq ht
  obtain ⟨hc, hfree⟩ := B.exists_freeBasis_lowerSide hB.pos hε hg
  let e : {y | B.height ε y < Sweep.potential Sweep.saddle} ≃ₜ {y | B.height ε y < t} :=
    Φ.toHomeomorph.subtype fun y => by
      show B.height ε y < Sweep.potential Sweep.saddle ↔ B.height ε (Φ y) < t
      rw [lt_iff_le_and_ne, lt_iff_le_and_ne, (hΦ y).1, ne_eq, ne_eq, (hΦ y).2]
  refine ⟨?_, fun x => ?_⟩
  · have := isPathConnected_iff_pathConnectedSpace.1 hc
    exact isPathConnected_iff_pathConnectedSpace.2 (e.surjective.pathConnectedSpace e.continuous)
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨f⟩ := hfree y
  exact ⟨(MulEquiv.ofBijective _ (map_homeomorph_bijective e y)).symm.trans f⟩

/-- **Seen in the manifold the basis above consists of the two upper cores.** -/
theorem exists_coreBasis_above (x : {y | t < B.height ε y}) :
    ∃ f : FundamentalGroup {y | t < B.height ε y} x ≃* FreeGroup (Fin 2),
      ∀ i : Fin 2, ∃ c : C(Circle, M), Injective c ∧
        range c = range (fun s : ℝ => B.torus i.succ (s, 0)) ∧
          RepresentsLoop (FundamentalGroup.map
            (⟨Subtype.val, continuous_subtype_val⟩ : C({y | t < B.height ε y}, M)) x
            (f.symm (.of i))) c := by
  obtain ⟨f, hf⟩ := (hB.exists_freeBasis_above hε hg ht).2 x
  refine ⟨f, fun i => ?_⟩
  obtain ⟨σ, hσ, hr⟩ := hf i
  have hemb := B.isOpenEmbedding_openTorus i.succ
  let c : C(Circle, M) :=
    ⟨fun ζ => B.openTorus i.succ (0, ζ), hemb.continuous.comp (by fun_prop)⟩
  refine ⟨c, fun ζ ζ' h => congrArg Prod.snd (hemb.injective h), ?_, ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun ζ => ⟨Complex.arg (ζ : ℂ), ?_⟩)
      (range_subset_iff.2 fun s => ⟨Circle.exp s, B.openTorus_exp _ _ s⟩)
    exact (B.openTorus_zero _ ζ).symm
  · have h := hr.map (⟨Subtype.val, continuous_subtype_val⟩ : C({y | t < B.height ε y}, M))
    rwa [show c = ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ σ from
      ContinuousMap.ext fun ζ => (hσ ζ).symm]

end IsSweep

/-- **The sides of the levels between the saddles, for every small parameter.** -/
theorem exists_sideGroups (B : SeifertBlocks o α β a b) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      B.IsSweep ε ∧ ∀ t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε),
        IsConnected {x : M | B.height ε x = t} ∧
        IsPathConnected {y | t < B.height ε y} ∧ IsPathConnected {y | B.height ε y < t} ∧
        (∀ x : {y | B.height ε y < t},
          Nonempty (FundamentalGroup {y | B.height ε y < t} x ≃* FreeGroup (Fin 2))) ∧
        ∀ x : {y | t < B.height ε y},
          ∃ f : FundamentalGroup {y | t < B.height ε y} x ≃* FreeGroup (Fin 2),
            ∀ i : Fin 2, ∃ σ : C(Circle, {y | t < B.height ε y}),
              (∀ c, (σ c : M) = B.openTorus i.succ (0, c)) ∧
                RepresentsLoop (f.symm (.of i)) σ := by
  obtain ⟨ε₁, hε₁, -, hprof⟩ := Sweep.exists_isSaddleProfile
  obtain ⟨ε₂, hε₂, hsweep⟩ := B.exists_isSweep
  refine ⟨min (1 / 1000) (min ε₁ ε₂), lt_min (by norm_num) (lt_min hε₁ hε₂), fun ε hε hle => ?_⟩
  obtain ⟨h0, h1, h2⟩ : ε ≤ 1 / 1000 ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ := by
    simpa only [le_min_iff] using hle
  have hB := hsweep ε hε h2
  refine ⟨hB, fun t ht => ?_⟩
  obtain ⟨hu, hf⟩ := hB.exists_freeBasis_above h0 (hprof ε hε h1) ht
  obtain ⟨hl, hlf⟩ := hB.exists_freeBasis_below h0 (hprof ε hε h1) ht
  exact ⟨hB.isConnected_level_between h0 (hprof ε hε h1) ht, hu, hl, hlf, hf⟩

end Manifold3.SeifertBlocks
