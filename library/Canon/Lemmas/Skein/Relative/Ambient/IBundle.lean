/-
Isotopy of relative framed links in an `I`-bundle is ambient isotopy.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfSpaceProdReal
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Skein.Relative.Ambient.Region
import Canon.Manifold.IBundle
import Canon.Manifold.ModelChangeEuclidean

/-!
# Isotopy of relative framed links in an `I`-bundle

An `I`-bundle over a surface with boundary has corners, the ends of the fibres over the boundary of
the surface.  Away from them its boundary is smooth.  So isotopy of relative framed links in the
`I`-bundle is ambient isotopy which fixes the boundary, if the framed points avoid the corners.

## Main results

* `Manifold.RegionChart.exists_univ_iff`: half-space coordinates of a manifold with corners.
* `Manifold.IsIBundleWithZeroSection.exists_regionChart`: the smooth part of the boundary.
* `Skein.relIsotopic_iBundle_iff`: isotopy is ambient isotopy.
-/

open scoped Manifold ContDiff
open Set Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A manifold has coordinates in a model near a point exactly when some map into this model is a
local diffeomorphism there. -/
theorem RegionChart.exists_univ_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {x : W} :
    (∃ c : RegionChart J I (univ : Set W), x ∈ c.source) ↔
      ∃ f : W → G, IsLocalDiffeomorphAt I J ∞ f x := by
  refine ⟨fun ⟨c, hc⟩ => ⟨c.coord, ⟨⟨c.coord, c.param, c.source, c.domain, fun y hy =>
    c.coord_mem y ⟨mem_univ y, hy⟩, fun z hz => (c.param_mem z hz).2, fun y hy =>
      c.param_coord y ⟨mem_univ y, hy⟩, c.coord_param⟩, c.isOpen_source, c.isOpen_domain,
      c.contMDiffOn_coord.mono fun y hy => ⟨mem_univ y, hy⟩, c.contMDiffOn_param⟩, hc,
      fun _ _ => rfl⟩, fun ⟨f, Φ, hx, _⟩ => ⟨⟨Φ.source, Φ.target, Φ, Φ.symm, Φ.open_source,
    Φ.open_target, Φ.contMDiffOn_toFun.mono fun y hy => hy.2, Φ.contMDiffOn_invFun,
    fun y hy => Φ.map_source hy.2, fun z hz => ⟨mem_univ _, Φ.map_target hz⟩,
    fun y hy => Φ.left_inv hy.2, fun z hz => Φ.right_inv hz⟩, hx⟩⟩

/-- The chart at a point is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_chartAt [IsManifold I ∞ W] (x : W) :
    IsLocalDiffeomorphAt I I ∞ (chartAt H x) x :=
  isLocalDiffeomorphAt_of_symm_contMDiffOn _ contMDiffOn_chart contMDiffOn_chart_symm
    (mem_chart_source H x)

/-- A homeomorphism from the product of two models to a third one, smooth both ways, is a local
diffeomorphism of the product of two manifolds. -/
theorem isLocalDiffeomorphAt_modelProd {E₁ E₂ F H₁ H₂ G : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G} (Ψ : ModelProd H₁ H₂ ≃ₜ G)
    (h : ContMDiffOn (I₁.prod I₂) J ∞ Ψ univ) (h' : ContMDiffOn J (I₁.prod I₂) ∞ Ψ.symm univ)
    (a : H₁ × H₂) : IsLocalDiffeomorphAt (I₁.prod I₂) J ∞ (fun b : H₁ × H₂ => Ψ b) a := by
  rw [chartedSpaceSelf_prod]
  exact isLocalDiffeomorphAt_of_symm_contMDiffOn Ψ.toOpenPartialHomeomorph h h' (mem_univ a)

variable {k : ℕ} [NeZero k] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace k) M]
  {p : W → M} {s : M → W}

/-- The boundary of an `I`-bundle is smooth at every point which lies over an interior point of the
base, or strictly between the ends of its fibre. -/
theorem IsIBundleWithZeroSection.exists_regionChart [IsManifold (𝓡∂ k) ∞ M]
    (h : IsIBundleWithZeroSection I (𝓡∂ k) p s) {x : W}
    (hx : (𝓡∂ k).IsInteriorPoint (p x) ∨ ∃ e : Bundle.Trivialization unitInterval p,
      x ∈ e.source ∧ ((e x).2 : ℝ) ∈ Ioo 0 1) :
    ∃ c : RegionChart (𝓡∂ (k + 1)) I univ, x ∈ c.source := by
  obtain ⟨e', hb, h1, h2, -⟩ := h (p x)
  have he' := isLocalDiffeomorphAt_of_symm_contMDiffOn e'.toOpenPartialHomeomorph h1 h2
    (e'.mem_source.2 hb)
  have hex : e'.toOpenPartialHomeomorph x = (p x, (e' x).2) := Prod.ext (e'.coe_fst' hb) rfl
  rw [RegionChart.exists_univ_iff]
  rcases hx with hx | ⟨e, hxe, he⟩
  · obtain ⟨f, hf⟩ := RegionChart.exists_univ_iff.1
      (RegionChart.exists_of_mem_interior (N := univ) (𝓡 k) (by simp) (by simp) hx)
    have h3 := (hf.prodMap (isLocalDiffeomorphAt_chartAt (I := 𝓡∂ 1) (e' x).2)).comp _ _
      (((Diffeomorph.prodComm _ _ _ _ ∞).isLocalDiffeomorph _).comp _ _
        (isLocalDiffeomorphAt_modelProd (halfSpaceProdHomeomorph k)
          (contMDiffOn_halfSpaceProdHomeomorph k ∞ _)
          (contMDiffOn_halfSpaceProdHomeomorph_symm k ∞ _) _))
    rw [← hex] at h3
    exact ⟨_, he'.comp _ _ h3⟩
  · have he2 : ((e' x).2 : ℝ) ∈ Ioo 0 1 := by
      set φ := e.coordChangeHomeomorph e' (e.mem_source.1 hxe) hb
      have hφ : φ (e x).2 = (e' x).2 := e.coordChange_apply_snd e' (e.mem_source.1 hxe)
      have h0 : 0 < (e x).2 := he.1
      have h1 : (e x).2 < 1 := he.2
      rw [← hφ]
      rcases φ.continuous.strictMono_of_inj_boundedOrder' φ.injective with hm | hm
      · exact ⟨(φ 0).2.1.trans_lt (hm h0), lt_of_lt_of_le (hm h1) (φ 1).2.2⟩
      · exact ⟨(φ 1).2.1.trans_lt (hm h1), lt_of_lt_of_le (hm h0) (φ 0).2.2⟩
    obtain ⟨g, hg⟩ := RegionChart.exists_univ_iff.1
      (RegionChart.exists_of_mem_interior (I := 𝓡∂ 1) (N := univ) (x := (e' x).2) 𝓘(ℝ, ℝ) (by simp)
        (by simp) (Icc_isInteriorPoint_interior he2))
    have h3 := ((isLocalDiffeomorphAt_chartAt (I := 𝓡∂ k) (p x)).prodMap hg).comp _ _
      (isLocalDiffeomorphAt_modelProd (halfSpaceProdReal (n := k + 1) finSumFinEquiv (by ext; simp))
        (contMDiffOn_halfSpaceProdReal _ _ ∞ _) (contMDiffOn_halfSpaceProdReal_symm _ _ ∞ _) _)
    rw [← hex] at h3
    exact ⟨_, he'.comp _ _ h3⟩

end Manifold

namespace Skein

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W}

/-- **Isotopy of relative framed links in an `I`-bundle over a surface is ambient isotopy which
fixes the boundary**, if no framed point meets the corners, the ends of the fibres over the
boundary of the surface. -/
theorem relIsotopic_iBundle_iff (hE : finrank ℝ E = 3)
    (h : IsIBundleWithZeroSection I (𝓡∂ 2) p s) {k : ℕ} {ξ : Fin k → ℝ → W}
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (p (ξ i t)) ∨
      ∃ e : Bundle.Trivialization unitInterval p, ξ i t ∈ e.source ∧
        ((e (ξ i t)).2 : ℝ) ∈ Ioo 0 1)
    {L L' : RelLink I univ ξ} :
    RelIsotopic I univ ξ L L' ↔
      ∃ Φ : ℝ → W → W, IsRegionIsotopy I univ Φ ∧ Φ 1 '' L.1 = L'.1 :=
  relIsotopic_iff_exists_isRegionIsotopy (n := 3) hE isClosed_univ fun i t ht =>
    ⟨mem_univ _, h.exists_regionChart (hξ i t ht)⟩

end Skein
