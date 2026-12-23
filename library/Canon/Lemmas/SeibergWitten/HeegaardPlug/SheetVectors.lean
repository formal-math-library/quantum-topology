/-
Tangent vectors of the product of the line and a three-manifold along a sheet of a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetTangent

/-!
# Tangent vectors along a sheet

A holomorphic disc in a symmetric product of the surface gives a holomorphic curve between the pages
of a plug.  We compare the tangent vectors in coordinates of a sheet of the curve with those in the
coordinates given by the strip and a chart of the surface.

## Main result

* `SeibergWitten.HeegaardPlug.IsSheetChart.exists_vectors`
-/

open Complex EmbeddedContact Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR
open HeegaardFloer Manifold Metric Set SeibergWitten.LargeField SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Tangent vectors in coordinates of the product. -/
private theorem mfderiv_comp_eq {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℂ × ℂ → ℝ × M} {f : E → ℂ × ℂ}
    {f' : E →L[ℝ] ℂ × ℂ} {z : E}
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (f z)) (hf : HasFDerivAt f f' z)
    (a : E) : mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => G (f z)) z a =
      tangentVector e (G (f z)) (boxQuaternion he G (f z) (f' a)) := by
  rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv hG]
  exact DFunLike.congr_fun (hG.hasMFDerivAt.comp z hf.hasMFDerivAt).mfderiv a

variable {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The complex time and a chart of the surface are holomorphic coordinates between the pages. -/
private theorem leftMul_mfderiv_chart [IsManifold 𝓘(ℂ) ω S] (F : PlugField o ι a b c thin T L)
    {ε μ : ℝ} (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {y : ℂ × ℂ}
    (hy : ε - μ + (1 - 2 * ε + 2 * μ) * y.1.re ∈ Ioo ε (1 - ε)) (hyφ : y.2 ∈ φ.target)
    (hyc : φ.symm y.2 ≠ c.symm 0) :
    let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
    MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G y ∧ ∀ a : ℂ × ℂ,
      leftMul F.isFrame F.field (G y).2 (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G y a) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G y (I • a) := by
  intro G
  obtain ⟨h1, h2⟩ := F.mem_source_narrowPoint hε (x := (y.1, φ.symm y.2)) ⟨hy, hyc⟩
  obtain ⟨h3, h4⟩ := hF _ h1 h2
  have h5 := F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds h1)
  have h6 := contMDiffAt_discMap (q := narrowPoint ε μ (y.1, φ.symm y.2)) h3.contMDiffAt h5
  have h7 := ((contMDiffAt_symm_of_mem_maximalAtlas hφ hyφ).mdifferentiableAt
    (by simp)).hasMFDerivAt
  set D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm y.2
  have h8 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm y.2 (D.restrictScalars ℝ) :=
    ⟨h7.1, h7.2.restrictScalars ℝ⟩
  have h9 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun y : ℂ × ℂ => (y.1, φ.symm y.2)) y
      _ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasMFDerivAt.prodMk
    (h8.comp y (ContinuousLinearMap.snd ℝ ℂ ℂ).hasMFDerivAt)
  have h10 := F.hasMFDerivAt_pageMap (ε := ε) (μ := μ) h9.mdifferentiableAt
    (h6.mdifferentiableAt (by simp))
  refine ⟨h10.mdifferentiableAt, fun a => ?_⟩
  rw [h10.mfderiv, h9.mfderiv]
  refine (h3.leftMul_mfderiv (h5.mdifferentiableAt (by simp)) h4 _).trans (congrArg (mfderiv
    (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))) ?_)
  refine (congrArg (I • ·) (narrowDeriv_apply ε μ _)).trans ((Prod.ext (smul_comm _ _ _)
    (D.map_smul I a.2).symm).trans (narrowDeriv_apply ε μ _).symm)

omit [ChartedSpace ℂ S] in
/-- The only point of a tuple in a disc, in the chart. -/
theorem add_coordinate_mem {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}
    {q : SymmetricProductSpace S g} (hq : q ∈ onePoint φ c r g) :
    c + coordinate φ c r q ∈ φ.target ∧ c + coordinate φ c r q ∈ ball c r := by
  obtain ⟨p, t, h1, h2, h3, h4⟩ := hq
  rw [coordinate_eq h1 h2 h3 h4, add_sub_cancel]
  exact ⟨φ.map_source h2, mem_ball_iff_norm.2 h3⟩

variable [RiemannSurface S] [Nonempty S]
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- The tangent vectors of the product **in two coordinate systems**, at a point of a sheet that is
alone in a disc of the chart `φ`. -/
theorem IsSheetChart.exists_vectors (F : PlugField o ι a b c thin T L) {ε μ : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) {N₀ : Set (ℂ × ℂ)}
    {G₀ : ℂ × ℂ → ℂ × S} {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hG : IsSheetChart (fun ζ => stripForm u (ζ.re, ζ.im)) N₀ G₀ J₀) {ζ : ℂ}
    (hζ' : ζ ∈ verticalStrip 0 1) (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ}
    (hc : closedBall c' r ⊆ φ.target) (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) :
    let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
    let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
    let p (ζ : ℂ) : ℝ × M := G (ζ, s ζ)
    φ.symm (s ζ) ≠ c.symm 0 → ∃ (B : ℂ × ℂ →L[ℝ] ℍ[ℝ]) (t : ℂ × ℂ),
      (∀ a, B (I • a) = imQ (F.field (p ζ).2) * B a) ∧
      (∀ a, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) a =
        tangentVector F.frame (p ζ) (B a)) ∧
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector F.frame (p ζ) (B t) ∧
      ∀ z, (z, 0) ∈ N₀ → G₀ (z, 0) = (ζ, φ.symm (s ζ)) →
        let L := fderiv ℝ (fun x => ((G₀ x).1, φ (G₀ x).2)) (z, 0)
        let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (G₀ x))
        Function.Injective L ∧ (∀ a : ℂ, (L (a, 0)).1 = 0 → a = 0) ∧
          (∀ a : ℂ, L (a, 0) = (L (a, 0)).1 • t) ∧
          (∀ a : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => G₁ (z, 0)) z a =
            tangentVector F.frame (p ζ) (B (L (a, 0)))) ∧
          ∀ a, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) a =
            tangentVector F.frame (p ζ) (B (L a)) := by
  intro s G p hpc
  have hp := fun ζ hζ => contMDiffAt_stripForm (u := u) hhol (ζ := ζ) hζ
  obtain ⟨hst, hsr⟩ : s ζ ∈ φ.target ∧ s ζ ∈ ball c' r := add_coordinate_mem hq
  obtain ⟨hGd, hGI⟩ := leftMul_mfderiv_chart F hε hF hφ (y := (ζ, s ζ)) hζ hst hpc
  have hs : DifferentiableAt ℂ s ζ := by
    obtain ⟨h1, h2, -⟩ := onePoint_props (d := g) hφ hc
    exact (contDiffAt_const.add ((h2.contMDiffAt (h1.mem_nhds hq)).comp ζ
      (hp ζ hζ')).contDiffAt).differentiableAt (by simp)
  let γ (ζ : ℂ) : ℂ × ℂ := (ζ, s ζ)
  have hγ : HasFDerivAt γ _ ζ := (hasFDerivAt_id ζ).prodMk hs.hasDerivAt.complexToReal_fderiv
  have hB (a : ℂ × ℂ) : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) a =
      tangentVector F.frame (p ζ) (boxQuaternion F.isFrame G (ζ, s ζ) a) :=
    ((tangentVector_boxQuaternion G (ζ, s ζ) a).trans (boxDeriv_eq_mfderiv hGd a)).symm
  refine ⟨boxQuaternion F.isFrame G (ζ, s ζ), (1, deriv s ζ), fun a => ?_, hB,
    MDifferentiableAt.comp (g := G) (f := γ) ζ hGd hγ.differentiableAt.mdifferentiableAt, ?_,
    fun z hzN hz => ?_⟩
  · refine injective_tangentVector F.isFrame (p := p ζ) ?_
    rw [← hB, ← leftMul_tangentVector (he := F.isFrame), ← hB]
    exact (hGI a).symm
  · refine (mfderiv_comp_eq (f := γ) F.isFrame hGd hγ 1).trans ?_
    congr 2
    simp
  · intro L G₁
    have hzL : z ∈ lonePart φ (fun ζ => stripForm u (ζ.re, ζ.im)) N₀ G₀ c' r :=
      ⟨hzN, by rwa [hz], by rwa [hz], hz ▸ φ.map_target hst,
        by rwa [hz, φ.right_inv hst, ← mem_ball_iff_norm]⟩
    let g₀ (x : ℂ × ℂ) : ℂ × ℂ := ((G₀ x).1, φ (G₀ x).2)
    have hg := hG.chart_props hφ hzN hzL.2.2.2.1
    have hg₀ : HasFDerivAt g₀ L (z, 0) := (hg.1.differentiableAt (by simp)).hasFDerivAt
    have hgz : g₀ (z, 0) = (ζ, s ζ) := by simp only [g₀, hz, φ.right_inv hst]
    have hG₁ : G₁ =ᶠ[𝓝 (z, 0)] fun x => G (g₀ x) := by
      filter_upwards [(hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds
        hzN)).continuousAt.snd.eventually_mem (φ.open_source.mem_nhds hzL.2.2.2.1)] with x hx
      simp only [G₁, G, g₀, φ.left_inv hx]
    have hGd' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (g₀ (z, 0)) := hgz ▸ hGd
    refine ⟨hg.2, fun a => hG.eq_zero_of_fst_fderiv hp hφ hc hzL, fun a => ?_, fun a => ?_,
      fun a => ?_⟩
    · refine Prod.ext (by simp) ((hG.snd_fderiv hp hφ hc hzL a).trans ?_)
      rw [hz]
      change fderiv ℝ s ζ _ = _
      rw [hs.hasDerivAt.complexToReal_fderiv.fderiv]
      exact mul_comm _ _
    · have h1 : (fun z => G₁ (z, 0)) =ᶠ[𝓝 z] fun z => G (g₀ (z, 0)) :=
        (Continuous.prodMk_left (0 : ℂ)).continuousAt.eventually hG₁
      rw [h1.mfderiv_eq]
      refine (mfderiv_comp_eq (f := fun z => g₀ (z, 0)) F.isFrame hGd' (HasFDerivAt.comp (g := g₀) z
        hg₀ (hasFDerivAt_prodMk_left z 0)) a).trans ?_
      rw [hgz]
      rfl
    · rw [hG₁.mfderiv_eq]
      refine (mfderiv_comp_eq (f := g₀) F.isFrame hGd' hg₀ a).trans ?_
      rw [hgz]

end SeibergWitten.HeegaardPlug
