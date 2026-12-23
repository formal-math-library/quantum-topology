/-
The linearised equation of the surface of a holomorphic disc between the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UprightSurface

/-!
# The equation in the pages

The fields along a holomorphic disc in a symmetric product of the Heegaard surface move the surface
of the disc between the pages. So they give normal fields of this surface. The linearised equation
of the surface at such a field is given by the linearised equation of the disc.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.mul_curveOperator_eq`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold Metric FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- **The equation in the pages**: the linearised equation of the surface at the normal field of a
motion `X` of the tuples is the linearised equation of the disc at `X`. -/
theorem PlugField.mul_curveOperator_eq (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 (ε / 2)) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R') {ζ : ℂ}
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ} (hc : closedBall c' r ⊆ φ.target)
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) {X : ℝ × ℝ → Fin g → ℂ}
    (hX : ContDiff ℝ ∞ X) {η : ℝ → M → ℍ[ℝ]} (hη : IsTestField univ η)
    (hηs : IsTestField univ (spread σ d foot η))
    (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he τ y)) :
    let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
    let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
    let p (ζ : ℂ) : ℝ × M := G (ζ, s ζ)
    let v' (ζ : ℂ) (x : Fin g → ℂ) : ℂ :=
      pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) x
    φ.symm (s ζ) ≠ c.symm 0 → p ζ ∈ interior Ω → (∀ᶠ ζ' in 𝓝 ζ, σ (p ζ').1 (p ζ').2 = 0) →
    (∀ᶠ x in 𝓝 (p ζ), v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
    (∀ᶠ ζ' in 𝓝 ζ, ∀ w : ℍ[ℝ],
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ', s ζ') ((0 : ℂ), v' ζ' (X (ζ'.re, ζ'.im))) =
        tangentVector e (p ζ') w → η (p ζ').1 (p ζ').2 = derivMap e σ (p ζ') w) →
    ∀ h w : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector e (p ζ) h →
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) ((0 : ℂ), v' ζ
        (linearExpr Φ (complexStructurePath _) (CR.rep ξ) X (ζ.re, ζ.im))) =
          tangentVector e (p ζ) w →
      h * curveOperator he τ P B σ (normalField he τ v σ d foot η) (p ζ).1 (p ζ).2 =
        derivMap e σ (p ζ) w := by
  intro s G p v' hs hp hσ hv hη' h₁ w hh₁ hw
  have hκ : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
  have hζs : ζ ∈ verticalStrip 0 1 :=
    ⟨by nlinarith [hζ.1, hμ.1], by nlinarith [hζ.2, hμ.1]⟩
  have hO : ∀ᶠ ζ' : ℂ in 𝓝 ζ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ'.re ∈ Ioo ε (1 - ε) :=
    (continuous_const.add (continuous_const.mul continuous_re)).continuousAt.eventually
      (isOpen_Ioo.mem_nhds hζ)
  -- the surface near the point
  have hu' : ContinuousAt (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) ζ :=
    (contMDiffAt_stripForm hhol hζs).continuousAt
  have hsc : ContinuousAt s ζ := continuousAt_const.add
    (((contMDiffOn_coordinate hφ hc).continuousOn.continuousAt
      ((isOpen_onePoint hc).mem_nhds hq)).comp (f := fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) hu')
  have hsφ : s ζ ∈ φ.target := by
    obtain ⟨pt, t, hpt, hp, hp', ht⟩ := hq
    rw [show s ζ = c' + coordinate φ c' r _ from rfl, coordinate_eq hpt hp hp' ht,
      add_sub_cancel]
    exact φ.map_source hp
  have hφs : ContinuousAt (fun ζ => φ.symm (s ζ)) ζ := (φ.continuousAt_symm hsφ).comp hsc
  have hpc : ContinuousAt p ζ :=
    (F.contMDiffAt_pageMap_narrowPoint hε (x := (ζ, φ.symm (s ζ))) ⟨hζ, hs⟩
      fun x hx hx' => (hF x hx hx').1).continuousAt.comp (f := fun ζ => (ζ, φ.symm (s ζ)))
        (continuousAt_id.prodMk hφs)
  obtain ⟨δ, hδ, hδ'⟩ := nhds_basis_closedBall.eventually_iff.1
    (hO.and ((hu'.eventually ((isOpen_onePoint hc).mem_nhds hq)).and ((hφs.eventually_ne hs).and
      ((hpc.eventually (isOpen_interior.mem_nhds hp)).and (hσ.and
        (hpc.eventually (eventually_eventually_nhds.2 hv)))))))
  -- the chart of the surface
  obtain ⟨K, hK⟩ := F.exists_uprightChart hε hF ha hb hu h hhol hξ hca hz
  obtain ⟨K', hK⟩ := hK φ hφ c' r hc ({μ} ×ˢ closedBall ζ δ)
    (isCompact_singleton.prod (isCompact_closedBall _ _)) (by
      rintro ⟨_, ζ'⟩ ⟨rfl, hζ'⟩
      exact ⟨⟨hμ.1.le, hμ.2⟩, (hδ' hζ').1, (hδ' hζ').2.1, (hδ' hζ').2.2.1⟩)
  obtain ⟨k, k', hk, hk'⟩ := hK hμ.1 hS fun ζ' hζ' => (hδ' hζ'.2).2.2.2
  have hi : interior {ζ' | (μ, ζ') ∈ ({μ} ×ˢ closedBall ζ δ : Set (ℝ × ℂ))} ∈ 𝓝 ζ :=
    interior_mem_nhds.2 (mem_of_superset (closedBall_mem_nhds ζ hδ) fun ζ' hζ' => ⟨rfl, hζ'⟩)
  -- the velocity
  have hqs : (ζ.re, ζ.im) ∈ openStrip := ⟨hζs, mem_univ _⟩
  let M' (a : ℝ × ℝ) : ℂ := pointVelocity Φ φ c' r (a, CR.rep ξ a) (X a)
  have hM : ContDiffAt ℝ ∞ M' (ζ.re, ζ.im) := by
    have h₂ : strip ∈ 𝓝 (ζ.re, ζ.im) := mem_of_superset (isOpen_openStrip.mem_nhds hqs)
      fun b hb => ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩
    obtain ⟨-, h₃, -⟩ := GLUB.exists_section_of_disc
      (isAlmostComplexPath_complexStructurePath (d := g) (X := SymmetricProductSpace S g)).1
      h.isOpen_source h.contMDiffOn h.isInvertible h.contMDiffOn_inverse h.right_inv hhol
      fun q hq => (hξ.eq_inverse h hq).1
    have h₄ : ContDiffAt ℝ ∞ (CR.rep ξ) (ζ.re, ζ.im) :=
      (h₃.contDiffAt (isOpen_openStrip.mem_nhds hqs)).congr_of_eventuallyEq
        (eventually_of_mem h₂ fun a ha => (hξ.eq_inverse h ha).2.symm)
    have h₅ : ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) ∈ V ∩ Φ ⁻¹' onePoint φ c' r g :=
      ⟨h.subset_source ⟨mem_of_mem_nhds h₂, hξ.mem_ball _⟩, by
        rwa [mem_preimage, ← hξ.2 _ (mem_of_mem_nhds h₂)]⟩
    exact (((contDiffOn_pointVelocity h hφ hc).contDiffAt
      ((h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source
        (isOpen_onePoint hc)).mem_nhds h₅)).comp (ζ.re, ζ.im) (f := fun a => (a, CR.rep ξ a))
        (contDiffAt_id.prodMk h₄)).clm_apply hX.contDiffAt
  let N (ζ : ℂ) : ℂ := v' ζ (X (ζ.re, ζ.im))
  have hN : ContDiffAt ℝ ∞ N ζ := hM.comp ζ equivRealProdCLM.contDiff.contDiffAt
  have hN' (z : ℂ) : fderiv ℝ N ζ z = fderiv ℝ M' (ζ.re, ζ.im) (z.re, z.im) := by
    have h₂ : HasFDerivAt M' (fderiv ℝ M' (ζ.re, ζ.im)) (equivRealProdCLM ζ) :=
      (hM.differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (h₂.comp ζ equivRealProdCLM.hasFDerivAt).fderiv z
  have hηk : ∀ᶠ ζ' in 𝓝 ζ, η (p ζ').1 (p ζ').2 = k ζ' (N ζ') := by
    filter_upwards [hi, hη'] with ζ' hζ' h₂
    obtain ⟨_, -, -, -, h₃, -⟩ := hk' ζ' hζ'
    obtain ⟨w, hw⟩ := surjective_tangentVector (he := he) (p := p ζ')
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ', s ζ') ((0 : ℂ), N ζ'))
    exact (h₂ w hw.symm).trans ((h₃ (N ζ')).2 w hw.symm).symm
  obtain ⟨h₂, -, -, h₃, h₄, -⟩ := hk' ζ (mem_of_mem_nhds hi)
  obtain rfl : h₁ = h₂ := injective_tangentVector he
    (hh₁.symm.trans ((h₃ 1).trans (congrArg (tangentVector e (p ζ)) (by simp))))
  rw [hk.curveOperator_eq η hη hηs hηv N ζ (mem_of_mem_nhds hi) hN hηk, ← (h₄ _).2 w hw,
    ← (h₄ _).1]
  refine congrArg (fun z => h₁ * k' ζ z) (Eq.trans ?_ (congrArg (I * ·)
    (dbar_pointVelocity h hhol hξ hφ hc hqs hq (hX.differentiable (by simp) _))))
  simp [planeOperator, hN', mul_add, ← mul_assoc, M']

end SeibergWitten.HeegaardPlug
