/-
Conormal spinors along the surface of a holomorphic disc in the pages of a plug.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Sheets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TupleChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UprightSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.DualSum

/-!
# Conormal spinors in the pages

The points of the tuples of a holomorphic disc give a surface between the pages of a plug. Forms on
the motions of these tuples, with compact support, are conormal spinors along the surface.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_pageConormal`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold Metric FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff ENNReal Manifold Quaternion RealInnerProductSpace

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

/-- Products of multiples of quaternions. -/
private theorem inner_mul_mul (q a b : ℍ[ℝ]) : ⟪q * a, q * b⟫ = ‖q‖ ^ 2 * ⟪a, b⟫ := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- Real linear forms on the plane are products. -/
private theorem inner_I_mul (l : ℂ →L[ℝ] ℝ) (b : ℂ) :
    ⟪equivRealProdCLM.symm (-l I, l 1), I * b⟫ = l b := by
  have h1 : b = b.re • (1 : ℂ) + b.im • I := by simp
  conv_rhs => rw [h1, map_add, map_smul, map_smul]
  simp [Complex.inner]
  ring

/-- **Conormal spinors in the pages**: a form on the motions of the tuples of a disc is a conormal
spinor along its surface. -/
theorem PlugField.exists_pageConormal (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 (ε / 2)) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R')
    (hσ : ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), s ≠ c.symm 0 →
        let p := F.pageMap (narrowPoint ε μ (ζ, s))
        p ∈ interior Ω → σ p.1 p.2 = 0 ∧
          ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2)
    {w : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport w →
      ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) ∧
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω) :
    ∃ W' N : ℝ → M → ℍ[ℝ], IsTestField univ W' ∧ IsConormal he τ v σ W' ∧ IsTestField univ N ∧
      (∀ t y, imQ (v t y) * N t y = N t y * imQ (direction he τ y)) ∧
      (∀ t y, σ t y = 0 → (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport w →
        ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε μ (ζ, s)) ≠ (t, y)) →
          W' t y = 0 ∧ N t y = 0) ∧
      (∀ Ω' : Set (ℝ × M), (∀ p : ℝ × M, ‖σ p.1 p.2‖ < d → (∃ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport w ∧
        ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε μ (ζ, s)) = foot p) →
          p ∈ Ω') → IsTestField Ω' (spread σ d foot W')) ∧
      (∀ Z : Set (ℝ × M), IsClosed Z → Z ⊆ Ω →
        IsDualValue he τ v σ P B d foot (curveRegion σ d foot Z) W' N 0) ∧
      ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
        (∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
          s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω) →
        F.IsTupleForm ε μ e σ Ψ u ζ (w (ζ.re, ζ.im)) fun p h => h * W' p.1 p.2 := by
  classical
  have hF' : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x := fun x hx hx2 => (hF x hx hx2).1
  set q : ℂ → SymmetricProductSpace S g := fun ζ => stripForm u (ζ.re, ζ.im)
  let N : Set ℂ := {ζ | ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)}
  have hN : IsOpen N := isOpen_Ioo.preimage (by fun_prop)
  have hNs {ζ : ℂ} (hζ : ζ ∈ N) : ζ ∈ verticalStrip 0 1 := by
    have h0 := hε.2
    have h1 := hμ.1
    constructor <;> nlinarith [hζ.1, hζ.2]
  have hqs {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) : ContinuousAt q ζ :=
    (contMDiffAt_stripForm hhol hζ).continuousAt
  let A : Set ℂ := {ζ | (ζ.re, ζ.im) ∈ tsupport w}
  have hA : IsCompact A := equivRealProdCLM.toHomeomorph.isCompact_preimage.2 hwc
  obtain ⟨n, U, K₀, χ, φ, c₀, r₀, hU, -, hχ1, -, hφ⟩ := exists_sheets (z₀ := c.symm 0) (q := q)
    (fun ζ hζ => (hqs hζ).continuousWithinAt) hA fun ζ hζ => ⟨hNs (hws ζ hζ).1, (hws ζ hζ).2.1,
      fun hc => ((hws ζ hζ).2.2 _ hc).1 rfl⟩
  let s (i : Fin n) (j : Fin g) (ζ : ℂ) : S :=
    (φ i j).symm (c₀ i j + coordinate (φ i j) (c₀ i j) (r₀ i j) (q ζ))
  let p (i : Fin n) (j : Fin g) (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, s i j ζ))
  have hφ1 {i : Fin n} {ζ : ℂ} (hζ : ζ ∈ U i) (j : Fin g) :
      q ζ ∈ onePoint (φ i j) (c₀ i j) (r₀ i j) g := ((hφ i).2 ζ hζ).2.2.2.1 j
  have hs {i : Fin n} {ζ : ℂ} (hζ : ζ ∈ U i) (j : Fin g) : s i j ζ ∈ points (q ζ) ∧
      s i j ζ ≠ c.symm 0 := by
    obtain ⟨t, h1, -⟩ := exists_points_eq_cons_coordinate (hφ1 hζ j) rfl
    have h2 : s i j ζ ∈ points (q ζ) := h1 ▸ Multiset.mem_cons_self _ _
    exact ⟨h2, fun h3 => ((hφ i).2 ζ hζ).2.1 (h3 ▸ h2)⟩
  have hp {i : Fin n} {ζ : ℂ} (hζ : ζ ∈ U i ∩ N) (j : Fin g) : ContinuousAt (p i j) ζ := by
    have h1 := (contMDiffOn_coordinate ((hφ i).1 j).1 ((hφ i).1 j).2).continuousOn.continuousAt
      ((isOpen_onePoint ((hφ i).1 j).2).mem_nhds (hφ1 hζ.1 j))
    obtain ⟨t, k1, k2, k3, k4⟩ := exists_points_eq_cons_coordinate (hφ1 hζ.1 j) rfl
    have h2 : ContinuousAt (s i j) ζ := by
      refine ((φ i j).continuousAt_symm ?_).comp
        (f := fun ζ => c₀ i j + coordinate (φ i j) (c₀ i j) (r₀ i j) (q ζ))
          (continuousAt_const.add (h1.comp (hqs (hNs hζ.2))))
      rw [coordinate_eq k1 k2 k3 k4, add_sub_cancel]
      exact (φ i j).map_source k2
    exact (F.contMDiffAt_pageMap_narrowPoint (x := (ζ, s i j ζ)) hε ⟨hζ.2, (hs hζ.1 j).2⟩
      hF').continuousAt.comp (f := fun ζ => (ζ, s i j ζ)) (continuousAt_id.prodMk h2)
  let O (i : Fin n) : Set ℂ := {ζ ∈ U i ∩ N | ∀ j, p i j ζ ∈ interior Ω}
  have hO (i : Fin n) : IsOpen (O i) := by
    refine isOpen_iff_eventually.2 fun ζ hζ => ?_
    filter_upwards [((hU i).1.inter hN).mem_nhds hζ.1, eventually_all.2 fun j =>
      (hp hζ.1 j).eventually_mem (isOpen_interior.mem_nhds (hζ.2 j))] with ζ' h1 h2 using ⟨h1, h2⟩
  have hK (i : Fin n) := exists_compact_between
    ((hU i).2.2.2.hasCompactSupport.isCompact.inter_right hA.isClosed) (hO i) (fun ζ hζ =>
      ⟨⟨(hU i).2.2.2.tsupport_subset hζ.1, (hws ζ hζ.2).1⟩, fun j => ((hws ζ hζ.2).2.2 _
        (hs ((hU i).2.2.2.tsupport_subset hζ.1) j).1).2⟩)
  choose K hKc hKχ hKO using hK
  have hinj {i : Fin n} {ζ ζ' : ℂ} (hζ : ζ ∈ K i) (hζ' : ζ' ∈ N) {s' : S} (hs' : s' ≠ c.symm 0)
      (j : Fin g) (hpp : p i j ζ = F.pageMap (narrowPoint ε μ (ζ', s'))) :
      ζ = ζ' ∧ s i j ζ = s' := by
    have h1 := (hKO i hζ).1
    exact Prod.ext_iff.1 (F.pageMap_narrowPoint_inj (x := (ζ, _)) (y := (ζ', _)) hε
      ⟨h1.2, (hs h1.1 j).2⟩ hμ.1 ⟨hζ', hs'⟩ hpp)
  -- the charts of the surface
  obtain ⟨_, hC⟩ := F.exists_uprightDualChart hε hF ha hb hu h hhol hξ hca hz
  have hk (j : Fin n × Fin g) : ∃ (K' : ℝ) (k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (α : ℂ → ℝ),
      IsCurveChart he τ v σ P B d foot K' (interior (K j.1)) (p j.1 j.2) k k'
        (fun _ => .mul ℝ ℂ I) (fun _ => -.id ℝ ℂ) (fun _ => 0) ∧
      IsDualChart he τ v σ d foot Ω K' (interior (K j.1)) (p j.1 j.2) k k' α ∧
      ∀ ζ ∈ interior (K j.1), ∀ (W' : ℝ → M → ℍ[ℝ]) (l : (Fin g → ℂ) →L[ℝ] ℝ), (∀ b : ℂ,
        ⟪W' (p j.1 j.2 ζ).1 (p j.1 j.2 ζ).2, k' ζ (I * b)⟫ * α ζ =
          l (pointMotion Ψ u (φ j.1 j.2) (c₀ j.1 j.2) (r₀ j.1 j.2) (ζ.re, ζ.im) b)) →
        F.IsPointForm ε μ e σ Ψ u (φ j.1 j.2) (c₀ j.1 j.2) (r₀ j.1 j.2) ζ l
          fun p h => h * W' p.1 p.2 := by
    obtain ⟨K', hK'⟩ := hC _ ((hφ j.1).1 j.2).1 _ _ ((hφ j.1).1 j.2).2 ({μ} ×ˢ K j.1)
      (isCompact_singleton.prod (hKc j.1)) (by
        rintro ⟨_, ζ⟩ ⟨rfl, hζ⟩
        have h1 := (hKO _ hζ).1
        exact ⟨⟨hμ.1.le, hμ.2⟩, h1.2, hφ1 h1.1 j.2, (hs h1.1 j.2).2⟩)
    obtain ⟨k, k', α, hk, hk', hk2⟩ := hK' hμ.1 hS (fun ζ hζ => by
      have h1 := hKO _ hζ.2
      exact ⟨h1.2 j.2, hσ ζ h1.1.2 _ (hs h1.1.1 j.2).1 (hs h1.1.1 j.2).2 (h1.2 j.2)⟩)
    have h1 : {ζ | (μ, ζ) ∈ ({μ} : Set ℝ) ×ˢ K j.1} = K j.1 := by
      ext
      simp
    rw [h1] at hk hk' hk2
    refine ⟨K', k, k', α, hk, hk', fun ζ hζ W' l hl => ?_⟩
    obtain ⟨h₀, hα, -, -, h2, h3, -⟩ := hk2 ζ hζ
    intro b h₁ w₁ hh hw₁
    obtain rfl : h₀ = h₁ := by simpa using injective_tangentVector he ((h2 1).symm.trans hh)
    have h4 := (h3 b).1.trans ((h3 b).2 w₁ hw₁)
    refine Eq.trans ?_ (hl b)
    rw [hα, mul_comm, ← inner_mul_mul, h4]
  choose K' k k' α hk hk' hkW using hk
  -- the form in the charts
  let l (j : Fin n × Fin g) (ζ : ℂ) : ℂ →L[ℝ] ℝ := (w (ζ.re, ζ.im)).comp
    (pointMotion Ψ u (φ j.1 j.2) (c₀ j.1 j.2) (r₀ j.1 j.2) (ζ.re, ζ.im))
  let f (j : Fin n × Fin g) (ζ : ℂ) : ℂ :=
    χ j.1 ζ • equivRealProdCLM.symm (-l j ζ I, l j ζ 1)
  have hf (j : Fin n × Fin g) (ζ b : ℂ) : ⟪f j ζ, I * b⟫ = χ j.1 ζ * l j ζ b := by
    rw [real_inner_smul_left, inner_I_mul]
  have hfA (j : Fin n × Fin g) : tsupport (f j) ⊆ tsupport (χ j.1) ∩ A := by
    refine subset_inter (tsupport_smul_subset_left _ _) (closure_minimal (fun ζ hζ =>
      subset_tsupport _ fun h0 => hζ ?_) hA.isClosed)
    simp [f, l, h0]
  have hft (j : Fin n × Fin g) : IsPlaneTest (interior (K j.1)) (f j) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun ζ => ?_, ((hU j.1).2.2.2.hasCompactSupport.isCompact.inter
      hA).of_isClosed_subset (isClosed_tsupport _) (hfA j), (hfA j).trans (hKχ j.1)⟩
    by_cases hζ : ζ ∈ tsupport (f j)
    · have h1 := (hKO _ (interior_subset (hKχ _ (hfA j hζ)))).1
      have h2 : ContDiff ℝ ∞ fun ζ : ℂ => (ζ.re, ζ.im) := equivRealProdCLM.contDiff
      have h3 : (ζ.re, ζ.im) ∈ openStrip := ⟨hNs h1.2, mem_univ _⟩
      have h4 : {q ∈ openStrip | stripForm u q ∈ onePoint (φ j.1 j.2) (c₀ j.1 j.2) (r₀ j.1 j.2) g} ∈
          𝓝 (ζ.re, ζ.im) := inter_mem (isOpen_openStrip.mem_nhds h3)
        (((StripDisc.continuousOn_stripForm u).continuousAt (mem_of_superset
          (isOpen_openStrip.mem_nhds h3) openStrip_subset_strip)).eventually
            ((isOpen_onePoint ((hφ j.1).1 j.2).2).mem_nhds (hφ1 h1.1 j.2)))
      have h5 : ContDiffAt ℝ ∞ (l j) ζ := (hw.comp h2).contDiffAt.clm_comp
        (((contDiffOn_pointMotion h hsm hξ ((hφ j.1).1 j.2).1
          ((hφ j.1).1 j.2).2).contDiffAt h4).comp ζ h2.contDiffAt)
      exact (hU j.1).2.2.2.contDiff.contDiffAt.smul
        (equivRealProdCLM.symm.contDiff.contDiffAt.comp ζ
          ((h5.clm_apply contDiffAt_const).neg.prodMk (h5.clm_apply contDiffAt_const)))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hζ)
  have hfK {j : Fin n × Fin g} {ζ : ℂ} (hζ : ζ ∈ tsupport (f j)) : ζ ∈ interior (K j.1) :=
    hKχ _ (hfA j hζ)
  -- the spinor
  obtain ⟨W', N', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hS.exists_conormal_of_charts hk' hk
    (fun _ => ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const⟩) (fun j =>
      ⟨fun ζ hζ => (hp (hKO _ (interior_subset hζ)).1 j.2).continuousWithinAt,
        fun ζ hζ => interior_subset ((hKO _ (interior_subset hζ)).2 j.2)⟩) hft
  have hfs {j : Fin n × Fin g} {ζ : ℂ} (hζ : ζ ∈ tsupport (f j)) :
      (ζ.re, ζ.im) ∈ tsupport w ∧ s j.1 j.2 ζ ∈ points (q ζ) :=
    ⟨(hfA j hζ).2, (hs (hKO _ (interior_subset (hfK hζ))).1.1 j.2).1⟩
  have hfp (j : Fin n × Fin g) {t : ℝ} {y : M} (hty : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport w →
      ∀ s ∈ points (q ζ), F.pageMap (narrowPoint ε μ (ζ, s)) ≠ (t, y)) :
      (t, y) ∉ p j.1 j.2 '' tsupport (f j) := by
    rintro ⟨ζ, hζ, h10⟩
    exact hty ζ (hfs hζ).1 _ (hfs hζ).2 h10
  refine ⟨fun t y => ∑ j, W' j t y, N', h1, h2, h3, h4, fun t y h0 hty =>
    ⟨Finset.sum_eq_zero fun j _ => h5 j t y h0 (hfp j hty), h6 t y h0 fun j => hfp j hty⟩,
    fun Ω' hΩ' => h8 Ω' fun z hz hzj => hΩ' z hz ?_, h9, fun ζ hζ hζs => ?_⟩
  · obtain ⟨j, ζ, hζ, h10⟩ := hzj
    exact ⟨ζ, (hfs hζ).1, _, (hfs hζ).2, h10⟩
  refine PlugField.isTupleForm_iff.2 fun φ' hφ' c' r' hc' hq' hs' => ?_
  set s' := φ'.symm (c' + coordinate φ' c' r' (stripForm u (ζ.re, ζ.im)))
  have hs1 : s' ∈ points (q ζ) := by
    obtain ⟨t, h10, -⟩ := exists_points_eq_cons_coordinate hq' rfl
    exact h10 ▸ Multiset.mem_cons_self _ _
  have hterm (j : Fin n × Fin g) : F.IsPointForm ε μ e σ Ψ u φ' c' r' ζ
      (if s j.1 j.2 ζ = s' then χ j.1 ζ • w (ζ.re, ζ.im) else 0) fun p h => h * W' j p.1 p.2 := by
    by_cases hj : ζ ∈ interior (K j.1) ∧ s j.1 j.2 ζ = s'
    · rw [if_pos hj.2]
      refine (hkW j ζ hj.1 (W' j) _ fun b => ?_).congr_chart hε hF' h hξ hμ.1 hζ hφ' hc'
        ((hφ j.1).1 j.2).1 ((hφ j.1).1 j.2).2 hq' (hφ1 (hKO _ (interior_subset hj.1)).1.1 j.2)
        hj.2.symm hs'
      rw [h7 j ζ hj.1, hf]
      rfl
    · have h10 : W' j (F.pageMap (narrowPoint ε μ (ζ, s'))).1
          (F.pageMap (narrowPoint ε μ (ζ, s'))).2 = 0 := by
        refine h5 j _ _ (hσ ζ hζ s' hs1 hs' (hζs s' hs1).2).1 ?_
        rintro ⟨ζ', hζ', h11⟩
        obtain ⟨rfl, h12⟩ := hinj (interior_subset (hfK hζ')) hζ hs' j.2 h11
        exact hj ⟨hfK hζ', h12⟩
      have h11 : (if s j.1 j.2 ζ = s' then χ j.1 ζ • w (ζ.re, ζ.im) else 0) = 0 := by
        refine ite_eq_right_iff.2 fun h12 => smul_eq_zero.2 ?_
        by_contra! h13
        exact hj ⟨hKχ _ ⟨subset_tsupport _ h13.1, subset_tsupport w h13.2⟩, h12⟩
      rw [h11]
      intro b h₁ w₁ _ _
      exact (congrArg (⟪h₁ * ·, _⟫) h10).trans (by rw [mul_zero, inner_zero_left]; rfl)
  have hsum : ∑ j : Fin n × Fin g, (if s j.1 j.2 ζ = s' then χ j.1 ζ • w (ζ.re, ζ.im) else 0) =
      w (ζ.re, ζ.im) := by
    by_cases hζA : ζ ∈ A
    · refine (Fintype.sum_prod_type _).trans ((Finset.sum_congr rfl fun i _ => ?_).trans
        ((Finset.sum_smul (f := fun i => χ i ζ)).symm.trans (by rw [hχ1 ζ hζA, one_smul])))
      by_cases hi : ζ ∈ U i
      · obtain ⟨-, -, h10, -, h11⟩ := (hφ i).2 ζ hi
        obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 (h11 ▸ hs1)
        refine (Finset.sum_eq_single j (fun j' _ hj' => if_neg fun h12 => hj' ?_) (by simp)).trans
          (if_pos hj)
        exact Multiset.inj_on_of_nodup_map (h11 ▸ h10) _ (Finset.mem_univ _) _ (Finset.mem_univ _)
          (h12.trans hj.symm)
      · have h10 : χ i ζ = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hi ((hU i).2.2.2.tsupport_subset h)
        simp [h10]
    · rw [image_eq_zero_of_notMem_tsupport (f := w) hζA]
      simp
  rw [← hsum]
  intro b h₁ w₁ hh hw₁
  have h10 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hterm j b h₁ w₁ hh hw₁
  beta_reduce at h10 ⊢
  rw [Finset.mul_sum, sum_inner, h10, sum_apply]

end SeibergWitten.HeegaardPlug
