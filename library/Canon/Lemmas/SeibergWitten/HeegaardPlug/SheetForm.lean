/-
Normal fields of the surface of a holomorphic disc, as forms on the motions of its tuples.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TupleForm
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion

/-!
# Normal fields in a sheet

In the pages of a plug a holomorphic disc in a symmetric product gives a surface.  A function with
compact support in coordinates of a sheet of this surface is a normal field of it, and a form on the
motions of the tuples of the disc.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_clockField`: in upright coordinates.
* `SeibergWitten.HeegaardPlug.IsSheetChart.exists_tupleForm`: in other coordinates.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Manifold
open MeasureTheory Metric FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ComplexConjugate ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The area of a part of a holomorphic curve in two coordinate systems. -/
private theorem sqrt_eq_stripArea {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {B : ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    (hB : ∀ a, B (I • a) = imQ v * B a) {t : ℂ × ℂ} {L : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hL : ∀ a, L (a, 0) = (L (a, 0)).1 • t) :
    √(‖B (L (1, 0))‖ ^ 2 * ‖B (L (I, 0))‖ ^ 2 - ⟪B (L (1, 0)), B (L (I, 0))⟫ ^ 2) =
      stripArea L * ‖B t‖ ^ 2 := by
  have h1 (a : ℂ) : B (a • t) = a.re • B t + a.im • (imQ v * B t) := by
    have h2 : a • t = a.re • t + a.im • I • t := by
      conv_lhs => rw [← re_add_im a, add_smul, mul_smul]
      rfl
    rw [h2, map_add, map_smul, map_smul, hB]
  have h2 : ⟪B t, imQ v * B t⟫ = 0 := by
    have h2 := inner_imQ_mul v (B t) (B t)
    rw [real_inner_comm] at h2
    linarith
  have h3 : ‖imQ v * B t‖ = ‖B t‖ := by rw [norm_mul, LargeField.norm_imQ hv, one_mul]
  have h4 (a b : ℂ) : ⟪B (a • t), B (b • t)⟫ = (conj a * b).re * ‖B t‖ ^ 2 := by
    rw [h1, h1]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h2, h3, real_inner_comm (B t) (imQ v * B t)]
    simp
    ring
  have h5 (a b : ℂ) : (conj a * a).re * (conj b * b).re - (conj a * b).re ^ 2 =
      (conj a * b).im ^ 2 := by
    simp
    ring
  have h6 : (stripArea L * ‖B t‖ ^ 2) ^ 2 =
      (conj (L (1, 0)).1 * (L (I, 0)).1).im ^ 2 * (‖B t‖ ^ 2) ^ 2 := by
    rw [mul_pow, stripArea, sq_abs]
  rw [← Real.sqrt_sq (mul_nonneg (abs_nonneg _) (sq_nonneg _) : 0 ≤ stripArea L * ‖B t‖ ^ 2), h6,
    hL 1, hL I, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h4, h4, h4, ← hL 1,
    ← hL I, ← h5]
  congr 1
  ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- A form along the disc that is given by a function on a sheet gives a normal field. -/
private theorem IsSheetChart.exists_normalField (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) {N₀ : Set (ℂ × ℂ)}
    {G₀ : ℂ × ℂ → ℂ × S} {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hG : IsSheetChart (fun ζ => stripForm u (ζ.re, ζ.im)) N₀ G₀ J₀) {f : ℂ → ℂ}
    (hf : IsPlaneTest {z | (z, 0) ∈ N₀} f) {l : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ}
    (hl : IsSheetForm Ψ u N₀ G₀ (tsupport f) f l) {μ : ℝ} (hμ : μ ∈ Ioc 0 (ε / 2))
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R')
    (hσ : ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), s ≠ c.symm 0 →
        let p := F.pageMap (narrowPoint ε μ (ζ, s))
        p ∈ interior Ω → σ p.1 p.2 = 0 ∧
          ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) :
    let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (G₀ x))
    (∀ z ∈ tsupport f, ε - μ + (1 - 2 * ε + 2 * μ) * (G₀ (z, 0)).1.re ∈ Ioo ε (1 - ε) ∧
      (G₀ (z, 0)).2 ≠ c.symm 0 ∧ G₁ (z, 0) ∈ interior Ω) →
    ∃ N : ℝ → M → ℍ[ℝ], IsTestField univ N ∧
      (∀ t y, imQ (v t y) * N t y = N t y * imQ (direction he τ y)) ∧
      (∀ t y, σ t y = 0 → (∀ z ∈ tsupport f, G₁ (z, 0) ≠ (t, y)) → N t y = 0) ∧
      (∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
        (∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
          s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω) →
        F.IsTupleForm ε μ e σ Ψ u ζ (l (ζ.re, ζ.im)) fun p h => ‖h‖ ^ 2 • N p.1 p.2) ∧
      ∀ η : ℝ → M → ℍ[ℝ], IsTestField univ η →
        (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he τ y)) → ∃ h : ℂ → ℂ,
          (∀ z ∈ tsupport f, ∀ h' : ℍ[ℝ],
            mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) ((0 : ℂ), h z) =
              tangentVector e (G₁ (z, 0)) h' →
                η (G₁ (z, 0)).1 (G₁ (z, 0)).2 = derivMap e σ (G₁ (z, 0)) h') ∧
          curveIntegral e σ foot (fun t y => ⟪N t y, η t y⟫) = ∫ z, ⟪f z, h z⟫ := by
  intro G₁ hfG
  have hr (x : ℂ × S) : (narrowPoint ε μ x).1.re = ε - μ + (1 - 2 * ε + 2 * μ) * x.1.re := by
    simp [narrowPoint]
  -- the part of the sheet in the domain
  have h₁ := hG.isComplexChart F (μ := μ) (he := F.isFrame) (v := fun _ => F.field) hε.1 hF
    fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  have hO := h₁.contMDiffOn.continuousOn.isOpen_inter_preimage h₁.isOpen
    (isOpen_interior : IsOpen (interior Ω))
  have hc₀ : Continuous fun z : ℂ => (z, (0 : ℂ)) := by fun_prop
  obtain ⟨Q, hQ, hfQ, hQO⟩ := exists_compact_between hf.hasCompactSupport (hO.preimage hc₀)
    fun z hz => ⟨⟨hf.tsupport_subset hz, (hr _).symm ▸ (hfG z hz).1, (hfG z hz).2.1⟩,
      (hfG z hz).2.2⟩
  obtain ⟨K, hK, h₂⟩ := hG.exists_isSurfaceChart_of_isCompact F hε (Q := {μ} ×ˢ Q)
    (isCompact_singleton.prod hQ) (fun y hy => by
      obtain ⟨h3, h4⟩ := (hQO hy.2).1
      obtain rfl : y.1 = μ := hy.1
      exact ⟨hμ.1.le, h3, h4⟩) hF
  have hQσ {z : ℂ} (hz : z ∈ interior Q) : (G₁ (z, 0) ∈ interior Ω ∧
      σ (G₁ (z, 0)).1 (G₁ (z, 0)).2 = 0) ∧
      ∀ᶠ x in 𝓝 (G₁ (z, 0)), v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2 := by
    obtain ⟨⟨h3, h4, h5⟩, h6⟩ := hQO (interior_subset hz)
    obtain ⟨h7, h8⟩ := hσ (G₀ (z, 0)).1 (hr _ ▸ h4) _ (hG.mem_points z h3) h5 h6
    exact ⟨⟨h6, h7⟩, h8⟩
  let E (z : ℂ) : ℂ →L[ℝ] ℍ[ℝ] := (boxQuaternion F.isFrame G₁ (z, 0)).comp (.inr ℝ ℂ ℂ)
  have h₃ : IsSurfaceChart he v K (interior Q) (fun z => G₁ (z, 0)) E (curveLead J₀) (curveTurn J₀)
      (curveTerm J₀) := by
    have h3 := h₂ (μ := μ) (he := F.isFrame) (v := fun _ => F.field)
      fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩
    have h4 : {z | (μ, z) ∈ ({μ} : Set ℝ) ×ˢ Q} = Q := by
      ext
      simp
    rw [h4] at h3
    exact h3.congr_field fun z hz => (hQσ hz).2
  obtain ⟨k', -, hk'⟩ := h₃.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK
    fun z hz => (hQσ hz).1
  obtain ⟨α, hα⟩ := h₃.exists_isDualChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK (fun z hz => (hQσ hz).1) hk'
  have hp {z : ℂ} (hz : z ∈ interior Q) := h₃.isCurvePoint hS.contMDiff_field hS.field_ne_zero
    hS.contMDiff hS.dotProduct_self hS.isNormalSection (fun z hz => (hQσ hz).1) hz
  obtain ⟨N, h4, h5, h6, h7⟩ := hα.exists_normal f ⟨hf.contDiff, hf.hasCompactSupport, hfQ⟩
  have hev {z : ℂ} (hz : z ∈ interior Q) (w : ℍ[ℝ]) :
      tangentVector F.frame (G₁ (z, 0)) w = tangentVector e (G₁ (z, 0)) w := by
    simp only [tangentVector, (hQσ hz).2.self_of_nhds.2]
    rfl
  have hE {z : ℂ} (hz : z ∈ interior Q) (x : ℂ) :
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) ((0 : ℂ), x) =
        tangentVector e (G₁ (z, 0)) (E z x) := by
    refine (boxDeriv_eq_mfderiv ((h₁.contMDiffOn.contMDiffAt (h₁.isOpen.mem_nhds
      (hQO (interior_subset hz)).1)).mdifferentiableAt (by simp)) _).symm.trans ?_
    exact (tangentVector_boxQuaternion G₁ (z, 0) (0, x)).symm.trans (hev hz _)
  refine ⟨N, h4, h5, fun t y h0 hty => h6 t y h0 ?_, fun ζ hζ hζp => ?_, fun η hη hηv => ?_⟩
  · rintro ⟨z, hz, hzt⟩
    exact hty z hz hzt
  · intro φ hφ c' r hc hq s G p hpc x h w hh hw
    change ⟪‖h‖ ^ 2 • N (p ζ).1 (p ζ).2, derivMap e σ (p ζ) w⟫ = _
    have hζ' : ζ ∈ verticalStrip 0 1 := by
      have h8 : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
      constructor
      · exact pos_of_mul_pos_right (by linarith [hζ.1, hμ.1]) h8.le
      · exact lt_of_mul_lt_mul_left (by linarith [hζ.2, hμ.1]) h8.le
    obtain ⟨B', t, hB1, hB, -, hBt, hBz⟩ := hG.exists_vectors F hε hF hhol hζ' hζ hφ hc hq hpc
    obtain ⟨t', ht', -⟩ := exists_points_eq_cons_coordinate hq (p := φ.symm (s ζ)) rfl
    have hmem : φ.symm (s ζ) ∈ points (stripForm u (ζ.re, ζ.im)) :=
      ht' ▸ Multiset.mem_cons_self _ _
    obtain ⟨h8, h9⟩ := hl ζ hζ' φ hφ c' r hc hq x
    by_cases hz : ∃ z ∈ tsupport f, G₀ (z, 0) = (ζ, φ.symm (s ζ))
    swap
    · push Not at hz
      have h10 : N (p ζ).1 (p ζ).2 = 0 := by
        refine h6 _ _ (hσ ζ hζ _ hmem hpc (hζp _ hmem).2).1 ?_
        rintro ⟨z, hz1, hz2⟩
        exact hz z hz1 (F.pageMap_narrowPoint_inj hε ⟨(hfG z hz1).1, (hfG z hz1).2.1⟩ hμ.1
          ⟨hζ, hpc⟩ hz2)
      rw [h10, smul_zero, inner_zero_left]
      exact (h8 hz).symm
    obtain ⟨z, hzf, hz⟩ := hz
    have hzN : (z, 0) ∈ N₀ := hf.tsupport_subset hzf
    have hzQ := hfQ hzf
    obtain ⟨hLi, hL0, hLt, hG₁, hG₁'⟩ := hBz z hzN hz
    have h10 := h9 z hzN hz
    set L := fderiv ℝ (fun x => ((G₀ x).1, φ (G₀ x).2)) (z, 0)
    have hG₁z : G₁ (z, 0) = p ζ := congrArg (fun y => F.pageMap (narrowPoint ε μ y)) hz
    have hev' (w : ℍ[ℝ]) : tangentVector F.frame (p ζ) w = tangentVector e (p ζ) w :=
      hG₁z ▸ hev hzQ w
    obtain rfl : h = B' t := injective_tangentVector he (hh.symm.trans (hBt.trans (hev' _)))
    obtain rfl : w = B' (0, x) := injective_tangentVector he (hw.symm.trans ((hB _).trans
      (hev' _)))
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective (f := (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hLi
      (0, x)
    have hM (a : ℂ × ℂ) : surfaceMap he (fun z => G₁ (z, 0)) E z a = B' (L a) := by
      have h11 : surfaceMap he (fun z => G₁ (z, 0)) E z (a.1, 0) = B' (L (a.1, 0)) := by
        refine injective_tangentVector he (p := G₁ (z, 0)) ((h₃.mfderiv_eq hzQ a.1).symm.trans ?_)
        rw [hG₁z, ← hev']
        exact hG₁ a.1
      have h12 : E z a.2 = B' (L (0, a.2)) := by
        refine injective_tangentVector he (p := G₁ (z, 0)) ((hE hzQ a.2).symm.trans ?_)
        rw [hG₁z, ← hev']
        exact hG₁' _
      have h13 : surfaceMap he (fun z => G₁ (z, 0)) E z a =
          surfaceMap he (fun z => G₁ (z, 0)) E z (a.1, 0) + E z a.2 := by simp [surfaceMap]
      rw [h13, h11, h12, ← map_add, ← map_add]
      simp
    have h11 : derivMap e σ (G₁ (z, 0)) (B' (0, x)) = derivMap e σ (G₁ (z, 0)) (E z y.2) := by
      rw [← show L y = (0, x) from hy, ← hM, (hp hzQ).apply_eq, chartNormal, surfaceMap,
        ContinuousLinearMap.coprod_comp_inr]
      rfl
    have hv : F.field (p ζ).2 ⬝ᵥ F.field (p ζ).2 = 1 := by
      rw [← hG₁z, ← (hQσ hzQ).2.self_of_nhds.1]
      exact hS.dotProduct_self _ _
    have h12 : α z = stripArea L * ‖B' t‖ ^ 2 := by
      refine (hα.density_eq z hzQ _ _ (h₃.mfderiv_eq hzQ 1) (h₃.mfderiv_eq hzQ I)).trans ?_
      rw [hM, hM]
      exact sqrt_eq_stripArea hv hB1 hLt
    have h13 := h7 z hzQ y.2
    have h14 := h10 y hy
    refine mul_left_cancel₀ (stripArea_ne_zero hL0) (Eq.trans ?_ h14.symm)
    rw [← h13, h12, real_inner_smul_left, ← hG₁z, h11, ← mul_assoc]
    exact mul_comm _ _
  · have h8 (z : ℂ) (hz : z ∈ interior Q) : ∃ x : ℂ,
        derivMap e σ (G₁ (z, 0)) (E z x) = η (G₁ (z, 0)).1 (G₁ (z, 0)).2 := by
      obtain ⟨x, -, hx⟩ := (hp hz).exists_chartNormal_eq (hηv _ _)
      rw [chartNormal, surfaceMap, ContinuousLinearMap.coprod_comp_inr] at hx
      exact ⟨x.2, hx⟩
    choose! h hh using h8
    refine ⟨h, fun z hz h' hz' => ?_, ?_⟩
    · rw [← hh z (hfQ hz), injective_tangentVector he ((hE (hfQ hz) _).symm.trans hz')]
    · rw [hα.curveIntegral_eq (fun t y => ⟪N t y, η t y⟫) (h4.1.continuous.inner hη.1.continuous) _
        hf.hasCompactSupport hfQ fun t y h0 hN => by_contra fun h => hN (by
          rw [h6 t y h0 h, inner_zero_left])]
      refine (setIntegral_congr_fun (isClosed_tsupport f).measurableSet fun z hz => ?_).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => ⟪f z, h z⟫) fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_left])
      rw [← hh z (hfQ hz)]
      exact h7 z (hfQ hz) (h z)

/-- **Normal fields in an upright sheet**: a function on the strip is a normal field along one sheet
of the surface of a disc, and a form on the motions of the tuples. -/
theorem PlugField.exists_clockField (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) {μ : ℝ} (hμ : μ ∈ Ioc 0 (ε / 2))
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R')
    (hσ : ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), s ≠ c.symm 0 →
        let p := F.pageMap (narrowPoint ε μ (ζ, s))
        p ∈ interior Ω → σ p.1 p.2 = 0 ∧
          ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ}
    (hc' : closedBall c' r ⊆ φ.target) {f : ℂ → ℂ} :
    let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
    let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (x.1, φ.symm (s x.1 + x.2)))
    IsPlaneTest {ζ | ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) ∧
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g ∧ φ.symm (s ζ) ≠ c.symm 0 ∧
        G₁ (ζ, 0) ∈ interior Ω} f →
    ∃ N : ℝ → M → ℍ[ℝ], IsTestField univ N ∧
      (∀ t y, imQ (v t y) * N t y = N t y * imQ (direction he τ y)) ∧
      (∀ t y, σ t y = 0 → (∀ z ∈ tsupport f, G₁ (z, 0) ≠ (t, y)) → N t y = 0) ∧
      (∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
        (∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
          s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω) →
        F.IsTupleForm ε μ e σ Ψ u ζ ((innerSL ℝ (f ζ)).comp
          (pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))))
            fun p h => ‖h‖ ^ 2 • N p.1 p.2) ∧
      ∀ η : ℝ → M → ℍ[ℝ], IsTestField univ η →
        (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he τ y)) → ∃ h : ℂ → ℂ,
          (∀ z ∈ tsupport f, ∀ h' : ℍ[ℝ],
            mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) ((0 : ℂ), h z) =
              tangentVector e (G₁ (z, 0)) h' →
                η (G₁ (z, 0)).1 (G₁ (z, 0)).2 = derivMap e σ (G₁ (z, 0)) h') ∧
          curveIntegral e σ foot (fun t y => ⟪N t y, η t y⟫) = ∫ z, ⟪f z, h z⟫ := by
  intro s G₁ hf
  have hζ {ζ : ℂ} (hζ : ζ ∈ tsupport f) : ζ ∈ verticalStrip 0 1 := by
    obtain ⟨h1, -⟩ := hf.tsupport_subset hζ
    have h2 : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
    constructor
    · exact pos_of_mul_pos_right (by linarith [h1.1, hμ.1]) h2.le
    · exact lt_of_mul_lt_mul_left (by linarith [h1.2, hμ.1]) h2.le
  have hG := isSheetChart_of_onePoint hhol hφ hc'
  refine hG.exists_normalField F hε hF hhol ⟨hf.contDiff, hf.hasCompactSupport, fun z hz => ?_⟩
    (isSheetForm_of_onePoint h hhol hξ hφ hc' fun z hz => ⟨hζ hz, (hf.tsupport_subset hz).2.1⟩) hμ
    hS hσ fun z hz => ?_
  · obtain ⟨-, h1, -⟩ := hf.tsupport_subset hz
    exact ⟨hζ hz, h1, by simpa using (add_coordinate_mem h1).2⟩
  · obtain ⟨h1, -, h2, h3⟩ := hf.tsupport_subset hz
    exact ⟨h1, by simpa [s] using h2, h3⟩

/-- **Normal fields in a sheet** come from forms along the disc that do not depend on the number
`μ`. -/
theorem IsSheetChart.exists_tupleForm (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) {N₀ : Set (ℂ × ℂ)} {G₀ : ℂ × ℂ → ℂ × S}
    {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hG : IsSheetChart (fun ζ => stripForm u (ζ.re, ζ.im)) N₀ G₀ J₀) {f : ℂ → ℂ}
    (hf : IsPlaneTest {z | (z, 0) ∈ N₀} f)
    (hfG : ∀ z ∈ tsupport f, (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧
      (points (stripForm u ((G₀ (z, 0)).1.re, (G₀ (z, 0)).1.im))).Nodup ∧
      c.symm 0 ∉ points (stripForm u ((G₀ (z, 0)).1.re, (G₀ (z, 0)).1.im))) :
    ∃ ψ : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧
      (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport ψ → ∃ z ∈ tsupport f, (G₀ (z, 0)).1 = ζ) ∧
      ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
        {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
        {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, μ ∈ Ioc 0 (ε / 2) →
        IsCurveSetting he τ v Ω σ P B d foot R' →
        (∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
          ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), s ≠ c.symm 0 →
            let p := F.pageMap (narrowPoint ε μ (ζ, s))
            p ∈ interior Ω → σ p.1 p.2 = 0 ∧
              ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
        let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (G₀ x))
        (∀ z ∈ tsupport f, ε - μ + (1 - 2 * ε + 2 * μ) * (G₀ (z, 0)).1.re ∈ Ioo ε (1 - ε) ∧
          G₁ (z, 0) ∈ interior Ω) →
        ∃ N : ℝ → M → ℍ[ℝ], IsTestField univ N ∧
          (∀ t y, imQ (v t y) * N t y = N t y * imQ (direction he τ y)) ∧
          (∀ t y, σ t y = 0 → (∀ z ∈ tsupport f, G₁ (z, 0) ≠ (t, y)) → N t y = 0) ∧
          (∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
            (∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
              s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω) →
            F.IsTupleForm ε μ e σ Ψ u ζ (ψ (ζ.re, ζ.im)) fun p h => ‖h‖ ^ 2 • N p.1 p.2) ∧
          ∀ η : ℝ → M → ℍ[ℝ], IsTestField univ η →
            (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he τ y)) → ∃ h : ℂ → ℂ,
              (∀ z ∈ tsupport f, ∀ h' : ℍ[ℝ],
                mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) ((0 : ℂ), h z) =
                  tangentVector e (G₁ (z, 0)) h' →
                    η (G₁ (z, 0)).1 (G₁ (z, 0)).2 = derivMap e σ (G₁ (z, 0)) h') ∧
              curveIntegral e σ foot (fun t y => ⟪N t y, η t y⟫) = ∫ z, ⟪f z, h z⟫ := by
  obtain ⟨l, h1, h2, h3⟩ := hG.exists_isSheetForm h hhol hξ hf fun z hz =>
    ⟨(hfG z hz).1, (hfG z hz).2.1⟩
  have h4 : ContinuousOn (fun z => (G₀ (z, 0)).1) (tsupport f) := fun z hz =>
    (ContinuousAt.comp (f := fun z : ℂ => (z, (0 : ℂ))) (g := fun x => (G₀ x).1)
      (hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds (hf.tsupport_subset hz))).continuousAt.fst
        (by fun_prop)).continuousWithinAt
  have h5 := (hf.hasCompactSupport.isCompact.image_of_continuousOn h4).image
    equivRealProdCLM.continuous
  have h6 := closure_minimal (s := Function.support l) (fun q hq => by
    exact ⟨⟨q.1, q.2⟩, h2 ⟨q.1, q.2⟩ hq, rfl⟩) h5.isClosed
  refine ⟨l, h1, h5.of_isClosed_subset isClosed_closure h6, fun ζ hζ => ?_,
    fun {μ e he v τ Ω σ P B d foot R'} hμ hS hσ => ?_⟩
  · obtain ⟨w, hw, hwζ⟩ := h6 hζ
    exact equivRealProdCLM.injective hwζ ▸ hw
  · intro G₁ hfc
    exact hG.exists_normalField F hε hF hhol hf h3 hμ hS hσ fun z hz => ⟨(hfc z hz).1,
      fun h0 => (hfG z hz).2.2 (h0 ▸ hG.mem_points z (hf.tsupport_subset hz)), (hfc z hz).2⟩

end SeibergWitten.HeegaardPlug
