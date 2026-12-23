/-
Motions of the tuples of a holomorphic disc near its edges, in the frames of the collars.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscOverPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TupleVelocity

/-!
# Motions of tuples near the edges

Near an edge of a holomorphic disc its tuples have one point in each collar. In the frames of the
collars a motion of the tuples moves each point by one component.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.eq_mk`: the tuples.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_pointVelocity_eq`: the velocities of the points.
-/

open Complex Filter FloerAnalysis FloerAnalysis.BP FloerAnalysis.GenericCurves FloerAnalysis.TR
open HeegaardFloer HeegaardFloer.ClassMaslov Manifold Metric SeibergWitten.DiscSurface Set
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}
  {q : ℂ → SymmetricProductSpace S g}

/-- The coordinate from an edge on is smooth. -/
theorem contDiff_edgeCoord (σ : ℝ) : ContDiff ℝ ∞ (edgeCoord σ) := by
  have h1 : edgeCoord σ = fun z => ((1 / 2 + σ / 2 : ℝ) : ℂ) + reSign (-σ) z := funext fun z => by
    apply Complex.ext
    · simp [edgeCoord, reSign_apply]
      ring
    · simp [edgeCoord, reSign_apply]
  rw [h1]
  exact contDiff_const.add (reSign (-σ)).contDiff

/-- The tuples near the edge of the sign `σ`, whose collars are numbered by `s`. -/
theorem IsDiscPlan.eq_mk (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q f)
    {s : Fin g → Fin g ⊕ Fin g} {σ : ℝ} (hσ : σ ^ 2 = 1) (hs : ∀ j, zeroSign j = σ ↔ ∃ i, s i = j)
    {ζ : ℂ} (hζ : (edgeCoord σ ζ).re ∈ Ioo 0 ℓ) :
    q ζ = SymmetricProductSpace.mk fun i => P (s i) (f (s i) (edgeCoord σ ζ)) := by
  obtain ⟨p, hp⟩ := mk_surjective (q ζ)
  have h0 (i : Fin g) : zeroSign (s i) = σ := (hs _).2 ⟨i, rfl⟩
  have h1 (j : Fin g ⊕ Fin g) (hj : zeroSign j = σ) :
      (⟨1 / 2 + zeroSign j * (1 / 2 - (edgeCoord σ ζ).re), (edgeCoord σ ζ).im⟩ : ℂ) = ζ := by
    rw [hj]
    exact edgeCoord_edgeCoord hσ ζ
  have h2 (i : Fin g) : ∃ k, P (s k) (f (s k) (edgeCoord σ ζ)) = p i := by
    have h3 := (hP.mem_points_iff (s i) _ hζ (p i)).1
    rw [h1 _ (h0 i), ← hp, mem_points_mk] at h3
    obtain ⟨j, hj, h4⟩ := h3 ⟨i, rfl⟩
    obtain ⟨k, rfl⟩ := (hs j).1 (hj.trans (h0 i))
    exact ⟨k, h4⟩
  choose τ hτ using h2
  rcases isEmpty_or_nonempty (Fin g) with hg | ⟨⟨i₀⟩⟩
  · exact hp.symm.trans (congrArg _ (Subsingleton.elim _ _))
  have h3 : Function.Injective p := by
    have h3 := hP.nodup (s i₀) _ hζ
    rwa [h1 _ (h0 i₀), ← hp, nodup_points_mk] at h3
  have h4 : Function.Injective τ := fun i j hij => h3 (by rw [← hτ i, ← hτ j, hij])
  rw [← hp, mk_eq_mk_iff]
  let e := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 h4)
  refine ⟨e.symm, funext fun i => ?_⟩
  have h5 := hτ (e.symm i)
  rwa [show τ (e.symm i) = i from e.apply_symm_apply i] at h5

omit [RiemannSurface S] [Nonempty S] in
/-- The coordinates of a collar in a holomorphic coordinate `φ` of the surface. -/
private theorem exists_collarFactor {δ : ℝ} {P : ℂ → S} {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) : ∃ B : ℂ → ℂ, ∀ z : ℂ, |z.im| < δ →
      P z ∈ φ.source → ContDiffAt ℝ ∞ B z ∧ B z ≠ 0 ∧
        ∀ y, fderiv ℝ (fun z => φ (P z)) z (collarFrame ν z y) = B z * y := by
  refine ⟨fun z => (√(ν (z, 0)).im)⁻¹ * fderiv ℝ (fun z => φ (P z)) z 1, fun z hz hzφ => ?_⟩
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ (P z) := contMDiffAt_of_mem_maximalAtlas hφ hzφ
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (P z) :=
    ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
  have hν0 : 0 < (ν (z, 0)).im := hν.im_pos z 0 hz
  obtain ⟨A, hA⟩ := exists_hasMFDerivAt (h1.mdifferentiableAt (by simp))
  have h3 (v : ℂ) : fderiv ℝ (fun z => φ (P z)) z v = A (discDeriv P z v) := by
    have h3 := (hA.comp z ((hP z hz).1.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact (congrArg (· v) ((mfderiv_eq_fderiv (𝕜 := ℝ)).symm.trans h3) :)
  have hν1 := (Real.sqrt_pos.2 hν0).ne'
  refine ⟨?_, mul_ne_zero (ofReal_ne_zero.2 (inv_ne_zero hν1)) fun h0 => ?_, fun y => ?_⟩
  · have h4 : ContDiffAt ℝ ∞ (fun z => (ν (z, 0)).im) z := by
      have h4 : ContDiffAt ℝ ∞ ν (z, 0) := hν.contDiffOn.contDiffAt
        (((isOpen_lt (by fun_prop) continuous_const : IsOpen {z : ℂ | |z.im| < δ}).prod
          isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
      exact imCLM.contDiff.contDiffAt.comp z (h4.comp z (contDiffAt_id.prodMk contDiffAt_const))
    have h5 : ContDiffAt ℝ ∞ (fun z => φ (P z)) z := (h2.comp z (hP z hz).1).contDiffAt
    have h6 := ofRealCLM.contDiff.contDiffAt.comp z ((h4.sqrt hν0.ne').inv hν1)
    exact h6.mul ((h5.fderiv_right (by simp)).clm_apply contDiffAt_const)
  · have h4 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm (φ (P z)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hzφ))
    have h5 := ((h4.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      ((h2.comp z (hP z hz).1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h6 : φ.symm ∘ φ ∘ P =ᶠ[𝓝 z] P := by
      filter_upwards [(hP z hz).1.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hzφ)]
        with z hz using φ.left_inv hz
    rw [h6.mfderiv_eq] at h5
    have h7 : discDeriv P z 1 = 0 := by
      refine (DFunLike.congr_fun h5 (1 : ℂ)).trans ?_
      refine (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (P z))) ?_).trans (map_zero _)
      rw [mfderiv_eq_fderiv]
      exact h0
    exact one_ne_zero (α := ℂ) ((hP z hz).2 (h7.trans (map_zero (discDeriv P z)).symm))
  · have h4 := hν.discDeriv_apply hz (√(ν (z, 0)).im)⁻¹ y
    refine (h3 _).trans ?_
    beta_reduce
    rw [h3, collarFrame, h4, mul_right_comm, ← smul_eq_mul (_ * y), map_smul, smul_eq_mul]
    ring

/-- **The velocities of the points near an edge**, for motions that are given in the frame of the
collars. The holomorphic coordinate `h` of the point `i` and the factor `k` are as in
`exists_endEdge`. -/
theorem IsDiscPlan.exists_pointVelocity_eq
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {s : Fin g → Fin g ⊕ Fin g} {σ : ℝ} (hσ : σ ^ 2 = 1) (hs : ∀ j, zeroSign j = σ ↔ ∃ i, s i = j)
    {ζ₀ : ℂ} (hζ₀ : (edgeCoord σ ζ₀).re ∈ Ioo 0 ℓ) (i : Fin g) :
    let e := edgeCoord σ
    let Q (ζ : ℂ) : S := P (s i) (f (s i) (e ζ))
    let φ := chartAt ℂ (Q ζ₀)
    ∃ (O : Set ℂ) (h k : ℂ → ℂ) (c' : ℂ) (r : ℝ), IsOpen O ∧ ζ₀ ∈ O ∧ ContDiffOn ℝ ∞ k O ∧
      (∀ ζ ∈ O, (e ζ).re ∈ Ioo 0 ℓ ∧ Q ζ ∈ φ.source ∧ φ (Q ζ) = h ζ ∧ DifferentiableAt ℂ h ζ ∧
        DifferentiableAt ℝ k ζ ∧ k ζ ≠ 0 ∧ ∀ y : ℂ,
          fderiv ℝ (fun z => φ (P (s i) z)) (f (s i) (e ζ))
            (collarFrame (ν (s i)) (f (s i) (e ζ)) (1 * y)) = k ζ * y) ∧
      closedBall c' r ⊆ φ.target ∧ ∀ ζ ∈ O, stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g ∧
        c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)) = h ζ ∧
        ∀ X v : Fin g → ℂ, GLUB.fibreDeriv Φ ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X =
            tupleFrame (fun i => P (s i)) (fun i z => (√(ν (s i) (z, 0)).im)⁻¹)
              (fun i => f (s i) (e ζ)) v →
          pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X = k ζ * v i := by
  intro e Q φ
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  have h0 : zeroSign (s i) = σ := (hs _).2 ⟨i, rfl⟩
  have he (ζ : ℂ) : HasFDerivAt e (reSign (-σ)) ζ := hasFDerivAt_edgeCoord σ ζ
  have hstrip {ζ : ℂ} (hζ : (e ζ).re ∈ Ioo 0 ℓ) : ζ ∈ verticalStrip 0 1 := by
    have h1 := hP.edge_mem_Ioc.2
    have h2 : (e ζ).re = 1 / 2 + σ * (1 / 2 - ζ.re) := rfl
    rw [h2] at hζ
    obtain rfl | rfl := mul_self_eq_one_iff.1 ((sq σ).symm.trans hσ)
    · exact ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
    · exact ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  have hQ {ζ : ℂ} (hζ : (e ζ).re ∈ Ioo 0 ℓ) : Q ζ ∈ points (stripForm u (ζ.re, ζ.im)) := by
    rw [hP.eq_mk hσ hs hζ, mem_points_mk]
    exact ⟨i, rfl⟩
  have him {i : Fin g} {z : ℂ} (hz : z.re ∈ Ioo 0 ℓ) : |(f (s i) z).im| < δ :=
    (hP.norm_le (s i) z hz).1.trans_lt (half_lt_self (hP.edge_mem_Ioc.1.trans_le hP.edge_le))
  have hn : (points (stripForm u (ζ₀.re, ζ₀.im))).Nodup := by
    have h1 := hP.nodup (s i) _ hζ₀
    rwa [h0, show (⟨1 / 2 + σ * (1 / 2 - (e ζ₀).re), (e ζ₀).im⟩ : ℂ) = ζ₀ from
      edgeCoord_edgeCoord hσ ζ₀] at h1
  obtain ⟨r, hr, hc, hq⟩ := exists_mem_onePoint hn (hQ hζ₀) (mem_chart_source ℂ (Q ζ₀))
  have hUo : IsOpen {z : ℂ | z.re ∈ Ioo 0 ℓ} := isOpen_Ioo.preimage continuous_re
  have hf {z : ℂ} (hz : z.re ∈ Ioo 0 ℓ) : ContDiffAt ℝ ∞ (f (s i)) z :=
    (hP.contDiffOn (s i)).contDiffAt (hUo.mem_nhds hz)
  have hQc : ContinuousAt Q ζ₀ := (hP.collar (s i) _ (him hζ₀)).1.continuousAt.comp
    (f := fun ζ => f (s i) (e ζ)) ((hf hζ₀).continuousAt.comp (f := e) (he ζ₀).continuousAt)
  have hφQ : ContinuousAt (fun ζ => ‖φ (Q ζ) - φ (Q ζ₀)‖) ζ₀ :=
    (((φ.continuousAt (mem_chart_source ℂ (Q ζ₀))).comp hQc).sub continuousAt_const).norm
  have hev : ∀ᶠ ζ in 𝓝 ζ₀, (e ζ).re ∈ Ioo 0 ℓ ∧ Q ζ ∈ φ.source ∧ ‖φ (Q ζ) - φ (Q ζ₀)‖ < r ∧
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ (φ (Q ζ₀)) r g :=
    ((he ζ₀).continuousAt.eventually (hUo.mem_nhds hζ₀)).and ((hQc.eventually
      (φ.open_source.mem_nhds (mem_chart_source ℂ (Q ζ₀)))).and ((hφQ.eventually_lt_const
        (by simpa using hr)).and ((hP.contMDiffAt ζ₀ (hstrip hζ₀)).continuousAt.eventually
          ((isOpen_onePoint hc).mem_nhds hq))))
  obtain ⟨O, hO, hOo, hζO⟩ := _root_.eventually_nhds_iff.1 hev
  obtain ⟨B, hB⟩ := exists_collarFactor (hP.isSqueeze (s i))
    (fun z hz => ⟨(hP.collar (s i) z hz).1, (hP.collar (s i) z hz).2.1⟩) hφ
  have hO' {ζ : ℂ} (hζ : ζ ∈ O) : φ (Q ζ) =
      φ (Q ζ₀) + coordinate φ (φ (Q ζ₀)) r (stripForm u (ζ.re, ζ.im)) := by
    obtain ⟨h1, h2, h3, h4⟩ := hO ζ hζ
    rw [coordinate_eq_of_mem h4 (hQ h1) h2 h3, add_sub_cancel]
  refine ⟨O, fun ζ => φ (Q ζ₀) + coordinate φ (φ (Q ζ₀)) r (stripForm u (ζ.re, ζ.im)),
    fun ζ => B (f (s i) (e ζ)), φ (Q ζ₀), r, hOo, hζO, fun ζ hζ => ?_, fun ζ hζ => ?_, hc,
      fun ζ hζ => ⟨(hO ζ hζ).2.2.2, rfl, fun X v hX => ?_⟩⟩
  · obtain ⟨h1, h2, -⟩ := hO ζ hζ
    exact ((hB _ (him h1) h2).1.comp ζ ((hf h1).comp ζ (f := e)
      (contDiff_edgeCoord σ).contDiffAt)).contDiffWithinAt
  · obtain ⟨h1, h2, h3, h4⟩ := hO ζ hζ
    obtain ⟨k1, k2, k3⟩ := hB _ (him h1) h2
    refine ⟨h1, h2, hO' hζ, ?_, ?_, k2, fun y => by rw [one_mul]; exact k3 y⟩
    · have k4 := (((contMDiffOn_coordinate hφ hc).contMDiffAt
        ((isOpen_onePoint hc).mem_nhds h4)).comp ζ (hP.contMDiffAt ζ (hstrip h1))).mdifferentiableAt
          (by simp)
      exact k4.differentiableAt.const_add _
    · exact (k1.differentiableAt (by simp)).comp ζ (((hf h1).differentiableAt (by simp)).comp ζ
        (f := e) (he ζ).differentiableAt)
  · obtain ⟨⟨r', h1, h2⟩, h3⟩ := hξ
    obtain ⟨l1, l2, -, l3⟩ := hO ζ hζ
    have hq' : (ζ.re, ζ.im) ∈ strip := ⟨Ioo_subset_Icc_self (hstrip l1), mem_univ _⟩
    have h4 := h3 _ hq'
    have h5 := hB _ (him l1) l2
    have h6 := pointVelocity_eq_fderiv h (Transverse.mk_mem_source h hq' ((h2 _).trans_lt h1))
      (P := fun i => P (s i)) (z := fun i => f (s i) (e ζ))
      (w := fun i => collarFrame (ν (s i)) (f (s i) (e ζ)) (v i)) (fun i => ?_)
      (h4.symm.trans (hP.eq_mk hσ hs l1)) (X := X) (hX.trans ?_) hφ hc (h4 ▸ l3) (i := i) ?_
    · exact h6.trans (h5.2.2 _)
    · exact (hP.collar (s i) _ (him l1)).1.mdifferentiableAt (by simp)
    · refine congrArg (quotientDeriv SymmetricProductSpace.mk _) (funext fun i => ?_)
      refine Eq.trans ?_ ((hP.isSqueeze (s i)).discDeriv_apply (him l1) _ (v i)).symm
      rfl
    · rw [← h4, ← hO' hζ, φ.left_inv l2]

/-- **Motions near an edge as normal fields**: the points behind the edge go on with the frame
`E₁`. -/
theorem DiscSetting.IsMotionMap.edge_eq
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f) {t : ℝ}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap Φ ξ E π N N')
    {s : Fin g → Fin g ⊕ Fin g} {σ : ℝ} (hσ : σ ^ 2 = 1) (hs : ∀ j, zeroSign j = σ ↔ ∃ i, s i = j)
    {i : Fin g} {z : ℂ} :
    let c₁ : ℝ := 1 - 2 * ε
    let e := edgeCoord σ
    let ζ := (c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ)
    ∀ {p : ℝ × M} {E₁ : ℂ →L[ℝ] ℍ[ℝ]}, (e ζ).re ∈ Ioo 0 ℓ → ζ ∈ E →
      p = F.pageMap (ε + c₁ * z, P (s i) (f (s i) (e ζ))) →
      (∀ {y₀ : S} {O : Set ℂ} {h k : ℂ → ℂ}, IsOpen O →
        (∀ ζ ∈ O, let φ := chartAt ℂ y₀
          (e ζ).re ∈ Ioo 0 ℓ ∧ P (s i) (f (s i) (e ζ)) ∈ φ.source ∧
          φ (P (s i) (f (s i) (e ζ))) = h ζ ∧ DifferentiableAt ℂ h ζ ∧ DifferentiableAt ℝ k ζ ∧
          k ζ ≠ 0 ∧ ∀ y : ℂ, fderiv ℝ (fun z => φ (P (s i) z)) (f (s i) (e ζ))
            (collarFrame (ν (s i)) (f (s i) (e ζ)) (1 * y)) = k ζ * y) →
        ζ ∈ O → MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε (chartAt ℂ y₀))
          (z, h ζ) →
        ∀ y : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε (chartAt ℂ y₀)) (z, h ζ)
          ((0 : ℂ), k ζ * y) = tangentVector D.field.frame p (E₁ y)) →
      π p = ζ ∧ ∀ X v : Fin g → ℂ, GLUB.fibreDeriv Φ ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X =
          tupleFrame (fun i => P (s i)) (fun i z => (√(ν (s i) (z, 0)).im)⁻¹)
            (fun i => f (s i) (e ζ)) v →
        N p X = derivMap D.field.frame D.σ p (E₁ (v i)) := by
  intro c₁ e ζ p E₁ hζ hζE hp hE₁
  obtain ⟨O, h', k, c', r', hO, hζO, -, hk, hc, hv⟩ := hP.exists_pointVelocity_eq h hξ hσ hs hζ i
  obtain ⟨hq, hs', hv⟩ := hv ζ hζO
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = P (s i) (f (s i) (e ζ)) := ⟨_, rfl⟩
  have hφ : chartAt ℂ y₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  rw [← hy₀] at hp
  simp only [e, ← hy₀] at hk hc hq hs' hv
  have hε := hP.mem_Ioc
  have hF (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) :=
    (hP.isProductAt x hx hx').1
  have hc₂ : ((c₁ + 2 * D.μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by
    have := hE.mem_Ioc.1
    linarith [hε.2, show c₁ = 1 - 2 * ε from rfl])
  -- the page
  have hpage (x : ℂ × ℂ) : F.pageChart ε (chartAt ℂ y₀) x = F.pageMap (narrowPoint ε D.μ
      ((c₁ * x.1 + D.μ) / (c₁ + 2 * D.μ : ℝ), (chartAt ℂ y₀).symm x.2)) := by
    refine congrArg F.pageMap (Prod.ext ?_ rfl)
    change (ε : ℂ) + (c₁ : ℝ) * x.1 = ((ε - D.μ : ℝ) : ℂ) +
      (c₁ + 2 * D.μ : ℝ) * ((c₁ * x.1 + D.μ) / (c₁ + 2 * D.μ : ℝ))
    rw [mul_div_cancel₀ _ hc₂, ofReal_sub ε]
    ring
  obtain ⟨-, k1, k2, -⟩ := hk ζ hζO
  rw [show edgeCoord σ ζ = e ζ from rfl, ← hy₀] at k1 k2
  have hs : (chartAt ℂ y₀).symm (h' ζ) = y₀ := by rw [← k2, (chartAt ℂ y₀).left_inv k1]
  have hmem : y₀ ∈ points (stripForm u (ζ.re, ζ.im)) := by
    rw [hP.eq_mk hσ ‹_› hζ, mem_points_mk]
    exact ⟨i, hy₀.symm⟩
  have h0 := (hE.mem_region ζ hζE y₀ hmem).1
  obtain ⟨k3, k4⟩ := mdifferentiableAt_page F hε hF (hE.mem_Ioo ζ hζE) hφ
    (k2 ▸ (chartAt ℂ y₀).map_source k1) (hs.symm ▸ h0)
  have k5 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε (chartAt ℂ y₀))
      (z, h' ζ) := by
    have k5 : DifferentiableAt ℝ (fun x : ℂ × ℂ => ((c₁ * x.1 + D.μ) / (c₁ + 2 * D.μ : ℝ), x.2))
      (z, h' ζ) := by fun_prop
    rw [show F.pageChart ε (chartAt ℂ y₀) = _ from funext hpage]
    exact MDifferentiableAt.comp (z, h' ζ) (f := fun x : ℂ × ℂ =>
      ((c₁ * x.1 + D.μ) / (c₁ + 2 * D.μ : ℝ), x.2)) k3 k5.mdifferentiableAt
  obtain ⟨j1, j2, -⟩ := hm.eq_pageMotion ζ hζE _ hφ c' r' hc hq
  have hp' : p = F.pageMap (narrowPoint ε D.μ (ζ, (chartAt ℂ y₀).symm (h' ζ))) :=
    (hp.trans (congrArg (fun s => F.pageMap (ε + c₁ * z, s)) hs.symm)).trans (hpage (z, h' ζ))
  dsimp only at j1 j2
  rw [hs', ← hp'] at j1 j2
  refine ⟨j1, fun X v hX => ?_⟩
  have k6 := hE₁ hO hk hζO k5 (v i)
  have k7 := derivMap_eq_pageMotion_chart F hε hF (e := D.field.frame)
    D.isDiscSection.isCurveSetting.isNormalSection.contMDiff (hE.mem_Ioo ζ hζE) hφ hq (X := X)
    (w := E₁ (v i)) (Φ := Φ) (ξ := ξ)
  dsimp only at k7
  rw [hs', ← hp', hv X v hX] at k7
  rw [j2]
  refine (k7 (hs.symm ▸ h0) (.inr (Eq.trans ?_ k6))).symm
  have k8 := (k5.hasMFDerivAt.comp (h' ζ) (hasFDerivAt_prodMk_right z (h' ζ)).hasMFDerivAt).mfderiv
  have k9 : (fun y => F.pageMap (narrowPoint ε D.μ (ζ, (chartAt ℂ y₀).symm y))) =
      F.pageChart ε (chartAt ℂ y₀) ∘ fun y => (z, y) := funext fun y => (hpage (z, y)).symm
  rw [k9]
  exact DFunLike.congr_fun k8 (k ζ * v i)

end SeibergWitten.HeegaardPlug
