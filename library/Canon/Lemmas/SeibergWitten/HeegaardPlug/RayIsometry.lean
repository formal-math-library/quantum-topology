/-
Holomorphic curves on the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEdge
import Canon.Lemmas.SeibergWitten.VortexSurface.IsometricSheets

/-!
# Rays are isometric

The surfaces of discs and of slides contain the products of the rays of the handles and the line of
times. These parts are flat. So the coordinate of the strip keeps the norms in mean square there, up
to the factor four, which does not depend on the surface.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.isIsometricSheet_ray`: **rays are isometric**.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsEdgeSheet.isCurveChart_ray`: the surface of a disc has
  such a chart there.
-/

open Complex Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L}

section Ray

variable {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)
  (j : Fin g ⊕ Fin g)

/-- Tangent vectors on the ray of a handle. -/
private theorem tangentVector_ray {r : ℝ} (hr : r ∈ Ioo 0 H.tubeLength) (hB : r < B) (s t : ℝ)
    (v : ℂ × ℝ) : ((s, mfderiv (𝓡 3) (𝓡 3) (N.handle j) (spacePoint (r, 0)) (spacePoint v)) :
      ℝ × EuclideanSpace ℝ (Fin 3)) = tangentVector N.frame (t, N.handle j (spacePoint (r, 0)))
        ⟨s, μ * v.1.re, μ * v.1.im, μ * v.2⟩ := by
  have h1 : ((r : ℂ), (0 : ℝ)) ∈ rayDomain H.tubeLength H.tubeWidth := by
    exact .inr (by simpa [H.tubeWidth_pos] using hr)
  have h2 : spacePoint (r, 0) ∈ ball 0 B :=
    (N.isScaled j).source_eq ▸ N.axis_mem_source j (abs_lt.2 ⟨by linarith [hr.1], hB⟩)
  have h3 := (N.isScaled j).mfderiv_vector h2 ![v.1.re, v.1.im, v.2]
  rw [H.vector_spacePoint h1] at h3
  refine Prod.ext rfl (h3.trans ?_)
  simp [ExactField.vector, tangentVector, Fin.sum_univ_three, smul_smul]

/-- The components of a tangent vector on the ray of a handle. -/
private theorem eq_of_tangentVector_eq {r : ℝ} (hr : r ∈ Ioo 0 H.tubeLength) (hB : r < B)
    {p : ℝ × M} (hp : p.2 = N.handle j (spacePoint (r, 0))) {h : ℍ[ℝ]} {s : ℝ} {v : ℂ × ℝ}
    (hh : tangentVector N.frame p h =
      ((s, mfderiv (𝓡 3) (𝓡 3) (N.handle j) (spacePoint (r, 0)) (spacePoint v)) :
        ℝ × EuclideanSpace ℝ (Fin 3))) : h = ⟨s, μ * v.1.re, μ * v.1.im, μ * v.2⟩ := by
  obtain ⟨t, y⟩ := p
  subst hp
  exact injective_tangentVector (he := N.isFrame) (hh.trans (tangentVector_ray N j hr hB s t v))

/-- Coordinates on the product of the ray and the line of times. -/
private theorem mfderiv_ray {r k s : ℝ} {z : ℂ} (hr : r + k * z.re ∈ Ioo 0 H.tubeLength)
    (hB : r + k * z.re < B) {G : ℂ → ℝ × M} (hG : ∀ᶠ z in 𝓝 z,
      G z = (s * z.im, N.handle j (spacePoint ((r + k * z.re : ℝ), 0)))) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G z ∧ ∀ x : ℂ,
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G z x =
        tangentVector N.frame (G z) ⟨s * x.im, μ * (k * x.re), 0, 0⟩ := by
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (N.handle j) (spacePoint ((r + k * z.re : ℝ), 0)) :=
    (N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt ((N.handle j).open_source.mem_nhds
      (N.axis_mem_source j (abs_lt.2 ⟨by linarith [hr.1], hB⟩)))
  have h2 : HasFDerivAt (fun z : ℂ => s * z.im) (s • imCLM) z := imCLM.hasFDerivAt.const_mul s
  let S : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    isBoundedLinearMap_spacePoint.toContinuousLinearMap
  have h3 : HasFDerivAt (fun z : ℂ => spacePoint ((r + k * z.re : ℝ), 0))
      (S.comp ((ofRealCLM.comp (k • reCLM)).prod 0)) z :=
    S.hasFDerivAt.comp z ((ofRealCLM.hasFDerivAt.comp z
      ((reCLM.hasFDerivAt.const_mul k).const_add r)).prodMk (hasFDerivAt_const 0 z))
  have h4 : ContDiff ℝ ∞ fun z : ℂ => s * z.im := contDiff_const.mul imCLM.contDiff
  have h5 : ContDiff ℝ ∞ fun z : ℂ => spacePoint ((r + k * z.re : ℝ), 0) :=
    isBoundedLinearMap_spacePoint.contDiff.comp ((ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul reCLM.contDiff))).prodMk contDiff_const)
  refine ⟨(h4.contMDiff.contMDiffAt.prodMk
    (h1.comp z h5.contMDiff.contMDiffAt)).congr_of_eventuallyEq hG, fun x => ?_⟩
  have h6 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G z x = ((s * x.im, mfderiv (𝓡 3) (𝓡 3)
      (N.handle j) (spacePoint ((r + k * z.re : ℝ), 0)) (spacePoint ((k * x.re : ℝ), 0))) :
        ℝ × EuclideanSpace ℝ (Fin 3)) :=
    congrArg (fun L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L x)
      ((Filter.EventuallyEq.mfderiv_eq hG).trans (h2.hasMFDerivAt.prodMk
        ((h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp z h3.hasMFDerivAt)).mfderiv)
  refine h6.trans ((tangentVector_ray N j hr hB _ (G z).1 _).trans ?_)
  rw [hG.self_of_nhds]
  simp
  rfl

/-- **Rays are isometric**: a sheet that runs along the ray of a handle and in the time, with the
normal vectors of the ray. -/
theorem AlignedField.isIsometricSheet_ray (hμ : 0 < μ) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {c₁ r k ς : ℝ} (hc : 0 < c₁) (hk : μ * |k| = c₁) (hς : ς ^ 2 = 1) {V : Set ℂ} (hV : IsOpen V)
    {F₁ : ℂ → ℝ × M} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    (hr : ∀ z ∈ V, r + k * z.re ∈ Ioo 0 H.tubeLength ∧ r + k * z.re < B)
    (hF : ∀ z ∈ V, F₁ z = (c₁ * z.im, N.handle j (spacePoint ((r + k * z.re : ℝ), 0))))
    (he : ∀ z ∈ V, ∀ i, e i (F₁ z).2 = N.frame i (F₁ z).2)
    (hE : ∀ z ∈ V, ∀ b : ℂ, tangentVector e (F₁ z) (E z b) = ((0, mfderiv (𝓡 3) (𝓡 3) (N.handle j)
      (spacePoint ((r + k * z.re : ℝ), 0)) (spacePoint ((b.re / μ : ℝ) * I, ς * b.im / μ))) :
        ℝ × EuclideanSpace ℝ (Fin 3))) : IsIsometricSheet e c₁ V F₁ E := by
  have hsq (a : ℍ[ℝ]) : ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
    rw [sq ‖a‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h1 (z : ℂ) (hz : z ∈ V) := mfderiv_ray N j (s := c₁) (hr z hz).1 (hr z hz).2
    ((hV.eventually_mem hz).mono hF)
  have h2 (z : ℂ) (hz : z ∈ V) (h : ℍ[ℝ]) :
      tangentVector N.frame (F₁ z) h = tangentVector e (F₁ z) h := by
    simp only [tangentVector, he z hz]
    rfl
  have h3 (z : ℂ) (hz : z ∈ V) (x : ℂ) : ∃ h : ℍ[ℝ], h.re = c₁ * x.im ∧ h.imI = μ * (k * x.re) ∧
      h.imJ = 0 ∧ h.imK = 0 ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z x = tangentVector e (F₁ z) h :=
    ⟨_, rfl, rfl, rfl, rfl, ((h1 z hz).2 x).trans (h2 z hz _)⟩
  have h4 (z : ℂ) (hz : z ∈ V) (b : ℂ) : (E z b).re = 0 ∧ (E z b).imI = 0 ∧ (E z b).imJ = b.re ∧
      (E z b).imK = ς * b.im := by
    have h4 := eq_of_tangentVector_eq N j (hr z hz).1 (hr z hz).2 (congrArg Prod.snd (hF z hz))
      ((h2 z hz _).trans (hE z hz b))
    rw [h4]
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp <;> field_simp
  refine ⟨hV, fun z hz => (h1 z hz).1.contMDiffWithinAt, fun z hz w hw hzw => ?_, fun z hz => ?_⟩
  · rw [hF z hz, hF w hw, Prod.mk.injEq] at hzw
    have h5 (z : ℂ) (hz : z ∈ V) : spacePoint ((r + k * z.re : ℝ), 0) ∈ (N.handle j).source :=
      N.axis_mem_source j (abs_lt.2 ⟨by linarith [(hr z hz).1.1, (hr z hz).2], (hr z hz).2⟩)
    have h6 := congrArg (· 0) ((N.handle j).injOn (h5 z hz) (h5 w hw) hzw.2)
    have hk0 : k ≠ 0 := fun h0 => hc.ne' (by rw [← hk, h0, abs_zero, mul_zero])
    refine Complex.ext (mul_left_cancel₀ hk0 ?_) (mul_left_cancel₀ hc.ne' hzw.1)
    simpa [spacePoint] using h6
  · obtain ⟨W, a1, a2, a3, a4, hW⟩ := h3 z hz 1
    obtain ⟨W', b1, b2, b3, b4, hW'⟩ := h3 z hz I
    rw [one_re, mul_one] at a2
    rw [one_im, mul_zero] at a1
    rw [I_im, mul_one] at b1
    rw [I_re, mul_zero, mul_zero] at b2
    refine ⟨W, W', hW, hW', ?_, ?_, ?_, fun b => ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) hc.le, hsq, a1, a2, a3, a4, ← hk, mul_pow, mul_pow, sq_abs]
      ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) hc.le, hsq, b1, b2, b3, b4]
      ring
    · simp [Quaternion.inner_def, a1, a3, a4, b2]
    · obtain ⟨c1, c2, c3, c4⟩ := h4 z hz b
      refine ⟨by simp [Quaternion.inner_def, a1, a3, a4, c2],
        by simp [Quaternion.inner_def, b2, b3, b4, c1], ?_⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hsq, c1, c2, c3, c4, ← normSq_eq_norm_sq,
        normSq_apply]
      linear_combination b.im ^ 2 * hς

end Ray

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [Nonempty S] {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
  {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {A : EdgeAxis w d} {j : Fin g ⊕ Fin g}
  {C x₀ x₁ x₂ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ}
  {B : Set ℝ} {m c' : ℂ → ℝ}

omit [T2Space M] [CompactSpace M] in
/-- The surface of a disc on the ray of a handle. -/
private theorem DiscSetting.IsEdgeSheet.isIsometricSheet
    (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) (hx : x₂ ≤ -D.field.delay j / (1 - 2 * ε))
    (hx₂ : A.point ((D.field.delay j + (1 - 2 * ε) * x₂) / D.μ) ≤ H.tubeLength - 1 / 2) :
    IsIsometricSheet D.field.frame (1 - 2 * ε) (edgePart j (x₁ - 8 * D.μ) x₂) F₁ E := by
  have hμ := D.pos
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 1 - 2 * ε := ⟨_, rfl⟩
  have hc0 : 0 < c₁ := by linarith [hP.mem_Ioc.2]
  have hc1 : c₁ ≤ 1 := by linarith [hP.mem_Ioc.1]
  obtain ⟨ς, hς⟩ : ∃ ς : ℝ, ς = zeroSign j := ⟨_, rfl⟩
  have hςς : ς ^ 2 = 1 := by
    rw [hς]
    rcases zeroSign_eq j with h | h <;> simp [h]
  rw [← hc₁] at hx hx₂ ⊢
  -- the points of the ray
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, ∀ x, τ x = (D.field.delay j + c₁ * x) / D.μ := ⟨_, fun _ => rfl⟩
  have hττ (x y : ℝ) : τ x - τ y = c₁ / D.μ * (x - y) := by
    rw [hτ, hτ]
    ring
  have hcμ : 0 < c₁ / D.μ := div_pos hc0 hμ
  rw [← hτ] at hx₂
  have h1 : A.point (τ x₁) = a₁ := by
    rw [hτ, hc₁]
    exact h.point_barrier.2
  have h2 {x y : ℝ} (hx : A.point (τ x) ≤ H.tubeLength - 1 / 2)
      (hy : A.point (τ y) ≤ H.tubeLength - 1 / 2) :
      A.point (τ x) = A.point (τ y) + c₁ / D.μ * (x - y) := by
    rw [← hττ]
    rcases le_total (τ x) (τ y) with h3 | h3
    · exact (h.ray _ hy).2.2.2 _ h3
    · linarith [(h.ray _ hx).2.2.2 _ h3]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = A.point (τ x₂) + c₁ / D.μ * (1 / 2 + ς / 2 - x₂) := ⟨_, rfl⟩
  have key (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) x₂) :
      A.point (τ (edgeCoord ς z).re) = r + -ς * (c₁ / D.μ) * z.re ∧
        A.point (τ (edgeCoord ς z).re) ∈ Ioc 0 (H.tubeLength - 1 / 2) := by
    obtain ⟨x, hx'⟩ : ∃ x : ℝ, x = (edgeCoord ς z).re := ⟨_, rfl⟩
    have hre : x = 1 / 2 + ς * (1 / 2 - z.re) := hx'
    have hz' : x ∈ Ioo (x₁ - 8 * D.μ) x₂ := hx' ▸ hς ▸ hz
    rw [← hx']
    have h3 : A.point (τ x) ≤ H.tubeLength - 1 / 2 := (h.strictMono.monotone (sub_nonneg.1
      ((hττ x₂ x).symm ▸ mul_nonneg hcμ.le (sub_nonneg.2 hz'.2.le)))).trans hx₂
    refine ⟨by rw [h2 h3 hx₂, hr, hre]; ring, ?_, h3⟩
    have h4 : c₁ / D.μ * -(8 * D.μ) = -(8 * c₁) := by field_simp
    have h5 : c₁ / D.μ * -(8 * D.μ) < c₁ / D.μ * (x - x₁) :=
      mul_lt_mul_of_pos_left (by linarith [hz'.1]) hcμ
    rw [h2 h3 (y := x₁) (by linarith [hP.lt, hP.add_le_tubeLength, hP.nine_le]), h1]
    linarith [hP.one_le, hP.nine_le, hP.add_le]
  have hax (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) x₂) :=
    h.axis z ⟨hz.1, hc₁ ▸ hz.2.le.trans hx⟩
  refine D.field.isIsometricSheet_ray j hμ (r := r) (k := -ς * (c₁ / D.μ)) hc0 ?_ hςς ?_
    (fun z hz => ?_) (fun z hz => ?_) (fun _ _ _ => rfl) fun z hz b => ?_
  · have h3 : |ς| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hςς, one_pow]
    rw [abs_mul, abs_neg, h3, abs_of_pos hcμ, one_mul, mul_div_cancel₀ _ hμ.ne']
  · exact isOpen_Ioo.preimage (continuous_re.comp (continuous_iff_continuousAt.2 fun z =>
      (hasFDerivAt_edgeCoord _ z).continuousAt))
  · obtain ⟨h3, h4, h5⟩ := key z hz
    rw [← h3, D.isRaised.tubeLength_eq]
    refine ⟨⟨h4, by linarith⟩, ?_⟩
    linarith [H.tubeLength_le_core, H.le_radius 0 le_rfl, D.radius_le,
      H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith [hP.two_lt])]
  · rw [← (key z hz).1, hτ, hς, hc₁]
    exact (hax z hz).1
  · obtain ⟨h3, -, h4⟩ := key z hz
    have h5 := ((hax z hz).2.2.2.2 b).2
    rw [← hς, ← hc₁, ← hτ, (h.ray _ h4).2.2.1, h3] at h5
    refine h5.trans (congrArg (fun v : ℂ × ℝ => ((0, mfderiv (𝓡 3) (𝓡 3) (D.field.handle j)
      (spacePoint ((r + -ς * (c₁ / D.μ) * z.re : ℝ), 0)) (spacePoint v)) :
        ℝ × EuclideanSpace ℝ (Fin 3))) (Prod.ext ?_ ?_))
    · simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_self,
        sub_zero, mul_im, add_zero]
      rw [inv_mul_eq_div]
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, mul_re, I_re, I_im, mul_zero, mul_one,
        sub_zero, zero_add, add_zero, zero_mul]
      rw [inv_mul_eq_div, hς, mul_div_assoc]

/-- **On the ray of a handle** the chart of the surface of a disc has the bound four. -/
theorem DiscSetting.IsEdgeSheet.isCurveChart_ray
    (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) (hx : x₂ ≤ -D.field.delay j / (1 - 2 * ε))
    (hx₂ : A.point ((D.field.delay j + (1 - 2 * ε) * x₂) / D.μ) ≤ H.tubeLength - 1 / 2) :
    IsCurveChart D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot 4
      (edgePart j (x₁ - 8 * D.μ) x₂) F₁ (fun z => (derivMap D.field.frame D.σ (F₁ z)).comp (E z))
      k' (fun _ => .mul ℝ ℂ (-I)) (fun z => .mul ℝ ℂ (n' z)) (fun z => -S₀ z) := by
  obtain ⟨hε, hε'⟩ := hP.mem_Ioc
  have hV : edgePart j (x₁ - 8 * D.μ) x₂ ⊆ edgePart j (x₁ - 8 * D.μ) (ℓ / 4) := fun z hz =>
    ⟨hz.1, hz.2.trans_le <| hx.trans <| (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2
      (D.field.delay_pos D.pos (zero_lt_two.trans hP.two_lt).le j).le) (by linarith)).trans
        (by linarith [hP.edge_mem_Ioc.1])⟩
  refine (h.isIsometricSheet hP hx hx₂).isCurveChart ⟨by linarith, by linarith⟩
    D.isDiscSection.isCurveSetting (fun z hz => ⟨D.region_subset (h.mem_region z (hV hz)).1,
      (h.mem_region z (hV hz)).2.1⟩) h.isCurveChart hV fun z hz b w hw => ?_
  rw [(h.factors z (hV hz)).2.2.2.2 b w hw, h.factor_eq_one z ⟨hz.1, hz.2.le.trans hx⟩, one_mul]

end SeibergWitten.HeegaardPlug
