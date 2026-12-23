
/-
Functions on a strip as normal fields of the surface of a holomorphic disc over the pages.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.LinearFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscOverPages
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCongr

/-!
# Functions on a strip over the pages

In a complex linear frame along a holomorphic disc in the symmetric product the motions of its
tuples are functions on the strip with values in `ℂ^g`. Over a closed part of the strip where the
tuples consist of different points, off the basepoint, these functions are normal fields of the
surface of the disc. In the coordinate of the closed pages on the strip the linearised equation is
`∂ₜ - i ∂ₛ` up to a potential.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsDiscFrame`: complex linear frames along the disc.
* `SeibergWitten.HeegaardPlug.widePotential`: the potential.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsMotionMap.exists_frameField`: **functions as fields.**
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isStripLift`: functions on the strip as fields.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer MeasureTheory Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Quaternion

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
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}
  {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}

/-- The field `G` is a bounded complex linear frame along the disc. -/
structure IsDiscFrame (Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g)
    (ξ : StripSections g p) (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G strip
  bijective (q : ℝ × ℝ) (hq : q ∈ strip) : Function.Bijective (G q)
  fibreDeriv_smul (q : ℝ × ℝ) (hq : q ∈ strip) (v : Fin g → ℂ) :
    GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q (I • v)) =
      I • GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q v)
  exists_norm_le : ∃ C, ∀ q ∈ strip, ‖G q‖ ≤ C

/-- Integrals in the coordinate `m + k ζ`. -/
theorem integral_norm_sq_add_mul (a : ℂ → EuclideanSpace ℂ (Fin g)) (m k : ℝ) :
    ∫ ζ : ℂ, ‖a (m + k * ζ)‖ ^ 2 = |(k ^ 2)⁻¹| * ∫ z, ‖a z‖ ^ 2 := by
  have h := Measure.integral_comp_smul (volume : Measure ℂ) (fun z => ‖a (m + z)‖ ^ 2) k
  simp only [real_smul, finrank_real_complex] at h
  rw [h, integral_add_left_eq_self (fun z => ‖a z‖ ^ 2), smul_eq_mul]

/-- **Functions on the wide strip as motions of the tuples**, in the frame `G`. -/
theorem motion_of_isPlaneTest (hG : ContDiffOn ℝ ∞ G strip) {C : ℝ}
    (hC : ∀ q ∈ strip, ‖G q‖ ≤ C) {m k : ℝ} (hk : 1 / 2 ≤ k)
    {W : Set ℂ} (hW : ∀ ζ : ℂ, (m + k * ζ : ℂ) ∈ W → strip ∈ 𝓝 (ζ.re, ζ.im))
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : IsPlaneTest W a)
    {l : EuclideanSpace ℂ (Fin g) →L[ℝ] Fin g → ℂ} (hl : ∀ v, ‖l v‖ ≤ 2 * ‖v‖) :
    let X (q : ℝ × ℝ) := G q (l (a (m + k * (q.1 + q.2 * I))))
    ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X → (m : ℂ) + k * ζ ∈ tsupport a) ∧
        ∫ ζ : ℂ, ‖X (ζ.re, ζ.im)‖ ^ 2 ≤ 16 * C ^ 2 * ∫ z, ‖a z‖ ^ 2 := by
  intro X
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by linarith : k ≠ 0)
  let e' : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (k : ℂ) hk0).trans (Homeomorph.addLeft (m : ℂ))
  let e : ℝ × ℝ ≃ₜ ℂ := equivRealProdCLM.symm.toHomeomorph.trans e'
  have he (q : ℝ × ℝ) : e q = m + k * (q.1 + q.2 * I) := by
    simp [e, e', equivRealProdCLM_symm_apply]
  have he' (ζ : ℂ) : e (ζ.re, ζ.im) = m + k * ζ := by rw [he, re_add_im]
  have hX (q : ℝ × ℝ) : X q = G q (l (a (e q))) := by rw [he]
  have hec : ContDiff ℝ ∞ e :=
    contDiff_const.add (contDiff_const.mul equivRealProdCLM.symm.contDiff)
  have h1 : tsupport X ⊆ e ⁻¹' tsupport a := by
    refine closure_minimal (fun q hq => subset_tsupport _ fun h => hq ?_)
      ((isClosed_tsupport a).preimage e.continuous)
    rw [hX, h, map_zero, map_zero]
  have h2 (q : ℝ × ℝ) (hq : e q ∈ tsupport a) : strip ∈ 𝓝 q := by
    simpa using hW (q.1 + q.2 * I) (he q ▸ ha.tsupport_subset hq)
  have h3 (q : ℝ × ℝ) : ‖X q‖ ≤ C * (2 * ‖a (e q)‖) := by
    by_cases hq : e q ∈ tsupport a
    · rw [hX]
      exact (G q).le_of_opNorm_le_of_le (hC q (mem_of_mem_nhds (h2 q hq))) (hl _)
    · rw [hX, image_eq_zero_of_notMem_tsupport hq, map_zero, map_zero, norm_zero, norm_zero,
        mul_zero, mul_zero]
  have h4 : HasCompactSupport fun ζ : ℂ => (C * (2 * ‖a (m + k * ζ)‖)) ^ 2 :=
    (ha.hasCompactSupport.comp_homeomorph e').comp_left (g := fun v => (C * (2 * ‖v‖)) ^ 2)
      (by simp)
  refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_,
    HasCompactSupport.of_support_subset_isCompact (e.isCompact_preimage.2 ha.hasCompactSupport)
      ((subset_tsupport X).trans h1), fun ζ hζ => he' ζ ▸ h1 hζ, ?_⟩
  · by_cases hq : q ∈ tsupport X
    · have h5 := (hG.contDiffAt (h2 q (h1 hq))).clm_apply
        (l.contDiff.comp (ha.contDiff.comp hec)).contDiffAt
      exact h5.congr_of_eventuallyEq (.of_forall hX)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hq)
  · have h7 : |(k ^ 2)⁻¹| ≤ 4 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_of_inv_le₀ (by norm_num) (by nlinarith)
    refine (integral_mono_of_nonneg (.of_forall fun ζ => sq_nonneg _)
      (Continuous.integrable_of_hasCompactSupport (μ := volume) ?_ h4)
        (.of_forall fun ζ => pow_le_pow_left₀ (norm_nonneg _) (he' ζ ▸ h3 _) 2)).trans ?_
    · have := ha.contDiff.continuous
      fun_prop
    · simp only [mul_pow]
      rw [integral_const_mul, integral_const_mul, integral_norm_sq_add_mul]
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7
        (integral_nonneg (μ := volume) fun z => sq_nonneg ‖a z‖)) (sq_nonneg C)]

/-- The derivatives of a function in the coordinate on the wide strip. -/
private theorem contDiff_comp_place {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ContDiff ℝ ∞ a)
    (m k : ℝ) :
    let b (q : ℝ × ℝ) := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ)
      (a (m + k * (q.1 + q.2 * I)))
    ContDiff ℝ ∞ b ∧ ∀ ζ : ℂ, fderiv ℝ b (ζ.re, ζ.im) (1, 0) =
        k • (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ) (fderiv ℝ a (m + k * ζ) 1) ∧
      fderiv ℝ b (ζ.re, ζ.im) (0, 1) =
        k • (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ) (fderiv ℝ a (m + k * ζ) I) := by
  set e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ
  intro b
  have hb : b = e ∘ a ∘ fun q => (m : ℂ) + k * equivRealProdCLM.symm q := by
    ext q : 1
    simp [b, equivRealProdCLM_symm_apply]
  have h0 (q : ℝ × ℝ) : HasFDerivAt (fun q => (m : ℂ) + k * equivRealProdCLM.symm q)
      ((k : ℂ) • (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) q :=
    (equivRealProdCLM.symm.hasFDerivAt.const_mul (k : ℂ)).const_add _
  refine ⟨hb ▸ e.contDiff.comp (ha.comp (contDiff_const.add (contDiff_const.mul
    equivRealProdCLM.symm.contDiff))), fun ζ => ?_⟩
  have h1 : (m : ℂ) + k * equivRealProdCLM.symm (ζ.re, ζ.im) = m + k * ζ := by
    rw [show equivRealProdCLM.symm (ζ.re, ζ.im) = ζ from equivRealProdCLM.symm_apply_apply ζ]
  have h2 := e.hasFDerivAt.comp (ζ.re, ζ.im) (((ha.differentiable (by simp) _).hasFDerivAt).comp
    (ζ.re, ζ.im) (h0 (ζ.re, ζ.im)))
  have h3 (v : ℝ × ℝ) : fderiv ℝ b (ζ.re, ζ.im) v =
      k • e (fderiv ℝ a (m + k * ζ) (v.1 + v.2 * I)) := by
    rw [hb, h2.fderiv, h1, ← map_smul, ← map_smul, ← equivRealProdCLM_symm_apply, real_smul]
    rfl
  exact ⟨by simp [h3], by simp [h3]⟩

/-- The potential of the linearised equation of the disc `r` in the frame `G`, in the coordinate
`m + k ζ` on the strip. -/
def widePotential {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin g → ℂ) X] (r : StripRep g X)
    (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (m k : ℝ) (w : ℂ) :
    EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
  let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ
  (-(I / k)) • e.symm.toContinuousLinearMap.comp
    ((gaugePotential r G ((w.re - m) / k, w.im / k)).comp e.toContinuousLinearMap)

omit [CompactSpace S] in
/-- The linearised equation at a motion of the tuples in the frame `G`, in the coordinate on the
wide strip. -/
private theorem linearExpr_motion (hG : IsDiscFrame Φ ξ G)
    (hΦ : ∀ q ∈ strip, (GLUB.fibreDeriv Φ (q, CR.rep ξ q)).IsInvertible) {m k : ℝ} (hk : k ≠ 0)
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ContDiff ℝ ∞ a) {ζ : ℂ}
    (hζ : strip ∈ 𝓝 (ζ.re, ζ.im)) :
    let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ
    linearExpr Φ (complexStructurePath _) (CR.rep ξ)
        (fun q => G q (e (a (m + k * (q.1 + q.2 * I))))) (ζ.re, ζ.im) =
      G (ζ.re, ζ.im) ((k * I : ℂ) • e (planeOperator (fun _ => (-I) • ContinuousLinearMap.id ℝ _)
        (fun _ => ContinuousLinearMap.id ℝ _) (widePotential
          (Transverse.chartRep Φ (complexStructurePath _) (CR.rep ξ)) G m k) a (m + k * ζ))) := by
  intro e
  obtain ⟨h1, h2⟩ := contDiff_comp_place ha m k
  have h3 : (((m + k * ζ : ℂ).re - m) / k, (m + k * ζ : ℂ).im / k) = (ζ.re, ζ.im) := by
    simp [hk]
  have h4 (z : ℂ) (v : EuclideanSpace ℂ (Fin g)) : e (z • v) = z • e v := rfl
  rw [linearExpr_frame hG.contDiffOn hG.bijective hG.fibreDeriv_smul hΦ h1 hζ, (h2 ζ).1, (h2 ζ).2]
  refine congrArg (G (ζ.re, ζ.im)) ?_
  simp only [planeOperator, widePotential, h3, re_add_im, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_add, h4, smul_add, smul_smul]
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have h5 : (k : ℂ) * I * -I = k := by linear_combination (-(k : ℂ)) * I_mul_I
  have h6 : (k : ℂ) * I * -(I / k) = 1 := by
    field_simp
    exact (congrArg Neg.neg I_sq).trans (neg_neg 1)
  rw [h5, h6, one_smul, mul_smul, coe_smul, coe_smul, smul_comm I k]
  exact congrArg (HAdd.hAdd _) (e.apply_symm_apply _).symm

/-- Places of the strip in the coordinate `m + k ζ`. -/
theorem mem_of_add_mul_mem {m k : ℝ} (hk : k ∈ Icc (1 / 2) 2) {A : Set ℂ} {ζ : ℂ}
    (hζ : m + k * ζ ∈ (fun ζ : ℂ => m + k * ζ) '' A) : ζ ∈ A := by
  obtain ⟨ζ', h1, h2⟩ := hζ
  have hk0 : k ≠ 0 := by linarith [hk.1]
  rwa [← mul_left_cancel₀ (ofReal_ne_zero.2 hk0) (add_left_cancel h2)]

/-- The coordinates of a vector are bounded by its norm. -/
theorem norm_coordinates_le (v : EuclideanSpace ℂ (Fin g)) :
    ‖(PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap v‖ ≤ 2 * ‖v‖ :=
  ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => PiLp.norm_apply_le v i).trans
    (le_mul_of_one_le_left (norm_nonneg v) one_le_two)

/-- Multiples of the coordinates are bounded by the norm. -/
theorem norm_smul_coordinates_le {k : ℝ} (hk : k ∈ Icc (1 / 2) 2) (v : EuclideanSpace ℂ (Fin g)) :
    ‖((k * I : ℂ) • (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap) v‖ ≤
      2 * ‖v‖ := by
  refine (norm_smul_le (k * I : ℂ) _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith [hk.1])]
  exact mul_le_mul hk.2 ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i =>
    PiLp.norm_apply_le v i) (norm_nonneg _) zero_le_two

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [Nonempty S] in
/-- The places over the pages are inside the strip. -/
theorem DiscSetting.IsOverPages.strip_mem_nhds
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) (hε : ε ∈ Ioc 0 (1 / 4)) {ζ : ℂ}
    (hζ : ζ ∈ E) : strip ∈ 𝓝 (ζ.re, ζ.im) :=
  have h := hE.mem_strip hε ζ hζ
  prod_mem_nhds (Icc_mem_nhds h.1 h.2) Filter.univ_mem

/-- **A function on the strip over the pages is a field** along the surface of the disc, in the
frame `G` and the coordinate `m + k ζ`. -/
theorem DiscSetting.IsMotionMap.exists_frameField (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap Φ ξ E π N N')
    (hG : IsDiscFrame Φ ξ G) {m k : ℝ} (hk : k ∈ Icc (1 / 2) 2) {v : ℂ → EuclideanSpace ℂ (Fin g)}
    (hv : IsPlaneTest ((fun ζ : ℂ => m + k * ζ) '' E) v) :
    let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
    ∃ η w : ℝ → M → ℍ[ℝ], IsTestField univ η ∧ IsTestField univ w ∧
      (∀ t y, imQ (D.v t y) * η t y = η t y * imQ (direction D.field.isFrame D.u y)) ∧
      (∀ t y, D.σ t y = 0 →
        η t y = N (t, y) (G ((π (t, y)).re, (π (t, y)).im) (e (v (m + k * π (t, y))))) ∧
        w t y = N' (t, y) (G ((π (t, y)).re, (π (t, y)).im) ((k * I : ℂ) • e (planeOperator
          (fun _ => (-I) • ContinuousLinearMap.id ℝ _) (fun _ => ContinuousLinearMap.id ℝ _)
          (widePotential (Transverse.chartRep Φ (complexStructurePath _) (CR.rep ξ)) G m k) v
            (m + k * π (t, y))))) ∧
        w t y = curveOperator D.field.isFrame D.u D.form D.spinor D.σ
          (normalField D.field.isFrame D.u D.v D.σ D.radius D.foot η) t y) ∧
      ∀ Ω' : Set (ℝ × M), (∀ p : ℝ × M, ‖D.σ p.1 p.2‖ < D.radius →
        m + k * π (D.foot p) ∈ tsupport v → p ∈ Ω') →
          IsTestField Ω' (spread D.σ D.radius D.foot η) := by
  intro e
  have hk0 : k ≠ 0 := by linarith [hk.1]
  have hΦ (q : ℝ × ℝ) (hq : q ∈ strip) : (GLUB.fibreDeriv Φ (q, CR.rep ξ q)).IsInvertible := by
    obtain ⟨⟨r, h1, h2⟩, -⟩ := hξ
    exact h.isInvertible _ (Transverse.mk_mem_source h hq ((h2 q).trans_lt h1))
  have hW (ζ : ℂ) (hζ : m + k * ζ ∈ (fun ζ : ℂ => m + k * ζ) '' E) : strip ∈ 𝓝 (ζ.re, ζ.im) :=
    hE.strip_mem_nhds hP.mem_Ioc (mem_of_add_mul_mem hk hζ)
  obtain ⟨C, hC⟩ := hG.exists_norm_le
  obtain ⟨k1, k2, k3, -⟩ := motion_of_isPlaneTest hG.contDiffOn hC hk.1 hW hv (l := e)
    norm_coordinates_le
  obtain ⟨η, w, j1, j2, j3, j4, j5⟩ := hm.exists_field hD hu h hhol hξ hP hE k1 k2
    fun ζ hζ => mem_of_add_mul_mem hk (hv.tsupport_subset (k3 ζ hζ))
  refine ⟨η, w, j1, j2, j3, fun t y h0 => ?_, fun Ω' hΩ => j5 Ω' fun p hp hp' =>
    hΩ p hp (k3 _ hp')⟩
  obtain ⟨i1, i2, i3⟩ := j4 t y h0
  refine ⟨i1.trans ?_, i2.trans ?_, i3⟩
  · simp only [re_add_im]
  · by_cases hz : m + k * π (t, y) ∈ (fun ζ : ℂ => m + k * ζ) '' E
    · exact congrArg (N' (t, y)) (linearExpr_motion hG hΦ hk0 hv.contDiff (hW _ hz))
    · -- both sides vanish away from the support
      have z1 (Y : ℝ × ℝ → Fin g → ℂ) (q : ℝ × ℝ) (hq : q ∉ tsupport Y) :
          linearExpr Φ (complexStructurePath _) (CR.rep ξ) Y q = 0 := by
        have h1 := notMem_tsupport_iff_eventuallyEq.1 hq
        have h2 : fderiv ℝ Y q = 0 := by simpa using h1.fderiv_eq
        simp [linearExpr, h2, h1.eq_of_nhds]
      have z2 : (m + k * π (t, y) : ℂ) ∉ tsupport v := fun h1 => hz (hv.tsupport_subset h1)
      have z3 := notMem_tsupport_iff_eventuallyEq.1 z2
      have z4 : fderiv ℝ v (m + k * π (t, y)) = 0 := by simpa using z3.fderiv_eq
      refine (congrArg (N' (t, y)) (z1 _ _ (mt (k3 (π (t, y))) z2))).trans ?_
      simp [planeOperator, z4, z3.eq_of_nhds]

/-- **Functions on the strip over the pages.** The functions on the strip with support over the
closed set `A` are fields along the surface of the disc, in each coordinate `m + k ζ` on the strip.
The bound of their norms depends only on their support, not on the time. -/
theorem IsDiscPlan.exists_isStripLift (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {A : Set ℂ} (hA : IsClosed A) {x₁ : ℝ} (hx₁ : 0 < x₁) (hA' : ∀ ζ ∈ A, ζ.re ∈ Icc x₁ (1 - x₁) ∧
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im)))
    (hG : IsDiscFrame Φ ξ G) :
    ∃ K' : ℝ, ∀ {t r : ℝ} {E : Set ℂ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
        (fun ζ => stripForm u (ζ.re, ζ.im)) f t}, D.IsOverPages x₁ r E → 0 < r → A ⊆ E →
      ∀ {π : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}, D.IsMotionMap Φ ξ E π N N' →
      ∀ m k : ℝ, k ∈ Icc (1 / 2) 2 →
        let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
        IsStripLift D.field.isFrame D.u D.v D.domain D.σ D.form D.spinor D.radius D.foot K'
          (fun _ => (fun ζ : ℂ => m + k * ζ) '' A) (fun p => m + k * π p)
          (fun p => (N p).comp ((G ((π p).re, (π p).im)).comp e))
          (fun p => (N' p).comp ((G ((π p).re, (π p).im)).comp ((k * I : ℂ) • e)))
          (fun _ => (-I) • ContinuousLinearMap.id ℝ _) (fun _ => ContinuousLinearMap.id ℝ _)
          (widePotential (Transverse.chartRep Φ (complexStructurePath _) (CR.rep ξ)) G m k) := by
  have hε := hP.mem_Ioc
  obtain ⟨K₁, hK₁⟩ := hP.exists_curveIntegral_motion_le hD hu h hhol hξ hA hx₁ hA'
  obtain ⟨C, hC⟩ := hG.exists_norm_le
  refine ⟨|K₁| * (16 * C ^ 2), fun {t r E D} hE hr hAE {π N N'} hm m k hk => ?_⟩
  intro e
  have hW (ζ : ℂ) (hζ : m + k * ζ ∈ (fun ζ : ℂ => m + k * ζ) '' A) : ζ ∈ A :=
    mem_of_add_mul_mem hk hζ
  have hW' (ζ : ℂ) (hζ : m + k * ζ ∈ (fun ζ : ℂ => m + k * ζ) '' A) : strip ∈ 𝓝 (ζ.re, ζ.im) :=
    hE.strip_mem_nhds hε (hAE (hW ζ hζ))
  have hT {a : ℂ → EuclideanSpace ℂ (Fin g)}
      (ha : ∀ i, IsPlaneTest ((fun ζ : ℂ => m + k * ζ) '' A) fun z => a z i) :
      IsPlaneTest ((fun ζ : ℂ => m + k * ζ) '' A) a :=
    have h1 := isPlaneTest_of_components ha
    ⟨h1.contDiff, h1.hasCompactSupport,
      h1.tsupport_subset.trans (iUnion_subset fun _ => subset_rfl)⟩
  refine ⟨fun _ t y h0 hp => ?_, fun a ha => ?_, fun a ha => ?_, fun φ hφ a ha hL => ?_⟩
  · obtain ⟨hπ, s, hs, hp'⟩ | ⟨hπ, -⟩ := hm.exists_eq (t, y)
    · exact hp' ▸ D.region_subset (hE.mem_region _ hπ s hs).2.1
    · exact absurd (hAE (hW _ hp)) hπ
  · exact hm.exists_frameField hD hu h hhol hξ hP hE hG hk ⟨(hT ha).contDiff,
      (hT ha).hasCompactSupport, (hT ha).tsupport_subset.trans (image_mono hAE)⟩
  · obtain ⟨k1, k2, k3, -⟩ := motion_of_isPlaneTest hG.contDiffOn hC hk.1 hW' (hT ha)
      (norm_smul_coordinates_le hk)
    obtain ⟨s, j1, j2, j3, j4⟩ := hm.exists_value hD hu h hhol hξ hP hE hr k1 k2
      fun ζ hζ => hAE (hW ζ ((hT ha).tsupport_subset (k3 ζ hζ)))
    refine ⟨s, j1, j2, fun t y h0 => (j3 t y h0).trans ?_, fun Ω' hΩ => j4 Ω' fun p hp hp' =>
      hΩ p hp (k3 _ hp')⟩
    simp only [re_add_im]
    rfl
  · have h1 {l : EuclideanSpace ℂ (Fin g) →L[ℝ] Fin g → ℂ} (hl : ∀ v, ‖l v‖ ≤ 2 * ‖v‖)
        (h2 : (∀ t y, D.σ t y = 0 → φ t y = N (t, y) (G ((π (t, y)).re, (π (t, y)).im)
          (l (a (m + k * π (t, y)))))) ∨ ∀ t y, D.σ t y = 0 → φ t y = N' (t, y)
            (G ((π (t, y)).re, (π (t, y)).im) (l (a (m + k * π (t, y)))))) :
        curveIntegral D.field.frame D.σ D.foot (fun t y => ‖φ t y‖ ^ 2) ≤
          |K₁| * (16 * C ^ 2) * ∫ z, ‖a z‖ ^ 2 := by
      obtain ⟨k1, k2, k3, k4⟩ := motion_of_isPlaneTest hG.contDiffOn hC hk.1 hW' (hT ha) hl
      refine (hK₁ hE hr hAE hm k1 k2 (fun ζ hζ => hW ζ ((hT ha).tsupport_subset (k3 ζ hζ)))
        (by simpa only [re_add_im] using h2)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (le_abs_self _) k4 (integral_nonneg fun ζ => sq_nonneg _) (abs_nonneg _)
    exact hL.elim (fun hL => h1 norm_coordinates_le (.inl hL)) fun hL =>
      h1 (norm_smul_coordinates_le hk) (.inr hL)

end SeibergWitten.HeegaardPlug
