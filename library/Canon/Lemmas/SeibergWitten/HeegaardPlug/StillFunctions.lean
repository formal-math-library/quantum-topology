/-
The functions of two curves of lines at rest.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.OnePoint
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticMotions

/-!
# Functions of lines at rest

Two curves of the same lines at rest have different sections. If the derivatives of the sections
differ by a rotation, so do the fields of all functions: these are derivatives of the sections along
vectors that the lines determine.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.apply_eq_mul`
-/

open FloerAnalysis.GenericCurves SeibergWitten.VortexSurface Set SymmetricProductSpace
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {G : ExactField o} {x : SymmetricProductSpace S g}
  {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ h : Fin g ⊕ Fin g → ℝ → ℝ}
  {X X₁ : WideCurve M g}

omit [Nonempty S] in
/-- The points of the axes over the wide strip lie in the handles. -/
private theorem point_mem_source (N : AlignedField F A H P ν ε δ μ B) (hs : 156 ≤ s.room)
    (hw : 0 < w) (hd : 2 < d) (hε : ε ∈ Ioo 0 (1 / 2)) (hμ : 0 < μ)
    (hr : H.radius 0 = s.handle.radius 0) (hB : H.radius 0 < B) (j : Fin g ⊕ Fin g) {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈
      Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j)) :
    spacePoint ((s.axis o ι a b c T L j).point (N.neckTime j z), 0) ∈ (N.handle j).source := by
  have hlr := s.hasLongRay
  have hr' : s.strip ≤ s.handle.tubeLength - 1 / 2 := by
    rw [FineScale.strip]
    linarith [hlr.add_le, hlr.lt, hlr.add_le_tubeLength]
  have hr1 : 90 ≤ s.strip := by
    rw [FineScale.strip]
    linarith [hlr.one_le]
  have hA := (s.isCommon_axis hs hw hd o ι a b c T L).2 j
  have h0 : N.neckTime j z ≤ 0 := by
    have h1 := hz.2
    rw [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub,
      le_div_iff₀ (by linarith [hε.2])] at h1
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le
  have h1 := N.point_rayPlace (s := s) hs hw hd hε.2 hμ.ne' hr' j
  set t := (N.delay j + (1 - 2 * ε) * N.rayPlace s s.strip j) / μ with ht
  have h2 : t - 4 < N.neckTime j z := by
    have h3 : t * μ = N.delay j + (1 - 2 * ε) * N.rayPlace s s.strip j := div_mul_cancel₀ _ hμ.ne'
    rw [AlignedField.neckTime, lt_div_iff₀ hμ]
    nlinarith [hε.1, hε.2, mul_pos hε.1 hμ, hz.1]
  have h3 := (hA.ray (.refl _ _ _) t (h1.trans_le hr')).2.2.2 (t - 4) (by linarith)
  refine N.axis_mem_source j ?_
  rw [abs_of_pos (by linarith [hA.strictMono h2])]
  exact ((hA.strictMono.monotone h0).trans_eq (hA.point_zero.trans hr.symm)).trans_lt hB

/-- **The functions of two curves of lines at rest** differ by a rotation, as the derivatives of the
sections do. -/
theorem AlignedField.IsStillCurve.apply_eq_mul (hX : N.IsStillCurve s G x W ξ h X)
    (hX₁ : N.IsStillCurve s G x W ξ h X₁) (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hμ : 0 < μ) (hδ : 0 < δ) (hr : H.radius 0 = s.handle.radius 0)
    (hB : H.radius 0 < B) (hx : (points x).Nodup) (hx₀ : c.symm 0 ∉ points x)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (X.σ 0)) (hσ₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (X₁.σ 0))
    {y : M} (h0 : X.σ 0 y = 0) (hL : X.L (0, y) ≠ 0 ∨ X.L' (0, y) ≠ 0) {q : ℍ[ℝ]}
    (hD : ∀ b, pathDeriv e (fun _ => X₁.σ 0) 0 y b = pathDeriv e (fun _ => X.σ 0) 0 y b * q)
    (b : EuclideanSpace ℂ (Fin g)) : X₁.L (0, y) b = X.L (0, y) b * q := by
  have key {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → M} {p : E}
      (hf : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) f p) (hp : f p = y) (z : E) :
      fderiv ℝ (fun p => X₁.σ 0 (f p)) p z = fderiv ℝ (fun p => X.σ 0 (f p)) p z * q := by
    obtain ⟨h, hh⟩ := exists_fderiv_eq he hf z
    rw [hh hσ₁, hh hσ, hp, hD]
  obtain ⟨z, hz, p, hp, hy⟩ | ⟨j, z, ⟨hz, hy⟩ | ⟨hz, hy⟩⟩ := hX.cases h0 hL
  · -- the pages
    have hφ : chartAt ℂ p ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas p
    have hpφ := mem_chart_source ℂ p
    generalize chartAt ℂ p = φ at hφ hpφ
    obtain ⟨r, hr, hφr, hxr⟩ := exists_mem_onePoint hx hp hpφ
    have h1 : φ p + coordinate φ (φ p) r x = φ p := by
      rw [coordinate_eq_of_mem hxr hp hpφ (by simpa), sub_self, add_zero]
    have h2 := (hX.page z hz hφ hφr hxr).2.2 b
    have h3 := (hX₁.page z hz hφ hφr hxr).2.2 b
    simp only [h1, φ.left_inv hpφ, hy] at h2 h3
    rw [h2, h3]
    have h4 : (p, 2 - (ε + (1 - 2 * ε) * z : ℂ).re) ∈ F.page.source := by
      refine PlugField.mem_page_source_of_mem_Ioo (fun h => hx₀ (h ▸ hp)) ?_
      norm_num
      constructor <;> nlinarith [hz.1, hz.2, hε.1, hε.2]
    have h5 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm (φ p) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (FloerAnalysis.mem_maximalAtlas_real hφ)).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hpφ))
    rw [← φ.left_inv hpφ] at h4
    exact key (((F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds h4)).comp
      (φ p) (h5.prodMk contMDiffAt_const)).mdifferentiableAt (by simp))
        (by rwa [Function.comp_apply, φ.left_inv hpφ]) _
  · -- the lines
    have h2 := (hX.line j z hz).2.2.2 b
    have h3 := (hX₁.line j z hz).2.2.2 b
    beta_reduce at h2 h3
    rw [hy] at h2 h3
    rw [h2, h3]
    have ht : -(1 - 2 * ε) * (edgeCoord (zeroSign j) z).re ∈ Ioo 0 (N.delay j) := by
      have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
      have h1 := hz.1
      rw [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub, div_lt_iff₀ hc] at h1
      exact ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos hc) hz.2, by linarith⟩
    generalize -(1 - 2 * ε) * (edgeCoord (zeroSign j) z).re = t at ht hy
    have h4 : ((ξ j t : ℂ), t) ∈ lineDomain δ μ (-δ) (N.delay j) :=
      ⟨⟨by linarith [ht.1], ht.2⟩, by simpa using by positivity⟩
    exact key ((((N.isLineStrip j).contMDiffAt _ h4).comp (ξ j t : ℂ) (f := fun y : ℂ => (y, t))
      (ContDiff.contMDiff (by fun_prop)).contMDiffAt).mdifferentiableAt (by simp)) hy _
  · -- the axes
    have h2 := (hX.axis j z hz).2.2.2 b
    have h3 := (hX₁.axis j z hz).2.2.2 b
    rw [hy] at h2 h3
    rw [h2, h3]
    have h4 := point_mem_source N hs hw hd hε hμ hr hB j hz
    exact key (((N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt
      ((N.handle j).open_source.mem_nhds h4)).mdifferentiableAt (by simp)) hy _

end SeibergWitten.HeegaardPlug
