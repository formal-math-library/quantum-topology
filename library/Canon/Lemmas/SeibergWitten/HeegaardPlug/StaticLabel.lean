/-
The static section of a generator of a Heegaard diagram.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisTrajectory
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticArcs
import Canon.Lemmas.SeibergWitten.LargeField.VacuumExcess
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticQuotient

/-!
# The static section of a generator

A generator of a Heegaard diagram has a surface that does not move. A section of the spinor line
bundle with simple zeros along this surface and zeros of order `k` along the short orbit has the
zeros of the generator with `k` vortices at the basepoint.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eq_zero_of_isTrajectory`: the section is zero
  along the trajectories through its zeros.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.isLabelSection`
-/

open Complex Filter HeegaardFloer Manifold Metric SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- A function on the manifold with a complex linear derivative that is zero along the lines has a
complex derivative on the pages that is not zero. -/
theorem PlugField.exists_hasDerivAt_page (F : PlugField o ι a b c thin T L) {p : S} {t : ℝ}
    (hq : (p, t) ∈ F.page.source) (h : F.toExactField.IsProductAt F.height F.page (p, t))
    {f : M → ℂ} {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ}
    (hf : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) f (F.page (p, t)) D) (hD : Function.Surjective D)
    (hD0 : D (F.vector (F.field (F.page (p, t))) (F.page (p, t))) = 0)
    (hJ : ∀ w, D (leftMul F.isFrame F.field (F.page (p, t)) w).2 = I * D w.2) :
    ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (fun w => f (F.page ((chartAt ℂ p).symm w, t))) c
      (chartAt ℂ p p) := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, t) :=
    (F.isSmoothChart_page.contMDiffOn.contMDiffAt
      (F.page.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  obtain ⟨E, hE⟩ : ∃ E : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, t) E := ⟨_, h1.hasMFDerivAt⟩
  have h2 (w : ℂ) : D (E (I * w, 0)) = I * D (E (w, 0)) := by
    have h3 := congrArg Prod.snd (h.leftMul_apply w)
    simp only [hE.mfderiv] at h3
    exact (congrArg D h3).symm.trans (hJ _)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun p => f (F.page (p, t))) p
      (D.comp (E.comp (.inl ℝ ℂ ℝ))) := by
    have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun p : S => (p, t)) p
      (.inl ℝ ℂ ℝ) := (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _)
    have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun p : S => F.page (p, t)) p (E.comp (.inl ℝ ℂ ℝ)) :=
      hE.comp p h4
    exact HasMFDerivAt.comp (g := f) (f := fun p : S => F.page (p, t)) p hf h5
  have h4 (w : ℂ) : D (E (w, 0)) = w * D (E (1, 0)) := by
    have h5 := h2 1
    rw [mul_one] at h5
    have h6 : ((w, 0) : ℂ × ℝ) = w.re • (1, 0) + w.im • (I, 0) := by
      ext <;> simp
    rw [h6, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h5, real_smul, real_smul,
      ← mul_assoc, ← add_mul, re_add_im]
  refine ⟨D (E (1, 0)), fun h5 => ?_, ?_⟩
  · have h6 := ((F.isSmoothChart_page.isLocalDiffeomorphAt hq).bijective_mfderiv (by simp)).2
    rw [hE.mfderiv] at h6
    obtain ⟨x, hx⟩ := hD 1
    obtain ⟨⟨w, r⟩, rfl⟩ := h6 x
    have h7 : ((w, r) : ℂ × ℝ) = (w, 0) + r • (0, 1) := by ext <;> simp
    have h8 : E (0, 1) = F.vector (F.field (F.page (p, t))) (F.page (p, t)) :=
      (congrArg (fun A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A (0, 1)) hE.mfderiv).symm.trans
        h.mfderiv_apply
    replace hx : D (E (w, r)) = 1 := hx
    rw [h7, map_add, map_smul, map_add, map_smul, h4, h5, mul_zero, h8, hD0] at hx
    simp at hx
  · have h5 : HasFDerivWithinAt (𝕜 := ℝ) (fun w : ℂ => f (F.page ((chartAt ℂ p).symm w, t)))
      (D.comp (E.comp (.inl ℝ ℂ ℝ))) (range 𝓘(ℝ, ℂ)) (chartAt ℂ p p) := h3.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h5
    refine hasFDerivAt_of_restrictScalars ℝ h5 (ContinuousLinearMap.ext fun w => ?_)
    exact .trans (by simp) (h4 w).symm

variable [T2Space M] [CompactSpace M]

/-- A section with a simple zero at a point of a page is the coordinate of the page there, times a
spinor. -/
theorem PlugField.exists_eq_spinorSMul (F : PlugField o ι a b c thin T L) {p : S} {t : ℝ}
    (hq : (p, t) ∈ F.page.source) (h : F.toExactField.IsProductAt F.height F.page (p, t))
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {v : M → Fin 3 → ℝ} {J : Type*} [Finite J]
    {T' : J → LinearTube e} {k : J → ℕ} {Z : Set M} {s : M → ℍ[ℝ]}
    (hs : IsSectionAt he u v T' k (univ ×ˢ Z) (fun _ => s) (0, F.page (p, t)))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ∀ᶠ y in 𝓝 (F.page (p, t)),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v y ∧ v y ⬝ᵥ v y = 1)
    (hT : ∀ i t', k i ≠ 0 → F.page (p, t) ≠ T' i (t', 0)) (h0 : s (F.page (p, t)) = 0)
    (heF : ∀ k, e k (F.page (p, t)) = F.frame k (F.page (p, t)))
    (hvF : v (F.page (p, t)) = F.field (F.page (p, t))) :
    ∃ f : ℂ → ℍ[ℝ], ContinuousAt f 0 ∧ f 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 0, let z := F.page ((chartAt ℂ p).symm (chartAt ℂ p p + w), t)
        s z = spinorSMul (direction he u z) w (f w) := by
  obtain ⟨τ, f, hf⟩ := hs.exists_quotient hn hn1 hv hT
  have hf0 : f (F.page (p, t)) = 0 := by
    obtain ⟨-, h1, -, h2, -⟩ := hf.self_of_nhds
    rw [← norm_eq_zero, ← mul_one ‖f _‖, ← h1,
      ← Cylinder.norm_spinorSMul_eq (VortexSurface.sum_sq_direction hn1 _), ← h2, norm_eq_zero]
    exact h0
  obtain ⟨L, hL, hLs, hL0, hJ⟩ := hf.self_of_nhds.2.2.2.2 hf0
  obtain ⟨c, hc, hd⟩ := F.exists_hasDerivAt_page hq h hL hLs
    (by
      simp only [ExactField.vector, ← hvF, ← heF]
      exact hL0) (fun w => by
      rw [← hJ, EmbeddedContact.Flat.leftMul_congr (he := he) (v := v) (fun k => (heF k).symm)
        hvF.symm])
  let z (w : ℂ) : M := F.page ((chartAt ℂ p).symm (chartAt ℂ p p + w), t)
  have hz0 : z 0 = F.page (p, t) := by
    simp [z, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  have hz : ContinuousAt z 0 := by
    have h1 : ContinuousAt (chartAt ℂ p).symm (chartAt ℂ p p + 0) := by
      rw [add_zero]
      exact (chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)
    have h2 : ContinuousAt (fun w => (chartAt ℂ p).symm (chartAt ℂ p p + w)) 0 :=
      ContinuousAt.comp (f := fun w => chartAt ℂ p p + w) h1 (by fun_prop)
    refine ContinuousAt.comp (g := F.page) (F.page.continuousAt ?_) (h2.prodMk continuousAt_const)
    simpa [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)] using hq
  have hd0 : HasDerivAt (fun w => f (z w)) c 0 :=
    HasDerivAt.comp_const_add (chartAt ℂ p p) 0 (by rwa [add_zero])
  refine ⟨fun w => spinorSMul (direction he u (z w)) (dslope (fun w => f (z w)) 0 w) (τ (z w)), ?_,
    ?_, ?_⟩
  · have h1 : ContinuousAt (dslope (fun w => f (z w)) 0) 0 :=
      continuousAt_dslope_same.2 hd0.differentiableAt
    exact contDiff_spinorSMul.continuous.continuousAt.comp
      ((hn.continuous.continuousAt.comp hz).prodMk (h1.prodMk
        (ContinuousAt.comp (by rw [hz0]; exact hf.self_of_nhds.1) hz)))
  · beta_reduce
    rw [dslope_same, hd0.deriv, hz0, ← norm_ne_zero_iff,
      Cylinder.norm_spinorSMul_eq (VortexSurface.sum_sq_direction hn1 _), hf.self_of_nhds.2.1,
      mul_one]
    exact norm_ne_zero_iff.2 hc
  · filter_upwards [hz.eventually (hz0 ▸ hf)] with w hw
    refine hw.2.2.2.1.trans ?_
    rw [spinorSMul_spinorSMul (VortexSurface.sum_sq_direction hn1 _)]
    have h1 := sub_smul_dslope (fun w => f (z w)) 0 w
    rw [sub_zero, smul_eq_mul, hz0, hf0, sub_zero] at h1
    rw [mul_comm, h1]

variable {F : PlugField o ι a b c thin T L} {A : Set M} {w d : ℝ}
  {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- A section that vanishes along the lines of a generator vanishes along the trajectories through
its points. -/
theorem AlignedField.IsGuided.eq_zero_of_isTrajectory {G : ExactField o} {K κ ℓ η : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V' : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K κ ℓ η q (fun _ => G) ξ V')
    (hμ : 0 < μ) (hB : H.radius 0 < B) {u : (x : M) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    {r₀ : ℝ} (hr₀ : r₀ < H.radius 0) {v : M → Fin 3 → ℝ}
    (hv : ∀ y, G.field y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v y ∧ v y ⬝ᵥ v y = 1 ∧
      ∃ l : ℝ, G.field y = l • v y) {s : M → ℍ[ℝ]} {γ : ℝ → M}
    (hγ : G.IsTrajectory γ) (h0 : ∀ t, G.field (γ t) ≠ 0)
    (hN : ∀ t j, N.handle j 0 ≠ γ t) {ι' : Type*} [Finite ι']
    {T' : ι' → LinearTube N.frame} {k : ι' → ℕ} (hT : ∀ t i t', k i ≠ 0 → γ t ≠ T' i (t', 0))
    (hs : ∀ t, ContinuousAt s (γ t) ∧ (s (γ t) = 0 ↔ (0, γ t) ∈ N.surface q ξ))
    (hsS : ∀ y, (∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint (r, 0)) ≠ y) →
      IsSectionAt N.isFrame u v T' k (univ ×ˢ {y | (0, y) ∈ N.surface q ξ}) (fun _ => s) (0, y))
    {t : ℝ} (ht : s (γ t) = 0) (t' : ℝ) : s (γ t') = 0 := by
  have h1 : IsClopen {t | s (γ t) = 0} := by
    refine ⟨isClosed_eq (continuous_iff_continuousAt.2 fun t =>
      (hs t).1.comp hγ.continuous.continuousAt) continuous_const,
      isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    by_cases h2 : ∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint (r, 0)) ≠ γ t
    · exact hγ.eventually_apply_eq_zero (hsS _ h2) hn hn1 (hG.frame_eq 0)
        ((G.contMDiff.continuous.continuousAt.eventually_ne (h0 t)).mono hv) (hT t) ht
    · push Not at h2
      obtain ⟨j, r, hr, h2⟩ := h2
      have hr0 : 0 < r := hr.1.lt_of_ne' fun hr0 => hN t j (by
        rw [← h2, hr0]
        congr 1
        ext i
        fin_cases i <;> simp [spacePoint])
      filter_upwards [hG.eventually_mem_axis hμ hB j ⟨hr0, hr.2.trans_lt hr₀⟩ hγ h2.symm] with t' h3
      exact (hs t').2.2 (.inr ⟨j, h3⟩)
  exact (h1.eq_univ ⟨t, ht⟩ ▸ mem_univ t' : t' ∈ {t | s (γ t) = 0})

/-- **The static section of a generator** has the zeros of the generator. -/
theorem AlignedField.IsGuided.isLabelSection (hD : IsPlugDiagram a b c T) {E μ' : ℝ}
    (h : F.IsVariant F.handles F.toExactField E μ') (hA : IsClosed A) (hAF : Disjoint A F.middle)
    {G : ExactField o} (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 4)) (hd : 0 ≤ d)
    (hB : H.radius (d + 1) + 1 ≤ B) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {K κ ℓ η : ℝ}
    (hℓ : 0 < ℓ) {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V' : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (hG : N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G) ξ V')
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y)
    (huT : ∀ y ∈ F.short.image F.short.radius, direction N.isFrame u y = ![-1, 0, 0]) {k : ℕ}
    {s : M → ℍ[ℝ]} {m : ℤ} {r r₀ : ℝ} (hr : 0 < r) (hr₀ : r₀ ∈ Ioo 0 (H.radius 0)) :
    let v (y : M) : Fin 3 → ℝ := (√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y
    let Z : Set M := {y | (0, y) ∈ N.surface (fun _ => x) ξ}
    (∀ y, G.field y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y ∧
      imQ (v y) * s y = s y * imQ (direction N.isFrame u y) ∧
      (s y = 0 ↔ y ∈ Z ∨ (k ≠ 0 ∧ ∃ t, y = F.short (t, 0)))) →
    (∀ y, (∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint (r, 0)) ≠ y) →
      IsSectionAt N.isFrame u v (fun _ : Unit => F.short.congr hFN) (fun _ => k) (univ ×ˢ Z)
        (fun _ => s) (0, y)) →
    (∀ p : ℝ × ℂ, ‖p.2‖ < r →
      s (F.short p) = orbitSpinor (exp (2 * Real.pi * I * m * p.1) * p.2 ^ k)) →
    F.IsLabelSection G (direction N.isFrame u) x k s := by
  intro v Z hs hsS hsT
  have hT := hD.lt
  have hmid {z : M} (hz : z ∈ F.screen) := F.screen_subset_middle hT hz
  have hB0 : H.radius 0 < B := by
    have := H.strictMono_radius (by linarith : 0 < d + 1)
    linarith
  -- in the middle of the plug the field is that of the plug
  have hmA {z : M} (hz : z ∈ F.middle) : z ∉ A := fun h1 => disjoint_left.1 hAF h1 hz
  have hGF {z : M} (hz : z ∈ F.middle) : G.field z = F.field z :=
    ((hG.eventually_field_eq_of_notMem hμ (hmA hz)).self_of_nhds 0).trans
      (N.field_eq_of_notMem hA hB0 (hmA hz)).1
  have hG0 {z : M} (hz : z ∈ F.middle) : G.field z ≠ 0 := hGF hz ▸ h.field_ne_zero hz
  have hv {z : M} (hz : z ∈ F.middle) : v z = G.field z := by
    simp [v, hGF hz, (h.eventually_eq hz).self_of_nhds.2.2.2]
  have hvG {y : M} (hy : G.field y ≠ 0) : ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v y ∧
      v y ⬝ᵥ v y = 1 ∧ ∃ l : ℝ, G.field y = l • v y := by
    obtain ⟨h1, h2, h3⟩ := sqrt_dotProduct_spec hy rfl
    refine ⟨?_, h3, _, h2⟩
    have h4 : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℝ => (√(w ⬝ᵥ w))⁻¹ • w) (G.field y) := by
      have h4 : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℝ => w ⬝ᵥ w) (G.field y) := by
        simp only [dotProduct]
        fun_prop
      exact ((h4.sqrt (Real.sqrt_pos.1 h1).ne').inv h1.ne').smul contDiffAt_id
    exact h4.contMDiffAt.comp y (G.contMDiff y)
  have hshort (t : ℝ) : F.short (t, 0) ∈ F.middle :=
    .inr ⟨(t, 0), by simpa using (half_pos F.short.radius_pos).le, rfl⟩
  have hshort' : G.IsTrajectory fun t => F.short (t, 0) := fun t => by
    have h1 := h.isOrbit_short.isTrajectory t
    have h2 : G.vector (G.field (F.short (t, 0))) (F.short (t, 0)) =
        F.vector (F.field (F.short (t, 0))) (F.short (t, 0)) := by
      simp only [ExactField.vector, hGF (hshort t), hG.frame_eq 0,
        N.frame_eq _ (hmA (hshort t))]
    exact h1.congr_mfderiv (congrArg _ h2.symm)
  have hpage {p : S} (hp : p ∈ points x) {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) :
      (p, t) ∈ F.page.source :=
    PlugField.mem_page_source_of_mem_Ioo (hD.ne_basepoint hx.1 hp) ht
  have hpm {p : S} (hp : p ∈ points x) : F.page (p, 3 / 2) ∈ F.middle :=
    F.page_mem_middle (hpage hp (by norm_num)) (by norm_num)
  have hpZ {p : S} (hp : p ∈ points x) : F.page (p, 3 / 2) ∈ Z :=
    .inl (.inl ⟨⟨1 / 2, F.height p⟩, ⟨by linarith [hε.2], by linarith [hε.2]⟩, p, hp,
      hD.ne_basepoint hx.1 hp, Prod.ext (sub_self _) (by norm_num [discMap])⟩)
  refine ⟨fun z hz => (hs z hz).1.continuousAt, fun z hz => ?_, ?_, fun z hz h0 => ?_, ?_, ?_⟩
  · rw [← hv (hmid hz)]
    exact (hs z (hG0 (hmid hz))).2.1
  · rintro γ hγ (⟨p, hp, t₀, ht₀⟩ | ⟨hk, h0⟩)
    · have h1 (t : ℝ) : G.field (γ t) ≠ 0 := by
        have h1 : G.IsTrajectory fun r => γ (r + t₀) := hγ.comp_add t₀
        simpa using h1.field_ne_zero (by simpa [ht₀] using hG0 (hpm hp)) (t - t₀)
      have h2 (t t' : ℝ) : γ t ≠ F.short (t', 0) := fun h2 => by
        have h3 := hγ.eq_of_eq hshort' h2 (t₀ - t)
        rw [sub_add_cancel, ht₀] at h3
        exact F.winding_page_ne_zero (hpage hp (by norm_num)) ((F.winding_eq_zero_iff _).2 ⟨_, h3⟩)
      refine hG.eq_zero_of_isTrajectory hμ ?_ hn hn1 hr₀.2 (v := v) ?_ hγ h1 ?_
        (T' := fun _ : Unit => F.short.congr hFN) (k := fun _ => k) (fun t _ t' _ => h2 t t')
        (fun t => ⟨(hs _ (h1 t)).1.continuousAt, ?_⟩) hsS (t := t₀) ?_ 0
      · exact hB0
      · exact fun y hy => hvG hy
      · intro t j h3
        refine h1 t ?_
        rw [← h3]
        have h4 : N.field (N.handle j 0) = 0 := by
          rw [(N.isScaled j).field_apply 0 (mem_ball_self ((H.radius_pos le_rfl).trans hB0)),
            H.field_zero, smul_zero]
        exact ((hG.field_eq_or 0 _).resolve_right fun h5 => by simp [h4] at h5).trans h4
      · exact (hs _ (h1 t)).2.2.trans (or_iff_left fun ⟨_, t', h3⟩ => h2 t t' h3)
      · rw [ht₀]
        exact (hs _ (hG0 (hpm hp))).2.2.2 (.inl (hpZ hp))
    · obtain ⟨t, ht⟩ := (F.winding_eq_zero_iff _).1 h0
      exact (hs _ (hG0 (ht ▸ hshort t))).2.2.2 (.inr ⟨hk, t, ht⟩)
  · obtain h1 | ⟨hk, h1⟩ := (hs z (hG0 (hmid hz))).2.2.1 h0
    · obtain ⟨p, hp, t, ht, h2⟩ := hG.exists_page_eq hμ hε hd hB0 hℓ h1 (hmA (hmid hz))
      exact .inr ⟨p, hp, t, ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hε.1]⟩, h2.symm⟩
    · exact .inl ((F.winding_eq_zero_iff _).2 h1)
  · intro p hp
    have hq := hpage hp (t := 3 / 2) (by norm_num)
    have hpA := hmA (hpm hp)
    exact F.exists_eq_spinorSMul hq (h.isProductAt_page (p, 3 / 2) hq (by norm_num))
      (hsS (F.page (p, 3 / 2)) fun j r hr h1 => hpA (h1 ▸ N.handle_subset j
        ((N.handle j).map_source (N.axis_mem_source j (by
          rw [abs_of_nonneg hr.1]; linarith [hr.2, hr₀.2]))))) hn hn1
      ((G.contMDiff.continuous.continuousAt.eventually_ne (hG0 (hpm hp))).mono
        fun y hy => ⟨(hvG hy).1, (hvG hy).2.1⟩) (fun _ t _ ht =>
          F.winding_page_ne_zero hq ((F.winding_eq_zero_iff _).2 ⟨t, ht⟩))
      ((hs _ (hG0 (hpm hp))).2.2.2 (.inl (hpZ hp))) (N.frame_eq _ hpA)
      ((hv (hpm hp)).trans (hGF (hpm hp)))
  · refine ⟨fun _ => orbitSpinor 1, continuousAt_const,
      norm_ne_zero_iff.1 (by simp [norm_orbitSpinor]), ?_⟩
    filter_upwards [ball_mem_nhds 0 hr, ball_mem_nhds 0 F.short.radius_pos] with w hw hw'
    rw [hsT (0, w) (by simpa using hw), huT _ ⟨(0, w), by simpa using hw', rfl⟩,
      spinorSMul_orbitSpinor]
    simp

end SeibergWitten.HeegaardPlug
