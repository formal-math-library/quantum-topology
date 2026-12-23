/-
Kähler potentials and biholomorphic maps.
-/
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Transport

/-!
# Kähler potentials and biholomorphic maps

A biholomorphic map of vector spaces carries the form, the transport and the smooth families of a
pulled back Kähler potential to those of the potential.

## Main results

* `KahlerPotential.kahlerForm_comp`
* `KahlerPotential.isTransportLine_comp_iff`
-/

open EmbeddedKahler Function Set Filter
open scoped ContDiff Topology

namespace KahlerPotential

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] {Φ : E' → ℝ} {g : E ≃ E'}

theorem liouvilleForm_comp (hΦ : Differentiable ℝ Φ) (hg : ContDiff ℂ ∞ g) (y v : E) :
    liouvilleForm (fun z => Φ (g z)) y v = liouvilleForm Φ (g y) (fderiv ℂ g y v) := by
  have hd := hg.differentiable (by simp) y
  have h := ((hΦ (g y)).hasFDerivAt.comp y (hd.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [liouvilleForm, liouvilleForm, ← map_smul]
  exact congrArg Neg.neg (DFunLike.congr_fun h _)

/-- The form is the polarisation of the Levi form. -/
theorem kahlerForm_polarisation {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) (y v w : E) :
    2 * kahlerForm Φ y v (Complex.I • w) =
      SeidelSmith.levi Φ y (v + w) - SeidelSmith.levi Φ y v - SeidelSmith.levi Φ y w := by
  have h : IsSymmSndFDerivAt ℝ Φ y := hΦ.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [kahlerForm_eq hΦ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  simp only [SeidelSmith.levi, smul_add, map_add, add_apply]
  rw [h.eq w v, h.eq (Complex.I • w) (Complex.I • v)]
  ring

/-- **The form of a pulled back potential** is the pulled back form. -/
theorem kahlerForm_comp (hΦ : ContDiff ℝ 2 Φ) {f : E → E'} (hf : ContDiff ℝ 2 f)
    (hd : Differentiable ℂ f) (y v w : E) : kahlerForm (fun z => Φ (f z)) y v w =
      kahlerForm Φ (f y) (fderiv ℂ f y v) (fderiv ℂ f y w) := by
  have h1 := kahlerForm_polarisation (hΦ.comp hf) y v (-Complex.I • w)
  have h2 := kahlerForm_polarisation hΦ (f y) (fderiv ℂ f y v) (-Complex.I • fderiv ℂ f y w)
  have h3 := fun v => SeidelSmith.levi_comp hΦ hf hd (y := y) (v := v)
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h1 h2
  simp only [comp_def, h3, map_add, map_smul] at h1
  linarith

section Biholomorphic

variable (hg : ContDiff ℂ ∞ g) (hg' : ContDiff ℂ ∞ g.symm)
include hg hg'

/-- The derivatives of the map and its inverse are inverse to each other. -/
theorem fderiv_symm_fderiv (y v : E) : fderiv ℂ g.symm (g y) (fderiv ℂ g y v) = v := by
  have h := ((hg'.differentiable (by simp) (g y)).hasFDerivAt.comp y
    (hg.differentiable (by simp) y).hasFDerivAt).fderiv
  rw [g.symm_comp_self, fderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

theorem fderiv_fderiv_symm (y : E) (v : E') :
    fderiv ℂ g y (fderiv ℂ g.symm (g y) v) = v := by
  have h := fderiv_symm_fderiv (g := g.symm) hg' hg (g y) v
  rwa [g.symm_symm, g.symm_apply_apply] at h

omit hg' in
theorem fderiv_mem_tangent {Y : Set E'} {y v : E} (hv : v ∈ tangent (g ⁻¹' Y) y) :
    fderiv ℂ g y v ∈ tangent Y (g y) := by
  have hd := ((hg.differentiable (by simp) y).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    (s := g ⁻¹' Y)
  have h : tangent (g ⁻¹' Y) y ≤
      (tangent Y (g y)).comap ((fderiv ℂ g y).restrictScalars ℝ).toLinearMap :=
    Submodule.span_le.2 fun w hw => Submodule.subset_span
      (tangentConeAt_mono (image_preimage_subset g Y) (hd.mapsTo_tangent_cone hw))
  exact h hv

/-- The tangent spaces correspond. -/
theorem fderiv_mem_tangent_iff {Y : Set E'} {y v : E} :
    fderiv ℂ g y v ∈ tangent Y (g y) ↔ v ∈ tangent (g ⁻¹' Y) y := by
  refine ⟨fun h => ?_, fderiv_mem_tangent hg⟩
  rw [← g.symm_preimage_preimage Y] at h
  have h1 := fderiv_mem_tangent (g := g.symm) hg' h
  rwa [fderiv_symm_fderiv hg hg', g.symm_apply_apply] at h1

/-- A pulled back Kähler potential is one. -/
theorem IsKahlerPotential.comp (hΦ : IsKahlerPotential Φ) :
    IsKahlerPotential fun y => Φ (g y) where
  contDiff := hΦ.contDiff.comp (hg.restrict_scalars ℝ)
  pos y v hv := by
    rw [kahlerForm_comp (contDiff_infty.1 hΦ.contDiff 2)
      (contDiff_infty.1 (hg.restrict_scalars ℝ) 2) (hg.differentiable (by simp)), map_smul]
    refine hΦ.pos _ _ fun h0 => hv ?_
    rw [← fderiv_symm_fderiv hg hg' y v, h0, map_zero]

variable {F : ℝ → Set E'} {σ : ℝ} {I : Set ℝ}

/-- **Transport lines for a pulled back potential.** -/
theorem isTransportLine_comp_iff (hΦ : ContDiff ℝ ∞ Φ) {u : ℝ → E} :
    IsTransportLine (fun y => Φ (g y)) (fun s => g ⁻¹' F s) σ u I ↔
      IsTransportLine Φ F σ (g ∘ u) I := by
  have hΦd := hΦ.differentiable (by simp)
  have hc := kahlerForm_comp (contDiff_infty.1 hΦ 2) (contDiff_infty.1 (hg.restrict_scalars ℝ) 2)
    (hg.differentiable (by simp))
  refine forall₂_congr fun s _ => and_congr_right fun _ => ⟨fun ⟨V, hV, h⟩ => ?_,
    fun ⟨V, hV, h⟩ => ?_⟩
  · refine ⟨fderiv ℂ g (u s) V, ((hg.differentiable (by simp) (u s)).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivWithinAt s hV, fun w hw => ?_⟩
    have h1 := fderiv_fderiv_symm hg hg' (u s) w
    have h2 := h _ ((fderiv_mem_tangent_iff hg hg').1 (h1.symm ▸ hw))
    rwa [hc, liouvilleForm_comp hΦd hg, h1] at h2
  · refine ⟨fderiv ℂ g.symm (g (u s)) V, ?_, fun w hw => ?_⟩
    · have h1 := ((hg'.differentiable (by simp) (g (u s))).hasFDerivAt.restrictScalars
        ℝ).comp_hasDerivWithinAt s hV
      simpa [Function.comp_def] using h1
    · rw [hc, liouvilleForm_comp hΦd hg, fderiv_fderiv_symm hg hg']
      exact h _ ((fderiv_mem_tangent_iff hg hg').2 hw)

end Biholomorphic

section Families

variable {F : ℝ → Set E'} {I : Set ℝ} {s : ℝ} {y : E} {k : ℕ} {G : ℝ × E' → Fin k → ℂ}

theorem isEquationAt_comp (hg : ContDiff ℂ ∞ g) (h : IsEquationAt F I s (g y) G) :
    IsEquationAt (fun s => g ⁻¹' F s) I s y fun p => G (p.1, g p.2) := by
  have hc : Tendsto (fun p : ℝ × E => (p.1, g p.2)) (𝓝 (s, y)) (𝓝 (s, g y)) :=
    (continuous_fst.prodMk (hg.continuous.comp continuous_snd)).tendsto _
  refine (hc.eventually h).mono fun p hp => ⟨?_, ?_, hp.2.2⟩
  · exact hp.1.comp p (contDiffAt_fst.prodMk ((hg.restrict_scalars ℝ).contDiffAt.comp p
      contDiffAt_snd))
  · exact hp.2.1.comp p.2 (hg.differentiable (by simp) p.2)

theorem surjective_fderiv_comp_iff (hg : ContDiff ℂ ∞ g) (hg' : ContDiff ℂ ∞ g.symm)
    (h : DifferentiableAt ℂ (fun x => G (s, x)) (g y)) :
    Surjective (fderiv ℂ (fun x => G (s, g x)) y) ↔
      Surjective (fderiv ℂ (fun x => G (s, x)) (g y)) := by
  have h1 := (h.hasFDerivAt.comp y (hg.differentiable (by simp) y).hasFDerivAt).fderiv
  have h2 : Surjective (fderiv ℂ g y) := fun v => ⟨_, fderiv_fderiv_symm hg hg' y v⟩
  change Surjective (fderiv ℂ ((fun x => G (s, x)) ∘ g) y) ↔ _
  rw [h1, ContinuousLinearMap.coe_comp]
  exact h2.of_comp_iff _

/-- Smooth families are pulled back to smooth families. -/
theorem isSmoothFamilyAt_comp (hg : ContDiff ℂ ∞ g) (hg' : ContDiff ℂ ∞ g.symm)
    (h : IsSmoothFamilyAt F I s (g y)) : IsSmoothFamilyAt (fun s => g ⁻¹' F s) I s y := by
  obtain ⟨k, G, hG, hs⟩ := h
  exact ⟨k, _, isEquationAt_comp hg hG,
    (surjective_fderiv_comp_iff hg hg' hG.self_of_nhds.2.1).2 hs⟩

/-- Critical points are pulled back to critical points. -/
theorem isCriticalAt_comp (hg : ContDiff ℂ ∞ g) (hg' : ContDiff ℂ ∞ g.symm)
    (h : IsCriticalAt F I s (g y)) : IsCriticalAt (fun s => g ⁻¹' F s) I s y := by
  obtain ⟨hy, k, G, hG, hs, hr⟩ := h
  have hc : Tendsto (fun p : ℝ × E => (p.1, g p.2)) (𝓝 (s, y)) (𝓝 (s, g y)) :=
    (continuous_fst.prodMk (hg.continuous.comp continuous_snd)).tendsto _
  refine ⟨hy, k, _, isEquationAt_comp hg hG,
    fun h1 => hs ((surjective_fderiv_comp_iff hg hg' hG.self_of_nhds.2.1).1 h1), ?_⟩
  filter_upwards [hc.eventually hr, hc.eventually hG] with p h1 h2 h3 h4 h5
  exact (surjective_fderiv_comp_iff hg hg' h2.2.1).2 (h1 h3 h4 h5)

end Families

end KahlerPotential
