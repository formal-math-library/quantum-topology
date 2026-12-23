/-
Band germs, their families and the framing relation under diffeomorphisms of the manifold.
-/
import Canon.Lemmas.Skein.Fibred.Shadow
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# Band germs under diffeomorphisms

A diffeomorphism of the three-manifold carries band germs to band germs, smooth families of band
germs to smooth families, and preserves the relation of framing the same curves with the same
tangent planes; a smooth family of diffeomorphisms moves a band germ through a smooth family of
band germs.

## Main results

* `Skein.IsBandGerm.comp_diffeomorph`, `Skein.Fibred.IsGermFamily.comp_diffeomorph`,
  `Skein.Fibred.SameFraming.comp_diffeomorph`: images under a diffeomorphism.
* `Skein.IsBandGerm.isGermFamily_diffeomorph`: the family of images of a band germ under a
  smooth family of diffeomorphisms.
* `Skein.Fibred.isRegularGermOver_empty`: every band germ is regular over the empty set.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Every band germ is regular over the empty set. -/
theorem isRegularGermOver_empty {F : Type*} [TopologicalSpace F] (o : Manifold.Orientation I M)
    (p : M → F) {n : ℕ} (g : Fin n → ℝ × ℝ → M) : IsRegularGermOver o p g ∅ :=
  ⟨⟨fun _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ _ _ h => h.elim⟩, fun _ _ _ _ _ h => h.elim⟩

omit [IsManifold I ∞ M] in
/-- A diffeomorphism of `M` carries band germs to band germs. -/
theorem _root_.Skein.IsBandGerm.comp_diffeomorph {n : ℕ} {g : Fin n → ℝ × ℝ → M}
    (hg : IsBandGerm I g) (Θ : M ≃ₘ⟮I, I⟯ M) : IsBandGerm I fun i q => Θ (g i q) := by
  obtain ⟨hsm, hper, hinj, hsep, hint⟩ := hg
  have hΘ : MDifferentiable I I Θ := Θ.contMDiff.mdifferentiable (by simp)
  have hΘ' : MDifferentiable I I Θ.symm := Θ.symm.contMDiff.mdifferentiable (by simp)
  refine ⟨fun i => Θ.contMDiff.comp (hsm i), fun i s t => ?_, fun i s => ?_,
    fun i j s s' h => hsep i j s s' (Θ.injective h), fun i s => ?_⟩
  · show Θ (g i (s + 1, t)) = Θ (g i (s, t))
    rw [hper i s t]
  · have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Θ (g i q)) (s, 0) =
        (mfderiv I I Θ (g i (s, 0))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)) :=
      mfderiv_comp (s, 0) (hΘ _) ((hsm i).mdifferentiableAt (by simp))
    rw [h3]
    exact (injective_mfderiv_of_leftInverse (hΘ _) (hΘ' _) Θ.symm_apply_apply).comp (hinj i s)
  · exact isInteriorPoint_of_rightInverse hΘ hΘ' Θ.symm_apply_apply Θ.apply_symm_apply (hint i s)

omit [IsManifold I ∞ M] in
/-- A diffeomorphism of `M` carries smooth families of band germs to smooth families of band
germs. -/
theorem IsGermFamily.comp_diffeomorph {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : IsGermFamily I G) (Θ : M ≃ₘ⟮I, I⟯ M) : IsGermFamily I fun u i q => Θ (G u i q) :=
  ⟨fun i => Θ.contMDiff.comp (hG.1 i), fun u hu => (hG.2 u hu).comp_diffeomorph Θ⟩

omit [IsManifold I ∞ M] in
/-- A smooth family of diffeomorphisms of `M` moves a band germ through a smooth family of band
germs; the time may be reparametrised by any smooth function. -/
theorem _root_.Skein.IsBandGerm.isGermFamily_diffeomorph {n : ℕ} {g : Fin n → ℝ × ℝ → M}
    (hg : IsBandGerm I g) {Ψ : ℝ → M ≃ₘ⟮I, I⟯ M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => Ψ q.1 q.2) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) : IsGermFamily I fun u i q => Ψ (τ u) (g i q) := by
  refine ⟨fun i => ?_, fun u _ => hg.comp_diffeomorph (Ψ (τ u))⟩
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × ℝ × ℝ => (τ q.1, g i q.2)) :=
    (hτ.comp contDiff_fst).contMDiff.prodMk ((hg.1 i).comp contDiff_snd.contMDiff)
  exact hΨ.comp h2

omit [IsManifold I ∞ M] in
/-- A diffeomorphism of `M` preserves the relation of framing the same curves with the same
tangent planes. -/
theorem SameFraming.comp_diffeomorph {n n' : ℕ} {g : Fin n → ℝ × ℝ → M}
    {g' : Fin n' → ℝ × ℝ → M} (h : SameFraming I g g') (hg : IsBandGerm I g)
    (hg' : IsBandGerm I g') (Θ : M ≃ₘ⟮I, I⟯ M) :
    SameFraming I (fun i q => Θ (g i q)) fun i q => Θ (g' i q) := by
  obtain ⟨σ, ρ, hρ⟩ := h
  have hΘ : MDifferentiable I I Θ := Θ.contMDiff.mdifferentiable (by simp)
  refine ⟨σ, ρ, fun i => ⟨(hρ i).1, (hρ i).2.1, (hρ i).2.2.1, fun s => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (hρ i).2.2.2 s
  refine ⟨congrArg Θ h1, ?_⟩
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Θ (g' (σ i) q)) (ρ i s, 0) =
      (mfderiv I I Θ (g' (σ i) (ρ i s, 0))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' (σ i)) (ρ i s, 0)) :=
    mfderiv_comp _ (hΘ _) ((hg'.1 (σ i)).mdifferentiableAt (by simp))
  have e2 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Θ (g i q)) (s, 0) =
      (mfderiv I I Θ (g i (s, 0))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)) :=
    mfderiv_comp _ (hΘ _) ((hg.1 i).mdifferentiableAt (by simp))
  have key : ∀ (D₁ D₂ : E →L[ℝ] E) (f₁ f₂ : ℝ × ℝ →L[ℝ] E), D₁ = D₂ →
      LinearMap.range f₁.toLinearMap = LinearMap.range f₂.toLinearMap →
      LinearMap.range (D₁.comp f₁).toLinearMap = LinearMap.range (D₂.comp f₂).toLinearMap := by
    rintro D _ f₁ f₂ rfl h
    rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp, LinearMap.range_comp, h]
  rw [e1, e2]
  have hD : ∀ x y : M, x = y → (mfderiv I I Θ x : E →L[ℝ] E) = mfderiv I I Θ y := by
    rintro x _ rfl
    rfl
  exact key _ _ _ _ (hD _ _ h1) h2

end Skein.Fibred
