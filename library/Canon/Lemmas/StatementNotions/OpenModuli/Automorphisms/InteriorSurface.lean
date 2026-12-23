/-
The interior of a surface with an almost complex structure is a Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.ComplexCharts
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

/-!
# The interior as a Riemann surface

The isothermal coordinates of a smooth almost complex structure on a surface with boundary are the
charts of a Riemann surface, the interior.  Smooth maps that respect the structure are holomorphic
in them.

## Main results

* `StatementNotions.OpenModuli.exists_riemannSurface_interior`: the Riemann surface.
-/

open Set Function Topology Filter Bundle Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {J : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x}

/-- A map that respects the structures is holomorphic in complex coordinates. -/
theorem IsComplexChart.differentiableAt_comp {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {T : Type*} [TopologicalSpace T] [ChartedSpace H' T]
    {J' : ∀ x : T, TangentSpace I' x →L[ℝ] TangentSpace I' x} {e : OpenPartialHomeomorph S ℂ}
    {e' : OpenPartialHomeomorph T ℂ} (he : IsComplexChart J e) (he' : IsComplexChart J' e')
    {F : S → T} {x : S} (hx : x ∈ e.source) (hFx : F x ∈ e'.source)
    (hF : MDifferentiableAt I I' F x)
    (hJF : ∀ v, mfderiv I I' F x (J x v) = J' (F x) (mfderiv I I' F x v)) :
    DifferentiableAt ℂ (e' ∘ F ∘ e.symm) (e x) := by
  have hd : e.MDifferentiable I 𝓘(ℝ, ℂ) :=
    ⟨he.contMDiffOn.mdifferentiableOn (by simp), he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have hd' : MDifferentiableAt I' 𝓘(ℝ, ℂ) e' (F x) :=
    (he'.contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt (e'.open_source.mem_nhds hFx)
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e' ∘ F ∘ e.symm) (e x) := by
    refine MDifferentiableAt.comp (e x) (g := e' ∘ F) (I' := I) ?_
      (hd.mdifferentiableAt_symm (e.map_source hx))
    rw [e.left_inv hx]
    exact hd'.comp x hF
  -- its derivative in the direction of a tangent vector
  have h1 : ∀ v, fderiv ℝ (e' ∘ F ∘ e.symm) (e x) (mfderiv I 𝓘(ℝ, ℂ) e x v) =
      (mfderiv I' 𝓘(ℝ, ℂ) e' (F x) (mfderiv I I' F x v) : ℂ) := fun v => by
    have h2 : (e' ∘ F ∘ e.symm) ∘ e =ᶠ[𝓝 x] e' ∘ F := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact congrArg (e' ∘ F) (e.left_inv hy)
    have h3 := h2.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℂ))
    rw [mfderiv_comp x hg (hd.mdifferentiableAt hx), mfderiv_comp x hd' hF, mfderiv_eq_fderiv] at h3
    exact DFunLike.congr_fun h3 v
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hg.differentiableAt, ?_⟩
  obtain ⟨u, hu⟩ := (hd.mfderiv_bijective hx).2 (1 : ℂ)
  have hu' : (mfderiv I 𝓘(ℝ, ℂ) e x (J x u) : ℂ) = Complex.I :=
    (he.map_eq x hx u).trans ((congrArg (Complex.I * ·) hu).trans (mul_one _))
  have h4 := h1 (J x u)
  rw [hJF] at h4
  exact (congrArg (fderiv ℝ (e' ∘ F ∘ e.symm) (e x)) hu').symm.trans (h4.trans
    ((he'.map_eq _ hFx _).trans (congrArg (Complex.I * ·) ((h1 u).symm.trans
      (congrArg (fderiv ℝ (e' ∘ F ∘ e.symm) (e x)) hu)))))

/-- **The interior is a Riemann surface**, and the maps that respect the structure are holomorphic
on it. -/
theorem exists_riemannSurface_interior [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S]
    [Nonempty (I.interior S)] (hE : finrank ℝ E = 2) (hJ2 : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x =>
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : S => TangentSpace I x →L[ℝ] TangentSpace I x)
        x (J x)) :
    ∃ _ : ChartedSpace ℂ (I.interior S), RiemannSurface (I.interior S) ∧
      ∀ (f : I.interior S → I.interior S) (F : S → S), (∀ x, (f x : S) = F x) →
        MDifferentiable I I F → (∀ x v, mfderiv I I F x (J x v) = J (F x) (mfderiv I I F x v)) →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  have ho : IsOpen (I.interior S) := I.isOpen_interior (n := ∞) (by simp)
  choose e hmem he using fun x : I.interior S => exists_isComplexChart hE hJ2 hJ x.2
  let ι := ho.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let c : I.interior S → OpenPartialHomeomorph (I.interior S) ℂ := fun x => ι ≫ₕ e x
  have hι : ∀ x : S, x ∈ I.interior S → (ι.symm x : S) = x := fun x hx =>
    ι.right_inv (by simpa [ι] using hx)
  -- maps in the coordinates
  have key : ∀ (f : I.interior S → I.interior S) (F : S → S), (∀ x, (f x : S) = F x) →
      MDifferentiable I I F → (∀ x v, mfderiv I I F x (J x v) = J (F x) (mfderiv I I F x v)) →
      ∀ a b x, x ∈ (c a).source → f x ∈ (c b).source →
        DifferentiableAt ℂ (c b ∘ f ∘ (c a).symm) (c a x) := fun f F hf hF hJF a b x hx hfx => by
    have h1 := (he a).differentiableAt_comp (he b) hx.2 (show F x ∈ (e b).source from
      hf x ▸ hfx.2) (hF x) (hJF x)
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ContinuousAt (e a).symm (e a x) := (e a).continuousAt_symm ((e a).map_source hx.2)
    have h3 : I.interior S ∈ 𝓝 ((e a).symm (e a x)) := by
      rw [(e a).left_inv (show (x : S) ∈ (e a).source from hx.2)]
      exact ho.mem_nhds x.2
    filter_upwards [h2.preimage_mem_nhds h3] with z hz
    show e b (f (ι.symm ((e a).symm z))) = e b (F ((e a).symm z))
    rw [hf, hι _ hz]
  let _ : ChartedSpace ℂ (I.interior S) := ⟨range c, c, fun x => ⟨trivial, hmem x⟩, mem_range_self⟩
  have hRS : RiemannSurface (I.interior S) :=
    { toIsManifold := by
        refine isManifold_of_contDiffOn _ _ (I.interior S) ?_
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        have hd : DifferentiableOn ℂ (c b ∘ (c a).symm) ((c a).symm ≫ₕ c b).source :=
          fun z hz => by
            have h1 := key id id (fun _ => rfl) mdifferentiable_id (fun x v => by simp) a b
              ((c a).symm z) ((c a).map_target hz.1) hz.2
            rw [(c a).right_inv hz.1] at h1
            exact h1.differentiableWithinAt
        simpa using (hd.analyticOnNhd ((c a).symm ≫ₕ c b).open_source).contDiffOn
          (n := ω) ((c a).symm ≫ₕ c b).open_source.uniqueDiffOn
      toT2Space := inferInstance }
  refine ⟨inferInstance, hRS, fun f F hf hF hJF x => ?_⟩
  refine (mdifferentiableAt_iff_of_mem_source (mem_chart_source ℂ x)
    (mem_chart_source ℂ (f x))).2 ⟨?_, ?_⟩
  · exact (continuous_induced_rng.2 (by
      rw [show Subtype.val ∘ f = F ∘ Subtype.val from funext hf]
      exact hF.continuous.comp continuous_subtype_val)).continuousAt
  · simpa using! (key f F hf hF hJF x (f x) x ⟨trivial, hmem x⟩
      ⟨trivial, hmem _⟩).differentiableWithinAt

end StatementNotions.OpenModuli

end
