import Canon.Models.MirrorObstruction.LocalEnds
import Canon.Models.MirrorObstruction.TameBalls
import Canon.Skein.Surface.ThickenedOrientation

noncomputable section

namespace AffineMirror

open Set Topology Function unitInterval KauffmanBracketSanity SphereDiscSizing
open scoped ContDiff Manifold

/-- Carrying an orientation along a linear equivalence commutes with reindexing it. -/
theorem reindex_map {M N ι ι' : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℝ M] [Module ℝ N] (f : ι ≃ ι') (e : M ≃ₗ[ℝ] N) (o : Orientation ℝ M ι) :
    Orientation.reindex ℝ N f (Orientation.map ι e o) =
      Orientation.map ι' e (Orientation.reindex ℝ M f o) := by
  induction o using Module.Ray.ind with | h v hv =>
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]

/-- Read through `Φ ∘ ψ`, an oriented cube chart of an orientation given by affine charts is the
restriction to the cube of a map of `ℝ³` that is `C²` on an open set containing the cube, with
positive Jacobian determinant at the centre when `Φ` carries the base orientation to the
standard orientation of `ℝ³`. -/
theorem exists_of_mem_orientedCharts_ofAffineCharts (ψ : M → E) (c : E)
    (L : M → (E ≃L[ℝ] E)) (h : ∀ x z, extChartAt J x z = c + L x (ψ z))
    (o₀ : Orientation ℝ E (Fin (Module.finrank ℝ E))) (Φ : E ≃L[ℝ] ℝ × ℝ × ℝ)
    (hΦ : Orientation.map (Fin 3) Φ.toLinearEquiv
      (Orientation.reindex ℝ E (finCongr (Fact.out : Module.finrank ℝ E = 3)) o₀) =
        Canon.Skein.StandardBall.orientation)
    {β : C(SkeinCube, M)}
    (hβ : β ∈ SkeinCube.orientedCharts (ManifoldOrientation.ofAffineCharts ψ c L h o₀)) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsOpen U ∧
      Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ U ∧ ContDiffOn ℝ 2 W U ∧ (∀ p, Φ (ψ (β p)) = W p.1) ∧
      0 < LinearMap.det (fderiv ℝ W 0 : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) := by
  obtain ⟨-, U, T, hU, hsub, hT, -, hder, hβT⟩ := hβ
  have hq : ∀ v ∈ Icc (-1 : ℝ × ℝ × ℝ) 1, ∃ q : Canon.Skein.StandardBall,
      ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)) = v := by
    rintro v ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨(⟨v.1, h1, h4⟩, ⟨v.2.1, h2, h5⟩, ⟨v.2.2, h3, h6⟩), rfl⟩
  have h0mem : (0 : ℝ × ℝ × ℝ) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 :=
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  have hcU : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ U := fun v hv => by
    obtain ⟨q, rfl⟩ := hq v hv
    exact hsub q
  have hψ : ∀ p y, Φ (ψ (T y)) = Φ ((L (T p)).symm (extChartAt J (T p) (T y) - c)) := by
    intro p y
    rw [h, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hg : ∀ p ∈ U, ContDiffAt ℝ ∞ (fun y => extChartAt J (T p) (T y)) p := by
    intro p hp
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ T p := (hT p hp).contMDiffAt (hU.mem_nhds hp)
    exact contMDiffAt_iff_contDiffAt.1 (contMDiffAt_iff_target.1 h1).2
  have hW : ∀ p ∈ U, ContDiffAt ℝ ∞ (fun y => Φ (ψ (T y))) p := by
    intro p hp
    have e : (fun y => Φ (ψ (T y))) =
        fun y => Φ ((L (T p)).symm (extChartAt J (T p) (T y) - c)) := funext (hψ p)
    rw [e]
    exact Φ.contDiff.contDiffAt.comp p
      ((L (T p)).symm.contDiff.contDiffAt.comp p ((hg p hp).sub contDiffAt_const))
  refine ⟨U, fun y => Φ (ψ (T y)), hU, hcU,
    fun p hp => ((hW p hp).of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt, fun p => ?_, ?_⟩
  · obtain ⟨q, hq'⟩ := hq p.1 p.2
    have e : SkeinCube.ofStandardBall q = p := Subtype.ext hq'
    have := hβT q
    rw [ContinuousMap.comp_apply, e] at this
    rw [this, hq']
  · obtain ⟨e, he, ho⟩ := hder 0 (hcU h0mem)
    have hd : HasFDerivAt (fun y => extChartAt J (T 0) (T y)) (e : (ℝ × ℝ × ℝ) →L[ℝ] E) 0 := by
      rw [he]
      exact ((hg 0 (hcU h0mem)).differentiableAt (by simp)).hasFDerivAt
    have hd' : HasFDerivAt (fun y => Φ (ψ (T y)))
        ((((Φ : E →L[ℝ] ℝ × ℝ × ℝ).comp ((L (T 0)).symm : E →L[ℝ] E)).comp
          (e : (ℝ × ℝ × ℝ) →L[ℝ] E))) 0 := by
      have e' : (fun y => Φ (ψ (T y))) =
          fun y => ((Φ : E →L[ℝ] ℝ × ℝ × ℝ).comp ((L (T 0)).symm : E →L[ℝ] E))
            (extChartAt J (T 0) (T y) - c) := funext (hψ 0)
      rw [e']
      exact ((Φ : E →L[ℝ] ℝ × ℝ × ℝ).comp ((L (T 0)).symm : E →L[ℝ] E)).hasFDerivAt.comp 0
        (hd.sub_const c)
    let f : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) :=
      e.toLinearEquiv.trans ((L (T 0)).symm.toLinearEquiv.trans Φ.toLinearEquiv)
    have hf : ((fderiv ℝ (fun y => Φ (ψ (T y))) 0 : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) = (f : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) := by
      rw [hd'.fderiv]
      rfl
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
      simp only [Fintype.card_fin, Module.finrank_prod, Module.finrank_self]
    rw [hf]
    refine (Orientation.map_eq_iff_det_pos Canon.Skein.StandardBall.orientation _ hcard).1 ?_
    have ho' : Orientation.map (Fin 3) e.toLinearEquiv Canon.Skein.StandardBall.orientation =
        Orientation.map (Fin 3) (L (T 0)).toLinearEquiv
          (Orientation.reindex ℝ E (finCongr (Fact.out : Module.finrank ℝ E = 3)) o₀) := by
      rw [ho, ← reindex_map]
      rfl
    have hLL : (L (T 0)).toLinearEquiv.trans
        ((L (T 0)).symm.toLinearEquiv.trans Φ.toLinearEquiv) = Φ.toLinearEquiv :=
      LinearEquiv.ext fun v => by
        show Φ ((L (T 0)).symm (L (T 0) v)) = Φ v
        rw [ContinuousLinearEquiv.symm_apply_apply]
    simp only [f]
    rw [← ManifoldOrientation.orientation_map_map, ho', ManifoldOrientation.orientation_map_map,
      hLL, hΦ]

/-- On a manifold with affine charts in a continuous injective global coordinate `ψ`, with a
linear isomorphism `Φ : E ≃ ℝ³` carrying the base orientation to the standard one, no oriented
cube chart is isotopic through tame balls to the mirror image of an oriented cube chart. -/
theorem noMirrorJoin_ofAffineCharts (ψ : M → E) (hψc : Continuous ψ) (hψi : Injective ψ)
    (c : E) (L : M → (E ≃L[ℝ] E)) (h : ∀ x z, extChartAt J x z = c + L x (ψ z))
    (o₀ : Orientation ℝ E (Fin (Module.finrank ℝ E))) (Φ : E ≃L[ℝ] ℝ × ℝ × ℝ)
    (hΦ : Orientation.map (Fin 3) Φ.toLinearEquiv
      (Orientation.reindex ℝ E (finCongr (Fact.out : Module.finrank ℝ E = 3)) o₀) =
        Canon.Skein.StandardBall.orientation) :
    owed_noMirrorJoin (ManifoldOrientation.ofAffineCharts ψ c L h o₀) := by
  intro β₁ h₁ β₂ h₂ hj
  obtain ⟨U₁, T₁, hU₁, hc₁, hT₁, hβ₁, hp₁⟩ :=
    exists_of_mem_orientedCharts_ofAffineCharts ψ c L h o₀ Φ hΦ h₁
  obtain ⟨U₂, T₂, hU₂, hc₂, hT₂, hβ₂, hp₂⟩ :=
    exists_of_mem_orientedCharts_ofAffineCharts ψ c L h o₀ Φ hΦ h₂
  obtain ⟨H, hH, h0, h1⟩ := hj
  let K : C(I × SkeinCube, ℝ × ℝ × ℝ) :=
    ⟨fun q => Φ (ψ (H q)), Φ.continuous.comp (hψc.comp H.continuous)⟩
  let R : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))
  have hR : LinearMap.det (R : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) = -1 := by
    have e : (R : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) =
        LinearMap.prodMap (-LinearMap.id) LinearMap.id := LinearMap.ext fun _ => rfl
    rw [e, LinearMap.det_prodMap]
    simp
  have hRc : ∀ v ∈ Icc (-1 : ℝ × ℝ × ℝ) 1, R v ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 :=
    fun v hv => (SkeinCube.reflect ⟨v, hv⟩).2
  have h0mem : (0 : ℝ × ℝ × ℝ) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 :=
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  have hfd : fderiv ℝ (T₁ ∘ R) 0 = (fderiv ℝ T₁ 0).comp R := by
    have hT : HasFDerivAt T₁ (fderiv ℝ T₁ 0) (R 0) := by
      rw [map_zero]
      exact ((hT₁.differentiableOn (by norm_num) 0 (hc₁ h0mem)).differentiableAt
        (hU₁.mem_nhds (hc₁ h0mem))).hasFDerivAt
    exact (hT.comp 0 R.hasFDerivAt).fderiv
  have hdet : LinearMap.det (fderiv ℝ (T₁ ∘ R) 0 : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) *
      LinearMap.det (fderiv ℝ T₂ 0 : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) < 0 := by
    have e : (((fderiv ℝ T₁ 0).comp R : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) =
        (fderiv ℝ T₁ 0 : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) ∘ₗ
          (R : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) := rfl
    rw [hfd, e, LinearMap.det_comp, hR]
    nlinarith
  obtain ⟨t, ht⟩ := Degree3.not_injective_of_opposite_jacobians_on K (W₀ := T₁ ∘ R) (W₁ := T₂)
    (hU₁.preimage R.continuous) hU₂ (fun v hv => hc₁ (hRc v hv)) hc₂
    (hT₁.comp R.contDiff.contDiffOn (fun v hv => hv)) hT₂
    (fun x => by
      change Φ (ψ (H (0, x))) = T₁ (R x.1)
      rw [h0 x]
      exact hβ₁ _)
    (fun x => by
      change Φ (ψ (H (1, x))) = T₂ x.1
      rw [h1 x]
      exact hβ₂ _) hdet
  exact ht (Φ.injective.comp (hψi.comp (injective_of_isTameBall (hH t))))

end AffineMirror

end
