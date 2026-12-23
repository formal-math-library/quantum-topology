/-
Coordinates along the points of a clean disc exist.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetChart

/-!
# Sheet charts exist

The points of the tuples of a clean holomorphic disc form a small immersed disc near each of these
points. The discs parallel to it give holomorphic coordinates of the product of the strip and the
surface.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isSheetChart`: coordinates along the points of a clean disc.
-/

open Complex Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold Set Topology
open SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The translates of an immersed holomorphic disc in the plane are coordinates. -/
theorem exists_translates {γ : ℂ → ℂ × ℂ} (hγ : ContDiffAt ℂ ω γ 0) (h : deriv γ 0 ≠ 0) :
    ∃ w : ℂ × ℂ, ∃ U ∈ 𝓝 (0 : ℂ × ℂ), InjOn (fun x => γ x.1 + x.2 • w) U ∧ ∀ x ∈ U,
      ContDiffAt ℂ ω (fun x => γ x.1 + x.2 • w) x ∧
        Function.Injective (fderiv ℂ (fun x => γ x.1 + x.2 • w) x) := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ × ℂ, ∀ a : ℂ × ℂ, a.1 • deriv γ 0 + a.2 • w = 0 → a = 0 := by
    by_cases h₁ : (deriv γ 0).1 = 0
    · have h₂ : (deriv γ 0).2 ≠ 0 := fun h₂ => h (Prod.ext h₁ h₂)
      refine ⟨(1, 0), fun a ha => ?_⟩
      have ha₁ := congrArg Prod.fst ha
      have ha₂ := congrArg Prod.snd ha
      simp [h₁, h₂] at ha₁ ha₂
      exact Prod.ext ha₂ ha₁
    · refine ⟨(0, 1), fun a ha => ?_⟩
      have ha₁ : a.1 = 0 := by simpa [h₁] using congrArg Prod.fst ha
      exact Prod.ext ha₁ (by simpa [ha₁] using congrArg Prod.snd ha)
  set H : ℂ × ℂ → ℂ × ℂ := fun x => γ x.1 + x.2 • w
  have hH : ContDiffAt ℂ ω H 0 :=
    (ContDiffAt.comp (0 : ℂ × ℂ) (g := γ) hγ contDiffAt_fst).add
      (contDiffAt_snd.smul contDiffAt_const)
  let D : ℂ × ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (deriv γ 0) +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight w
  let A : (ℂ × ℂ) ≃L[ℂ] ℂ × ℂ := (LinearEquiv.ofInjectiveEndo (D : _ →ₗ[ℂ] _)
    ((injective_iff_map_eq_zero _).2 hw)).toContinuousLinearEquiv
  have hA : HasFDerivAt H (A : ℂ × ℂ →L[ℂ] ℂ × ℂ) 0 :=
    ((((hγ.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp (0 : ℂ × ℂ)
      hasFDerivAt_fst).add (hasFDerivAt_snd.smul_const w)).congr_fderiv (by ext <;> simp [A, D]))
  have hA' : ∀ᶠ x in 𝓝 0, Function.Injective (fderiv ℂ H x) := by
    have h₁ : range ((↑) : ((ℂ × ℂ) ≃L[ℂ] ℂ × ℂ) → _) ∈ 𝓝 (fderiv ℂ H 0) := by
      rw [hA.fderiv]
      exact A.nhds
    filter_upwards [(hH.fderiv_right (m := 0) (by simp)).continuousAt.eventually_mem h₁] with x hx
    obtain ⟨B, hB⟩ := hx
    rw [← hB]
    exact B.injective
  have he := ContDiffAt.mem_toOpenPartialHomeomorph_source hH hA (by simp)
  exact ⟨w, _, inter_mem ((OpenPartialHomeomorph.open_source _).mem_nhds he)
    ((hH.eventually (by simp)).and hA'), (OpenPartialHomeomorph.injOn _).mono inter_subset_left,
    fun x hx => hx.2⟩

/-- **Coordinates along the points of a clean disc** exist near each of these points, and they are
holomorphic. -/
theorem exists_isSheetChart {d : ℕ} {q : ℂ → SymmetricProductSpace S d} {x p : S} {ζ₀ : ℂ}
    (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω q ζ₀) (h : IsCleanAt x q ζ₀) (hp : p ∈ points (q ζ₀))
    {O : Set (ℂ × S)} (hO : O ∈ 𝓝 (ζ₀, p)) : ∃ (N : Set (ℂ × ℂ)) (G : ℂ × ℂ → ℂ × S),
      IsSheetChart q N G (fun _ => I • .id ℝ (ℂ × ℂ)) ∧ (0, 0) ∈ N ∧ G (0, 0) = (ζ₀, p) ∧
        MapsTo G N O ∧ ∀ r > 0, ∀ᶠ y in 𝓝 (ζ₀, p), y.2 ∈ points (q y.1) →
          ∃ z : ℂ, ‖z‖ < r ∧ (z, 0) ∈ N ∧ G (z, 0) = y := by
  set φ := chartAt ℂ p
  have hpφ : p ∈ φ.source := mem_chart_source ℂ p
  obtain ⟨γ, hγ₀, hγ, hγd, hγv, hγr⟩ := h.exists_immersion hq hp (inter_mem hO
    ((φ.open_source.preimage continuous_snd).mem_nhds hpφ))
  let Ψ (y : ℂ × ℂ) : ℂ × S := (y.1, φ.symm y.2)
  let γ' (t : ℂ) : ℂ × ℂ := ((γ t).1, φ (γ t).2)
  have hΨγ (t : ℂ) : Ψ (γ' t) = γ t := Prod.ext rfl (φ.left_inv (hγv t).1.2)
  have hΨ (y : ℂ × ℂ) (hy : y.2 ∈ φ.target) :
      ContMDiffAt 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω Ψ y :=
    contDiffAt_fst.contMDiffAt.prodMk ((contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas p) hy).comp y contDiffAt_snd.contMDiffAt)
  have hγ' : ContDiffAt ℂ ω γ' 0 := by
    refine contMDiffAt_iff_contDiffAt.1 (hγ.fst.prodMk_space
      (ContMDiffAt.comp (0 : ℂ) (g := φ) ?_ hγ.snd))
    exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (hγv 0).1.2
  have hΨd (y : ℂ × ℂ) (hy : y.2 ∈ φ.target) :
      Function.Injective (mfderiv 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) Ψ y) := by
    have h₁ : HasMFDerivAt 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) Ψ y ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm y.2).comp (ContinuousLinearMap.snd ℂ ℂ ℂ))) :=
      hasFDerivAt_fst.hasMFDerivAt.prodMk
        (((mdifferentiable_chart p).symm.mdifferentiableAt hy).hasMFDerivAt.comp y
          hasFDerivAt_snd.hasMFDerivAt)
    rw [h₁.mfderiv]
    intro (a : ℂ × ℂ) (b : ℂ × ℂ) hab
    have h₂ := Prod.ext_iff.1 hab
    exact Prod.ext h₂.1 ((mdifferentiable_chart p).symm.mfderiv_injective hy h₂.2)
  have hγt (t : ℂ) : (γ' t).2 ∈ φ.target := φ.map_source (hγv t).1.2
  have hd : deriv γ' 0 ≠ 0 := fun hd => by
    have h₁ := ((hΨ _ (hγt 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℂ)
      (hγ'.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    rw [show Ψ ∘ γ' = γ from funext hΨγ] at h₁
    rw [h₁.mfderiv] at hγd
    have h₂ : fderiv ℂ γ' 0 1 = fderiv ℂ γ' 0 0 := by
      rw [fderiv_apply_one_eq_deriv, hd, map_zero]
    exact one_ne_zero (α := ℂ) (hγd (a₁ := (1 : ℂ)) (a₂ := (0 : ℂ))
      (congrArg (mfderiv 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) Ψ (γ' 0)) h₂))
  obtain ⟨w, U, hU, hUi, hUd⟩ := exists_translates hγ' hd
  set H : ℂ × ℂ → ℂ × ℂ := fun x => γ' x.1 + x.2 • w
  have hH (z : ℂ) : H (z, 0) = γ' z := by simp [H]
  have hG (z : ℂ) : Ψ (H (z, 0)) = γ z := by rw [hH, hΨγ]
  have hev : ∀ᶠ x in 𝓝 0, x ∈ U ∧ (H x).2 ∈ φ.target ∧ Ψ (H x) ∈ O := by
    have hc := (hUd 0 (mem_of_mem_nhds hU)).1.continuousAt
    have h₀ : (H 0).2 ∈ φ.target := (hH 0).symm ▸ hγt 0
    have h₁ : Ψ (H 0) = (ζ₀, p) := (hG 0).trans hγ₀
    filter_upwards [hU, hc.snd.eventually_mem (φ.open_target.mem_nhds h₀),
      (ContinuousAt.comp (g := Ψ) (hΨ _ h₀).continuousAt hc).eventually_mem (h₁ ▸ hO)]
      with x hx hx' hx'' using ⟨hx, hx', hx''⟩
  obtain ⟨N, hN, hNo, h0⟩ := eventually_nhds_iff.1 hev
  have hGc (x : ℂ × ℂ) (hx : x ∈ N) : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (Ψ ∘ H) x :=
    (hΨ _ (hN x hx).2.1).comp x (hUd x (hN x hx).1).1.contMDiffAt
  have hGd (x : ℂ × ℂ) (hx : x ∈ N) : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (Ψ ∘ H) x
      (((mfderiv 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) Ψ (H x) : ℂ × ℂ →L[ℂ] ℂ × ℂ).comp
        (fderiv ℂ H x)).restrictScalars ℝ) := by
    have hz := ((hΨ _ (hN x hx).2.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((hUd x (hN x hx).1).1.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    exact ⟨hz.1, hz.2.restrictScalars ℝ⟩
  refine ⟨N, Ψ ∘ H, ⟨hNo, fun x hx => ?_, contDiffOn_const, fun x hx => ?_, fun x hx a => ?_,
    ?_, fun z hz => ?_⟩, h0, (hG 0).trans hγ₀, fun x hx => (hN x hx).2.2, fun r hr => ?_⟩
  · exact ContMDiffAt.contMDiffWithinAt
      ⟨(hGc x hx).1, ((hGc x hx).2.restrict_scalars ℝ).of_le le_top⟩
  · rw [(hGd x hx).mfderiv]
    exact (hΨd _ (hN x hx).2.1).comp (hUd x (hN x hx).1).2
  · rw [(hGd x hx).mfderiv]
    exact map_smul ((mfderiv 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) Ψ (H x) : ℂ × ℂ →L[ℂ] ℂ × ℂ).comp
      (fderiv ℂ H x)) I a
  · intro z hz z' hz' hzz
    have h₁ := Prod.ext_iff.1 hzz
    exact congrArg Prod.fst (hUi (hN _ hz).1 (hN _ hz').1
      (Prod.ext h₁.1 (φ.symm.injOn (hN _ hz).2.1 (hN _ hz').2.1 h₁.2)))
  · rw [Function.comp_apply, hG]
    exact (hγv z).2
  · obtain ⟨ρ, hρ, hρN⟩ := Metric.isOpen_iff.1 (hNo.preimage (continuous_id.prodMk
      (continuous_const (y := (0 : ℂ))))) 0 h0
    filter_upwards [hγr _ (lt_min hr hρ)] with y hy hyq
    obtain ⟨z, hz, hzy⟩ := hy hyq
    exact ⟨z, hz.trans_le (min_le_left _ _), hρN (by simpa using hz.trans_le (min_le_right _ _)),
      (hG z).trans hzy⟩

end SeibergWitten.HeegaardPlug
