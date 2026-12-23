/-
Smooth curves deformed by almost conformal homeomorphisms.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Components
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Topology

/-!
# Families of smooth curves

An almost conformal homeomorphism of smooth curves carrying the marks to the marks is a
deformation.  So if the smooth curves are given by a parameter in a path connected set, and
curves with parameters close to the one of a curve are related to it by such maps with small
dilatation, the smooth curves form a path connected set of the moduli space.

## Main results

* `isDeformationWithin_of_homeomorph`.
* `isPathConnected_smooth_of_parameter`.
-/

open Function Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- **A homeomorphism of smooth curves is a deformation** if it is continuously differentiable,
almost conformal and carries the marks to the marks. -/
theorem isDeformationWithin_of_homeomorph {C D : StableNodalCurve g n} (hC : C.nodes = 0)
    (hD : D.nodes = 0) (H : C.carrier ≃ₜ D.carrier) (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H)
    {ε : ℝ} (hdil : HasDilatationLE H univ ε) (hm : ∀ i, H (C.mark i) = D.mark i)
    (K : Set C.carrier) : C.IsDeformationWithin K ε D := by
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  have : IsEmpty (Fin D.nodes) := by rw [hD]; infer_instance
  let F : C(D.carrier, C.Glued) :=
    ⟨fun y => C.toGlued (H.symm y), (continuous_toGlued C).comp H.symm.continuous⟩
  let f := liftGlued D F isEmptyElim
  have hf : ∀ x, f (D.toGlued (H x)) = C.toGlued x := fun x => by
    rw [liftGlued_toGlued]
    exact congrArg C.toGlued (H.symm_apply_apply x)
  refine ⟨f, fun q => ?_, fun i => by rw [← hm, hf], fun q hq => ?_,
    Injective.injOn fun p q hpq => ?_,
    fun p hp => ?_, univ, H, isOpen_univ, subset_univ _, hH.contMDiffOn, fun x _ => hf x,
    fun x _ => hdil x (mem_univ x)⟩
  · obtain ⟨x, rfl⟩ := surjective_toGlued C q
    exact ⟨_, hf x⟩
  · obtain ⟨k, -⟩ := hq
    exact isEmptyElim k
  · obtain ⟨a, rfl⟩ := surjective_toGlued D p
    obtain ⟨b, rfl⟩ := surjective_toGlued D q
    rw [← H.apply_symm_apply a, ← H.apply_symm_apply b] at hpq ⊢
    rw [hf, hf] at hpq
    rw [injective_toGlued hC hpq]
  · obtain ⟨k, -⟩ := hp
    exact isEmptyElim k

/-- **Connectedness from a parameter.**  If every smooth curve has a parameter in a path connected
set `S`, every point of `S` is a parameter, and curves with parameters near one of `C` are within
every `(K, ε)` of `C`, the smooth curves form a path connected set. -/
theorem isPathConnected_smooth_of_parameter {S : Set ℂ} (hS : IsPathConnected S)
    {R : StableNodalCurve g n → ℂ → Prop}
    (hsmooth : ∀ s C, R C s → C.nodes = 0)
    (hparam : ∀ C : StableNodalCurve g n, C.nodes = 0 → ∃ s ∈ S, R C s)
    (hcurve : ∀ s ∈ S, ∃ C, R C s)
    (hclose : ∀ C, ∀ s ∈ S, R C s → ∀ ε > (0 : ℝ), ∀ᶠ s' in 𝓝[S] s, ∀ D, R D s' →
      C.IsDeformationWithin univ ε D) :
    IsPathConnected {x : StableNodalCurve.Moduli g n |
      ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x} := by
  classical
  set T := {x : StableNodalCurve.Moduli g n |
    ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x}
  obtain ⟨s₀, hs₀, hS'⟩ := hS
  obtain ⟨C₀, hC₀⟩ := hcurve s₀ hs₀
  let Φ : ℂ → StableNodalCurve.Moduli g n := fun s =>
    if h : s ∈ S then .mk (hcurve s h).choose else .mk C₀
  have hT : ∀ s ∈ S, Φ s ∈ T := fun s hs =>
    ⟨_, hsmooth s _ (hcurve s hs).choose_spec,
      (show Φ s = _ from dif_pos hs).symm⟩
  have key : ∀ C, ∀ s ∈ S, R C s → Tendsto Φ (𝓝[S] s) (𝓝 (.mk C)) := fun C s hs hC => by
    rw [(nhds_hasBasis C).tendsto_right_iff]
    rintro ⟨K, ε⟩ ⟨-, -, hε⟩
    filter_upwards [hclose C s hs hC ε hε, self_mem_nhdsWithin] with s' hs' hs'S
    exact ⟨_, (hs' _ (hcurve s' hs'S).choose_spec).mono (subset_univ K) le_rfl,
      (show Φ s' = _ from dif_pos hs'S).symm⟩
  have hΦ : ContinuousOn Φ S := fun s hs => by
    show Tendsto Φ (𝓝[S] s) (𝓝 (Φ s))
    rw [show Φ s = _ from dif_pos hs]
    exact key _ s hs (hcurve s hs).choose_spec
  refine ⟨Φ s₀, hT s₀ hs₀, ?_⟩
  rintro x ⟨C, hC, rfl⟩
  obtain ⟨s, hs, hR⟩ := hparam C hC
  have hsp : Φ s ⤳ .mk C := specializes_iff_pure.2
    (by simpa [Tendsto] using (key C s hs hR).mono_left (pure_le_nhdsWithin hs))
  obtain ⟨γ, hγ⟩ := hS' hs
  refine JoinedIn.trans ⟨γ.map' (hΦ.mono (range_subset_iff.2 hγ)), fun t => hT _ (hγ t)⟩ ?_
  exact hsp.joinedIn (hT s hs) ⟨C, hC, rfl⟩

end StableMappingClass.Moduli
