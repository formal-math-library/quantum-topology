import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Perturbation
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Move
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.MorseNudge
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Raise

/-!
# Perturbations of the second height as moves of the dual sphere

A small perturbation of the height of the image of a point, supported in a compact set off the core
whose image misses the poles, is made by an orientation preserving diffeomorphism of the sphere of
the dual knot that moves no point outside the image of the set.

## Main results

* `Canon.GordonLuecke.SurgeryPair.eventually_exists_move`
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

attribute [local instance] perturbation_fact_four

/-- Off the poles the height has no critical point. -/
private theorem mfderiv_height_ne_zero {x : SphereThree} (hx : x.1 3 ^ 2 ≠ 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x : SphereThree => x.1 3) x ≠ 0 := fun h0 => by
  obtain ⟨b, q, rfl⟩ := exists_mem_range_levelPoint hx
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : SphereThree => x.1 3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contMDiff.comp contMDiff_coe_sphere
  have h1 := (hh.mdifferentiableAt (x := levelPoint b q) (by simp)).hasMFDerivAt.comp q
    ((contMDiff_levelPoint b).mdifferentiableAt (x := q) (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ((fun x : SphereThree => x.1 3) ∘ levelPoint b) q
      ((fderiv ℝ ThinPosition.levelHeight q.1).comp (.fst ℝ ℝ ℂ)) := by
    rw [show (fun x : SphereThree => x.1 3) ∘ levelPoint b =
      fun y => ThinPosition.levelHeight y.1 from funext (height_levelPoint b)]
    exact ((ThinPosition.contDiff_levelHeight.differentiable (by simp) _).hasFDerivAt.comp q
      hasFDerivAt_fst).hasMFDerivAt
  have he : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x : SphereThree => x.1 3) (levelPoint b q)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (levelPoint b) q ((1 : ℝ), (0 : ℂ))) =
      fderiv ℝ ThinPosition.levelHeight q.1 1 :=
    DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) ((1 : ℝ), (0 : ℂ))
  rw [h0] at he
  exact (ThinPosition.deriv_levelHeight_pos q.1).ne'
    ((fderiv_apply_one_eq_deriv (f := ThinPosition.levelHeight) (x := q.1)).symm.trans
      (he.symm.trans rfl))

variable (S : SurgeryPair)

/-- The perturbation carried to the dual sphere, on the image of the supports. -/
private def carried (ψ : Bool → SphereThree → ℝ) : Parameters →ₗ[ℝ] SphereThree → ℝ where
  toFun c := indicator (S.map '' ⋃ b, tsupport (ψ b)) (perturbation ψ c ∘ S.invMap)
  map_add' c c' := by
    rw [map_add, ← indicator_add']
    rfl
  map_smul' a c := by
    funext p
    rw [map_smul, RingHom.id_apply, Pi.smul_apply]
    simp only [indicator, comp_apply]
    split <;> simp

variable {S}

/-- Small perturbations supported off the core, with image off the poles, are made by moves of the
dual sphere that move no point as far as a given distance. -/
theorem eventually_exists_move {ψ : Bool → SphereThree → ℝ}
    (hψ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ b))
    (hsupp : ∀ b, tsupport (ψ b) ⊆ range (levelPoint b))
    (hT : ∀ b, ∀ x ∈ tsupport (ψ b), x ∉ coreCircle S.tube ∧ (S.map x).1 3 ^ 2 ≠ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 (0 : Parameters), ∃ (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
      (_ : IsOrientationPreserving (ManifoldOrientation.sphere 3)
        (ManifoldOrientation.sphere 3) D)
      (_ : EqOn D id (coreCircle S.dualTube)),
      (∀ p ∉ S.map '' ⋃ b, tsupport (ψ b), D p = p) ∧ (∀ p, dist (D p) p < ε) ∧
      ∀ x ∉ coreCircle S.tube, (D (S.map x)).1 3 = (S.map x).1 3 + perturbation ψ c x := by
  set T : Set SphereThree := ⋃ b, tsupport (ψ b)
  have hTc : IsCompact T := isCompact_iUnion fun b => (isClosed_tsupport (ψ b)).isCompact
  have hTK : ∀ x ∈ T, x ∉ coreCircle S.tube ∧ (S.map x).1 3 ^ 2 ≠ 1 := fun x hx =>
    (mem_iUnion.1 hx).elim fun b hb => hT b x hb
  set C := S.map '' T
  have hC : IsCompact C :=
    hTc.image_of_continuousOn (S.contMDiffOn_map.continuousOn.mono fun x hx => (hTK x hx).1)
  have hCK : ∀ p ∈ C, p ∉ coreCircle S.dualTube := by
    rintro _ ⟨x, hx, rfl⟩
    exact S.image_map.subset (mem_image_of_mem _ (hTK x hx).1)
  have hpole : IsOpen {p : SphereThree | p.1 3 ^ 2 ≠ 1} :=
    isOpen_ne_fun (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp
      continuous_subtype_val).pow 2) continuous_const
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : SphereThree => x.1 3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contMDiff.comp contMDiff_coe_sphere
  obtain ⟨v, hv, η, hη, hmove⟩ := exists_forall_small_raise hh hC hpole
    (by rintro _ ⟨x, hx, rfl⟩; exact (hTK x hx).2)
    (by rintro _ ⟨x, hx, rfl⟩; exact mfderiv_height_ne_zero (hTK x hx).2) hε
  set δ := S.carried ψ
  have hδout : ∀ c, ∀ p ∉ C, δ c p = 0 := fun c p hp => indicator_of_notMem hp _
  have hδmap : ∀ c, ∀ x ∉ coreCircle S.tube, δ c (S.map x) = perturbation ψ c x := fun c x hx => by
    by_cases hp : S.map x ∈ C
    · rw [show δ c (S.map x) = _ from indicator_of_mem hp _, comp_apply, S.invMap_map hx]
    · rw [hδout c _ hp, perturbation_eq_zero fun b => image_eq_zero_of_notMem_tsupport fun h =>
        hp ⟨x, mem_iUnion.2 ⟨b, h⟩, rfl⟩]
  have hδs : ∀ c, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (δ c) := fun c p => by
    by_cases hp : p ∈ coreCircle S.dualTube
    · exact contMDiffAt_const.congr_of_eventuallyEq
        ((hC.isClosed.isOpen_compl.eventually_mem fun h => hCK p h hp).mono (hδout c))
    refine ((contMDiff_perturbation hψ hsupp c _).comp p
      (S.contMDiffAt_invMap hp)).congr_of_eventuallyEq ?_
    filter_upwards [S.symm.isReciprocalGluing.isOpen_compl.mem_nhds hp] with p' hp'
    obtain ⟨x, hx, rfl⟩ := S.exists_map_eq hp'
    rw [hδmap c x hx, comp_apply, S.invMap_map hx]
  -- the move is small for small coefficients
  let L : SphereThree → Parameters →ₗ[ℝ] ℝ := fun p =>
    { toFun := fun c => fieldDeriv (δ c) v p
      map_add' := fun c c' => by
        rw [map_add]
        exact DFunLike.congr_fun ((((hδs c).mdifferentiableAt (x := p) (by simp)).hasMFDerivAt.add
          ((hδs c').mdifferentiableAt (x := p) (by simp)).hasMFDerivAt).mfderiv) (v p)
      map_smul' := fun a c => by
        rw [map_smul, RingHom.id_apply]
        exact DFunLike.congr_fun ((((hδs c).mdifferentiableAt (x := p)
          (by simp)).hasMFDerivAt.const_smul a).mfderiv) (v p) }
  have hsmall : ∀ᶠ c in 𝓝 (0 : Parameters),
      ∀ p, |δ c p| < η ∧ |fieldDeriv (δ c) v p| < η := by
    have key : ∀ {F : SphereThree → Parameters →ₗ[ℝ] ℝ}, (∀ c, Continuous fun p => F p c) →
        ∀ {a : ℝ}, 0 < a → ∀ᶠ c in 𝓝 (0 : Parameters), ∀ p, |F p c| < a := fun {F} hF {a} ha => by
      have hc : Continuous fun z : Parameters × SphereThree => |F z.2 z.1| :=
        (continuous_apply_parameters F hF).abs
      exact (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : Parameters))
        (P := fun c p => |F p c| < a) fun p _ => hc.continuousAt.eventually
          (eventually_lt_nhds (by simpa using ha))).mono fun c hc p => hc p (mem_univ p)
    exact (((key (F := fun p => (LinearMap.proj p).comp δ) (fun c => (hδs c).continuous)
      hη).and (key (F := L) (fun c => continuous_mfderiv_field (hδs c) hv) hη))).mono
        fun c hc p => ⟨hc.1 p, hc.2 p⟩
  filter_upwards [hsmall] with c hc
  obtain ⟨D, hD, hD0, -, hDε, hraise⟩ := hmove (δ c) (hδs c) (hδout c) hc
  exact ⟨D, hD, fun p hp => hD0 p (hδout c p fun h => hCK p h hp),
    fun p hp => hD0 p (hδout c p hp), hDε, fun x hx => by rw [hraise, hδmap c x hx]⟩

end Canon.GordonLuecke.SurgeryPair

end
