import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A motion of the normal disc carried by a tube

A map of the plane, the identity off the unit disc, pushes a tube along all its discs at once and
fixes the rest. If it takes the punctured plane diffeomorphically onto the complement of a set,
the push takes the complement of the core diffeomorphically onto that of the set in all discs.

## Main definitions

* `Canon.tubePush`

## Main results

* `Canon.bijOn_tubePush`, `Canon.isLocalDiffeomorphAt_tubePush`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

variable {M : Type*} {τ : Circle × ℂ → M} {Φ : ℂ → ℂ} {Z : Set ℂ}

/-- The map acting as `Φ` on each disc of the tube, and as the identity elsewhere. -/
def tubePush (τ : Circle × ℂ → M) (Φ : ℂ → ℂ) : M → M :=
  extend τ (fun p => τ (p.1, Φ p.2)) id

theorem tubePush_apply (hτ : Injective τ) (θ : Circle) (w : ℂ) :
    tubePush τ Φ (τ (θ, w)) = τ (θ, Φ w) :=
  hτ.extend_apply _ _ _

theorem tubePush_of_notMem {x : M} (hx : x ∉ range τ) : tubePush τ Φ x = x :=
  extend_apply' _ _ _ hx

/-- Off the closed unit tube the push moves nothing. -/
theorem tubePush_eq_self (hτ : Injective τ) (hfix : ∀ w, 1 ≤ ‖w‖ → Φ w = w) {x : M}
    (hx : x ∉ τ '' (univ ×ˢ ball 0 1)) : tubePush τ Φ x = x := by
  by_cases h : x ∈ range τ
  · obtain ⟨⟨θ, w⟩, rfl⟩ := h
    rw [tubePush_apply hτ, hfix w]
    exact not_lt.1 fun hw => hx ⟨(θ, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, rfl⟩
  · exact tubePush_of_notMem h

/-- The push takes the complement of the core onto that of the set in all discs. -/
theorem bijOn_tubePush (hτ : Injective τ) (hΦ : BijOn Φ {0}ᶜ Zᶜ) :
    BijOn (tubePush τ Φ) (τ '' (univ ×ˢ {0}))ᶜ (τ '' (univ ×ˢ Z))ᶜ := by
  refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun y hy => ?_⟩
  · by_cases h : x ∈ range τ
    · obtain ⟨⟨θ, w⟩, rfl⟩ := h
      rw [tubePush_apply hτ]
      rintro ⟨⟨θ', v⟩, ⟨-, hv⟩, e⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (hτ e)
      exact hΦ.mapsTo (fun h => hx ⟨(θ, w), ⟨mem_univ _, h⟩, rfl⟩) hv
    · rw [tubePush_of_notMem h]
      exact fun h' => h (image_subset_range _ _ h')
  · by_cases h : x ∈ range τ <;> by_cases h' : y ∈ range τ
    · obtain ⟨⟨θ, w⟩, rfl⟩ := h
      obtain ⟨⟨θ', v⟩, rfl⟩ := h'
      rw [tubePush_apply hτ, tubePush_apply hτ] at e
      obtain ⟨rfl, hwv⟩ := Prod.mk.inj (hτ e)
      obtain rfl : w = v := hΦ.injOn (fun h => hx ⟨(θ, w), ⟨mem_univ _, h⟩, rfl⟩)
        (fun h => hy ⟨(θ, v), ⟨mem_univ _, h⟩, rfl⟩) hwv
      rfl
    · obtain ⟨⟨θ, w⟩, rfl⟩ := h
      rw [tubePush_apply hτ, tubePush_of_notMem h'] at e
      exact absurd ⟨_, e⟩ h'
    · obtain ⟨⟨θ', v⟩, rfl⟩ := h'
      rw [tubePush_apply hτ, tubePush_of_notMem h] at e
      exact absurd ⟨_, e.symm⟩ h
    · rwa [tubePush_of_notMem h, tubePush_of_notMem h'] at e
  · by_cases h : y ∈ range τ
    · obtain ⟨⟨θ, v⟩, rfl⟩ := h
      obtain ⟨w, hw, rfl⟩ := hΦ.surjOn fun h => hy ⟨(θ, v), ⟨mem_univ _, h⟩, rfl⟩
      refine ⟨τ (θ, w), ?_, tubePush_apply hτ θ w⟩
      rintro ⟨⟨θ', w'⟩, ⟨-, hw'⟩, e⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (hτ e)
      exact hw hw'
    · exact ⟨y, fun h' => h (image_subset_range _ _ h'), tubePush_of_notMem h⟩

variable [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Off the core the push is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_tubePush (hτ : IsOpenEmbedding τ)
    (hτd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ)
    (hΦ : BijOn Φ {0}ᶜ Zᶜ) (hfix : ∀ w, 1 ≤ ‖w‖ → Φ w = w)
    (hd : ∀ w ≠ 0, ContDiffAt ℝ ∞ Φ w) (hb : ∀ w ≠ 0, Bijective (fderiv ℝ Φ w)) {x : M}
    (hx : x ∉ τ '' (univ ×ˢ {0})) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (tubePush τ Φ) x := by
  have : Nonempty M := ⟨x⟩
  have hcore : IsClosed (τ '' (univ ×ˢ ({0} : Set ℂ))) :=
    ((isCompact_univ.prod isCompact_singleton).image hτ.continuous).isClosed
  have key : ∀ y ∉ τ '' (univ ×ˢ ({0} : Set ℂ)), ∃ f : M → M,
      tubePush τ Φ =ᶠ[𝓝 y] f ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y := by
    intro y hy
    by_cases h : y ∈ range τ
    · obtain ⟨⟨θ, w⟩, rfl⟩ := h
      have hw : w ≠ 0 := fun e => hy ⟨(θ, w), ⟨mem_univ _, e⟩, rfl⟩
      have hΦd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ w := by
        refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_compl_singleton
          (contMDiffOn_iff_contDiffOn.2 fun v hv => (hd v hv).contDiffWithinAt) hw ?_
        rw [mfderiv_eq_fderiv]
        exact hb w hw
      set q := hτd (θ, w)
      refine ⟨fun z => τ ((q.localInverse z).1, Φ (q.localInverse z).2), ?_, ?_⟩
      · filter_upwards [q.localInverse.open_source.mem_nhds q.localInverse_mem_source]
          with z hz
        conv_lhs => rw [← q.localInverse_right_inv hz]
        exact tubePush_apply hτ.injective _ _
      · have h1 := q.localInverse_isLocalDiffeomorphAt
        have e : q.localInverse (τ (θ, w)) = (θ, w) :=
          q.localInverse_left_inv q.localInverse_mem_target
        have h2 : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
            (fun p : Circle × ℂ => (p.1, Φ p.2)) (q.localInverse (τ (θ, w))) := by
          rw [e]
          exact ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph θ).prodMap hΦd
        exact IsLocalDiffeomorphAt.comp (𝓡 3) M (h1.comp _ _ h2) (hτd _)
    · refine ⟨id, ?_, (Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph y⟩
      filter_upwards [((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).image
        hτ.continuous).isClosed.isOpen_compl.mem_nhds fun h' => h (image_subset_range _ _ h')]
        with z hz
      exact tubePush_eq_self hτ.injective hfix fun h' =>
        hz (image_mono (prod_mono subset_rfl ball_subset_closedBall) h')
  refine isLocalDiffeomorphAt_of_injOn hcore.isOpen_compl (fun y hy => ?_)
    (bijOn_tubePush hτ.injective hΦ).injOn (fun y hy => ?_) hx
  · obtain ⟨f, e, hf⟩ := key y hy
    exact (hf.contMDiffAt.congr_of_eventuallyEq e).contMDiffWithinAt
  · obtain ⟨f, e, hf⟩ := key y hy
    rw [e.mfderiv_eq]
    exact bijective_differential (I := 𝓡 3) (J := 𝓡 3) hf (by simp)

end Canon

end
