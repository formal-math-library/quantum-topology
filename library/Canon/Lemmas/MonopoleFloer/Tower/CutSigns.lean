/-
The signed counts of the trajectories that `U` counts for a single reducible zero.
-/
import Canon.Lemmas.MonopoleFloer.PlaneBorders
import Canon.Lemmas.MonopoleFloer.Tower.PlaneBorder

/-!
# The signed counts over a flat connection

## Main result

* `MonopoleFloer.HasOneZero.isUnit_integralCutReducible`: neighbouring stable classes have the
  count one, up to the sign.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a) {F : DiracBasis he u q a} {N : ℤ ≃ CriticalClass he u q}
  (hN : ∀ n, (N n).IsRepresentedBy he u q ⟨a, 0, F.vector n⟩) (d : OrientationData he u q) {p : Y}
  (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ})
  (hl : ∀ b r φ η, IsSmoothField (b, φ) → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η → ∀ z : ℂ,
    σ.1 ⟨b, r, fun y => φ y + spinorSMul (direction he u y) z (η y)⟩ =
      σ.1 ⟨b, r, φ⟩ + z * σ.1 ⟨b, r, η⟩)
  (h0 : ∀ c, IsCriticalPoint he u q c → σ.1 c ≠ 0)

include h hN hl h0

/-- **The count is a sign** for neighbouring stable classes. -/
theorem HasOneZero.isUnit_integralCutReducible {n : ℤ} (hn : 0 ≤ n) :
    IsUnit (integralCutReducible d σ (N (n + 1)) (N n)) := by
  have hσ := σ.2.1
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have h1 := h.support_cut F h0 n
  have h2 : (F.cut σ.1 n).support.Nonempty := by simp [h1]
  have h3 : (F.cut σ.1 n).support.max' h2 = n + 1 := by simp [h1]
  have h4 : (F.cut σ.1 n).support.min' h2 = n := by simp [h1]
  have hγ : IsTrajectory he u q (N (n + 1)) (N n) (F.path (F.cut σ.1 n)) :=
    (h.isTrajectory_iff F fun t => ⟨rfl, rfl⟩).2
      ⟨_, h2, rfl, by rw [h3]; exact hN _, by rw [h4]; exact hN _⟩
  obtain ⟨γ, hγt, hγ₀, hγ₁, K, hK, hKγ⟩ := h.exists_extended_path
    (hT := FurtherTheory.solvableOperator_of_frame hu hu0 (hn := contMDiff_direction he u hu hu0)) F
      h2
  obtain ⟨-, -, -, ⟨c₀, r₀, t₀⟩, c₁, r₁, t₁⟩ := id hγ
  obtain rfl : c₀ = γ ⊥ := (t₀.unique (F.tendsToPoint_path_atBot h h2)).trans hγ₀.symm
  obtain rfl : c₁ = γ ⊤ := (t₁.unique (F.tendsToPoint_path_atTop h h2)).trans hγ₁.symm
  rw [integralCutReducible, if_neg fun h5 => ((h.mem_unstableClasses_iff hN n).1 h5.2).not_ge hn,
    if_neg fun h5 => ((h.mem_unstableClasses_iff hN _).1 h5.1).not_ge (by omega),
    (h.cutTrajectories_eq_singleton hl h0 hN hσ n).2]
  obtain ⟨β, hβ⟩ := h.exists_isPlaneBorder F hl h0 hσ hn
  have h5 : F.path (F.cut σ.1 n) = fun t : ℝ => γ t := funext fun t => (hγt t).symm
  rw [h5] at hβ hγ t₀ t₁ ⊢
  exact isUnit_signedCount_plane hσ h.isTame d hK hKγ hγ r₀ r₁
    (h.isNondegenerate r₁.choose) t₀ t₁ ⟨β, hβ⟩

end MonopoleFloer
