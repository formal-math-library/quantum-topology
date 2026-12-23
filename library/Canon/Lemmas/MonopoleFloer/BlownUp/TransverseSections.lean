/-
Generic members of affine families of sections of the line bundle of a basepoint.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.MonopoleFloer.BlownUp.Obstruction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Sections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.RegularZeros

/-!
# Transverse sections on the blow-up

Let countably many families of points of the blow-up meet all trajectories at time zero, up to
gauge.  A section of the line bundle of a basepoint is generic if it has regular zeros on all of
them.  So in an affine family of sections whose parameters change the values at each point at will
the generic sections are dense.

## Main results

* `MonopoleFloer.IsPointFamilyAt.isTransverseAt`: regular zeros on a family.
* `MonopoleFloer.exists_isGδ_isGenericSection`: generic members of a family of sections.
-/

open scoped Manifold ContDiff
open Set Manifold Function FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {p : Y}

include hu hu0 hq

/-- **A section with a regular zero on a family of points** is transverse to zero along the
trajectory to which the family belongs. -/
theorem IsPointFamilyAt.isTransverseAt {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) {a b : CriticalClass he u q}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)}
    (hT : ∀ g : Y → ℂ, ∀ v ∈ T, (fun t => turnTangent he u g (v t)) ∈ T) {k : ℕ}
    {F : (Fin k → ℝ) → BlownUp Y} (hF : IsSmoothPointFamily F) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {s : Fin k → ℝ} (h : IsPointFamilyAt he u q T F s fun t => (γ t).gauge (e := e) he u g)
    (h1 : Surjective (fderiv ℝ (fun w => σ (F w)) s)) : IsTransverseAt he u q σ T γ := by
  have hgi := inv_mem_gaugeGroup hg
  have hγ' := hγ.gauge hu hu0 hq hg
  have hgp : g p ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 p])
  intro z
  obtain ⟨v, hv⟩ := h1 (g p * z)
  obtain ⟨w, hwT, hw, hw0, hwv⟩ := h.exists_isDecaying v
  have hws (t : ℝ) := (hw.1.2 t).1
  have hback (t : ℝ) := gauge_inv_gauge (he := he) hu0 hg (γ t)
  refine ⟨_, hT (fun y => (g y)⁻¹) w hwT, ?_, funext fun t => ?_, ?_⟩
  · have h2 := hw.gauge hu hu0 hgi hγ'
    simpa only [hback] using h2
  · have h2 := linearisedFlow_gauge hu hu0 hq hgi (γ := fun t => (γ t).gauge (e := e) he u g)
      (hγ'.2.1 t).1 (hws t)
    simp only [hback, hw0] at h2
    rw [h2]
    exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [turnTangent, spinorSMul]))
  · have hc : IsSmoothTangentPath (coordinates fun t : ℝ => F (s + t • v)) := by
      have h2 : ContDiff ℝ ∞ fun t : ℝ => s + t • v :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      exact ⟨isSmoothFamily_comp hF.1 h2, hF.2.comp h2⟩
    have h2 := (hasDerivAt_section hσ hc).deriv
    rw [← hwv, show deriv (fun t : ℝ => σ (F (s + t • v))) 0 = _ from
      ((hσ.2 k F hF).differentiable (by simp) s).lineDeriv_eq_fderiv, hv] at h2
    have h3 (r : ℝ) : σ ((F (s + (0 : ℝ) • v)).move r (w 0)) =
        g p * σ ((γ 0).move r (turnTangent he u (fun y => (g y)⁻¹) (w 0))) := by
      have h5 := hσ.apply_gauge hg
        (c := (γ 0).move r (turnTangent he u (fun y => (g y)⁻¹) (w 0)))
        (isSmoothField_add_smul (hγ.2.1 0).1 (isSmoothField_turnField
          (contMDiff_direction he u hu hu0) hgi (hws 0)) r)
      rw [gauge_move, turnTangent_inv hu0 hg, show (γ 0).gauge _ _ g = F s from h.apply_zero] at h5
      rwa [zero_smul, add_zero]
    simp only [h3, deriv_const_mul_field] at h2
    exact (mul_left_cancel₀ hgp h2).symm

/-- **Generic members of an affine family of sections are generic sections** if the parameters give
all values at each point, and countably many families of points meet all trajectories. -/
theorem exists_isGδ_isGenericSection {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {S : P → BlownUp Y → ℂ}
    (hS : ∀ κ, IsBasepointSection e (direction he u) p (S κ))
    (hL : ∀ c, IsConfiguration e c → ∃ L : P →L[ℝ] ℂ, Surjective L ∧ ∀ κ, S κ c = S 0 c + L κ)
    {T : Set (Σ k, (Fin k → ℝ) → BlownUp Y)} (hT : T.Countable)
    (hTF : ∀ F ∈ T, IsSmoothPointFamily F.2 ∧ ∀ s, IsConfiguration e (F.2 s))
    (hTγ : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ →
      ∃ F ∈ T, ∃ g ∈ gaugeGroup Y, ∃ s,
        ((∀ t, 0 < (γ t).radius) → IsPointFamilyAt he u q univ F.2 s
          fun t => (γ t).gauge (e := e) he u g) ∧
        ((∀ t, (γ t).radius = 0) → IsPointFamilyAt he u q boundaryVariations F.2 s
          fun t => (γ t).gauge (e := e) he u g)) :
    ∃ G : Set P, IsGδ G ∧ Dense G ∧ ∀ κ ∈ G, IsGenericSection he u q p (S κ) := by
  have := hT.to_subtype
  choose! L hL hLS using hL
  have hLF (F : T) (κ : P) : (fun w => L (F.1.2 w) κ) = fun w => S κ (F.1.2 w) - S 0 (F.1.2 w) :=
    funext fun w => by rw [hLS _ ((hTF F F.2).2 w) κ, add_sub_cancel_left]
  choose G hG hGd hGκ using fun F : T => exists_isGδ_surjective_fderiv
    ((hS 0).2 _ _ (hTF F F.2).1) (T := fun w => L (F.1.2 w)) fun κ => by
      rw [hLF]
      exact ((hS κ).2 _ _ (hTF F F.2).1).sub ((hS 0).2 _ _ (hTF F F.2).1)
  refine ⟨⋂ F, G F, .iInter hG, dense_iInter_of_Gδ hG hGd, fun κ hκ =>
    ⟨hS κ, fun a b γ hγ h0 => ?_⟩⟩
  obtain ⟨F, hF, g, hg, s, h1, h2⟩ := hTγ a b γ hγ
  have key {A : Set (ℝ → Tangent Y)}
      (hA : ∀ g : Y → ℂ, ∀ v ∈ A, (fun t => turnTangent he u g (v t)) ∈ A)
      (h : IsPointFamilyAt he u q A F.2 s fun t => (γ t).gauge (e := e) he u g) :
      IsTransverseAt he u q (S κ) A γ := by
    have h3 : S κ (F.2 s) = 0 := by
      rw [← h.apply_zero, (hS κ).apply_gauge hg (hγ.2.1 0).1, h0, mul_zero]
    have h4 := hGκ ⟨F, hF⟩ κ (mem_iInter.1 hκ _) s (hL _ ((hTF F hF).2 s))
      (by rw [← hLS _ ((hTF F hF).2 s) κ, h3])
    simp only [← hLS _ ((hTF F hF).2 _) κ] at h4
    exact h.isTransverseAt hu hu0 hq (hS κ) hγ hA (hTF F hF).1 hg h4
  by_cases hr : ∀ t, (γ t).radius = 0
  · have h3 : IsTransverseAt he u q (S κ) boundaryVariations γ :=
      key (fun _ _ hv t => hv t) (h2 hr)
    exact ⟨fun z => (h3 z).imp fun _ h => ⟨mem_univ _, h.2⟩, fun _ => h3⟩
  · obtain ⟨t, ht⟩ := not_forall.1 hr
    exact ⟨key (fun _ _ _ => mem_univ _)
      (h1 (hγ.radius_pos hu hu0 hq ((hγ.2.1 t).2.1.lt_of_ne' ht))), fun h => absurd h hr⟩

end MonopoleFloer
