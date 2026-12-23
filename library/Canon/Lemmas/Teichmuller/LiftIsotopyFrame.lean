/-
The lift of the holonomy along a closed curve moved by an isotopy of the surface, read from the
secant directions of the development.
-/
import Canon.Lemmas.Teichmuller.LiftIsotopy
import Canon.Lemmas.Teichmuller.SecantLift
import Canon.Topology.Isotopy

/-!
# The holonomy lift along an isotopic curve

Let `M` be the canonical lift to `SL(2, ℝ)` of the holonomy along the closed curve `γ` of a
surface with a developing map (`Teichmuller.IsHolonomyLift`), and let the surface be moved by an
isotopy ending at a homeomorphism `φ`.  The moved curve `φ ∘ γ` is only continuous, so its
development has no velocity; but it has a continuous lift whose development is injective on all
the short intervals, and following the secant directions of this development
(`Teichmuller.secantDir`) for one period gives the same matrix `M`, for every small step.

The proof follows the secant directions along the lifted track of the isotopy
(`Teichmuller.IsHolonomyLift.exists_lift_homotopy`): at the start they give the matrix of the
velocities, along the track nothing changes because the lift is locally constant, and at the end
the step can be changed freely below the scale of injectivity.

## Main statements

* `Teichmuller.IsHolonomyLift.exists_secantLift_of_homotopy`: the statement for a homotopy of
  the surface with injective stages which starts at the identity.
* `Teichmuller.IsHolonomyLift.exists_secantLift_of_isotopicB`: the statement for a homeomorphism
  isotopic to the identity.
-/

open UpperHalfPlane Set
open scoped MatrixGroups unitInterval

namespace Teichmuller

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {π : X → S} {dev : X → ℍ}

/-- **The holonomy lift along a curve moved by a homotopy with injective stages.**  Let `M` be
the canonical lift of the holonomy along the closed curve `γ`, and let `H` be a homotopy of the
surface which starts at the identity and has injective stages.  The moved curve
`t ↦ H (1, γ t)` has a continuous lift `κ'` to the covering space such that: one Möbius
transformation `T` carries the developed curve `dev ∘ κ'` to itself after one period; the
developed curve is never at the same point at two times that differ by at most `ε`; and
following its secant directions of any step `δ ≤ ε` for one period gives the matrix `M`. -/
theorem IsHolonomyLift.exists_secantLift_of_homotopy {γ : ℝ → S} {M : SL(2, ℝ)}
    (hM : IsHolonomyLift π dev γ M) (H : C(I × S, S)) (H0 : ∀ x, H (0, x) = x)
    (hinj : ∀ u, Function.Injective fun x => H (u, x)) :
    ∃ (κ' : ℝ → X) (T : SL(2, ℝ)) (ε : ℝ), 0 < ε ∧ Continuous κ' ∧
      (∀ t, π (κ' t) = H (1, γ t)) ∧ (∀ t, dev (κ' (t + 1)) = T • dev (κ' t)) ∧
      (∀ t, ∀ s ∈ Ioc (0 : ℝ) ε, dev (κ' (t + s)) ≠ dev (κ' t)) ∧
      ∀ δ ∈ Ioc (0 : ℝ) ε, IsFrameLiftOn (fun t => dev (κ' t))
        (fun t => secantDir (dev (κ' t)) (dev (κ' (t + δ)))) 0 1 M := by
  obtain ⟨K, T, ε₁, hε₁, hKπ, hKT, hne, hc, hd, hlift⟩ := hM.exists_lift_homotopy H H0 hinj
  have hdev : Continuous dev := hM.1.2.1
  -- the developed stages of the lifted track
  set c : ℝ → ℝ → ℍ := fun s t => dev (K (projIcc 0 1 zero_le_one s, t)) with hcdef
  have hc0 : c 0 = fun t => dev (K (0, t)) := by
    funext t
    simp only [hcdef, projIcc_left]
    rfl
  have hc1 : c 1 = fun t => dev (K (1, t)) := by
    funext t
    simp only [hcdef, projIcc_right]
    rfl
  have hccont : Continuous fun p : ℝ × ℝ => c p.1 p.2 :=
    hdev.comp (K.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))
  have hcT : ∀ s t, c s (t + 1) = T • c s t := fun s t => hKT _ t
  have hcne : ∀ s t, ∀ δ ∈ Ioc (0 : ℝ) ε₁, c s (t + δ) ≠ c s t := fun s t δ hδ =>
    hne _ t δ hδ
  -- at the start, a small step gives the matrix of the velocities
  obtain ⟨ε₀, hε₀, hS⟩ := exists_pos_isTangentLift_iff_isFrameLiftOn_secantDir
    (c := fun t => dev (K (0, t))) hc hd (fun t => hKT 0 t)
  set ε₂ := min ε₀ ε₁ with hε₂def
  have hε₂ : 0 < ε₂ := lt_min hε₀ hε₁
  have hε₂₁ : ε₂ ≤ ε₁ := min_le_right _ _
  have h0 : IsFrameLiftOn (c 0) (fun t => secantDir (c 0 t) (c 0 (t + ε₂))) 0 1 M := by
    rw [hc0]
    exact ((hS ε₂ hε₂ (min_le_left _ _)).2 M).1 hlift
  -- along the track the matrix does not change
  have h1 : IsFrameLiftOn (c 1) (fun t => secantDir (c 1 t) (c 1 (t + ε₂))) 0 1 M :=
    (isFrameLiftOn_secantDir_iff_of_homotopy hε₂.le hccont.continuousOn (fun s _ t => hcT s t)
      (fun s _ t _ => hcne s t ε₂ ⟨hε₂, hε₂₁⟩) M).1 h0
  rw [hc1] at h1
  have hcont1 : Continuous fun t : ℝ => dev (K (1, t)) :=
    hdev.comp (K.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨fun t => K (1, t), T, ε₁, hε₁, K.continuous.comp (continuous_const.prodMk continuous_id),
    fun t => hKπ 1 t, fun t => hKT 1 t, fun t s hs => hne 1 t s hs, fun δ hδ => ?_⟩
  -- at the end, the step is changed
  rcases le_total δ ε₂ with hle | hle
  · exact (isFrameLiftOn_secantDir_iff hδ.1.le hle hcont1.continuousOn (fun t => hKT 1 t)
      (fun t _ δ' hδ' => hne 1 t δ' ⟨lt_of_lt_of_le hδ.1 hδ'.1, hδ'.2.trans hε₂₁⟩) M).2 h1
  · exact (isFrameLiftOn_secantDir_iff hε₂.le hle hcont1.continuousOn (fun t => hKT 1 t)
      (fun t _ δ' hδ' => hne 1 t δ' ⟨lt_of_lt_of_le hε₂ hδ'.1, hδ'.2.trans hδ.2⟩) M).1 h1

/-- **The holonomy lift along an isotopic curve.**  Let `M` be the canonical lift of the
holonomy along the closed curve `γ`, and let `φ` be a homeomorphism of the surface isotopic to
the identity.  The curve `φ ∘ γ` has a continuous lift `κ'` to the covering space such that: one
Möbius transformation `T` carries the developed curve `dev ∘ κ'` to itself after one period; the
developed curve is never at the same point at two times that differ by at most `ε`; and
following its secant directions of any step `δ ≤ ε` for one period gives the matrix `M`. -/
theorem IsHolonomyLift.exists_secantLift_of_isotopicB {γ : ℝ → S} {M : SL(2, ℝ)}
    (hM : IsHolonomyLift π dev γ M) {φ : S ≃ₜ S} (hφ : (Homeomorph.refl S).IsotopicB φ) :
    ∃ (κ' : ℝ → X) (T : SL(2, ℝ)) (ε : ℝ), 0 < ε ∧ Continuous κ' ∧
      (∀ t, π (κ' t) = φ (γ t)) ∧ (∀ t, dev (κ' (t + 1)) = T • dev (κ' t)) ∧
      (∀ t, ∀ s ∈ Ioc (0 : ℝ) ε, dev (κ' (t + s)) ≠ dev (κ' t)) ∧
      ∀ δ ∈ Ioc (0 : ℝ) ε, IsFrameLiftOn (fun t => dev (κ' t))
        (fun t => secantDir (dev (κ' t)) (dev (κ' (t + δ)))) 0 1 M := by
  obtain ⟨F⟩ := hφ
  obtain ⟨κ', T, ε, hε, hκ', hπ, hT, hne, hlift⟩ :=
    hM.exists_secantLift_of_homotopy F.toContinuousMap (fun x => F.apply_zero x)
      (fun u => (F.prop u).injective)
  exact ⟨κ', T, ε, hε, hκ', fun t => (hπ t).trans (F.apply_one (γ t)), hT, hne, hlift⟩

end Teichmuller
