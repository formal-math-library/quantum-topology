/-
Positive normals of oriented surfaces that agree on an open set.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.SeifertNormal

/-!
# Surfaces that agree on an open set have the same positive normal

Let two oriented surfaces bounded by knots agree on an open set.  On a connected part of it which
contains a point where the two knots run together, the positive normal fields of the surfaces are
equal: they are equal or opposite at each point, and equal at the point of the knots.

## Main results

* `MixedLemmas.Levine.normal_eq_of_inter_eq`
-/

open Set
open scoped Manifold ContDiff Topology

namespace MixedLemmas.Levine

open Knot

/-- A curve of `F` that starts in an open set on which `F` lies in `G` becomes, when it is slowed
down, a curve of `G`. -/
theorem exists_curve_of_inter_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G U : Set E} (hU : IsOpen U) (hFG : F ∩ U ⊆ G) {γ : ℝ → E} {w : E}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ F) (hw : HasDerivWithinAt γ w (Ici 0) 0) (h0 : γ 0 ∈ U) :
    ∃ (δ : ℝ → E) (c : ℝ), 0 < c ∧ (∀ s, 0 ≤ s → δ s ∈ G) ∧ δ 0 = γ 0 ∧
      HasDerivWithinAt δ (c • w) (Ici 0) 0 := by
  have hpre : γ ⁻¹' U ∈ 𝓝[Ici 0] (0 : ℝ) := hw.continuousWithinAt (hU.mem_nhds h0)
  obtain ⟨c, hc, hcU⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (zero_lt_one' ℝ)).1 hpre
  have hc0 : (0 : ℝ) < c / 2 := half_pos hc
  have hz : c / 2 * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2)) = 0 := by simp
  refine ⟨γ ∘ fun s : ℝ => c / 2 * (s / (1 + s ^ 2)), c / 2, hc0, fun s hs => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := slowParam_mem hc0.le hs
    exact hFG ⟨hγ _ h1, hcU ⟨h1, by linarith⟩⟩
  · rw [Function.comp_apply, hz]
  · exact HasDerivWithinAt.scomp (t' := Ici 0) 0 (by rwa [hz])
      (hasDerivAt_slowParam (c / 2)).hasDerivWithinAt fun s hs => (slowParam_mem hc0.le hs).1

/-- **Surfaces that agree on an open set have the same positive normal** on every connected part
of it that contains a point where the two knots run together. -/
theorem normal_eq_of_inter_eq {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F F' U A : Set (EuclideanSpace ℝ (Fin 3))}
    {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface K F ν)
    (h' : IsSeifertMatrix.IsOrientedSurface K' F' ν') (hU : IsOpen U) (hF : F ∩ U = F' ∩ U)
    (hA : IsPreconnected A) (hAF : A ⊆ F ∩ U) {t₀ : ℝ} (ht : K 0 =ᶠ[𝓝 t₀] K' 0)
    (ht₀ : K 0 t₀ ∈ A) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ A) : ν p = ν' p := by
  obtain ⟨-, hint, hedge, hν, h1, ho⟩ := h
  obtain ⟨-, -, -, hν', h1', ho'⟩ := h'
  have hA' : A ⊆ F' := fun q hq => (hF ▸ hAF hq : q ∈ F' ∩ U).1
  -- the second field is orthogonal to the curves of the first surface
  have hcurve : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 ∈ U → HasDerivWithinAt γ w (Ici 0) 0 →
      inner ℝ (ν' (γ 0)) w = 0 ∧ ∀ t, γ 0 = K' 0 t →
        0 ≤ (Matrix.of ![w.ofLp, (ν' (γ 0)).ofLp, (deriv (K' 0) t).ofLp]).det := by
    intro γ w hγ h0 hw
    obtain ⟨δ, c, hc, hδ, hδ0, hδw⟩ :=
      exists_curve_of_inter_subset hU (hF.subset.trans inter_subset_left) hγ hw h0
    have h := ho' δ _ hδ hδw
    rw [hδ0] at h
    refine ⟨?_, fun t htγ => ?_⟩
    · have h2 := h.1
      rw [inner_smul_right] at h2
      exact (mul_eq_zero.1 h2).resolve_left hc.ne'
    · have h2 := h.2 0 t htγ
      have e : (Matrix.of ![(c • w).ofLp, (ν' (γ 0)).ofLp, (deriv (K' 0) t).ofLp]).det =
          c * (Matrix.of ![w.ofLp, (ν' (γ 0)).ofLp, (deriv (K' 0) t).ofLp]).det := by
        simp [Matrix.det_fin_three]
        ring
      rw [e] at h2
      exact nonneg_of_mul_nonneg_right h2 hc
  -- at every point the two normals are equal or opposite
  have hdich : ∀ q ∈ A, ν' q = ν q ∨ ν' q = -ν q := by
    intro q hq
    have hchart : IsSurfaceAt F q ∨ IsSurfaceWithEdgeAt F K.carrier q := by
      by_cases hqL : q ∈ K.carrier
      · exact Or.inr (hedge q hqL)
      · exact Or.inl (hint q ⟨(hAF hq).1, hqL⟩)
    refine normal_eq_or_eq_neg (hAF hq).1 hchart (h1 q (hAF hq).1) (h1' q (hA' hq))
      (fun γ w hγ h0 hd => ?_) (fun γ w hγ h0 hd => ?_)
    · have h := (ho γ w hγ hd).1
      rwa [h0] at h
    · have h := (hcurve γ w hγ (h0 ▸ (hAF hq).2) hd).1
      rwa [h0] at h
  have hsign : ∀ q ∈ A, inner ℝ (ν q) (ν' q) = (1 : ℝ) ∨ inner ℝ (ν q) (ν' q) = (-1 : ℝ) := by
    intro q hq
    rcases hdich q hq with h | h
    · exact Or.inl (by rw [h, real_inner_self_eq_norm_sq, h1 q (hAF hq).1, one_pow])
    · exact Or.inr (by
        rw [h, inner_neg_right, real_inner_self_eq_norm_sq, h1 q (hAF hq).1, one_pow])
  -- they are equal at the point of the knots
  have heq₀ : ν' (K 0 t₀) = ν (K 0 t₀) := by
    refine normal_eq_of_edge (F := F) (C := K.carrier) (c := K 0) (ℓ := deriv (K 0) t₀) (t₀ := t₀)
      (fun t => mem_iUnion.2 ⟨0, t, rfl⟩)
      (((K.contDiff 0).differentiable (by simp)).differentiableAt.hasDerivAt)
      (K.deriv_ne_zero 0 t₀) (hedge _ (mem_iUnion.2 ⟨0, t₀, rfl⟩)) (h1 _ (hAF ht₀).1)
      (h1' _ (hA' ht₀)) (fun γ w hγ h0 hd => ?_) (fun γ w hγ h0 hd => ?_)
    · have h := ho γ w hγ hd
      have h2 := h.2 0 t₀ h0
      rw [h0] at h h2
      exact ⟨h.1, h2⟩
    · have h := hcurve γ w hγ (h0 ▸ (hAF ht₀).2) hd
      have h2 := h.2 t₀ (h0.trans ht.eq_of_nhds)
      rw [← ht.deriv_eq] at h2
      rw [h0] at h h2
      exact ⟨h.1, h2⟩
  have hs₀ : inner ℝ (ν (K 0 t₀)) (ν' (K 0 t₀)) = (1 : ℝ) := by
    rw [heq₀, real_inner_self_eq_norm_sq, h1 _ (hAF ht₀).1, one_pow]
  -- the sign is constant
  have hs : inner ℝ (ν p) (ν' p) = (1 : ℝ) := by
    refine (hsign p hp).resolve_right fun h => ?_
    have hcont : ContinuousOn (fun q => inner ℝ (ν q) (ν' q)) A :=
      (hν.continuous.inner hν'.continuous).continuousOn
    have hIcc := hA.intermediate_value hp ht₀ hcont
    rw [h, hs₀] at hIcc
    obtain ⟨q, hq, hq0⟩ := hIcc (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
    have hq0' : inner ℝ (ν q) (ν' q) = (0 : ℝ) := hq0
    rcases hsign q hq with h' | h' <;> rw [h'] at hq0' <;> norm_num at hq0'
  rcases hdich p hp with h | h
  · exact h.symm
  · rw [h, inner_neg_right, real_inner_self_eq_norm_sq, h1 p (hAF hp).1] at hs
    norm_num at hs

end MixedLemmas.Levine
