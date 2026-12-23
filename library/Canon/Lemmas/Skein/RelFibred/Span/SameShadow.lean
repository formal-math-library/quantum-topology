/-
Good parametrisations with the same shadows.
-/
import Canon.Lemmas.Skein.RelFibred.Span.GoodParam

/-!
# Good parametrisations with the same shadows

Goodness of a parametrisation of a relative framed link over a surface is a condition on the
shadows of its centre lines and on its collars.  So a collared parametrisation whose centre
lines have, parameter by parameter, the shadows of the centre lines of a good parametrisation,
and agree with them over the zone, is good, and it has no new crossing.

## Main results

* `Skein.RelFibred.IsGenericParam.of_proj_eq`: a collared parametrisation with the shadows of
  the centre lines of a good one is good, and the crossings of its shadows are crossings of the
  given one.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

/-- **Goodness depends on the shadows of the centre lines and the collars only.**  Let `(b, a)`
be a good parametrisation of size `δ` and `(b', a')` a parametrisation of a relative framed
link, collared of a size `δ' ≤ δ`, whose centre lines have at every parameter the shadow of the
centre lines of `(b, a)`, and the point of `(b, a)` wherever this shadow lies in the zone of
size `δ'`.  Then `(b', a')` is a good parametrisation of size `δ'`, and every crossing of the
shadows of its centre lines is a crossing of the shadows of the centre lines of `(b, a)`. -/
theorem IsGenericParam.of_proj_eq [IsManifold (𝓡∂ 2) ∞ F]
    (h : IsGenericParam o p s ξ χ δ b a) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {b' : Fin n → ℝ × ℝ → W} {a' : Fin m → ℝ × ℝ → W} {δ' : ℝ}
    (h' : IsRelLinkParam I univ ξ b' a') (hcol : IsCollared s χ δ' a') (hδ : δ' ≤ δ)
    (hproj : ∀ x, ∀ σ ∈ window (relPer n m) x,
      p (relGerm b' a' x (σ, 0)) = p (relGerm b a x (σ, 0)))
    (hzone : ∀ x, ∀ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) ∈ zone χ δ' →
      relGerm b' a' x (σ, 0) = relGerm b a x (σ, 0)) :
    IsGenericParam o p s ξ χ δ' b' a' ∧
      shadowCrossings p (relCoreSet b' a') ⊆ shadowCrossings p (relCoreSet b a) := by
  have hba := h.isRelBandGerm hst
  have hba' := h'.isRelBandGerm hst hcol
  have hδ1 : δ ≤ 1 := by linarith [h.isCollared.2.1]
  -- a crossing of the new shadows is a crossing of the given ones
  have hcross : shadowCrossings p (relCoreSet b' a') ⊆ shadowCrossings p (relCoreSet b a) := by
    rintro y ⟨z, hz, z', hz', hne, hpz, hpz'⟩
    obtain ⟨x₁, σ₁, hσ₁, rfl⟩ := mem_relCoreSet_iff.1 hz
    obtain ⟨x₂, σ₂, hσ₂, rfl⟩ := mem_relCoreSet_iff.1 hz'
    refine ⟨relGerm b a x₁ (σ₁, 0), mem_relCoreSet_iff.2 ⟨x₁, σ₁, hσ₁, rfl⟩,
      relGerm b a x₂ (σ₂, 0), mem_relCoreSet_iff.2 ⟨x₂, σ₂, hσ₂, rfl⟩, fun heq => hne ?_,
      (hproj x₁ σ₁ hσ₁).symm.trans hpz, (hproj x₂ σ₂ hσ₂).symm.trans hpz'⟩
    have e := hba'.relGerm_add_of_sameParam (hba.sameParam hσ₁ hσ₂ heq) 0 0
    simp only [add_zero] at e
    exact e.symm
  -- near the parameters which a fibre chart sees the shadows agree
  have hev : ∀ {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
      {ψ : EuclideanSpace ℝ (Fin 3) → W}, IsFibreChart o p e ψ → ∀ x, ∀ σ ∈ window (relPer n m) x,
      p (relGerm b' a' x (σ, 0)) ∈ e.source →
      deriv (fun t => e (p (relGerm b' a' x (t, 0)))) σ =
        deriv (fun t => e (p (relGerm b a x (t, 0)))) σ := by
    intro e ψ hψ x σ hσ hsrc
    have hnhds := hba'.window_mem_nhds_of_mem_source hps hst hψ hσ hsrc
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hnhds] with t ht
    rw [hproj x t ht]
  refine ⟨⟨h', hcol, fun x σ hσ hz => ?_,
    ⟨fun e ψ hψ x σ hσ _ (hsrc : p (relGerm b' a' x (σ, 0)) ∈ e.source) => ?_,
    fun e ψ hψ x y σ hσ σ' hσ' _ (hsrc : p (relGerm b' a' x (σ, 0)) ∈ e.source)
      (heq : p (relGerm b' a' x (σ, 0)) = p (relGerm b' a' y (σ', 0))) hne => ?_,
    fun x y z σ hσ σ' hσ' σ'' hσ'' _
      (h1 : p (relGerm b' a' x (σ, 0)) = p (relGerm b' a' y (σ', 0)))
      (h2 : p (relGerm b' a' y (σ', 0)) = p (relGerm b' a' z (σ'', 0))) => ?_⟩,
    h.finite.subset hcross⟩, hcross⟩
  · -- clean over the smaller zone
    rw [hproj x σ hσ] at hz
    rw [hzone x σ hσ hz]
    obtain ⟨i, τ, hτ, e⟩ := h.isClean x σ hσ (zone_mono χ hδ hz)
    refine ⟨i, τ, ⟨hτ.1, ?_⟩, e⟩
    rw [e, proj_collarBand hps.proj_section] at hz
    obtain ⟨i', τ', hτ', t', ht', e'⟩ := exists_of_mem_zone hz
    have hsrc : (χ i).symm (halfPoint τ 0) ∈ (χ i).source :=
      hst.symm_halfPoint_mem_source i (hτ.2.trans hδ1) (by simp)
    have hsrc' : (χ i').symm (halfPoint τ' t') ∈ (χ i').source :=
      hst.symm_halfPoint_mem_source i' ((hτ'.2.trans hδ).trans hδ1) ht'
    obtain rfl : i = i' := hst.eq_of_mem_source hsrc (e' ▸ hsrc')
    have e2 := congrArg (χ i) e'
    rw [(χ i).right_inv (hst.halfPoint_mem_target i (hτ.2.trans hδ1) (by simp)),
      (χ i).right_inv (hst.halfPoint_mem_target i ((hτ'.2.trans hδ).trans hδ1) ht')] at e2
    have e3 : max τ 0 = max τ' 0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) e2
    rw [max_eq_left hτ.1, max_eq_left hτ'.1] at e3
    rw [e3]
    exact hτ'.2
  · rw [hev hψ x σ hσ hsrc]
    rw [hproj x σ hσ] at hsrc
    exact h.isRegularOverOn.1 e ψ hψ x σ hσ (mem_univ _) hsrc
  · rw [hev hψ x σ hσ hsrc, hev hψ y σ' hσ' (heq ▸ hsrc)]
    rw [hproj x σ hσ] at hsrc heq
    rw [hproj y σ' hσ'] at heq
    exact h.isRegularOverOn.2.1 e ψ hψ x y σ hσ σ' hσ' (mem_univ _) hsrc heq hne
  · rw [hproj x σ hσ] at h1
    rw [hproj y σ' hσ'] at h1 h2
    rw [hproj z σ'' hσ''] at h2
    exact h.isRegularOverOn.2.2 x y z σ hσ σ' hσ' σ'' hσ'' (mem_univ _) h1 h2

end Skein.RelFibred
