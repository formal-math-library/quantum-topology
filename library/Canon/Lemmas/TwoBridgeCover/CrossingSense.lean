import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Lemmas.Knot.SphereCarrier

/-!
# Closed curves that cross the equator in the sense of a plat

A family of closed curves in the 3-sphere crosses the equator `{x | x 2 = 0}` like an oriented
plat if at every crossing it runs to the side whose sign is that of the first coordinate of the
crossing.  The direction of every component that meets the equator is fixed by this rule, so two
oriented links which follow it and have the same image are equivalent as oriented links.

## Main definitions and results

* `Knot.TwoBridgeCover.CrossesLikePlat`
* `Knot.TwoBridgeCover.exists_orderIso_of_crossesLikePlat`
-/

open Metric Set Filter
open scoped Topology Manifold

noncomputable section

namespace Knot.TwoBridgeCover

variable {k k' : ℕ}

/-- At each crossing of the equator the curves run to the side of the sign of the first coordinate
of the crossing, and come from the other side. -/
def CrossesLikePlat (γ : Fin k → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  ∀ i t, (γ i t).1 2 = 0 →
    (∀ᶠ s in 𝓝[>] t, 0 < (γ i t).1 0 * (γ i s).1 2) ∧
      ∀ᶠ s in 𝓝[<] t, (γ i t).1 0 * (γ i s).1 2 < 0

/-- An increasing bijection of the line carries the right side of a point to the right side of its
image, and the left side to the left side. -/
theorem tendsto_orderIso_nhdsWithin (θ : ℝ ≃o ℝ) (t : ℝ) :
    Tendsto θ (𝓝[>] t) (𝓝[>] θ t) ∧ Tendsto θ (𝓝[<] t) (𝓝[<] θ t) :=
  ⟨tendsto_nhdsWithin_iff.2 ⟨(θ.continuous.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs => θ.strictMono hs⟩,
    tendsto_nhdsWithin_iff.2 ⟨(θ.continuous.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs => θ.strictMono hs⟩⟩

/-- A change of the numbering and increasing changes of the parameters keep the rule. -/
theorem CrossesLikePlat.reparam {γ : Fin k → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {γ' : Fin k' → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : CrossesLikePlat γ)
    (σ : Fin k' → Fin k) (θ : Fin k' → ℝ ≃o ℝ) (hγ : ∀ i t, γ' i t = γ (σ i) (θ i t)) :
    CrossesLikePlat γ' := fun i t ht => by
  obtain ⟨hr, hl⟩ := h (σ i) (θ i t) (by rwa [← hγ])
  simp only [hγ]
  exact ⟨(tendsto_orderIso_nhdsWithin (θ i) t).1.eventually hr,
    (tendsto_orderIso_nhdsWithin (θ i) t).2.eventually hl⟩

/-- The rule is kept by a map that multiplies the sign of the height, and at the points on the
equator that of the first coordinate, by one sign. -/
theorem CrossesLikePlat.comp {γ : Fin k → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hγ : CrossesLikePlat γ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {σ : SignType} (hσ : σ ≠ 0)
    (h2 : ∀ i t, SignType.sign ((f (γ i t)).1 2) = σ * SignType.sign ((γ i t).1 2))
    (h0 : ∀ i t, (γ i t).1 2 = 0 →
      SignType.sign ((f (γ i t)).1 0) = σ * SignType.sign ((γ i t).1 0)) :
    CrossesLikePlat fun i t => f (γ i t) := fun i t ht => by
  have hσσ : σ * σ = 1 := by cases σ <;> simp at hσ ⊢
  have ht : (γ i t).1 2 = 0 := by
    rwa [← sign_eq_zero_iff, h2, mul_eq_zero, sign_eq_zero_iff, or_iff_right hσ] at ht
  have h : ∀ s, SignType.sign ((f (γ i t)).1 0 * (f (γ i s)).1 2) =
      SignType.sign ((γ i t).1 0 * (γ i s).1 2) := fun s => by
    rw [sign_mul, sign_mul, h2, h0 i t ht, mul_mul_mul_comm, hσσ, one_mul]
  obtain ⟨hr, hl⟩ := hγ i t ht
  exact ⟨hr.mono fun s hs => sign_eq_one_iff.1 ((h s).trans (sign_eq_one_iff.2 hs)),
    hl.mono fun s hs => sign_eq_neg_one_iff.1 ((h s).trans (sign_eq_neg_one_iff.2 hs))⟩

/-- Two oriented links of the sphere that are carried by homeomorphisms onto one set, on which
both follow the rule and every component of the first meets the equator, have equally many
components, and these agree up to numbering and increasing changes of parameter. -/
theorem exists_orderIso_of_crossesLikePlat
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k'}
    (g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (himg : g '' K.carrier = g' '' K'.carrier) (hK : CrossesLikePlat fun i t => g (K i t))
    (hK' : CrossesLikePlat fun i t => g' (K' i t)) (hmeet : ∀ i, ∃ t, (g (K i t)).1 2 = 0) :
    ∃ (e : k = k') (σ : Equiv.Perm (Fin k)) (θ : Fin k → ℝ ≃o ℝ),
      (∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) ∧
        ∀ i t, g (K i t) = g' (K' (Fin.cast e (σ i)) (θ i t)) := by
  -- the components correspond
  have h1 : ∀ i, ∃ j, range (fun t => g'.symm (g (K i t))) ⊆ range (K' j) := fun i =>
    K'.exists_subset_range_of_subset_carrier
      (isPreconnected_range
        (g'.symm.continuous.comp (g.continuous.comp (K.contMDiff i).continuous)))
      (range_nonempty _) (by
        rintro _ ⟨t, rfl⟩
        obtain ⟨x, hx, e⟩ : g (K i t) ∈ g' '' K'.carrier :=
          himg ▸ mem_image_of_mem g (Link.apply_mem_carrier K i t)
        show g'.symm (g (K i t)) ∈ _
        rwa [← e, g'.symm_apply_apply])
  have h2 : ∀ j, ∃ i, range (fun t => g.symm (g' (K' j t))) ⊆ range (K i) := fun j =>
    K.exists_subset_range_of_subset_carrier
      (isPreconnected_range
        (g.symm.continuous.comp (g'.continuous.comp (K'.contMDiff j).continuous)))
      (range_nonempty _) (by
        rintro _ ⟨t, rfl⟩
        obtain ⟨x, hx, e⟩ : g' (K' j t) ∈ g '' K.carrier :=
          himg.symm ▸ mem_image_of_mem g' (Link.apply_mem_carrier K' j t)
        show g.symm (g' (K' j t)) ∈ _
        rwa [← e, g.symm_apply_apply])
  choose τ hτ using h1
  choose τ' hτ' using h2
  have hl : Function.LeftInverse τ' τ := fun i => by
    obtain ⟨t, ht⟩ := hτ i ⟨0, rfl⟩
    obtain ⟨s, hs⟩ := hτ' (τ i) ⟨t, rfl⟩
    exact (K.injective (hs.trans (show _ = K i 0 by simp [ht]))).1
  have hr : Function.RightInverse τ' τ := fun j => by
    obtain ⟨t, ht⟩ := hτ' j ⟨0, rfl⟩
    obtain ⟨s, hs⟩ := hτ (τ' j) ⟨t, rfl⟩
    exact (K'.injective (hs.trans (show _ = K' j 0 by simp [ht]))).1
  obtain rfl : k = k' := by simpa using Fintype.card_congr (Equiv.mk τ τ' hl hr)
  refine ⟨rfl, Equiv.mk τ τ' hl hr, ?_⟩
  suffices h : ∀ i, ∃ θ : ℝ ≃o ℝ, (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      ∀ t, g (K i t) = g' (K' (τ i) (θ t)) by
    choose θ hθ using h
    exact ⟨θ, fun i => (hθ i).1, fun i t => (hθ i).2 t⟩
  intro i
  have hrange : range (fun t => g'.symm (g (K i t))) = range (K' (τ i)) := by
    refine (hτ i).antisymm ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hτ' (τ i) ⟨t, rfl⟩
    rw [hl] at hs
    exact ⟨s, by simp [hs]⟩
  obtain ⟨ε, θ, hθ, hab⟩ := Circle.exists_orderIso_flip_of_range_eq
    (a := fun t => g'.symm (g (K i t))) (b := K' (τ i))
    (g'.symm.continuous.comp (g.continuous.comp (K.contMDiff i).continuous))
    (K'.contMDiff (τ i)).continuous (fun t => by simp only [K.periodic i t]) (K'.periodic (τ i))
    (fun s t h => (K.injective (g.injective (g'.symm.injective h))).2)
    (fun s t h => (K'.injective h).2) hrange
  have hg : ∀ t, g (K i t) = g' (K' (τ i) (Link.flip ε (θ t))) := fun t => by
    rw [← hab, g'.apply_symm_apply]
  refine ⟨θ, hθ, ?_⟩
  cases ε
  · exact hg
  · -- a reversed component would break the rule where it meets the equator
    exfalso
    obtain ⟨t, ht⟩ := hmeet i
    have h := (hK i t ht).1
    have h' := (hK' (τ i) (-θ t) (by simpa [hg, Link.flip] using ht)).2
    have hn : Tendsto (fun s => -θ s) (𝓝[>] t) (𝓝[<] (-θ t)) :=
      tendsto_neg_nhdsGT.comp (tendsto_orderIso_nhdsWithin θ t).1
    obtain ⟨s, hs, hs'⟩ := (h.and (hn.eventually h')).exists
    simp only [hg, Link.flip_true] at hs
    linarith

end Knot.TwoBridgeCover
