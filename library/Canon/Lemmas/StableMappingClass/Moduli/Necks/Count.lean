/-
The number of critical points of a function with simple poles and simple critical points.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Ramification
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Components

/-!
# Counting critical points

Let a function on a compact Riemann surface have simple poles at the points of `P`, be holomorphic
elsewhere, have critical points of local degree two at the points of `Q` and no others.  Then
`Q` has twice as many points as `P` plus the sum over the components of twice the genus less two.
On the normalisation of a stable curve of genus `g` the sum is twice `g` less one less the nodes.

## Main results

* `StableMappingClass.Moduli.card_critical`.
* `StableMappingClass.Moduli.card_critical_of_stableNodalCurve`.
-/

open Set
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {f : X → ℂ} {P Q : Finset X}

/-- **The number of critical points.** -/
theorem card_critical
    (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hpole : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ))
    (hQP : Disjoint Q P)
    (hcrit : ∀ x ∈ Q, RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ))
    (hreg : ∀ x ∉ P, x ∉ Q →
      RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ)) :
    (Q.card : ℤ) = 2 * P.card + ∑ᶠ K : ConnectedComponents X,
      (2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ) - 2) := by
  classical
  have := finite_connectedComponents X
  have := Fintype.ofFinite (ConnectedComponents X)
  have hneg : ∀ p ∈ P, RiemannSurface.order f p < 0 := fun p hp => by
    rw [hpole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  set e : X → ℤ := fun x => (RiemannSurface.order (fun y => f y - f x) x).untop₀ - 1
  have he : ∀ x, e x = (if x ∈ Q then 1 else 0) - if x ∈ P then 2 else 0 := fun x => by
    by_cases hP : x ∈ P
    · simp [e, order_sub_apply_of_neg (hneg x hP), hpole x hP, hP,
        Finset.disjoint_right.1 hQP hP]
    · by_cases hQ : x ∈ Q
      · simp [e, hcrit x hQ, hP, hQ]
      · simp [e, hreg x hP hQ, hP, hQ]
  have hne : ∀ x, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤ := fun x => by
    by_cases hP : x ∈ P
    · simp [order_sub_apply_of_neg (hneg x hP), hpole x hP]
    · by_cases hQ : x ∈ Q
      · simp [hcrit x hQ]
      · simp [hreg x hP hQ]
  have hK : ∀ K : ConnectedComponents X,
      ∑ x ∈ (Q ∪ P).filter (ConnectedComponents.mk · = K), e x =
      2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ) - 2 := fun K => by
    obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe K
    have hset : connectedComponent x₀ =
        {x | ConnectedComponents.mk x = ConnectedComponents.mk x₀} :=
      (connectedComponents_preimage_singleton).symm
    show _ = 2 * (Surface.genus
      ↥{x | ConnectedComponents.mk x = ConnectedComponents.mk x₀} : ℤ) - 2
    rw [← genus_eq_of_homeomorph (Homeomorph.setCongr hset),
      ← finsum_mem_order_sub_one hhol hneg x₀ fun x _ => hne x]
    refine (finsum_mem_eq_sum_of_inter_support_eq e ?_).symm
    ext x
    have h0 : e x ≠ 0 → x ∈ Q ∪ P := fun h => by
      by_contra hx
      rw [Finset.mem_union, not_or] at hx
      exact h (by rw [he, if_neg hx.1, if_neg hx.2, sub_zero])
    simp only [hset, mem_inter_iff, Function.mem_support, Finset.coe_filter, mem_ofPred_eq]
    tauto
  have hsum : ∑ K : ConnectedComponents X, (2 * (Surface.genus
      {x // ConnectedComponents.mk x = K} : ℤ) - 2) = ∑ x ∈ Q ∪ P, e x := by
    simp_rw [← hK]
    exact Finset.sum_fiberwise _ _ _
  rw [finsum_eq_sum_of_fintype, hsum,
    Finset.sum_congr rfl fun x _ => he x, Finset.sum_sub_distrib]
  have hsubQ : (Q ∪ P).filter (· ∈ Q) = Q := by ext; simp +contextual
  have hsubP : (Q ∪ P).filter (· ∈ P) = P := by ext; simp +contextual
  rw [Finset.sum_boole, ← Finset.sum_filter, hsubQ, hsubP, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The number of critical points on a stable curve**, by its genus and its nodes. -/
theorem card_critical_of_stableNodalCurve {g n : ℕ} (D : StableNodalCurve g n)
    {f : D.carrier → ℂ} {P Q : Finset D.carrier}
    (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hpole : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ))
    (hQP : Disjoint Q P)
    (hcrit : ∀ x ∈ Q, RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ))
    (hreg : ∀ x ∉ P, x ∉ Q →
      RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ)) :
    (Q.card : ℤ) = 2 * P.card + 2 * ((g : ℤ) - 1 - D.nodes) := by
  have := D.compactSpace
  have := finite_connectedComponents D.carrier
  have := Fintype.ofFinite (ConnectedComponents D.carrier)
  rw [card_critical hhol hpole hQP hcrit hreg, finsum_eq_sum_of_fintype,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h := D.genus_eq
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at h
  have hz := congrArg (fun m : ℕ => (m : ℤ)) h
  push_cast at hz ⊢
  rw [Finset.card_univ]
  linarith

end StableMappingClass.Moduli
