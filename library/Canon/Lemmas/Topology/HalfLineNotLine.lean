import Canon.Geometry.Manifold.Topological
import Mathlib.Topology.Order.IntermediateValue

/-!
# The half-line is not locally a line at its end

No subset of the closed half-line `ℝ¹₊` that contains the end point is homeomorphic to the line:
removing a point disconnects the line, while removing the end point of a connected subset of the
half-line leaves it connected.
-/

open Set

/-- Removing the least point of a preconnected set of real numbers leaves a preconnected set. -/
theorem Real.isPreconnected_diff_singleton_of_subset_Ici {S : Set ℝ} {a : ℝ}
    (hS : IsPreconnected S) (ha : S ⊆ Ici a) : IsPreconnected (S \ {a}) := by
  rw [isPreconnected_iff_ordConnected] at hS ⊢
  refine ⟨fun x hx y hy z hz => ⟨hS.out hx.1 hy.1 hz, ?_⟩⟩
  have hxa : a < x := lt_of_le_of_ne (ha hx.1) (Ne.symm hx.2)
  exact ne_of_gt (lt_of_lt_of_le hxa hz.1)

/-- The complement of a point in a space homeomorphic to the real line is not preconnected. -/
theorem Homeomorph.not_isPreconnected_compl_singleton {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ ℝ) (p : X) : ¬ IsPreconnected ({p}ᶜ : Set X) := by
  intro h
  have h1 : IsPreconnected (e '' ({p}ᶜ : Set X)) := h.image e e.continuous.continuousOn
  rw [isPreconnected_iff_ordConnected] at h1
  have hm : ∀ t : ℝ, t ≠ e p → t ∈ e '' ({p}ᶜ : Set X) := fun t ht =>
    ⟨e.symm t, fun hp => ht (by rw [← mem_singleton_iff.mp hp, e.apply_symm_apply]),
      e.apply_symm_apply t⟩
  obtain ⟨x, hx, hxe⟩ := h1.out (hm (e p - 1) (by linarith)) (hm (e p + 1) (by linarith))
    (⟨by linarith, by linarith⟩ : e p ∈ Icc (e p - 1) (e p + 1))
  exact hx (e.injective hxe)

/-- If a space maps to the real line by a map inducing its topology, injectively, with least
value at `x₀`, then no subset through `x₀` is homeomorphic to the real line. -/
theorem Topology.IsInducing.isEmpty_homeomorph_real_of_forall_le {X : Type*} [TopologicalSpace X]
    {c : X → ℝ} (hc : Topology.IsInducing c) (hinj : Function.Injective c) {x₀ : X}
    (hmin : ∀ x, c x₀ ≤ c x) {U : Set X} (h₀ : x₀ ∈ U) : IsEmpty (U ≃ₜ ℝ) := by
  refine ⟨fun φ => φ.not_isPreconnected_compl_singleton ⟨x₀, h₀⟩ ?_⟩
  have hg : Topology.IsInducing (fun u : U => c u) := hc.comp Topology.IsInducing.subtypeVal
  have hconn : IsPreconnected (univ : Set U) :=
    (φ.symm.surjective.connectedSpace φ.symm.continuous).isPreconnected_univ
  have h1 : IsPreconnected ((fun u : U => c u) '' univ) :=
    hconn.image _ hg.continuous.continuousOn
  have h2 := Real.isPreconnected_diff_singleton_of_subset_Ici (a := c x₀) h1
    (by rintro _ ⟨u, -, rfl⟩; exact hmin u)
  rw [← hg.isPreconnected_image]
  convert h2 using 1
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, trivial, rfl⟩, fun h => hu (Subtype.ext (hinj h))⟩
  · rintro ⟨⟨u, -, rfl⟩, hu⟩
    exact ⟨u, fun h => hu (by rw [mem_singleton_iff.mp h]; rfl), rfl⟩

/-- No subset of the half-line `ℝ¹₊` through a point with coordinate zero is homeomorphic to the
line `ℝ¹`. -/
theorem Topology.isEmpty_homeomorph_of_mem_upperHalfSpace_one {U : Set (Topology.upperHalfSpace 1)}
    {p : Topology.upperHalfSpace 1} (hp : (p : EuclideanSpace ℝ (Fin 1)) 0 = 0) (hU : p ∈ U) :
    IsEmpty (U ≃ₜ EuclideanSpace ℝ (Fin 1)) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hc : Topology.IsInducing fun q : Topology.upperHalfSpace 1 => e q :=
    e.isInducing.comp Topology.IsInducing.subtypeVal
  have hinj : Function.Injective fun q : Topology.upperHalfSpace 1 => e q :=
    e.injective.comp Subtype.val_injective
  have hmin : ∀ q : Topology.upperHalfSpace 1, e p ≤ e q := fun q => by
    change (p : EuclideanSpace ℝ (Fin 1)) 0 ≤ (q : EuclideanSpace ℝ (Fin 1)) 0
    rw [hp]
    exact q.2 0 rfl
  exact ⟨fun φ => (hc.isEmpty_homeomorph_real_of_forall_le hinj hmin hU).false (φ.trans e)⟩
