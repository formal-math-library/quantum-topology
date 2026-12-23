/-
The local homology and cohomology of a manifold at an interior point, modulo two.
-/
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.ModTwoFundamental.ChainClass
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# Local classes modulo two

At an interior point of an `n`-manifold the local homology in degree `n` modulo two has exactly one
class that is not zero, and some local cocycle of degree `n` modulo two is not exact.

## Main results

* `TopManifold.eq_of_ne_zero_modTwo`
* `TopManifold.exists_notMem_relativeCoboundaries_modTwo`
* `TopManifold.modTwoClass_ne_zero`
-/

open AlgebraicTopology Set

noncomputable section

namespace TopManifold

variable {W : Type} [TopologicalSpace W] {n : ℕ}

/-- Two local classes modulo two at an interior point are equal if neither is zero. -/
theorem eq_of_ne_zero_modTwo [NeZero n] (hW : IsTopologicalManifold n W) {x : W}
    (hx : x ∉ boundary n W) {κ κ' : homologyAlong (ZMod 2) ({x} : Set W) n} (h : κ ≠ 0)
    (h' : κ' ≠ 0) : κ = κ' := by
  have := hW.2.1
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source :=
    (hW.2.2 x).resolve_right fun ⟨_, Φ, hΦ, h0⟩ => hx ⟨Φ, hΦ, h0⟩
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source (ZMod 2) Φ hΦ
    finrank_euclideanSpace_fin
  have key : ∀ {κ : homologyAlong (ZMod 2) ({x} : Set W) n}, κ ≠ 0 → κ = μ := fun {κ} h => by
    obtain ⟨r, rfl⟩ := hμ.2 κ
    have hr : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
    have h1 : r = 1 := hr r fun h0 => h (by simp [h0])
    simp [h1]
  exact (key h).trans (key h').symm

/-- At an interior point some local cocycle of top degree modulo two is not exact. -/
theorem exists_notMem_relativeCoboundaries_modTwo (hW : IsTopologicalManifold (n + 1) W) {x : W}
    (hx : x ∉ boundary (n + 1) W) :
    ∃ θ ∈ relativeCocycles (ZMod 2) W (ZMod 2) {x}ᶜ (n + 1),
      θ ∉ relativeCoboundaries (ZMod 2) W (ZMod 2) {x}ᶜ (n + 1) := by
  have := hW.2.1
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin (n + 1))), x ∈ Φ.source :=
    (hW.2.2 x).resolve_right fun ⟨_, Φ, hΦ, h0⟩ => hx ⟨Φ, hΦ, h0⟩
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ Φ hΦ
    finrank_euclideanSpace_fin
  let e : ℤ ≃ₗ[ℤ] homologyAlong ℤ ({x} : Set W) (n + 1) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ μ) hμ
  -- the multiple of the generator, modulo two, is the value of a cocycle
  let f : relativeCycles W ({x}ᶜ : Set W) (n + 1) → ZMod 2 := fun z =>
    ((e.symm (relChainClass {x}ᶜ (n + 1) (z : singularChain W (n + 1))) : ℤ) : ZMod 2)
  have hadd : ∀ z z', f (z + z') = f z + f z' := fun z z' =>
    (congrArg (fun t => ((e.symm t : ℤ) : ZMod 2)) (relChainClass_add (n := n + 1) z.2 z'.2)).trans
      ((congrArg (fun t : ℤ => (t : ZMod 2)) (map_add e.symm _ _)).trans (Int.cast_add _ _))
  have hzero : ∀ z : relativeCycles W ({x}ᶜ : Set W) (n + 1),
      HomologousRel {x}ᶜ (z : singularChain W (n + 1)) 0 → f z = 0 := fun z h =>
    (congrArg (fun t => ((e.symm t : ℤ) : ZMod 2))
      ((relChainClass_eq_of_homologousRel (n := n + 1) z.2 h).trans relChainClass_zero)).trans
        ((congrArg (fun t : ℤ => (t : ZMod 2)) (map_zero e.symm)).trans Int.cast_zero)
  obtain ⟨θ, ⟨hθ, hθc⟩, hθe⟩ := exists_mem_relativeCocycles_eq_int
    (AddMonoidHom.mk' f hadd).toIntLinearMap
    (fun z hz => hzero z ⟨0, -(z : singularChain W (n + 1)), neg_mem hz, by simp⟩)
    (fun w z hz => hzero z ⟨-w, 0, zero_mem _, by simp [hz]⟩)
  refine ⟨θ, ⟨mem_relativeCochains_iff_forall.2 (mem_relativeCochains_iff_forall.1 hθ),
    funext fun σ => ?_⟩, fun ⟨η, hη, hηθ⟩ => ?_⟩
  · rw [singularCoboundary_apply_eq_linearCombination (R := ZMod 2),
      ← singularCoboundary_apply_eq_linearCombination (R := ℤ)]
    exact congrFun hθc σ
  · obtain ⟨c, hc, hcμ⟩ := exists_relChainClass_eq {x}ᶜ n μ
    have h1 : Finsupp.linearCombination ℤ θ c = 1 := (hθe ⟨c, hc⟩).trans <| by
      have h2 : e.symm μ = 1 := (LinearEquiv.symm_apply_eq e).2
        (LinearMap.toSpanSingleton_apply_one ℤ _ μ).symm
      show ((e.symm (relChainClass {x}ᶜ (n + 1) c) : ℤ) : ZMod 2) = 1
      rw [hcμ, h2, Int.cast_one]
    rw [← hηθ, linearCombination_singularCoboundary_eq,
      linearCombination_eq_zero_of_mem_relativeCochains hη hc] at h1
    exact zero_ne_one h1

/-- A chain on which the local cocycles that are not exact have the value one has a local class
modulo two different from zero. -/
theorem modTwoClass_ne_zero (hW : IsTopologicalManifold (n + 1) W) {x : W}
    (hx : x ∉ boundary (n + 1) W) {z : singularChain W (n + 1)}
    (hz : singularChainBoundary W (n + 1) z ∈ singularChainsIn W {x}ᶜ n)
    (h : ∀ θ ∈ relativeCocycles (ZMod 2) W (ZMod 2) {x}ᶜ (n + 1),
      θ ∉ relativeCoboundaries (ZMod 2) W (ZMod 2) {x}ᶜ (n + 1) →
        Finsupp.linearCombination ℤ θ z = 1) :
    modTwoClass ({x}ᶜ : Set W) (n + 1) z ≠ 0 := fun h0 => by
  obtain ⟨θ, hθ, hn⟩ := exists_notMem_relativeCoboundaries_modTwo hW hx
  have h1 := h θ hθ hn
  rw [linearCombination_eq_zero_of_modTwoClass_eq_zero ⟨0, _, hz, by simp⟩ h0 hθ] at h1
  exact zero_ne_one h1

end TopManifold
