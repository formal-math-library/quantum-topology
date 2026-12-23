/-
Groups of finite covolume are rigid.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Rigid
import Canon.Bridge.Proofs.JSJ.TreeAction

/-!
# Groups of finite covolume are rigid

A torsion free orientation preserving group of finite covolume has two squares that do not
commute, as it has no commutative normal subgroup, and it fixes a vertex in every action on a tree
with commutative stabilisers of edges.

## Main results

* `LowDimensionalTopology.Splitting.isRigid_of_finite_covolume`.
-/

open MeasureTheory Canon Canon.UpperHalfSpace3 Canon.TreeSplitting
open scoped MatrixGroups

namespace LowDimensionalTopology.Splitting

/-- **A torsion free orientation preserving group of finite covolume is rigid.** -/
theorem isRigid_of_finite_covolume {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {X : Type*} [TopologicalSpace X] (hΓ : IsUniformizingGroup Γ X)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Γ s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤) :
    IsRigid Γ := by
  refine ⟨?_, fun V _ T h => ?_⟩
  · by_contra! hsq
    obtain ⟨a, b, hab⟩ := Manifold3.JSJBridge.exists_not_commute hΓ hlift hs hsf
    let K : Subgroup Γ := Subgroup.closure (Set.range fun g : Γ => g * g)
    have hK : K = ⊥ := Manifold3.JSJBridge.eq_bot_of_commute hΓ hlift hs hsf K
      (fun k hk δ => by
        induction hk using Subgroup.closure_induction with
        | mem x hx =>
          obtain ⟨g, rfl⟩ := hx
          exact Subgroup.subset_closure ⟨δ * g * δ⁻¹, by group⟩
        | one => simp
        | mul x y _ _ hx hy =>
          rw [show δ * (x * y) * δ⁻¹ = δ * x * δ⁻¹ * (δ * y * δ⁻¹) by group]
          exact mul_mem hx hy
        | inv x _ hx =>
          rw [show δ * x⁻¹ * δ⁻¹ = (δ * x * δ⁻¹)⁻¹ by group]
          exact inv_mem hx)
      (fun x hx y hy => by
        have : K ≤ Subgroup.centralizer (K : Set Γ) := by
          refine (Subgroup.closure_le_centralizer_centralizer _).trans
            (Subgroup.centralizer_le ?_)
          refine SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 ?_)
          rintro _ ⟨g, rfl⟩
          refine Subgroup.mem_centralizer_iff.2 ?_
          rintro _ ⟨k, rfl⟩
          exact (hsq k g).eq
        exact (Subgroup.mem_centralizer_iff.1 (this hx) y hy).symm)
    have h1 : ∀ g : Γ, g = 1 := fun g => hΓ.eq_one_of_pow_eq_one_of_lift hlift g 2 two_pos (by
      rw [pow_two]
      exact (Subgroup.eq_bot_iff_forall K).1 hK _ (Subgroup.subset_closure ⟨g, rfl⟩))
    exact hab (by rw [h1 a, h1 b])
  · exact (Manifold3.JSJBridge.existsUnique_fixed_vertex hΓ hlift hs hsf h.isTree h.preservesAdj
      fun a b hab γ δ h1 h2 h3 h4 => h.commute hab γ δ h1 h2 h3 h4).exists

end LowDimensionalTopology.Splitting
