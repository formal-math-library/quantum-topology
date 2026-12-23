import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Real lifts of maps to the circle

A map to the circle `ℝ / ℤ` has a real lift when every loop at a base point lifts to a closed
path, and two real lifts differ by a locally constant integer.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon.FibredClass

variable {X : Type*} [TopologicalSpace X]

/-- A map to the circle, whose lifts along loops at `x₀` are all closed, has a real lift. -/
theorem exists_real_lift [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (g : C(X, UnitAddCircle)) (x₀ : X)
    (h : ∀ (γ : Path x₀ x₀) (θ : C(I, ℝ)), (∀ t, (θ t : UnitAddCircle) = g (γ t)) → θ 1 = θ 0) :
    ∃ θ : C(X, ℝ), ∀ x, (θ x : UnitAddCircle) = g x := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (g x₀)
  refine ((AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.existsUnique_continuousMap_lifts
    g x₀ a ha (fun γ γ0 => ?_) fun γ γ' Γ Γ' γ0 γ'0 Γ0 Γ'0 hΓ hΓ' h1 => ?_).exists.imp
      fun θ hθ x => congrFun hθ.2 x
  · obtain ⟨Γ, hΓ, Γ0⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_path_lifts (g.comp γ) a
      (by simp [γ0, ← ha])
    exact ⟨Γ, Γ0, hΓ⟩
  · let q : Path x₀ x₀ := (⟨γ, γ0, rfl⟩ : Path x₀ (γ 1)).trans
      (⟨γ', γ'0, h1.symm⟩ : Path x₀ (γ 1)).symm
    let M : C(I, ℝ) := ⟨fun t => Γ' t + (Γ 1 - Γ' 1), by fun_prop⟩
    let Q : Path a (M 0) := (⟨Γ, Γ0, rfl⟩ : Path a (Γ 1)).trans
      (⟨M, rfl, by show Γ' 1 + (Γ 1 - Γ' 1) = Γ 1; ring⟩ : Path (M 0) (Γ 1)).symm
    have hd : ((Γ 1 - Γ' 1 : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, show (Γ 1 : UnitAddCircle) = g (γ 1) from congrFun hΓ 1,
        show (Γ' 1 : UnitAddCircle) = g (γ' 1) from congrFun hΓ' 1, h1, sub_self]
    have hQ : ∀ t, (Q t : UnitAddCircle) = g (q t) := fun t => by
      simp only [Q, q, Path.trans_apply]
      split_ifs with ht
      · exact congrFun hΓ _
      · show ((Γ' _ + (Γ 1 - Γ' 1) : ℝ) : UnitAddCircle) = g (γ' _)
        rw [AddCircle.coe_add, hd, add_zero]
        exact congrFun hΓ' _
    have hend := h q Q.toContinuousMap hQ
    rw [show Q.toContinuousMap 1 = M 0 from Q.target,
      show Q.toContinuousMap 0 = a from Q.source] at hend
    have hM : Γ' 0 + (Γ 1 - Γ' 1) = a := hend
    linarith

/-- A difference of two real lifts is the same integer at any two points of a preconnected set. -/
theorem sub_eq_sub_of_coe_eq {s : Set X} (hs : IsPreconnected s) {u v : X → ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (h : ∀ x ∈ s, (u x : UnitAddCircle) = v x) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    u x - v x = u y - v y := by
  have hmem : ∀ z ∈ s, u z - v z ∈ range ((↑) : ℤ → ℝ) := fun z hz => by
    have h0 : ((u z - v z : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h z hz, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
    exact ⟨n, by simpa using hn⟩
  have hd : DiscreteTopology (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.discreteTopology
  exact hs.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ)) (isDiscrete_iff_discreteTopology.2 hd)
    (hu.sub hv) hmem hx hy

end Canon.FibredClass

end
