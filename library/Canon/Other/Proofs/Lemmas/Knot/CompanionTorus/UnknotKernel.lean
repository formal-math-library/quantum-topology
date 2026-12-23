import Canon.Other.Proofs.Lemmas.CharacterVariety.PeripheralSlope
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Group
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# Tori in the complement of an unknot

The group of the unknot is cyclic, so no torus in its complement injects on fundamental groups.

## Main results

* `Canon.IsUnknotInSphere.not_injective_map_torus`
-/

noncomputable section

open Set Topology

namespace Canon

/-- The free abelian group of rank two embeds in no cyclic group. -/
theorem not_injective_of_zpowers {G A : Type*} [Group G] [Group A]
    (e : A ≃* Multiplicative (ℤ × ℤ)) {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (φ : A →* G) : ¬ Function.Injective φ := by
  intro hφ
  obtain ⟨m, hm : g ^ m = _⟩ := hg (φ (e.symm (Multiplicative.ofAdd (1, 0))))
  obtain ⟨n, hn : g ^ n = _⟩ := hg (φ (e.symm (Multiplicative.ofAdd (0, 1))))
  have h : φ (e.symm (Multiplicative.ofAdd (1, 0)) ^ n) =
      φ (e.symm (Multiplicative.ofAdd (0, 1)) ^ m) := by
    rw [map_zpow, map_zpow, ← hm, ← hn, ← zpow_mul, ← zpow_mul, mul_comm]
  have h2 := congrArg (fun a => Multiplicative.toAdd (e a)) (hφ h)
  simp only [map_zpow, MulEquiv.apply_symm_apply, toAdd_zpow, toAdd_ofAdd] at h2
  obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by simpa [Prod.ext_iff, eq_comm] using h2
  have h3 : e.symm (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) = 1 :=
    hφ (by rw [← hm, zpow_zero, map_one])
  simp at h3

/-- No torus in the complement of an unknot injects on fundamental groups. -/
theorem IsUnknotInSphere.not_injective_map_torus {K : Set SphereThree} (hK : IsUnknotInSphere K)
    (f : C(Torus, ↥Kᶜ)) (x : Torus) : ¬ Function.Injective (FundamentalGroup.map f x) := by
  obtain ⟨h, -, rfl⟩ := hK
  let e : Circle × ℂ ≃ₜ ↥(h '' standardCircle)ᶜ :=
    standardCircleComplHomeomorph.trans (h.subtype fun q => by
      simp only [mem_compl_iff, h.injective.mem_set_image])
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace ↥(h '' standardCircle)ᶜ := e.surjective.pathConnectedSpace e.continuous
  obtain ⟨A⟩ := CharacterVariety.nonempty_fundamentalGroup_torus (Homeomorph.refl Torus) x
  let B := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (f x) (e (1, 0))
  intro hf
  refine not_injective_of_zpowers A (g := B.symm (FundamentalGroup.map ⟨e, e.continuous⟩ (1, 0)
    (coreClass 1))) (fun γ => ?_) (FundamentalGroup.map f x) hf
  obtain ⟨u, hu⟩ := (fundamentalGroup_map_bijective_of_homeomorph e (1, 0)).2 (B γ)
  obtain ⟨k, rfl⟩ := mem_zpowers_coreClass u
  refine ⟨k, B.injective ?_⟩
  show B ((B.symm _) ^ k) = B γ
  rw [map_zpow, B.apply_symm_apply, ← hu, ← map_zpow]

end Canon

end
