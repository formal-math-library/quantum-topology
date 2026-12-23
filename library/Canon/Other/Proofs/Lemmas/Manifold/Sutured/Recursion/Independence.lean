import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Independent classes of a compact side

The first homology of a connected compact side is finitely generated, so maps to the circle none of
whose products but the trivial one has a lift on the side are boundedly many.

## Main results

* `Canon.Sutured.exists_bound_independent`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- There is a bound on the number of classes of a connected compact side without relations. -/
theorem exists_bound_independent (hh : Chartwise.IsCompactSide h)
    (hc : IsConnected {x | 0 ≤ h x}) :
    ∃ C, ∀ {n : ℕ} (g : Fin n → N → Circle), (∀ i, ContinuousOn (g i) {x | 0 ≤ h x}) →
      (∀ m : Fin n → ℤ, HasLiftOn (fun x => ∏ i, g i x ^ m i) {x | 0 ≤ h x} → m = 0) →
      n ≤ C := by
  classical
  have : ConnectedSpace {x // 0 ≤ h x} := isConnected_iff_connectedSpace.1 hc
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have : LocallyPathConnectedSpace {x // 0 ≤ h x} := hh.locallyPathConnectedSpace
  have : PathConnectedSpace {x // 0 ≤ h x} :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨cs, -, -, -, -⟩ := hh.exists_sideManifold
  let := cs
  obtain ⟨z, hz⟩ := hc.nonempty
  let x₀ : {x // 0 ≤ h x} := ⟨z, hz⟩
  have : Group.FG (FundamentalGroup {x // 0 ≤ h x} x₀) := fundamentalGroup_fg_of_isCompact (𝓡∂ 3) x₀
  have : Group.FG (Abelianization (FundamentalGroup {x // 0 ≤ h x} x₀)) :=
    Group.fg_of_surjective (f := Abelianization.of) Quot.mk_surjective
  obtain ⟨S, hS⟩ := (GroupFG.iff_add_fg.1 this : AddGroup.FG
    (AbelianizedFundamentalGroup {x // 0 ≤ h x} x₀)).out
  refine ⟨S.card, fun {n} g hg hind => ?_⟩
  let f : Fin n → C({x // 0 ≤ h x}, Circle) := fun i =>
    ⟨fun x => g i x, continuousOn_iff_continuous_domRestrict.1 (hg i)⟩
  choose k hk using fun (i : Fin n) (s : S) => CircleMaps.exists_circleTurns_eq (f i) x₀ _
    (Circle.exp_surjective (f i x₀)).choose_spec (s : AbelianizedFundamentalGroup _ x₀)
  let M : (Fin n → ℤ) →ₗ[ℤ] (S → ℤ) :=
    { toFun := fun c s => ∑ i, c i * k i s
      map_add' := fun c d => funext fun s => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => funext fun s => by simp [Finset.mul_sum, mul_assoc] }
  have hM : Function.Injective M := (injective_iff_map_eq_zero M).2 fun c hc0 => hind c <| by
    have h1 : CircleMaps.turnsHom x₀ (∏ i, f i ^ c i) = 1 := by
      refine Multiplicative.toAdd.injective (AddMonoidHom.eq_of_eqOn_dense hS fun s hs => ?_)
      simp only [map_prod, map_zpow, toAdd_prod, toAdd_zpow, toAdd_one,
        AddMonoidHom.finsetSum_apply, AddMonoidHom.zero_apply]
      calc ∑ i, (c i • (CircleMaps.turnsHom x₀ (f i)).toAdd) s
          = ∑ i, (c i : ℝ) * ((k i ⟨s, hs⟩ : ℝ) * (2 * Real.pi)) :=
            Finset.sum_congr rfl fun i _ => by
              rw [← hk i ⟨s, hs⟩, ← zsmul_eq_mul]
              rfl
        _ = ((M c ⟨s, hs⟩ : ℤ) : ℝ) * (2 * Real.pi) := by
            simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Finset.sum_mul,
              Int.cast_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by simp [hc0]
    obtain ⟨θ, hθ⟩ := (CircleMaps.turnsHom_eq_one_iff _ x₀).1 h1
    refine ⟨fun x => if hx : 0 ≤ h x then θ ⟨x, hx⟩ else 0, ?_, fun x (hx : 0 ≤ h x) => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine θ.continuous.congr fun x => ?_
      simp only [Set.domRestrict_apply, dif_pos x.2]
    · simp only [dif_pos hx, hθ]
      simp [f]
      rfl
  simpa using LinearMap.finrank_le_finrank_of_injective hM

end Canon.Sutured

end
