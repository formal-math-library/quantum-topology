import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NotSeifert
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TorusKnotComplement

/-!
# Commensurable conjugates in the group of a hyperbolic manifold

In an orientable hyperbolic manifold of finite volume only the trivial class is commensurable
with all its conjugates: such a class is central, and a non-trivial central class makes the volume
infinite.

## Main results

* `Canon.HasHyperbolicVolume.eq_one_of_commensurable_conj`
-/

noncomputable section

open MeasureTheory Set Topology

namespace Canon

open UpperHalfSpace3

variable {X : Type*} [TopologicalSpace X] {v : ℝ} {x : X}

/-- A class commensurable with all its conjugates is trivial. -/
theorem HasHyperbolicVolume.eq_one_of_commensurable_conj (h : HasHyperbolicVolume X v)
    (hX : IsOrientableManifold 3 X) {a : FundamentalGroup X x}
    (ha : ∀ g, ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, (g * a * g⁻¹) ^ n = a ^ j) : a = 1 := by
  obtain ⟨-, Γ, hΓ, s, hs, hsv⟩ := h
  obtain ⟨φ⟩ := hΓ.nonempty_homeomorph
  have := hΓ.properlyDiscontinuous
  have := UpperHalfSpace3.simplyConnectedSpace
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  have hq := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
  obtain ⟨p, hp⟩ := hq.surjective x
  set e₀ : (φ.symm ∘ Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) ⁻¹' {x} := ⟨p, hp⟩
  set T := hq.fundamentalGroupToMulOpposite e₀
  set δ : Γ := (T a).unop with hδ
  have hcent : ∀ g : Γ, Commute g δ := fun g => by
    refine commute_of_commensurable_conj (hΓ.eq_one_of_pow_eq_one hX) (hΓ.commute_trans hX)
      (hΓ.exists_bound_root hX) (fun g => ?_) g
    obtain ⟨σ, hσ⟩ := hq.fundamentalGroupToMulOpposite_surjective e₀ (MulOpposite.op g⁻¹)
    obtain ⟨n, hn, j, hj⟩ := ha σ
    have := congrArg (fun a => (T a).unop) hj
    simp only [map_pow, map_zpow, map_mul, map_inv, MulOpposite.unop_pow, MulOpposite.unop_zpow,
      MulOpposite.unop_mul, MulOpposite.unop_inv, show T σ = MulOpposite.op g⁻¹ from hσ,
      MulOpposite.unop_op, inv_inv, ← hδ, ← mul_assoc] at this
    exact ⟨n, hn, j, this⟩
  by_contra hne
  have hδ1 : δ ≠ 1 := fun h1 => hne <| hq.fundamentalGroupToMulOpposite_injective e₀
    (MulOpposite.unop_injective (by rw [← hδ, h1, map_one, MulOpposite.unop_one]))
  obtain ⟨g, hg⟩ := hΓ.exists_eq_toIsometryEquiv hX δ.2
  have htop := hΓ.measure_eq_top_of_central (g := g) (hg ▸ δ.2)
    (fun h1 => hδ1 (Subtype.ext (hg.trans h1)))
    (fun e he => hg ▸ congrArg Subtype.val (hcent ⟨e, he⟩).eq) hs
  exact ENNReal.ofReal_ne_top (hsv.symm.trans htop)

end Canon

end
