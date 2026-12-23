import Canon.Other.Proofs.Lemmas.Knot.SmoothIntegerSurgery
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceTorsion

/-!
# No Scharlemann cycle in zero surgery

The first homology of zero surgery on a knot is infinite cyclic, so it has no torsion and the
surgered manifold holds no Scharlemann cycle.

## Main results

* `Canon.IsZeroSurgery.isEmpty_scharlemannFace`
-/

noncomputable section

open Topology

namespace Canon

/-- Zero surgery on a knot holds no Scharlemann cycle. -/
theorem IsZeroSurgery.isEmpty_scharlemannFace {K : Knot} {N : Type*} [TopologicalSpace N]
    [T2Space N] [LocallyPathConnectedSpace N] [PathConnectedSpace N] {p : ℕ} [NeZero p]
    {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hN : IsZeroSurgery K.1.sphereImage N) : IsEmpty (ScharlemannFace p Y N) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨x₀, a, ha, hfin⟩ := F.exists_isOfFinOrder_ne_one
  obtain ⟨b⟩ : Nonempty (Abelianization (FundamentalGroup N x₀) ≃* Multiplicative ℤ) :=
    IsRationalSurgery.nonempty_abelianization_mulEquiv (K := K) (p := 0) (q := 1)
      isCoprime_one_right (N := N) (by simpa [IsZeroSurgery] using hN) x₀
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have h : (n : ℤ) * (b a).toAdd = 0 := by
    have h₁ : (b a ^ n).toAdd = 0 := by rw [← map_pow, hpow, map_one, toAdd_one]
    rwa [toAdd_pow, nsmul_eq_mul] at h₁
  exact ha (b.map_eq_one_iff.1 (Multiplicative.toAdd.injective
    ((mul_eq_zero.1 h).resolve_left (Int.natCast_ne_zero.2 hn.ne'))))

end Canon
