/-
Elements of the Weyl group that map a root of a point of the torus into its orbit.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FixedConjugate

/-!
# Fixed blocks have fixed points

Let an element `v` of the Weyl group fix a point `s` of the torus and regular points near it, and
let `c` be a root of `s` whose order satisfies the standing assumption. If `v` maps `c` into its
orbit under the Weyl group of the centraliser of `s`, it fixes a member of this orbit.

## Main results

* `StatementNotions.GenusOne.FixesRegular.exists_fixed_root`
-/

open ChainFactorization QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.GenusOne

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {s c : Multiplicative Λ →* ℂˣ}
  {v u : Λ ≃ₗ[ℤ] Λ} {q : ℂˣ}

/-- **Fixed blocks have fixed points**: if the element maps a root `c` of the point `s` into its
orbit under the Weyl group of the centraliser, then it fixes a member of this orbit. -/
theorem FixesRegular.exists_fixed_root (hGq : SatisfiesRootOfUnityAssumption G q)
    (h : FixesRegular G s v) (hc : ∀ x, c x ^ orderOf q = s x) (hu : u ∈ pointWeylGroup G s)
    (huv : ∀ x, c (.ofAdd (u (v x))) = c (.ofAdd x)) :
    ∃ g ∈ pointWeylGroup G s, ∀ x, c (.ofAdd (g (v x))) = c (.ofAdd (g x)) := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have := Fintype.ofFinite G.cartan.roots
  have hle : pointWeylGroup G s ≤ Subgroup.closure (Set.range (rootDatum G).reflection) :=
    Subgroup.closure_mono (Set.image_subset_range _ _)
  have hcs : pointWeylGroup G c ≤ pointWeylGroup G s :=
    Subgroup.closure_mono (Set.image_mono fun β hβ => by
      rw [Set.mem_ofPred_eq, ← hc, show c (.ofAdd ((rootDatum G).root β)) = 1 from hβ, one_pow])
  obtain ⟨N, hN₀, hNq, hN⟩ := CommutingPairs.exists_coroot_eq_mul hGq
  obtain ⟨u₁, hu₁, ⟨f, hf, hf₀⟩, B, hB⟩ := exists_regular_root hGq (w := u * v)
    (mul_mem (hle hu) h.mem) huv
  have hw : u₁ * (u * v) ∈ Subgroup.closure (Set.range (rootDatum G).reflection) :=
    mul_mem (hle (hcs hu₁)) (mul_mem (hle hu) h.mem)
  have hcw (x) : c (.ofAdd ((u₁ * (u * v)) x)) = c (.ofAdd x) :=
    (apply_point_of_mem_pointWeylGroup hu₁ _).trans (huv x)
  have hwN : (u₁ * (u * v)) ^ N = 1 := by
    obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
    obtain ⟨c', h₁, -, h₂⟩ := hB p hp hpB
    exact CommutingPairs.pow_eq_one_of_regular hN hw h₁ h₂
  obtain ⟨w, hw'⟩ : ∃ w, w = u₁ * (u * v) := ⟨_, rfl⟩
  rw [← hw'] at hw hwN
  simp only [← hw'] at hcw
  replace hf (x) : f (w x) = f x := by rw [hw']; exact hf x
  have h' : FixesRegular G s w := by
    refine ⟨hw, fun x => by rw [← hc, ← hc, hcw], fun β hβ => ?_⟩
    refine ⟨_, apply_sum_range_pow hwN _, coroot'_sum_range_pow_ne_zero hw hwN fun h₀ => ?_⟩
    have hcβ : c (.ofAdd ((rootDatum G).root β)) = 1 := by
      have h₁ (k : ℕ) : c (.ofAdd ((w ^ k) ((rootDatum G).root β))) =
          c (.ofAdd ((rootDatum G).root β)) := by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, hcw, ih]
      have h₂ := congrArg (fun x => c (.ofAdd x)) h₀
      have h₃ : c (.ofAdd ((rootDatum G).root β)) ^ N = 1 := by
        simpa [ofAdd_sum, map_prod, h₁] using h₂
      exact (pow_one _).symm.trans (hNq.gcd_eq_one ▸ pow_gcd_eq_one.2 ⟨h₃, by rw [hc, hβ]⟩)
    have h₁ (k : ℕ) : f ((w ^ k) ((rootDatum G).root β)) = f ((rootDatum G).root β) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, hf, ih]
    have h₂ := congrArg f h₀
    rw [map_sum, map_zero, Finset.sum_congr rfl fun k _ => h₁ k, Finset.sum_const,
      Finset.card_range, smul_eq_zero] at h₂
    exact h₂.elim hN₀.ne' (hf₀ β hcβ)
  obtain ⟨g, hg, hgv⟩ := h.exists_conj h' (by
    rw [hw', ← mul_assoc, mul_inv_cancel_right]
    exact mul_mem (hcs hu₁) hu)
  refine ⟨g, hg, fun x => ?_⟩
  rw [← hcw (g x), ← hgv]
  simp

end StatementNotions.GenusOne
