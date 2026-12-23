/-
Elements of the Weyl group that fix a point of the torus and regular points near it: their order,
and regular roots of the point that they fix.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FixesRegular
import Canon.Lemmas.StatementNotions.GenusOne.RegularRoot

/-!
# Regular roots that an element of the Weyl group fixes

An element of the Weyl group that fixes a point of the torus and regular points near it has an order
prime to that of `q`, and it fixes regular roots of the point, of each large prime order.

## Main results

* `StatementNotions.GenusOne.FixesRegular.exists_pow_eq_one`
* `StatementNotions.GenusOne.FixesRegular.exists_regular_root`
-/

open ChainFactorization QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.GenusOne.FixesRegular

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {s : Multiplicative Λ →* ℂˣ} {v : Λ ≃ₗ[ℤ] Λ} {q : ℂˣ}

/-- The element fixes a one-parameter subgroup that moves the point to regular points. -/
theorem exists_function (h : FixesRegular G s v) : ∃ f : Λ →+ ℤ, (∀ x, f (v x) = f x) ∧
    ∀ β, f ((rootDatum G).root β) = 0 → s (.ofAdd ((rootDatum G).root β)) ≠ 1 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have := Fintype.ofFinite G.cartan.roots
  obtain ⟨f, hf, hfv⟩ := exists_fixed_function G v
  refine ⟨f, hf, fun β hβ hs => ?_⟩
  obtain ⟨l, hl, hlβ⟩ := h.exists_fixed β hs
  have h1 := hfv ((rootDatum G).RootForm l).toAddMonoidHom (fun x => by
    have h2 := rootForm_apply_apply h.mem l x
    rwa [hl] at h2) β hβ
  have h2 := (rootForm_self_mul_coroot' (P := rootDatum G) β l).trans
    (mul_eq_zero_of_right 2 (((rootDatum G).rootForm_symmetric.eq _ _).trans h1))
  exact hlβ ((mul_eq_zero.1 h2).resolve_left (RootPairing.IsAnisotropic.rootForm_root_ne_zero β))

/-- The order of the element divides a number prime to the order of `q`. -/
theorem exists_pow_eq_one (hGq : SatisfiesRootOfUnityAssumption G q) (h : FixesRegular G s v) :
    ∃ N : ℕ, 0 < N ∧ N.Coprime (orderOf q) ∧ v ^ N = 1 := by
  obtain ⟨f, hf, hs⟩ := h.exists_function
  exact exists_pow_eq_one_of_fixed hf h.apply_point hs hGq h.mem

/-- **Regular roots**: for every large prime `p` the element fixes a regular `p`-th root of the
point. -/
theorem exists_regular_root (hGq : SatisfiesRootOfUnityAssumption G q) (h : FixesRegular G s v) :
    ∃ B : ℕ, ∀ p, p.Prime → B < p → ∃ c' : Multiplicative Λ →* ℂˣ,
      (∀ x, c' (.ofAdd (v x)) = c' (.ofAdd x)) ∧ (∀ x, c' x ^ p = s x) ∧
      ∀ β, c' (.ofAdd ((rootDatum G).root β)) ≠ 1 := by
  obtain ⟨f, hf, hs⟩ := h.exists_function
  obtain ⟨N, hN0, -, hN⟩ := h.exists_pow_eq_one hGq
  exact exists_fixed_regular_root hf h.apply_point hs hN0 hN

end StatementNotions.GenusOne.FixesRegular
