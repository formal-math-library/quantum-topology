import Canon.Lemmas.AlgebraicTopology.SteenrodSquareBockstein
import Canon.Topology.StableSteenrod

/-!
# Properties of the Steenrod squares of formal suspensions

The Steenrod squares `Topology.FormalSuspension.sq` on the reduced cohomology modulo 2 of a
formal suspension `(X, n)` are computed on the components of a class:

* `sq_apply_of_eq`: the component of `Sqᵏ c` in degree `l + k` is the Steenrod square of the
  component of `c` in degree `l`;
* `reducedCohomologyEquiv_sq`: under the identifications of the reduced cohomology of `(X, n)`
  with the cohomology of `X` relative to its base point, `Sqᵏ` is the Steenrod square of `X`;
* `sq_zero_apply`: `Sq⁰` is the identity;
* `sq_eq_zero_of_lt`: `Sqᵏ` vanishes in the degrees `i < n + k`;
* `sq_suspend_apply`: formal suspension does not change the squares;
* `exists_sq_ne_zero`: a class of `X` relative to its base point with a nonzero square `Sqᵏ`
  gives a class of `(X, n)` with a nonzero square;
* `sq_one_sq_one`: `Sq¹ Sq¹ = 0`.
-/

universe u

namespace Topology

namespace FormalSuspension

/-- The component of `Sqᵏ c` in degree `m = l + k` is the Steenrod square `Sqᵏ` of the component
of `c` in degree `l`. -/
theorem sq_apply_of_eq (k : ℕ) (E : FormalSuspension.{u}) (i : ℤ)
    (c : E.reducedCohomology (ZMod 2) (ZMod 2) i)
    (m : {m : ℕ // (m : ℤ) + E.degree = i + k}) {l : ℕ} (hl : l + k = m.1) :
    sq k E i c m =
      AlgebraicTopology.steenrodSq k {E.space.pt} hl (c ⟨l, by have := m.2; omega⟩) := by
  obtain rfl : l = m.1 - k := by omega
  have h : k ≤ m.1 := by omega
  change (dite (k ≤ m.1) _ _ : E.reducedCohomology (ZMod 2) (ZMod 2) i →ₗ[ZMod 2]
    AlgebraicTopology.relativeCohomology (ZMod 2) E.space.right (ZMod 2) {E.space.pt} m.1) c = _
  rw [dif_pos h]
  rfl

/-- The component of `Sqᵏ c` in a degree `m < k` is zero. -/
theorem sq_apply_of_lt (k : ℕ) (E : FormalSuspension.{u}) (i : ℤ)
    (c : E.reducedCohomology (ZMod 2) (ZMod 2) i)
    (m : {m : ℕ // (m : ℤ) + E.degree = i + k}) (h : m.1 < k) : sq k E i c m = 0 := by
  change (dite (k ≤ m.1) _ _ : E.reducedCohomology (ZMod 2) (ZMod 2) i →ₗ[ZMod 2]
    AlgebraicTopology.relativeCohomology (ZMod 2) E.space.right (ZMod 2) {E.space.pt} m.1) c = _
  rw [dif_neg (by omega)]
  rfl

/-- Under the identifications of the reduced cohomology of `(X, n)` in the degrees `l + n` and
`l + k + n` with the cohomology of `X` relative to its base point in the degrees `l` and
`l + k`, the square `Sqᵏ` of the formal suspension is the Steenrod square `Sqᵏ` of `X` relative
to its base point. -/
theorem reducedCohomologyEquiv_sq (k : ℕ) (E : FormalSuspension.{u}) {i : ℤ} {l : ℕ}
    (hl : (l : ℤ) + E.degree = i) (hlk : ((l + k : ℕ) : ℤ) + E.degree = i + k)
    (c : E.reducedCohomology (ZMod 2) (ZMod 2) i) :
    reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hlk (sq k E i c) =
      AlgebraicTopology.steenrodSq k {E.space.pt} rfl
        (reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hl c) :=
  sq_apply_of_eq k E i c ⟨l + k, hlk⟩ rfl

/-- The square `Sq⁰` of a formal suspension is the identity: the components of `Sq⁰ c` are
those of `c`. -/
theorem sq_zero_apply (E : FormalSuspension.{u}) (i : ℤ)
    (c : E.reducedCohomology (ZMod 2) (ZMod 2) i)
    (m : {m : ℕ // (m : ℤ) + E.degree = i + (0 : ℕ)}) :
    sq 0 E i c m = c ⟨m.1, by have := m.2; omega⟩ := by
  rw [sq_apply_of_eq 0 E i c m (add_zero m.1), AlgebraicTopology.steenrodSq_zero,
    LinearMap.id_apply]

/-- The square `Sqᵏ` of the formal suspension `(X, n)` vanishes on the reduced cohomology of
degree `i < n + k`, that is, on the classes of `X` of degree less than `k`. -/
theorem sq_eq_zero_of_lt (k : ℕ) (E : FormalSuspension.{u}) {i : ℤ} (h : i < E.degree + k) :
    sq k E i = 0 := by
  refine LinearMap.ext fun c => funext fun m => ?_
  rcases Nat.lt_or_ge m.1 k with hm | hm
  · exact sq_apply_of_lt k E i c m hm
  · rw [sq_apply_of_eq k E i c m (Nat.sub_add_cancel hm),
      AlgebraicTopology.steenrodSq_eq_zero_of_lt _ _ (by have := m.2; omega)]
    rfl

/-- Formal suspension does not change the Steenrod squares: under the identification of the
reduced cohomology of the `m`-fold formal suspension of `E` in degree `i + m` with that of `E`
in degree `i`, the components of `Sqᵏ c` are those of `Sqᵏ` of the class corresponding to
`c`. -/
theorem sq_suspend_apply (k : ℕ) (E : FormalSuspension.{u}) (m i : ℤ)
    (c : (E.suspend m).reducedCohomology (ZMod 2) (ZMod 2) (i + m)) (l : ℕ)
    (h₁ : (l : ℤ) + (E.suspend m).degree = i + m + k) (h₂ : (l : ℤ) + E.degree = i + k) :
    sq k (E.suspend m) (i + m) c ⟨l, h₁⟩ =
      sq k E i (reducedCohomologySuspendEquiv (ZMod 2) (ZMod 2) E m i c) ⟨l, h₂⟩ := by
  rcases Nat.lt_or_ge l k with hl | hl
  · rw [sq_apply_of_lt k (E.suspend m) (i + m) c ⟨l, h₁⟩ hl,
      sq_apply_of_lt k E i _ ⟨l, h₂⟩ hl]
    rfl
  · rw [sq_apply_of_eq k (E.suspend m) (i + m) c ⟨l, h₁⟩ (Nat.sub_add_cancel hl),
      sq_apply_of_eq k E i _ ⟨l, h₂⟩ (Nat.sub_add_cancel hl)]
    rfl

/-- If the Steenrod square `Sqᵏ` of the pointed space `X` does not vanish on a class of degree
`l` relative to the base point, then the square `Sqᵏ` of the formal suspension `(X, n)` does not
vanish on the reduced cohomology of degree `l + n`. -/
theorem exists_sq_ne_zero (k : ℕ) (E : FormalSuspension.{u}) {i : ℤ} {l : ℕ}
    (hl : (l : ℤ) + E.degree = i)
    (h : ∃ x : AlgebraicTopology.relativeCohomology (ZMod 2) E.space.right (ZMod 2)
      {E.space.pt} l, AlgebraicTopology.steenrodSq k {E.space.pt} (rfl : l + k = l + k) x ≠ 0) :
    ∃ c : E.reducedCohomology (ZMod 2) (ZMod 2) i, sq k E i c ≠ 0 := by
  obtain ⟨x, hx⟩ := h
  have hlk : ((l + k : ℕ) : ℤ) + E.degree = i + k := by
    rw [Nat.cast_add]
    omega
  refine ⟨(reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hl).symm x, fun h0 => hx ?_⟩
  have h1 := reducedCohomologyEquiv_sq k E hl hlk
    ((reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hl).symm x)
  rw [h0, map_zero, LinearEquiv.apply_symm_apply] at h1
  exact h1.symm

/-- **`Sq¹ Sq¹ = 0`** on the reduced cohomology modulo 2 of a formal suspension. -/
theorem sq_one_sq_one (E : FormalSuspension.{u}) (i : ℤ)
    (c : E.reducedCohomology (ZMod 2) (ZMod 2) i) :
    sq 1 E (i + (1 : ℕ)) (sq 1 E i c) = 0 := by
  funext m
  rcases Nat.lt_or_ge m.1 1 with hm | hm
  · exact sq_apply_of_lt 1 E _ _ m hm
  · rw [sq_apply_of_eq 1 E _ _ m (Nat.sub_add_cancel hm)]
    rcases Nat.lt_or_ge (m.1 - 1) 1 with hm' | hm'
    · rw [sq_apply_of_lt 1 E i c ⟨m.1 - 1, _⟩ hm', map_zero]
      rfl
    · rw [sq_apply_of_eq 1 E i c ⟨m.1 - 1, _⟩ (Nat.sub_add_cancel hm'),
        AlgebraicTopology.steenrodSq_one_steenrodSq_one]
      rfl

end FormalSuspension

end Topology
