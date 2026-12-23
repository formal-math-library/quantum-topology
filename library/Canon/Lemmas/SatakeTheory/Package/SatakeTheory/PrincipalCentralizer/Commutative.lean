import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinnedDerivations
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PrincipalCentralizer.RepresentationBound

/-!
# The centraliser of the principal nilpotent is commutative

The elements of non-negative degree that commute with `E` are limits of elements that, for each
`s ≠ 0`, lie in one conjugate of a commutative algebra `D`, so they commute. In a representation
of a pinned group `D` is the algebra of endomorphisms that are scalar on each weight space, so
the centraliser of the principal nilpotent is abelian (Kostant).

## Main results

* `SatakeTheory.mul_comm_of_centralizer`: the algebraic statement.
* `SatakeTheory.lie_eq_zero_of_mem_principalCentralizer`: the centraliser is abelian.
-/

noncomputable section

open HopfAlgebra Module Polynomial

universe u w

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance 50] LieAlgebra.toModule

/-- **Elements of non-negative degree that commute with `E` commute with each other.** -/
theorem mul_comm_of_centralizer {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    {E R : A} (hRE : R * E - E * R = E) (hE : IsNilpotent E) {L : Submodule k A}
    (hLE : ∀ x ∈ L, E * x - x * E ∈ L)
    (hsurj : ∀ (m : ℕ), ∀ y ∈ L, R * y - y * R = ((m : k) + 1) • y →
      ∃ x ∈ L, R * x - x * R = (m : k) • x ∧ E * x - x * E = y)
    {D : Subalgebra k A} (hzero : ∀ x ∈ L, R * x - x * R = 0 → x ∈ D)
    (hD : ∀ x ∈ D, ∀ y ∈ D, x * y = y * x) {z z' : A}
    (hz : z ∈ L ∧ E * z = z * E ∧ ∃ m : ℕ, R * z - z * R = (m : k) • z)
    (hz' : z' ∈ L ∧ E * z' = z' * E ∧ ∃ m : ℕ, R * z' - z' * R = (m : k) • z') :
    z * z' = z' * z := by
  obtain ⟨hzL, hzE, m, hm⟩ := hz
  obtain ⟨hzL', hzE', m', hm'⟩ := hz'
  obtain ⟨F, hF0, hFL, hF⟩ := exists_curve_commute hsurj m hzL hm
  obtain ⟨G, hG0, hGL, hG⟩ := exists_curve_commute hsurj m' hzL' hm'
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff (R := k) _).1 fun φ => ?_)
  obtain ⟨p, hp⟩ := exists_eval_eq_linearMap_scalarEval φ (F * G - G * F)
  have hoff : ∀ s : k, s ≠ 0 → p.eval s = 0 := by
    intro s hs
    obtain ⟨u, v, -, hvu, hconj⟩ := exists_conj_mem hRE hE hLE hzero hs
    obtain ⟨a, haD, ha⟩ := hconj _ (hFL s) ((hF s).trans (sub_eq_zero.2 hzE))
    obtain ⟨c, hcD, hc⟩ := hconj _ (hGL s) ((hG s).trans (sub_eq_zero.2 hzE'))
    have h : ∀ x y : A, u * x * v * (u * y * v) = u * (x * y) * v := fun x y => by
      calc u * x * v * (u * y * v) = u * x * (v * u) * y * v := by simp only [mul_assoc]
        _ = u * (x * y) * v := by rw [hvu, mul_one]; simp only [mul_assoc]
    rw [hp, map_sub, map_mul, map_mul, ha, hc, h, h, hD _ haD _ hcD, sub_self, map_zero]
  have hp0 : p = 0 := by
    have : Infinite k := Infinite.of_injective _ Nat.cast_injective
    refine (mul_eq_zero.1 (Polynomial.funext fun s => ?_ : X * p = 0)).resolve_left X_ne_zero
    by_cases hs : s = 0
    · simp [hs]
    · simp [hoff s hs]
  have h0 := hp 0
  rw [hp0, eval_zero, map_sub, map_mul, map_mul, hF0, hG0] at h0
  exact h0.symm

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {ι : Type w} [Fintype ι]
  {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base} {P : Pinning k H X}

omit [CharZero k] [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] in
/-- Endomorphisms that are scalar on each weight space commute. -/
theorem scalarOnWeights_comm (φ : H →ₐc[k] AddMonoidAlgebra k X) (V : FDComod k H) :
    ∀ x ∈ scalarOnWeights φ V, ∀ y ∈ scalarOnWeights φ V, x * y = y * x := by
  intro x hx y hy
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ χ, FDComod.weightSpace φ V χ := by rw [FDComod.iSup_weightSpace]; trivial
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add a c _ _ ha hc => rw [map_add, map_add, ha, hc]
  | mem χ a ha =>
    obtain ⟨c₁, h₁⟩ := hx χ
    obtain ⟨c₂, h₂⟩ := hy χ
    rw [Module.End.mul_apply, Module.End.mul_apply, h₂ a ha, map_smul, h₁ a ha, map_smul, h₂ a ha,
      smul_comm]

/-- **The centraliser of the principal nilpotent of a pinned group is abelian.** -/
theorem lie_eq_zero_of_mem_principalCentralizer (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) {ξ η : PointDerivation k H}
    (hξ : ξ ∈ principalCentralizer P) (hη : η ∈ principalCentralizer P) : ⁅ξ, η⁆ = 0 := by
  refine eq_of_differential_eq fun V => ?_
  obtain ⟨R', hRE, hLE, hsurj, hzero, hsub⟩ := exists_centralizer_data hH hR V
  have hc := Algebra.isMulCommutative_adjoin k (s := {z | z ∈ LinearMap.range
      (PointDerivation.differential V).toLinearMap ∧
      PointDerivation.differential V P.principalNilpotent * z =
        z * PointDerivation.differential V P.principalNilpotent ∧
      ∃ m : ℕ, R' * z - z * R' = (m : k) • z}) fun x hx y hy =>
    mul_comm_of_centralizer hRE (isNilpotent_of_commutator_eq (k := k) hRE) hLE hsurj hzero
      (scalarOnWeights_comm P.torus V) hx hy
  rw [LieHom.map_lie, map_zero, Ring.lie_def, sub_eq_zero]
  exact setLike_mul_comm (hsub (Algebra.subset_adjoin ⟨ξ, hξ, rfl⟩))
    (hsub (Algebra.subset_adjoin ⟨η, hη, rfl⟩))

end SatakePackage.SatakeTheory

end
