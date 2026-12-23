/-
The quasi-R-matrix on tensors with a lowest weight vector.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiAction

/-!
# The quasi-R-matrix next to a lowest weight vector

* `LusztigRep.ofRootLattice_neg_apply_eq_zero`: an element of `U⁻` of nonzero degree kills the
  vectors that all divided powers `F_i^(n)`, `n ≠ 0`, kill.
* `LusztigRep.finsum_flipAction_tmul_of_forall_F_apply_eq_zero`: the quasi-R-matrix fixes
  `v ⊗ w` for a lowest weight vector `w`.
-/

universe u

open TensorProduct

noncomputable section

namespace QuantumGroup.LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- An element of the integral form of the negative part maps a lowest weight vector to a multiple
of itself. -/
theorem ofRootLattice_neg_apply_mem_span (V : LusztigRep G k q) {v : V.V}
    (hF : ∀ i n, n ≠ 0 → V.ρ (RestrictedUq.F G.latticeDatum k q i n) v = 0)
    (a : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan))
    (ha : a.1 ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice G.cartan)) :
    V.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q (RestrictedUq.ofLusztigForm _ k q a)) v ∈
      Submodule.span k {v} := by
  let f : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan) →+* Module.End k V.V :=
    (V.ρ.toRingHom.comp (RestrictedUq.ofRootLattice G.latticeDatum k q).toRingHom).comp
      (RestrictedUq.ofLusztigForm _ k q)
  have key : ∃ h : a.1 ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan),
      f ⟨a.1, h⟩ v ∈ Submodule.span k {v} := by
    refine Algebra.adjoin_induction
      (p := fun z _ => ∃ h, f ⟨z, h⟩ v ∈ Submodule.span k {v}) ?_ (fun c => ?_) ?_ ?_ ha
    · rintro _ ⟨i, n, rfl⟩
      have hg : dividedPowerB (genericParameter ℚ ^ G.cartan.d i) (Uq.F _ _ _ i) n ∈
          Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan) :=
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))
      refine ⟨hg, ?_⟩
      have h : f ⟨_, hg⟩ = V.ρ (RestrictedUq.F G.latticeDatum k q i n) := by
        rw [← RestrictedUq.ofRootLattice_F G.latticeDatum k q i n]
        rfl
      rw [h]
      by_cases hn : n = 0
      · rw [hn, RestrictedUq.F_zero, map_one, Module.End.one_apply]
        exact Submodule.mem_span_singleton_self v
      · rw [hF i n hn]
        exact zero_mem _
    · refine ⟨Subalgebra.algebraMap_mem _ c, ?_⟩
      have h : (⟨_, Subalgebra.algebraMap_mem _ c⟩ :
          Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan)) = c • 1 :=
        Subtype.ext (Algebra.algebraMap_eq_smul_one c)
      rw [h]
      change V.ρ (RestrictedUq.ofRootLattice _ k q (RestrictedUq.ofLusztigForm _ k q (c • 1))) v ∈ _
      rw [RestrictedUq.ofLusztigForm_smul, map_one, map_smul, map_smul, map_one, map_one,
        LinearMap.smul_apply, Module.End.one_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · rintro x y - - ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨add_mem hx hy, ?_⟩
      rw [show (⟨x + y, add_mem hx hy⟩ :
        Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan)) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
        map_add, LinearMap.add_apply]
      exact add_mem hx' hy'
    · rintro x y - - ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨mul_mem hx hy, ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy'
      rw [show (⟨x * y, mul_mem hx hy⟩ :
        Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan)) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl,
        map_mul, Module.End.mul_apply, ← hc, map_smul]
      exact Submodule.smul_mem _ _ hx'
  obtain ⟨_, h⟩ := key
  exact h

/-- An element of the integral form of the negative part of degree `-ν ≠ 0` kills the lowest
weight vectors. -/
theorem ofRootLattice_neg_apply_eq_zero (V : LusztigRep G k q) {x : Λ} {v : V.V}
    (hv : v ∈ V.weight x) (hF : ∀ i n, n ≠ 0 → V.ρ (RestrictedUq.F G.latticeDatum k q i n) v = 0)
    {ν : I →₀ ℤ} (hν : ν ≠ 0) (a : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan))
    (ha : a.1 ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice G.cartan))
    (haν : a.1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) G.cartan (Uq.F _ _ _) ν) :
    V.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q (RestrictedUq.ofLusztigForm _ k q a)) v =
      0 := by
  classical
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (V.ofRootLattice_neg_apply_mem_span hF a ha)
  have hw := V.ofRootLattice_neg_apply hv a ha haν
  have hne : x - Finsupp.linearCombination ℤ G.root ν ≠ x := fun h =>
    hν (G.linearCombination_root_injective ((sub_eq_self.1 h).trans (map_zero _).symm))
  rw [← hc, ← V.proj_of_mem (Submodule.smul_mem _ c hv), hc, V.proj_of_mem_of_ne hw hne]

/-- **The quasi-R-matrix, with exchanged legs, fixes `v ⊗ w` for a lowest weight vector `w`.** -/
theorem finsum_flipAction_tmul_of_forall_F_apply_eq_zero (X Y : LusztigRep G k q)
    {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice G.cartan) k q}
    (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ) {y : Λ} (v : X.V) {w : Y.V}
    (hw : w ∈ Y.weight y)
    (hF : ∀ i n, n ≠ 0 → Y.ρ (RestrictedUq.F G.latticeDatum k q i n) w = 0) :
    ∑ᶠ ν, flipAction X Y (Θ ν) (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := by
  rw [finsum_eq_single _ 0 fun ν hν => ?_, hΘ.zero, map_one, Module.End.one_apply]
  obtain ⟨Θ₀, -, hd⟩ := hΘ.exists_isSpecialization G.isFiniteType
  obtain ⟨n, a, b, hab, -, h2⟩ := hd ν
  have h2' : Θ ν = ∑ s, RestrictedUq.ofLusztigForm _ k q (a s) ⊗ₜ[k]
      RestrictedUq.ofLusztigForm _ k q (b s) := h2
  rw [h2', map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [flipAction_tmul, TensorProduct.map_tmul,
    Y.ofRootLattice_neg_apply_eq_zero hw hF hν (a s) (hab s).1 (hab s).2.1,
    TensorProduct.tmul_zero]

end QuantumGroup.LusztigRep

end
