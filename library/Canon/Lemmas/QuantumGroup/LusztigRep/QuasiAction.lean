/-
The action of the quasi-R-matrix on the tensor product of two objects of `Rep_q^fd(G)`.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Relations
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Restricted
import Canon.Lemmas.RootSystem.FiniteType

/-!
# The quasi-R-matrix on `Rep_q^fd(G)`

Let `Θ` be the quasi-R-matrix at `q` and `X`, `Y` objects of `Rep_q^fd(G)`.

* `FreeLusztigRep.finite_setOf_flipAction_ne_zero`: only finitely many `Θ_ν` act on `X ⊗ Y`.
* `LusztigRep.flipAction_apply_tmul`: they preserve the degree, on all objects.
* `LusztigRep.finsum_flipAction_tmul_of_forall_E_eq_zero`: their sum fixes `v ⊗ w` for a
  highest weight vector `v`.
* `FreeLusztigRep.finsum_flipAction_mul_E`, `FreeLusztigRep.finsum_flipAction_mul_F`: their sum
  `T` satisfies `Δ(u) T = T Δ̄(u)` for `u = E_i^(1)`, `F_i^(1)`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- The Cartan datum of a reductive datum is of finite type. -/
instance ReductiveDatum.fact_isFiniteType_cartan (G : ReductiveDatum I Λ) :
    Fact G.cartan.IsFiniteType :=
  ⟨G.isFiniteType⟩

namespace LusztigRep

/-- An element of the integral form of the positive part of degree `ν` of the root lattice
raises the degree by `ν` and, for `ν ≠ 0`, kills the highest weight vectors. -/
theorem ofRootLattice_pos_apply (V : LusztigRep G k q) {x : Λ} {v : V.V} (hv : v ∈ V.weight x)
    {ν : I →₀ ℤ} (y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan))
    (hy : y.1 ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice G.cartan))
    (hyν : y.1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) G.cartan (Uq.E _ _ _) ν) :
    V.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q (RestrictedUq.ofLusztigForm _ k q y)) v ∈
        V.weight (x + Finsupp.linearCombination ℤ G.root ν) ∧
      ((∀ i n, n ≠ 0 → V.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) → ν ≠ 0 →
        V.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q
          (RestrictedUq.ofLusztigForm _ k q y)) v = 0) := by
  classical
  let φ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan) → V.V := fun z =>
    V.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q (RestrictedUq.ofLusztigForm _ k q z)) v
  have key : ∃ h : y.1 ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan),
      φ ⟨y.1, h⟩ ∈ V.weight (x + Finsupp.linearCombination ℤ G.root ν) ∧
        ((∀ i n, n ≠ 0 → V.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
          (ν = 0 → φ ⟨y.1, h⟩ ∈ Submodule.span k {v}) ∧ (ν ≠ 0 → φ ⟨y.1, h⟩ = 0)) := by
    refine Uq.induction_of_mem_adjoin_gradedPart
      (fun i n => dividedPowerB (genericParameter ℚ ^ G.cartan.d i) (Uq.E _ _ _ i) n) 1
      (fun i n => ?_) (fun γ z => ∃ h, φ ⟨z, h⟩ ∈ V.weight
        (x + Finsupp.linearCombination ℤ G.root γ) ∧
          ((∀ i n, n ≠ 0 → V.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
            (γ = 0 → φ ⟨z, h⟩ ∈ Submodule.span k {v}) ∧ (γ ≠ 0 → φ ⟨z, h⟩ = 0)))
      (fun γ => ?_) ?_ (fun γ a b ha hb => ?_) (fun γ c a ha => ?_) (fun γ i n m hm => ?_)
      hy (Uq.monomialSpan_E_le_gradedPart ν hyν)
    · have h : Finsupp.single i (1 * (n : ℤ)) = n • Finsupp.single i 1 := by
        rw [Finsupp.smul_single, nsmul_one, one_mul]
      rw [h, dividedPowerB]
      refine Submodule.smul_mem _ _ (SetLike.pow_mem_graded n ?_)
      simpa using Uq.E_mem_gradedPart (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice G.cartan) i
    · refine ⟨zero_mem _, ?_⟩
      have h : φ ⟨0, zero_mem _⟩ = 0 := by
        change V.ρ (RestrictedUq.ofRootLattice _ k q (RestrictedUq.ofLusztigForm _ k q 0)) v = 0
        rw [map_zero, map_zero, map_zero, LinearMap.zero_apply]
      rw [h]
      exact ⟨zero_mem _, fun _ => ⟨fun _ => zero_mem _, fun _ => rfl⟩⟩
    · refine ⟨one_mem _, ?_⟩
      have h : φ ⟨1, one_mem _⟩ = v := by
        change V.ρ (RestrictedUq.ofRootLattice _ k q (RestrictedUq.ofLusztigForm _ k q 1)) v = v
        rw [map_one, map_one, map_one, Module.End.one_apply]
      rw [h, map_zero, add_zero]
      exact ⟨hv, fun _ => ⟨fun _ => Submodule.mem_span_singleton_self v, fun h => absurd rfl h⟩⟩
    · obtain ⟨hA, hwA, hzA⟩ := ha
      obtain ⟨hB, hwB, hzB⟩ := hb
      refine ⟨add_mem hA hB, ?_⟩
      have h : φ ⟨a + b, add_mem hA hB⟩ = φ ⟨a, hA⟩ + φ ⟨b, hB⟩ := by
        change V.ρ (RestrictedUq.ofRootLattice _ k q
          (RestrictedUq.ofLusztigForm _ k q (⟨a, hA⟩ + ⟨b, hB⟩))) v = _
        rw [map_add, map_add, map_add, LinearMap.add_apply]
      rw [h]
      exact ⟨add_mem hwA hwB, fun hE => ⟨fun h0 => add_mem ((hzA hE).1 h0) ((hzB hE).1 h0),
        fun h0 => by rw [(hzA hE).2 h0, (hzB hE).2 h0, add_zero]⟩⟩
    · obtain ⟨hA, hw, hz⟩ := ha
      refine ⟨Subalgebra.smul_mem _ hA c, ?_⟩
      have h : φ ⟨(c : RatFunc ℚ) • a, Subalgebra.smul_mem _ hA c⟩ =
          RestrictedUq.specializationHom k q c • φ ⟨a, hA⟩ := by
        change V.ρ (RestrictedUq.ofRootLattice _ k q
          (RestrictedUq.ofLusztigForm _ k q (c • ⟨a, hA⟩))) v = _
        rw [RestrictedUq.ofLusztigForm_smul, map_smul, map_smul, LinearMap.smul_apply]
      rw [h]
      exact ⟨Submodule.smul_mem _ _ hw, fun hE =>
        ⟨fun h0 => Submodule.smul_mem _ _ ((hz hE).1 h0),
          fun h0 => by rw [(hz hE).2 h0, smul_zero]⟩⟩
    · obtain ⟨hM, hw, hz⟩ := hm
      have hg : dividedPowerB (genericParameter ℚ ^ G.cartan.d i) (Uq.E _ _ _ i) n ∈
          Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan) :=
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))
      refine ⟨mul_mem hg hM, ?_⟩
      have h : φ ⟨_, mul_mem hg hM⟩ = V.ρ (RestrictedUq.E G.latticeDatum k q i n) (φ ⟨m, hM⟩) := by
        change V.ρ (RestrictedUq.ofRootLattice _ k q
          (RestrictedUq.ofLusztigForm _ k q (⟨_, hg⟩ * ⟨m, hM⟩))) v = _
        rw [map_mul, map_mul, map_mul, Module.End.mul_apply,
          ← RestrictedUq.ofRootLattice_E G.latticeDatum k q i n]
        rfl
      rw [h, one_mul, map_add, Finsupp.linearCombination_single, natCast_zsmul]
      refine ⟨?_, fun hE => ?_⟩
      · have := V.E_mem i n _ _ hw
        rwa [show x + (n • G.root i + Finsupp.linearCombination ℤ G.root γ) =
          x + Finsupp.linearCombination ℤ G.root γ + n • G.root i by abel]
      by_cases hγ : γ = 0
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hz hE).1 hγ)
        rw [← hc, map_smul, hγ, add_zero]
        by_cases hn : n = 0
        · subst hn
          rw [RestrictedUq.E_zero, map_one, Module.End.one_apply]
          exact ⟨fun _ => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v),
            fun h => absurd (by simp) h⟩
        · rw [hE i n hn, smul_zero]
          exact ⟨fun _ => zero_mem _, fun _ => rfl⟩
      · rw [(hz hE).2 hγ, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => rfl⟩
  obtain ⟨_, hw, hz⟩ := key
  exact ⟨hw, fun hE => (hz hE).2⟩

/-- An element of the integral form of the negative part of degree `-ν` of the root lattice
lowers the degree by `ν`. -/
theorem ofRootLattice_neg_apply (V : LusztigRep G k q) {x : Λ} {v : V.V} (hv : v ∈ V.weight x)
    {ν : I →₀ ℤ} (a : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan))
    (ha : a.1 ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice G.cartan))
    (haν : a.1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) G.cartan (Uq.F _ _ _) ν) :
    V.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q (RestrictedUq.ofLusztigForm _ k q a)) v ∈
      V.weight (x - Finsupp.linearCombination ℤ G.root ν) := by
  classical
  let φ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan) → V.V := fun z =>
    V.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q (RestrictedUq.ofLusztigForm _ k q z)) v
  have key : ∃ h : a.1 ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan),
      φ ⟨a.1, h⟩ ∈ V.weight (x + Finsupp.linearCombination ℤ G.root (-ν)) := by
    refine Uq.induction_of_mem_adjoin_gradedPart
      (fun i n => dividedPowerB (genericParameter ℚ ^ G.cartan.d i) (Uq.F _ _ _ i) n) (-1)
      (fun i n => ?_) (fun γ z => ∃ h, φ ⟨z, h⟩ ∈ V.weight
        (x + Finsupp.linearCombination ℤ G.root γ))
      (fun γ => ⟨zero_mem _, ?_⟩) ⟨one_mem _, ?_⟩ (fun γ a b ha hb => ?_) (fun γ c a ha => ?_)
      (fun γ i n m hm => ?_) ha (Uq.monomialSpan_F_le_gradedPart ν haν)
    · have h : Finsupp.single i (-1 * (n : ℤ)) = n • -Finsupp.single i 1 := by
        rw [← Finsupp.single_neg, Finsupp.smul_single, nsmul_eq_mul, mul_comm]
      rw [h, dividedPowerB]
      refine Submodule.smul_mem _ _ (SetLike.pow_mem_graded n ?_)
      simpa using Uq.F_mem_gradedPart (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice G.cartan) i
    · change V.ρ (RestrictedUq.ofRootLattice _ k q (RestrictedUq.ofLusztigForm _ k q 0)) v ∈ _
      rw [map_zero, map_zero, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    · change V.ρ (RestrictedUq.ofRootLattice _ k q (RestrictedUq.ofLusztigForm _ k q 1)) v ∈ _
      rw [map_one, map_one, map_one, Module.End.one_apply, map_zero, add_zero]
      exact hv
    · obtain ⟨hA, hwA⟩ := ha
      obtain ⟨hB, hwB⟩ := hb
      refine ⟨add_mem hA hB, ?_⟩
      change V.ρ (RestrictedUq.ofRootLattice _ k q
        (RestrictedUq.ofLusztigForm _ k q (⟨a, hA⟩ + ⟨b, hB⟩))) v ∈ _
      rw [map_add, map_add, map_add, LinearMap.add_apply]
      exact add_mem hwA hwB
    · obtain ⟨hA, hw⟩ := ha
      refine ⟨Subalgebra.smul_mem _ hA c, ?_⟩
      change V.ρ (RestrictedUq.ofRootLattice _ k q
        (RestrictedUq.ofLusztigForm _ k q (c • ⟨a, hA⟩))) v ∈ _
      rw [RestrictedUq.ofLusztigForm_smul, map_smul, map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ hw
    · obtain ⟨hM, hw⟩ := hm
      have hg : dividedPowerB (genericParameter ℚ ^ G.cartan.d i) (Uq.F _ _ _ i) n ∈
          Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice G.cartan) :=
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))
      refine ⟨mul_mem hg hM, ?_⟩
      have h : φ ⟨_, mul_mem hg hM⟩ = V.ρ (RestrictedUq.F G.latticeDatum k q i n) (φ ⟨m, hM⟩) := by
        change V.ρ (RestrictedUq.ofRootLattice _ k q
          (RestrictedUq.ofLusztigForm _ k q (⟨_, hg⟩ * ⟨m, hM⟩))) v = _
        rw [map_mul, map_mul, map_mul, Module.End.mul_apply,
          ← RestrictedUq.ofRootLattice_F G.latticeDatum k q i n]
        rfl
      rw [h, map_add, Finsupp.linearCombination_single, neg_one_mul, neg_smul, natCast_zsmul]
      have := V.F_mem i n _ _ hw
      rwa [show x + (-(n • G.root i) + Finsupp.linearCombination ℤ G.root γ) =
        x + Finsupp.linearCombination ℤ G.root γ - n • G.root i by abel]
  obtain ⟨_, hw⟩ := key
  rw [map_neg, ← sub_eq_add_neg] at hw
  exact hw

end LusztigRep

/-- The simple roots of a reductive group are linearly independent. -/
theorem ReductiveDatum.linearCombination_root_injective (G : ReductiveDatum I Λ) :
    Function.Injective (Finsupp.linearCombination ℤ G.root) := by
  intro ν ν' h
  refine DFunLike.coe_injective (G.isFiniteType.toWeight_injective (funext fun i => ?_))
  have hi : ∀ μ : I →₀ ℤ, G.cartan.toWeight μ i =
      G.coroot i (Finsupp.linearCombination ℤ G.root μ) := by
    intro μ
    rw [CartanDatum.toWeight_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype μ (fun j a => a • G.root j) (fun j => zero_smul ℤ (G.root j)), map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, G.coroot_root, smul_eq_mul]
  rw [hi, hi, h]

namespace LusztigRep

variable (X Y : LusztigRep G k q)

/-- `flipAction` sends `a ⊗ b` to the map `v ⊗ w ↦ (b v) ⊗ (a w)`. -/
theorem flipAction_tmul (a b : RestrictedUq (RootDatum.rootLattice G.cartan) k q) :
    flipAction X Y (a ⊗ₜ[k] b) =
      TensorProduct.map (X.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q b))
        (Y.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q a)) :=
  rfl

variable {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice G.cartan) k q}
  (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ)

include hΘ

/-- `Θ_ν` sends `v ⊗ w`, of degrees `x`, `y`, into the degree `x + y`, kills it if `X` has no
degree `x + ν`, and, for `ν ≠ 0`, if `v` is a highest weight vector. -/
theorem flipAction_apply_tmul (ν : I →₀ ℤ) {x y : Λ} {v : X.V} {w : Y.V}
    (hv : v ∈ X.weight x) (hw : w ∈ Y.weight y) :
    flipAction X Y (Θ ν) (v ⊗ₜ[k] w) ∈ (LusztigRep.tensorObj X Y).weight (x + y) ∧
      (X.weight (x + Finsupp.linearCombination ℤ G.root ν) = ⊥ →
        flipAction X Y (Θ ν) (v ⊗ₜ[k] w) = 0) ∧
      ((∀ i n, n ≠ 0 → X.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) → ν ≠ 0 →
        flipAction X Y (Θ ν) (v ⊗ₜ[k] w) = 0) := by
  obtain ⟨Θ₀, -, hν⟩ := hΘ.exists_isSpecialization G.isFiniteType
  obtain ⟨n, a, b, hab, -, h2⟩ := hν ν
  have h3 : flipAction X Y (Θ ν) (v ⊗ₜ[k] w) = ∑ s,
      X.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q
          (RestrictedUq.ofLusztigForm _ k q (b s))) v ⊗ₜ[k]
        Y.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q
          (RestrictedUq.ofLusztigForm _ k q (a s))) w := by
    have h2' : Θ ν = ∑ s, RestrictedUq.ofLusztigForm _ k q (a s) ⊗ₜ[k]
        RestrictedUq.ofLusztigForm _ k q (b s) := h2
    rw [h2', map_sum, LinearMap.sum_apply]
    rfl
  have hb := fun s => X.ofRootLattice_pos_apply hv (b s) (hab s).2.2.1 (hab s).2.2.2
  have ha := fun s => Y.ofRootLattice_neg_apply hw (a s) (hab s).1 (hab s).2.1
  refine ⟨?_, fun hz => ?_, fun hE hne => ?_⟩
  · rw [h3]
    refine Submodule.sum_mem _ fun s _ => ?_
    have h := Submodule.tmul_mem_tensorGrading (P := X.weight) (Q := Y.weight)
      (hb s).1 (ha s)
    rwa [show x + Finsupp.linearCombination ℤ G.root ν +
      (y - Finsupp.linearCombination ℤ G.root ν) = x + y by abel] at h
  · rw [h3]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h := (hb s).1
    rw [hz, Submodule.mem_bot] at h
    rw [h, TensorProduct.zero_tmul]
  · rw [h3]
    exact Finset.sum_eq_zero fun s _ => by rw [(hb s).2 hE hne, TensorProduct.zero_tmul]

/-- **The quasi-R-matrix fixes `v ⊗ w` for a highest weight vector `v`.** -/
theorem finsum_flipAction_tmul_of_forall_E_eq_zero {x y : Λ} {v : X.V} {w : Y.V}
    (hv : v ∈ X.weight x) (hw : w ∈ Y.weight y)
    (hE : ∀ i n, n ≠ 0 → X.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) :
    ∑ᶠ ν, flipAction X Y (Θ ν) (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := by
  rw [finsum_eq_single _ 0 fun ν hν =>
      (flipAction_apply_tmul X Y hΘ ν hv hw).2.2 hE hν,
    hΘ.zero, map_one, Module.End.one_apply]

end LusztigRep

namespace FreeLusztigRep

open LusztigRep (flipAction)

variable (X Y : FreeLusztigRep G k q)

variable {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice G.cartan) k q}
  (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ)

include hΘ

/-- **Only finitely many components of the quasi-R-matrix act on `X ⊗ Y`.** -/
theorem finite_setOf_flipAction_ne_zero :
    {ν | flipAction X.obj Y.obj (Θ ν) ≠ 0}.Finite := by
  classical
  have : Module.Finite k X.obj.V := X.property.1
  obtain ⟨S, hS⟩ := X.obj.exists_finset_weight
  have hbot : ∀ z ∉ S, X.obj.weight z = ⊥ := by
    intro z hz
    refine eq_bot_iff.mpr fun v hv => ?_
    have h := LinearMap.congr_fun (X.obj.sum_proj hS) v
    rw [LinearMap.sum_apply, LinearMap.id_apply,
      Finset.sum_eq_zero fun x hx =>
        X.obj.proj_of_mem_of_ne hv fun e => hz (by rw [e]; exact hx)] at h
    rw [Submodule.mem_bot]
    exact h.symm
  refine ((((S ×ˢ S).image fun p => p.2 - p.1).finite_toSet).preimage
    G.linearCombination_root_injective.injOn).subset fun ν hν => ?_
  by_contra hcon
  refine hν (TensorProduct.ext (X.obj.linearMap_ext fun x v hv =>
    Y.obj.linearMap_ext fun y w hw => ?_))
  change flipAction X.obj Y.obj (Θ ν) (v ⊗ₜ[k] w) = 0
  by_cases hx : x ∈ S
  · refine (LusztigRep.flipAction_apply_tmul X.obj Y.obj hΘ ν hv hw).2.1 (hbot _ fun h => hcon ?_)
    simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product]
    exact ⟨(x, _), ⟨hx, h⟩, by simp⟩
  · have h := hv
    rw [hbot x hx, Submodule.mem_bot] at h
    rw [h, TensorProduct.zero_tmul, map_zero]

/-- The family of the components acting on `X ⊗ Y` has finite support. -/
theorem hasFiniteSupport_flipAction :
    (fun ν => flipAction X.obj Y.obj (Θ ν)).HasFiniteSupport :=
  finite_setOf_flipAction_ne_zero X Y hΘ

/-- The sum of the components, applied to a vector. -/
theorem finsum_flipAction_apply (t : X.obj.V ⊗[k] Y.obj.V) :
    (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) t =
      ∑ᶠ ν, flipAction X.obj Y.obj (Θ ν) t :=
  map_finsum (LinearMap.applyₗ (R := k) t) (hasFiniteSupport_flipAction X Y hΘ)

/-- The sum of the components sends `v ⊗ w` into its degree. -/
theorem finsum_flipAction_apply_mem {x y : Λ} {v : X.obj.V} {w : Y.obj.V}
    (hv : v ∈ X.obj.weight x) (hw : w ∈ Y.obj.weight y) :
    (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) (v ⊗ₜ[k] w) ∈
      (LusztigRep.tensorObj X.obj Y.obj).weight (x + y) := by
  rw [finsum_flipAction_apply X Y hΘ]
  exact finsum_induction _ (zero_mem _) (fun _ _ => add_mem)
    fun ν => (LusztigRep.flipAction_apply_tmul X.obj Y.obj hΘ ν hv hw).1

/-- `Δ(E_i) Θ = Θ Δ̄(E_i)` on `X ⊗ Y`, with `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem finsum_flipAction_mul_E (i : I) :
    (TensorProduct.map LinearMap.id (Y.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1)) +
        TensorProduct.map (X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1))
          (Y.obj.ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i)))) *
      (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) =
    (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) *
      (TensorProduct.map LinearMap.id (Y.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1)) +
        TensorProduct.map (X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1))
          (Y.obj.ρ (RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i)))) := by
  classical
  set α := (RootDatum.rootLattice G.cartan).root i
  have hfin := hasFiniteSupport_flipAction X Y hΘ
  have hfin' : (fun ν => flipAction X.obj Y.obj (Θ (ν - α))).HasFiniteSupport :=
    hfin.preimage (fun a _ b _ h => sub_left_injective h)
  have hshift : ∑ᶠ ν, flipAction X.obj Y.obj (Θ (ν - α)) = ∑ᶠ ν, flipAction X.obj Y.obj (Θ ν) :=
    finsum_comp_equiv (Equiv.subRight α) (f := fun ν => flipAction X.obj Y.obj (Θ ν))
  have h1 : flipAction X.obj Y.obj (RestrictedUq.E _ k q i 1 ⊗ₜ[k] 1) =
      TensorProduct.map LinearMap.id (Y.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1)) := by
    rw [LusztigRep.flipAction_tmul, map_one, map_one, RestrictedUq.ofRootLattice_E]
    rfl
  have h2 : ∀ μ, flipAction X.obj Y.obj (RestrictedUq.K _ k q μ ⊗ₜ[k] RestrictedUq.E _ k q i 1) =
      TensorProduct.map (X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1))
        (Y.obj.ρ (RestrictedUq.K G.latticeDatum k q (Uq.rootSum G.latticeDatum μ))) := by
    intro μ
    rw [LusztigRep.flipAction_tmul, RestrictedUq.ofRootLattice_E, RestrictedUq.ofRootLattice_K]
  have hν : ∀ ν, flipAction X.obj Y.obj (RestrictedUq.E _ k q i 1 ⊗ₜ[k] 1) *
        flipAction X.obj Y.obj (Θ ν) +
      flipAction X.obj Y.obj (RestrictedUq.K _ k q α ⊗ₜ[k] RestrictedUq.E _ k q i 1) *
        flipAction X.obj Y.obj (Θ (ν - α)) =
      flipAction X.obj Y.obj (Θ ν) * flipAction X.obj Y.obj (RestrictedUq.E _ k q i 1 ⊗ₜ[k] 1) +
      flipAction X.obj Y.obj (Θ (ν - α)) *
        flipAction X.obj Y.obj (RestrictedUq.K _ k q (-α) ⊗ₜ[k] RestrictedUq.E _ k q i 1) :=
      fun ν => by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add,
      hΘ.comul_E_mul ν i]
  have hsum := finsum_congr hν
  rw [finsum_add_distrib (hfin.subset fun ν hν h0 => hν (by simp_all))
      (hfin'.subset fun ν hν h0 => hν (by simp_all)),
    finsum_add_distrib (hfin.subset fun ν hν h0 => hν (by simp_all))
      (hfin'.subset fun ν hν h0 => hν (by simp_all)),
    ← mul_finsum' _ _ hfin, ← mul_finsum' _ _ hfin', ← finsum_mul' _ _ hfin,
    ← finsum_mul' _ _ hfin', hshift, h1, h2, h2, map_neg, Uq.rootSum_root] at hsum
  rw [add_mul, mul_add]
  exact hsum

/-- `Δ(F_i) Θ = Θ Δ̄(F_i)` on `X ⊗ Y`, with `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem finsum_flipAction_mul_F (i : I) :
    (TensorProduct.map (X.obj.ρ (RestrictedUq.F G.latticeDatum k q i 1)) LinearMap.id +
        TensorProduct.map (X.obj.ρ (RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i)))
          (Y.obj.ρ (RestrictedUq.F G.latticeDatum k q i 1))) *
      (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) =
    (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) *
      (TensorProduct.map (X.obj.ρ (RestrictedUq.F G.latticeDatum k q i 1)) LinearMap.id +
        TensorProduct.map (X.obj.ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i)))
          (Y.obj.ρ (RestrictedUq.F G.latticeDatum k q i 1))) := by
  classical
  set α := (RootDatum.rootLattice G.cartan).root i
  have hfin := hasFiniteSupport_flipAction X Y hΘ
  have hfin' : (fun ν => flipAction X.obj Y.obj (Θ (ν - α))).HasFiniteSupport :=
    hfin.preimage (fun a _ b _ h => sub_left_injective h)
  have hshift : ∑ᶠ ν, flipAction X.obj Y.obj (Θ (ν - α)) = ∑ᶠ ν, flipAction X.obj Y.obj (Θ ν) :=
    finsum_comp_equiv (Equiv.subRight α) (f := fun ν => flipAction X.obj Y.obj (Θ ν))
  have h1 : flipAction X.obj Y.obj (1 ⊗ₜ[k] RestrictedUq.F _ k q i 1) =
      TensorProduct.map (X.obj.ρ (RestrictedUq.F G.latticeDatum k q i 1)) LinearMap.id := by
    rw [LusztigRep.flipAction_tmul, map_one, map_one, RestrictedUq.ofRootLattice_F]
    rfl
  have h2 : ∀ μ, flipAction X.obj Y.obj (RestrictedUq.F _ k q i 1 ⊗ₜ[k] RestrictedUq.K _ k q μ) =
      TensorProduct.map (X.obj.ρ (RestrictedUq.K G.latticeDatum k q (Uq.rootSum G.latticeDatum μ)))
        (Y.obj.ρ (RestrictedUq.F G.latticeDatum k q i 1)) := by
    intro μ
    rw [LusztigRep.flipAction_tmul, RestrictedUq.ofRootLattice_F, RestrictedUq.ofRootLattice_K]
  have hν : ∀ ν, flipAction X.obj Y.obj (1 ⊗ₜ[k] RestrictedUq.F _ k q i 1) *
        flipAction X.obj Y.obj (Θ ν) +
      flipAction X.obj Y.obj (RestrictedUq.F _ k q i 1 ⊗ₜ[k] RestrictedUq.K _ k q (-α)) *
        flipAction X.obj Y.obj (Θ (ν - α)) =
      flipAction X.obj Y.obj (Θ ν) * flipAction X.obj Y.obj (1 ⊗ₜ[k] RestrictedUq.F _ k q i 1) +
      flipAction X.obj Y.obj (Θ (ν - α)) *
        flipAction X.obj Y.obj (RestrictedUq.F _ k q i 1 ⊗ₜ[k] RestrictedUq.K _ k q α) :=
      fun ν => by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add,
      hΘ.comul_F_mul ν i]
  have hsum := finsum_congr hν
  rw [finsum_add_distrib (hfin.subset fun ν hν h0 => hν (by simp_all))
      (hfin'.subset fun ν hν h0 => hν (by simp_all)),
    finsum_add_distrib (hfin.subset fun ν hν h0 => hν (by simp_all))
      (hfin'.subset fun ν hν h0 => hν (by simp_all)),
    ← mul_finsum' _ _ hfin, ← mul_finsum' _ _ hfin', ← finsum_mul' _ _ hfin,
    ← finsum_mul' _ _ hfin', hshift, h1, h2, h2, map_neg, Uq.rootSum_root] at hsum
  rw [add_mul, mul_add]
  exact hsum

end FreeLusztigRep

end QuantumGroup

end
