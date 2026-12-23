import Canon.NT.Witnesses.NumberTheory.ModularForms.EichlerShimura.Basic
import Canon.NumberTheory.Automorphic.ArithmeticFuchsian.Quaternion
import Canon.NumberTheory.NumberField.Order.Singularity
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Integral

open scoped Quaternion MatrixGroups UpperHalfPlane NNReal ENNReal
open MeasureTheory

noncomputable section

namespace QuaternionAlgebra

/-- Characterisation: `Nm(w + xi + yj + zk) = w² - a x² - b y² + a b z²`.
Catalogue: nt-con-quaternion-algebra-4. -/
theorem reducedNorm_mk {R : Type*} [CommRing R] (a b w x y z : R) :
    reducedNorm (⟨w, x, y, z⟩ : ℍ[R,a,b]) = w ^ 2 - a * x ^ 2 - b * y ^ 2 + a * b * z ^ 2 := by
  simp [reducedNorm]; ring

/-- Sign check: `Nm(i) = -a` (as `i² = a` and `ī = -i`).
Catalogue: nt-con-quaternion-algebra-4. -/
theorem reducedNorm_i {R : Type*} [CommRing R] (a b : R) :
    reducedNorm (⟨0, 1, 0, 0⟩ : ℍ[R,a,b]) = -a := by
  rw [reducedNorm_mk]; ring

/-- Agreement: on Hamilton's quaternions `ℍ[ℝ] = ℍ[ℝ,-1,-1]` the reduced norm is Mathlib's
`Quaternion.normSq`, `w² + x² + y² + z²`.
Catalogue: nt-con-quaternion-algebra-4. -/
theorem reducedNorm_eq_normSq (q : ℍ[ℝ]) :
    reducedNorm (q : ℍ[ℝ,-1,-1]) = Quaternion.normSq q := by
  calc reducedNorm (q : ℍ[ℝ,-1,-1])
      = reducedNorm (⟨q.re, q.imI, q.imJ, q.imK⟩ : ℍ[ℝ,-1,-1]) := rfl
    _ = _ := by rw [reducedNorm_mk, Quaternion.normSq_def']; ring

/-- The ring map `ℍ[ℤ,-1,-1] → ℍ[ℚ,-1,-1]`; its image is the Lipschitz order. -/
def lipschitz : ℍ[ℤ,-1,-1] →+* ℍ[ℚ,-1,-1] where
  toFun x := ⟨x.re, x.imI, x.imJ, x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- Instance: the Lipschitz order `ℤ⟨1, i, j, k⟩` is an order of `ℍ[ℚ,-1,-1]`.
Catalogue: nt-def-order-in-a-quaternion-algebra. -/
theorem isOrder_lipschitz : IsOrder lipschitz.range := by
  unfold IsOrder
  refine ⟨?_, ?_⟩
  · let g : ℍ[ℤ,-1,-1] →ₗ[ℤ] ℍ[ℚ,-1,-1] := lipschitz.toAddMonoidHom.toIntLinearMap
    have hg : Submodule.span ℤ (lipschitz.range : Set ℍ[ℚ,-1,-1]) = Submodule.map g ⊤ := by
      rw [Submodule.map_top, ← Submodule.span_eq (LinearMap.range g)]
      congr 1
    rw [hg]
    exact (Module.finite_def.mp inferInstance).map g
  · rw [Submodule.span_span_of_tower, Submodule.eq_top_iff']
    intro x
    have hmem : ∀ y, lipschitz y ∈ Submodule.span ℚ (lipschitz.range : Set ℍ[ℚ,-1,-1]) :=
      fun y => Submodule.subset_span (RingHom.mem_range.mpr ⟨y, rfl⟩)
    have hx : x = x.re • lipschitz 1 + x.imI • lipschitz ⟨0, 1, 0, 0⟩ +
        x.imJ • lipschitz ⟨0, 0, 1, 0⟩ + x.imK • lipschitz ⟨0, 0, 0, 1⟩ := by
      ext <;> simp [lipschitz]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _)))
      (Submodule.smul_mem _ _ (hmem _))) (Submodule.smul_mem _ _ (hmem _))

/-- Non-instance: `ℤ = ⊥` is not an order (finitely generated, but its `ℚ`-span is `ℚ·1`).
Catalogue: nt-def-order-in-a-quaternion-algebra. -/
theorem not_isOrder_bot (a b : ℚ) : ¬ IsOrder (⊥ : Subring ℍ[ℚ,a,b]) := by
  intro h
  obtain ⟨-, hspan⟩ := h
  rw [Submodule.span_span_of_tower] at hspan
  have hle : Submodule.span ℚ ((⊥ : Subring ℍ[ℚ,a,b]) : Set ℍ[ℚ,a,b]) ≤
      LinearMap.ker (imIₗ (R := ℚ) (c₁ := a) (c₂ := 0) (c₃ := b)) := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hx
    simp
  rw [hspan] at hle
  have h1 := hle (Submodule.mem_top (x := (⟨0, 1, 0, 0⟩ : ℍ[ℚ,a,b])))
  simp at h1

/-- Agreement: `IsOrder` is Canon's `Subring.IsOrder` (`Canon.Algebra.Central.Simple`) on
`ℍ[ℚ,a,b]`: the `ℤ`-span of `O` is a lattice iff `O` is finitely generated of `ℤ`-rank `dim_ℚ B`.
Catalogue: nt-def-order-in-a-quaternion-algebra. -/
theorem isOrder_iff_subring_isOrder {a b : ℚ} (O : Subring ℍ[ℚ,a,b]) :
    IsOrder O ↔ O.IsOrder := by
  have hmem : ∀ x, x ∈ Submodule.span ℤ (O : Set ℍ[ℚ,a,b]) ↔ x ∈ O := fun x =>
    ⟨fun hx => (Submodule.span_le (p := O.toAddSubgroup.toIntSubmodule)).mpr (fun _ h => h) hx,
      fun hx => Submodule.subset_span hx⟩
  let e : Submodule.span ℤ (O : Set ℍ[ℚ,a,b]) ≃ₗ[ℤ] O :=
    AddEquiv.toIntLinearEquiv
      { toFun := fun x => ⟨x, (hmem x).mp x.2⟩
        invFun := fun x => ⟨x, (hmem x).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
  constructor
  · intro h
    have : (Submodule.span ℤ (O : Set ℍ[ℚ,a,b])).IsLattice ℚ := h
    have : Module.Finite ℤ O := Module.Finite.equiv e
    refine ⟨this, ?_⟩
    rw [← e.finrank_eq]
    apply Module.finrank_eq_of_rank_eq
    rw [Submodule.IsLattice.rank' ℚ, Module.finrank_eq_rank]
  · rintro ⟨hfin, hrank⟩
    have : Module.Finite ℤ (Submodule.span ℤ (O : Set ℍ[ℚ,a,b])) := Module.Finite.equiv e.symm
    refine Submodule.IsLattice.of_rank_le ℚ (Module.Finite.iff_fg.mp this) ?_
    rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, e.finrank_eq, hrank]

/-- `i ∈ ℍ[ℚ,-1,b]` is a unit (`i² = -1`), with inverse `-i`. -/
def iNeg (b : ℚ) : ℍ[ℚ,-1,b]ˣ :=
  ⟨⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, by ext <;> simp, by ext <;> simp⟩

/-- `i ∈ ℍ[ℚ,1,b]` is a unit (`i² = 1`), its own inverse. -/
def iPos (b : ℚ) : ℍ[ℚ,1,b]ˣ :=
  ⟨⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, by ext <;> simp, by ext <;> simp⟩

/-- Instance: for `a = -1`, `Nm(i) = 1`, so `i ∈ Γ(O)` for `O = B`.
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
theorem iNeg_mem_normOneGroup_top (b : ℚ) : iNeg b ∈ normOneGroup (⊤ : Subring ℍ[ℚ,-1,b]) := by
  show _ ∧ _ ∧ _
  refine ⟨Subring.mem_top _, Subring.mem_top _, ?_⟩
  rw [show ((iNeg b : ℍ[ℚ,-1,b]ˣ) : ℍ[ℚ,-1,b]) = ⟨0, 1, 0, 0⟩ from rfl, reducedNorm_mk]
  norm_num

/-- Non-instance: the norm-one unit `i` (`a = -1`) is not in `Γ(ℤ)`: `Γ` sees the order.
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
theorem iNeg_not_mem_normOneGroup_bot (b : ℚ) :
    iNeg b ∉ normOneGroup (⊥ : Subring ℍ[ℚ,-1,b]) := by
  rintro ⟨h, -, -⟩
  obtain ⟨n, hn⟩ := Subring.mem_bot.mp h
  have := congrArg QuaternionAlgebra.imI hn
  simp [iNeg] at this

/-- Non-instance: for `a = 1` the unit `i` (`i² = 1`) has `Nm(i) = -1`, so `i ∉ Γ(B)`.
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
theorem iPos_not_mem_normOneGroup_top (b : ℚ) :
    iPos b ∉ normOneGroup (⊤ : Subring ℍ[ℚ,1,b]) := by
  rintro ⟨-, -, h⟩
  rw [show ((iPos b : ℍ[ℚ,1,b]ˣ) : ℍ[ℚ,1,b]) = ⟨0, 1, 0, 0⟩ from rfl, reducedNorm_mk] at h
  norm_num at h

section Congruence

variable {R : Type*} [CommRing R] {a b : R}

/-- Characterisation (Milne's form): `Γ_O(N) = {u ∈ Γ_{a,b} | u - 1 ∈ N O}`; the condition on
`u⁻¹` in the carrier is implied.
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
theorem mem_principalCongruenceSubgroup_iff (O : Subring ℍ[R,a,b]) (N : ℕ) (u : ℍ[R,a,b]ˣ) :
    u ∈ principalCongruenceSubgroup O N ↔
      u ∈ normOneGroup O ∧ ∃ x ∈ O, (u : ℍ[R,a,b]) - 1 = N * x := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hu, x, hx, h⟩ => ⟨hu, ⟨x, hx, h⟩, -(↑u⁻¹ * x),
    O.neg_mem (O.mul_mem hu.2.1 hx), ?_⟩⟩
  calc ((u⁻¹ : ℍ[R,a,b]ˣ) : ℍ[R,a,b]) - 1 = -(↑u⁻¹ * ((u : ℍ[R,a,b]) - 1)) := by
        rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    _ = N * -(↑u⁻¹ * x) := by
        rw [h, ← mul_assoc, ← (Nat.cast_commute N _).eq, mul_assoc, mul_neg]

/-- Degenerate: `Γ_O(1) = Γ_{a,b}` (every `u ∈ O` has `u - 1 ∈ 1 · O`).
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
theorem principalCongruenceSubgroup_one (O : Subring ℍ[R,a,b]) :
    principalCongruenceSubgroup O 1 = normOneGroup O := by
  ext u
  rw [mem_principalCongruenceSubgroup_iff]
  exact ⟨And.left, fun h => ⟨h, _, O.sub_mem h.1 O.one_mem, by rw [Nat.cast_one, one_mul]⟩⟩

/-- Instance: every `Γ_{a,b}` is a congruence subgroup of itself (`N = 1`).
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
theorem isCongruenceSubgroup_normOneGroup (O : Subring ℍ[R,a,b]) :
    IsCongruenceSubgroup O (normOneGroup O) :=
  ⟨le_rfl, 1, one_ne_zero, (principalCongruenceSubgroup_one O).le⟩

/-- Instance: `Γ_O(N)` is a congruence subgroup for `N ≠ 0`.
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
theorem isCongruenceSubgroup_principalCongruenceSubgroup (O : Subring ℍ[R,a,b]) {N : ℕ}
    (hN : N ≠ 0) : IsCongruenceSubgroup O (principalCongruenceSubgroup O N) :=
  ⟨fun _ h => h.1, N, hN, le_rfl⟩

end Congruence

/-- `Nm(-1) = 1` and `-1 ∈ O`, so `-1 ∈ Γ(O)`, for the Lipschitz order. -/
theorem neg_one_mem_normOneGroup_lipschitz : -1 ∈ normOneGroup lipschitz.range := by
  refine ⟨neg_mem lipschitz.range.one_mem, ?_, ?_⟩
  · rw [inv_neg, inv_one, Units.val_neg, Units.val_one]
    exact neg_mem lipschitz.range.one_mem
  · rw [Units.val_neg, Units.val_one,
      show (-1 : ℍ[ℚ,-1,-1]) = ⟨-1, 0, 0, 0⟩ by ext <;> simp, reducedNorm_mk]
    norm_num

/-- Instance: `-1 ∈ Γ_O(2)` for the Lipschitz order `O` (`-1 - 1 = 2 · (-1)`).
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
theorem neg_one_mem_principalCongruenceSubgroup_lipschitz_two :
    -1 ∈ principalCongruenceSubgroup lipschitz.range 2 := by
  rw [mem_principalCongruenceSubgroup_iff]
  refine ⟨neg_one_mem_normOneGroup_lipschitz, -1, neg_mem lipschitz.range.one_mem, ?_⟩
  rw [Units.val_neg, Units.val_one]
  norm_num

/-- Non-instance: `-1 ∉ Γ_O(3)` for the Lipschitz order `O` (`-2 ∉ 3 O`): the modulus matters.
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
theorem neg_one_not_mem_principalCongruenceSubgroup_lipschitz_three :
    -1 ∉ principalCongruenceSubgroup lipschitz.range 3 := by
  rw [mem_principalCongruenceSubgroup_iff]
  rintro ⟨-, x, hx, h⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_range.mp hx
  have h1 := congrArg QuaternionAlgebra.re h
  rw [Units.val_neg, Units.val_one] at h1
  simp [lipschitz] at h1
  have h2 : (-2 : ℤ) = 3 * y.re := by exact_mod_cast (by linarith : (-2 : ℚ) = 3 * (y.re : ℚ))
  omega

/-- Non-instance: `B^{×}` is not a congruence subgroup of `Γ(ℤ)` in `ℍ[ℚ,-1,b]`: it is not contained
in `Γ(ℤ)` (it contains `i`).
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
theorem not_isCongruenceSubgroup_top (b : ℚ) :
    ¬ IsCongruenceSubgroup (⊥ : Subring ℍ[ℚ,-1,b]) ⊤ :=
  fun h => iNeg_not_mem_normOneGroup_bot b (h.1 (Subgroup.mem_top _))

/-- Non-instance: the trivial group is not a congruence subgroup of `Γ(B)` in `ℍ[ℚ,-1,b]`: for
`N ≠ 0`, `N` is invertible in `B`, so `Γ_B(N) = Γ(B) ∋ i` (but `Γ_B(0)` is trivial).
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
theorem not_isCongruenceSubgroup_bot (b : ℚ) :
    ¬ IsCongruenceSubgroup (⊤ : Subring ℍ[ℚ,-1,b]) ⊥ := by
  rintro ⟨-, N, hN, hle⟩
  have hmem : iNeg b ∈ principalCongruenceSubgroup (⊤ : Subring ℍ[ℚ,-1,b]) N := by
    rw [mem_principalCongruenceSubgroup_iff]
    refine ⟨iNeg_mem_normOneGroup_top b, (↑((N : ℚ)⁻¹) : ℍ[ℚ,-1,b]) * ((iNeg b : ℍ[ℚ,-1,b]) - 1),
      Subring.mem_top _, ?_⟩
    rw [← mul_assoc, ← QuaternionAlgebra.coe_natCast, ← QuaternionAlgebra.coe_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN), QuaternionAlgebra.coe_one, one_mul]
  have h1 := congrArg (fun u : ℍ[ℚ,-1,b]ˣ => (u : ℍ[ℚ,-1,b]).imI) (Subgroup.mem_bot.mp (hle hmem))
  simp [iNeg] at h1

end QuaternionAlgebra

namespace Submodule

/-- The lattice `ℤ = ℤ·1` in `ℚ`. -/
def zLine : Submodule ℤ ℚ := span ℤ {1}

/-- `ℤ` is a `ℤ`-lattice in `ℚ`. -/
theorem isLattice_zLine : zLine.IsLattice ℚ :=
  ⟨fg_span_singleton 1, by rw [zLine, span_span_of_tower]; exact Ideal.span_singleton_one⟩

/-- Instance: `ℤ ⊆ ℚ` is an `O`-lattice for the order `O = ℤ` of `B = ℚ` acting on `V = ℚ`.
Catalogue: nt-def-o-b-lattice-in-v. -/
theorem isOrderLattice_zLine_bot : IsOrderLattice ℚ (⊥ : Subring ℚ) zLine := by
  refine ⟨isLattice_zLine, ?_⟩
  intro x hx v hv
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hx
  obtain ⟨m, rfl⟩ := mem_span_singleton.mp hv
  exact mem_span_singleton.mpr ⟨n * m, by simp⟩

/-- Non-instance: `ℤ ⊆ ℚ` is a lattice but not stable under `O = ℚ` (`½ · 1 ∉ ℤ`).
Catalogue: nt-def-o-b-lattice-in-v. -/
theorem not_isOrderLattice_zLine_top : ¬ IsOrderLattice ℚ (⊤ : Subring ℚ) zLine := by
  rintro ⟨-, h⟩
  have h2 := h (1 / 2) (Subring.mem_top _) 1 (mem_span_singleton_self 1)
  obtain ⟨m, hm⟩ := mem_span_singleton.mp h2
  have h3 : (m : ℚ) = 1 / 2 := by simpa using hm
  have h4 : ((2 * m : ℤ) : ℚ) = 1 := by push_cast; rw [h3]; norm_num
  have h5 : 2 * m = 1 := by exact_mod_cast h4
  omega

/-- Degenerate: the zero submodule is an `O`-submodule but not a lattice in `ℚ`, for any `O`.
Catalogue: nt-def-o-b-lattice-in-v. -/
theorem not_isOrderLattice_bot (O : Subring ℚ) : ¬ IsOrderLattice ℚ O (⊥ : Submodule ℤ ℚ) := by
  rintro ⟨h, -⟩
  obtain ⟨-, hspan⟩ := h
  have hle : span ℚ ((⊥ : Submodule ℤ ℚ) : Set ℚ) ≤ ⊥ :=
    span_le.mpr fun x hx => by simpa using hx
  rw [hspan] at hle
  have h1 := hle (mem_top (x := (1 : ℚ)))
  simp at h1

section Multiplier

variable {A E : Type*} [CommRing A] [CommRing E] [Algebra A E]

/-- Characterisation (`R_R = R`): the multiplier ring of an order (any subalgebra) is itself.
Catalogue: nt-def-fractional-of-module-lattice-in-a-quadratic-extension. -/
theorem multiplierSubalgebra_toSubmodule (S : Subalgebra A E) :
    multiplierSubalgebra (Subalgebra.toSubmodule S) = S := by
  ext x
  constructor
  · intro hx
    simpa using hx 1 S.one_mem
  · intro hx
    exact fun y hy => S.mul_mem hx hy

/-- Agreement: as a submodule, `R_I` is Mathlib's ideal quotient `I / I`
(`Submodule.mem_div_iff_forall_mul_mem`).
Catalogue: nt-def-fractional-of-module-lattice-in-a-quadratic-extension. -/
theorem toSubmodule_multiplierSubalgebra (I : Submodule A E) :
    Subalgebra.toSubmodule I.multiplierSubalgebra = I / I := by
  ext x
  exact Submodule.mem_div_iff_forall_mul_mem.symm

/-- Agreement: on a fractional ideal `I`, `R_I` is Canon's `FractionalIdeal.multiplierRing I`
(`Canon.NumberTheory.NumberField.Order.Singularity`, Lenstra's multiplier ring).
Catalogue: nt-def-fractional-of-module-lattice-in-a-quadratic-extension. -/
theorem multiplierSubalgebra_coe_fractionalIdeal {R : Type*} [CommRing R] {S : Submonoid R}
    {P : Type*} [CommRing P] [Algebra R P] (I : FractionalIdeal S P) :
    (I : Submodule R P).multiplierSubalgebra = I.multiplierRing := by
  ext x
  exact Submodule.mem_div_iff_forall_mul_mem.symm

/-- Degenerate: the multiplier ring of the zero module is all of `E`.
Catalogue: nt-def-fractional-of-module-lattice-in-a-quadratic-extension. -/
theorem multiplierSubalgebra_bot : (⊥ : Submodule A E).multiplierSubalgebra = ⊤ := by
  ext x
  simp only [Algebra.mem_top, iff_true]
  intro y hy
  rw [mem_bot] at hy ⊢
  rw [hy, mul_zero]

/-- `I = O_E` (`A` integrally closed noetherian with fraction field `F`, `E/F` finite
separable) is a module, i.e. an `A`-lattice in `E`, and `R_{O_E} = O_E`.
Catalogue: nt-def-fractional-of-module-lattice-in-a-quadratic-extension. -/
theorem isLattice_integralClosure (A F E : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] :
    (Subalgebra.toSubmodule (integralClosure A E)).IsLattice F ∧
      multiplierSubalgebra (Subalgebra.toSubmodule (integralClosure A E)) =
        integralClosure A E := by
  refine ⟨⟨?_, ?_⟩, multiplierSubalgebra_toSubmodule _⟩
  · exact Module.Finite.iff_fg.mp (IsIntegralClosure.finite A F E (integralClosure A E))
  · refine eq_top_iff'.2 fun x => ?_
    obtain ⟨y, hy, hint⟩ := ((IsFractionRing.isAlgebraic_iff A F E).2
      (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
    have hy' : algebraMap A F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 hy
    have hx : x = (algebraMap A F y)⁻¹ • (y • x) := by
      rw [← algebraMap_smul F y x, smul_smul, inv_mul_cancel₀ hy', one_smul]
    rw [hx]
    exact smul_mem _ _ (subset_span hint)

/-- Non-instance: `E ≠ 0` is not homothetic to the zero module (the multiplier must be a unit).
Catalogue: nt-def-equivalence-of-fractional-ideals-modules-homothety. -/
theorem not_isHomothetic_top_bot [Nontrivial E] : ¬ (⊤ : Submodule A E).IsHomothetic ⊥ := by
  rintro ⟨α, h⟩
  have h1 : (α : E) ∈ (⊤ : Submodule A E).map (LinearMap.mulLeft A (α : E)) :=
    mem_map.mpr ⟨1, mem_top, by simp⟩
  rw [← h, mem_bot] at h1
  exact α.ne_zero h1

/-- Characterisation: equivalent modules have the same order, `R_{αI} = R_I`.
Catalogue: nt-def-equivalence-of-fractional-ideals-modules-homothety. -/
theorem multiplierSubalgebra_eq_of_isHomothetic {I J : Submodule A E} (h : I.IsHomothetic J) :
    J.multiplierSubalgebra = I.multiplierSubalgebra := by
  obtain ⟨α, rfl⟩ := h
  ext x
  constructor
  · intro hx y hy
    obtain ⟨z, hz, hz'⟩ := mem_map.mp (hx (α * y) (mem_map.mpr ⟨y, hy, rfl⟩))
    have h2 : (α : E) * z = α * (x * y) := by
      rw [LinearMap.mulLeft_apply] at hz'
      rw [hz']
      ring
    have h3 : z = x * y := by simpa using congrArg ((↑α⁻¹ : E) * ·) h2
    exact h3 ▸ hz
  · intro hx z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    refine mem_map.mpr ⟨x * y, hx y hy, ?_⟩
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply]
    ring

end Multiplier

end Submodule

namespace Matrix.SpecialLinearGroup

/-- The rotation `(cos θ, -sin θ; sin θ, cos θ) ∈ SL(2, ℝ)`. -/
def rot (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq θ]⟩

/-- Agreement: `specialOrthogonalGroup n` consists of the `g ∈ SL(n, ℝ)` whose matrix lies in
Mathlib's `Matrix.specialOrthogonalGroup n ℝ` (orthogonal of determinant `1`).
Catalogue: nt-def-special-orthogonal-group-so-2. -/
theorem mem_specialOrthogonalGroup_iff {n : Type*} [Fintype n] [DecidableEq n]
    (g : SpecialLinearGroup n ℝ) :
    g ∈ specialOrthogonalGroup n ↔ (g : Matrix n n ℝ) ∈ Matrix.specialOrthogonalGroup n ℝ :=
  ⟨fun h => Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨h, g.2⟩,
    fun h => (Matrix.mem_specialOrthogonalGroup_iff.mp h).1⟩

/-- Characterisation (Milne's description): every rotation matrix lies in `SO(2)`.
Catalogue: nt-def-special-orthogonal-group-so-2. -/
theorem rot_mem_specialOrthogonalGroup (θ : ℝ) : rot θ ∈ specialOrthogonalGroup (Fin 2) := by
  show ((rot θ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Non-instance: `T = (1, 1; 0, 1) ∈ SL(2, ℝ)` is not in `SO(2)` (`T Tᵀ ≠ 1`).
Catalogue: nt-def-special-orthogonal-group-so-2. -/
theorem T_not_mem_specialOrthogonalGroup :
    (⟨!![1, 1; 0, 1], by simp⟩ : SL(2, ℝ)) ∉ specialOrthogonalGroup (Fin 2) := by
  intro h
  change (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ at h
  rw [Matrix.mem_orthogonalGroup_iff] at h
  have := congrFun (congrFun h 0) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at this

end Matrix.SpecialLinearGroup

namespace Subgroup

/-- `ℍ` has infinite hyperbolic volume (it contains the strip `0 < Im z ≤ 1`, of infinite
Lebesgue measure, on which `1 / y² ≥ 1`). -/
theorem volume_univ_upperHalfPlane : volume (Set.univ : Set ℍ) = ⊤ := by
  set T : Set ℂ := Complex.im ⁻¹' Set.Ioc 0 1 with hT
  have hTm : MeasurableSet T := Complex.measurable_im measurableSet_Ioc
  have hvol : volume T = ⊤ := by
    have hpre : T = Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ Set.Ioc 0 1) := by
      ext z
      simp [hT, Complex.measurableEquivRealProd_apply]
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod measurableSet_Ioc).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_univ, Real.volume_Ioc]
    simp
  refine top_unique ?_
  rw [UpperHalfPlane.volume_eq_lintegral, Set.image_univ]
  calc (⊤ : ℝ≥0∞) = ∫⁻ _ in T, 1 := by rw [setLIntegral_one, hvol]
    _ ≤ ∫⁻ z in T, (((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      refine setLIntegral_mono' hTm fun z hz => ?_
      have h0 : 0 < ‖z.im‖₊ := nnnorm_pos.mpr hz.1.ne'
      have h1 : ‖z.im‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_of_nonneg hz.1.le]
        exact hz.2
      exact ENNReal.one_le_coe_iff.mpr (one_le_pow₀ (one_le_one_div h0 h1))
    _ ≤ ∫⁻ z in Set.range UpperHalfPlane.coe, (((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) :=
      lintegral_mono_set fun z hz => ⟨UpperHalfPlane.mk z hz.1, rfl⟩

/-- Non-instance: the trivial group is not of the first kind (a fundamental domain of `{1}` is
conull in `ℍ`, of infinite volume), although it is discrete.
Catalogue: nt-def-fuchsian-group-of-the-first-kind. -/
theorem not_isFuchsianOfFirstKind_bot : ¬ (⊥ : Subgroup SL(2, ℝ)).IsFuchsianOfFirstKind := by
  rintro ⟨-, F, hF, hfin⟩
  have hae : ∀ᵐ z ∂(volume : Measure ℍ), z ∈ F := by
    filter_upwards [hF.ae_covers] with z ⟨g, hg⟩
    have h1 : (g : PGL(2, ℝ)) = 1 := by
      obtain ⟨h, hh, he⟩ := mem_map.mp g.2
      rw [← he, mem_bot.mp hh, map_one]
    have h2 : g = 1 := Subtype.ext h1
    rwa [h2, one_smul] at hg
  have hc : volume Fᶜ = 0 := ae_iff.mp hae
  have hlt : volume (Set.univ : Set ℍ) < ⊤ := by
    calc volume (Set.univ : Set ℍ) = volume (F ∪ Fᶜ) := by rw [Set.union_compl_self]
      _ ≤ volume F + volume Fᶜ := measure_union_le _ _
      _ < ⊤ := by rw [hc, add_zero]; exact hfin
  exact hlt.ne volume_univ_upperHalfPlane

/-- Non-instance: `SL(2, ℝ)` itself is not of the first kind: it is not discrete (the continuous
section `z ↦ toSL2R z` of `g ↦ g • i` is non-constant on the connected `ℍ`). Without the
discreteness clause it would be, with the null fundamental domain `{i}`.
Catalogue: nt-def-fuchsian-group-of-the-first-kind. -/
theorem not_isFuchsianOfFirstKind_top : ¬ (⊤ : Subgroup SL(2, ℝ)).IsFuchsianOfFirstKind := by
  rintro ⟨hd, -⟩
  have hc : Continuous fun z : ℍ => (⟨z.toSL2R, mem_top _⟩ : (⊤ : Subgroup SL(2, ℝ))) :=
    UpperHalfPlane.continuous_toSL2R.subtype_mk _
  have h := PreconnectedSpace.constant inferInstance hc (x := UpperHalfPlane.I)
    (y := UpperHalfPlane.mk (2 * Complex.I) (by simp))
  have h' := congrArg (fun g : (⊤ : Subgroup SL(2, ℝ)) => (g : SL(2, ℝ)) • UpperHalfPlane.I) h
  simp only [UpperHalfPlane.toSL2R_smul_I] at h'
  have := congrArg UpperHalfPlane.im h'
  rw [UpperHalfPlane.I_im, UpperHalfPlane.mk_im] at this
  norm_num at this

section Examples

open Matrix ModularGroup NT.Witnesses.NumberTheory.ModularForms.EichlerShimura.Basic
open scoped Pointwise

/-- Instance: the modular group `SL(2, ℤ)` is of the first kind, with the standard fundamental
domain `|z| > 1`, `|Re z| < 1 / 2`.
Catalogue: nt-def-fuchsian-group-of-the-first-kind. -/
theorem isFuchsianOfFirstKind_modularGroup :
    (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)).range.IsFuchsianOfFirstKind := by
  refine ⟨inferInstance, fdo, ⟨isOpen_fdo.measurableSet.nullMeasurableSet, ?_, ?_⟩,
    volume_fdo_lt_top⟩
  · have hnull : volume {x : ℍ | ∀ g : SL(2, ℤ), g • x ∉ fdo} = 0 := by
      refine measure_mono_null (t := ⋃ g : SL(2, ℤ), g⁻¹ • (fd \ fdo)) ?_
        (measure_iUnion_null fun g => by rw [volume_int_smul]; exact volume_fd_diff_fdo)
      intro x hx
      obtain ⟨g, hg⟩ := exists_smul_mem_fd x
      exact Set.mem_iUnion.2 ⟨g, Set.mem_smul_set_iff_inv_smul_mem.2 (by
        rw [inv_inv]; exact ⟨hg, hx g⟩)⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    simp only [not_forall, not_not] at hx
    obtain ⟨g, hg⟩ := hx
    refine ⟨⟨_, mem_map_of_mem _ ⟨g, rfl⟩⟩, ?_⟩
    exact hg
  · rintro ⟨_, _, ⟨g₁, rfl⟩, rfl⟩ ⟨_, _, ⟨g₂, rfl⟩, rfl⟩ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, (he : g₂ • w = g₁ • z)⟩
    refine hne (Subtype.ext ?_)
    have h : (g₂⁻¹ * g₁) • z ∈ fdo := by rwa [mul_smul, ← he, inv_smul_smul]
    rcases eq_one_or_neg_one_of_mem_fdo_mem_fdo hz h with h | h
    · rw [inv_mul_eq_one.1 h]
    · rw [inv_mul_eq_iff_eq_mul, mul_neg_one] at h
      subst h
      refine ProjGenLinGroup.mk_eq_mk_iff.2 ⟨-1, Units.ext (Matrix.ext fun i j => ?_)⟩
      simp

/-- The map `z ↦ 2 z` of the upper half-plane, as an element of `SL(2, ℝ)`. -/
def dilation : SL(2, ℝ) :=
  ⟨!![√2, 0; 0, (√2)⁻¹], by simp⟩

theorem re_dilation_smul (z : ℍ) : (dilation • z).re = 2 * z.re := by
  have h : (√2 : ℂ) * √2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
  have h2 : ((dilation • z : ℍ) : ℂ) = 2 * z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [dilation, Algebra.algebraMap_self, RingHom.id_apply]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      Complex.ofReal_zero, add_zero, zero_mul, zero_add, Complex.ofReal_inv, div_inv_eq_mul]
    rw [mul_right_comm, h]
  simpa using congrArg Complex.re h2

theorem re_zpow_dilation_smul (n : ℤ) (z : ℍ) : (dilation ^ n • z).re = 2 ^ n * z.re := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one₀ two_ne_zero, add_comm, zpow_one_add, mul_smul, re_dilation_smul, ih]
    ring
  | pred n ih =>
    have h := re_dilation_smul (dilation ^ (-(n : ℤ) - 1) • z)
    rw [← mul_smul, ← zpow_one_add, add_sub_cancel, ih] at h
    rw [zpow_sub_one₀ two_ne_zero, mul_right_comm, h]
    ring

/-- The strip `1 ≤ Re z < 2` has infinite hyperbolic area. -/
theorem volume_strip : volume {z : ℍ | 1 ≤ z.re ∧ z.re < 2} = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  set T : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Set.Ico 1 2 ×ˢ Set.Ioc 0 (r + 1 : ℝ)⁻¹)
  have hT : MeasurableSet T :=
    Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ioc)
  have hvol : volume T = ((r + 1)⁻¹ : ℝ≥0) := by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, Real.volume_Ioc, sub_zero,
      show (2 - 1 : ℝ) = 1 by norm_num, ENNReal.ofReal_one, one_mul,
      show (r + 1 : ℝ)⁻¹ = ((r + 1)⁻¹ : ℝ≥0) by push_cast; rfl, ENNReal.ofReal_coe_nnreal]
  have hsub : T ⊆ UpperHalfPlane.coe '' {z : ℍ | 1 ≤ z.re ∧ z.re < 2} := fun z hz =>
    ⟨UpperHalfPlane.mk z hz.2.1, hz.1, rfl⟩
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine le_trans ?_ (lintegral_mono_set hsub)
  calc (r : ℝ≥0∞) ≤ ((r + 1) ^ 2 : ℝ≥0) * volume T := by
        rw [hvol, ← ENNReal.coe_mul, ENNReal.coe_le_coe, pow_two,
          mul_inv_cancel_right₀ (by positivity)]
        exact le_self_add
    _ = ∫⁻ _ in T, ((r + 1) ^ 2 : ℝ≥0) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in T, (((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
        refine setLIntegral_mono' hT fun z hz =>
          ENNReal.coe_le_coe.2 (pow_le_pow_left₀ zero_le ?_ 2)
        have hz' : (0 : ℝ) < z.im ∧ z.im ≤ (r + 1 : ℝ)⁻¹ := hz.2
        rw [one_div, le_inv_comm₀ (by positivity) (nnnorm_pos.2 hz'.1.ne'), ← NNReal.coe_le_coe,
          coe_nnnorm, Real.norm_of_nonneg hz'.1.le]
        exact_mod_cast hz'.2

theorem discreteTopology_zpowers_dilation : DiscreteTopology (zpowers dilation) := by
  refine discreteTopology_of_isOpen_singleton_one ?_
  let p : ℍ := UpperHalfPlane.mk (1 + Complex.I) (by simp)
  have hc : Continuous fun g : zpowers dilation => ((g : SL(2, ℝ)) • p).re :=
    UpperHalfPlane.continuous_re.comp (continuous_subtype_val.smul continuous_const)
  convert (isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 2)).preimage hc
  ext ⟨_, n, rfl⟩
  have h : ((dilation ^ n : SL(2, ℝ)) • p).re = 2 ^ n := by
    rw [re_zpow_dilation_smul]
    simp [p]
  simp only [Set.mem_singleton_iff, Set.mem_preimage, h, Set.mem_Ioo]
  constructor
  · intro h1
    rw [show dilation ^ n = 1 from congrArg Subtype.val h1, one_smul] at h
    rw [← h]
    norm_num [p]
  · rintro ⟨h1, h2⟩
    have h3 : n = 0 := by
      rw [one_div, ← zpow_neg_one] at h1
      have h1 := (zpow_lt_zpow_iff_right₀ one_lt_two).1 h1
      have h2 := (zpow_lt_zpow_iff_right₀ one_lt_two).1 (h2.trans_eq (zpow_one (2 : ℝ)).symm)
      omega
    subst h3
    exact Subtype.ext (zpow_zero _)

/-- Non-instance: the discrete group generated by `z ↦ 2 z` is not of the first kind, as its
fundamental domains have infinite hyperbolic area.
Catalogue: nt-def-fuchsian-group-of-the-first-kind. -/
theorem not_isFuchsianOfFirstKind_zpowers_dilation :
    DiscreteTopology (zpowers dilation) ∧ ¬ (zpowers dilation).IsFuchsianOfFirstKind := by
  refine ⟨discreteTopology_zpowers_dilation, ?_⟩
  rintro ⟨-, F, hF, hfin⟩
  set G := (zpowers dilation).map (ProjGenLinGroup.mk.comp SpecialLinearGroup.toGL)
  have hG (g : G) : ∃ h : GL (Fin 2) ℝ, ∀ z : ℍ, g • z = h • z := by
    obtain ⟨_, h, -, rfl⟩ := g
    exact ⟨SpecialLinearGroup.toGL h, fun _ => rfl⟩
  have : Countable G := ((ProjGenLinGroup.mk.comp SpecialLinearGroup.toGL).subgroupMap_surjective
    (zpowers dilation)).countable
  have : MeasurableConstSMul G ℍ := ⟨fun g => by
    obtain ⟨h, hh⟩ := hG g
    simp only [hh]
    exact (continuous_const_smul h).measurable⟩
  have : SMulInvariantMeasure G ℍ volume := ⟨fun g s hs => by
    obtain ⟨h, hh⟩ := hG g
    simp only [hh]
    exact SMulInvariantMeasure.measure_preimage_smul h hs⟩
  have hS : MeasurableSet {z : ℍ | 1 ≤ z.re ∧ z.re < 2} :=
    (measurableSet_le measurable_const UpperHalfPlane.continuous_re.measurable).inter
      (measurableSet_lt UpperHalfPlane.continuous_re.measurable measurable_const)
  obtain ⟨x, hx, y, hy, ⟨_, _, ⟨n, rfl⟩, rfl⟩, hg, he⟩ :=
    hF.exists_ne_one_smul_eq hS.nullMeasurableSet (by rwa [volume_strip])
  have h : 2 ^ n * x.re = y.re := by
    rw [← re_zpow_dilation_smul]
    exact congrArg UpperHalfPlane.re he
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h2 : (2 : ℝ) ^ n ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
    rw [zpow_neg_one] at h2
    nlinarith [hx.1, hx.2, hy.1]
  · exact hg (Subtype.ext (by simp))
  · have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ n := zpow_le_zpow_right₀ one_le_two (by omega)
    rw [zpow_one] at h2
    nlinarith [hx.1, hx.2, hy.2]

end Examples

end Subgroup

