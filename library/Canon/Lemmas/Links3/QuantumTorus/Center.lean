/-
The centre of a quantum torus over a domain.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Published3.QuantumTorus.CentralExponents
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The centre of a quantum torus

Over a domain the centre of the quantum torus of a lattice `Λ` is spanned by the generators `e a`
with `a` in the subgroup `Published3.QuantumTorus.centralExponents q ω`, and the quantum torus is a
free module over its centre, with a basis of generators `e (s c)` for representatives `s c` of the
classes of `Λ` modulo this subgroup.
-/

namespace Published3.QuantumTorus

open Skein.QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The coefficient at `b + a` of the product of `e b` and `x`. -/
theorem repr_e_mul (b : Λ) (x : Skein.QuantumTorus R q ω) (a : Λ) :
    (basis q ω).repr (e q ω b * x) (b + a) = (q ^ ω b a : Rˣ) * (basis q ω).repr x a := by
  have h : ((Finsupp.lapply (b + a)).comp
        ((basis q ω).repr : Skein.QuantumTorus R q ω →ₗ[R] Λ →₀ R)).comp
        (LinearMap.mulLeft R (e q ω b)) =
      ((q ^ ω b a : Rˣ) : R) • (Finsupp.lapply a).comp
        ((basis q ω).repr : Skein.QuantumTorus R q ω →ₗ[R] Λ →₀ R) := by
    apply linearMap_ext
    intro c
    classical
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, e_mul_e, map_smul,
      LinearEquiv.coe_coe, repr_e, Finsupp.lapply_apply, LinearMap.smul_apply,
      Finsupp.single_apply, add_right_inj]
    split_ifs with hc
    · rw [hc]
    · simp
  exact congrArg (fun f => f x) h

/-- The coefficient at `b + a` of the product of `x` and `e b`. -/
theorem repr_mul_e (b : Λ) (x : Skein.QuantumTorus R q ω) (a : Λ) :
    (basis q ω).repr (x * e q ω b) (b + a) = (q ^ ω a b : Rˣ) * (basis q ω).repr x a := by
  have h : ((Finsupp.lapply (b + a)).comp
        ((basis q ω).repr : Skein.QuantumTorus R q ω →ₗ[R] Λ →₀ R)).comp
        (LinearMap.mulRight R (e q ω b)) =
      ((q ^ ω a b : Rˣ) : R) • (Finsupp.lapply a).comp
        ((basis q ω).repr : Skein.QuantumTorus R q ω →ₗ[R] Λ →₀ R) := by
    apply linearMap_ext
    intro c
    classical
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, e_mul_e, map_smul,
      LinearEquiv.coe_coe, repr_e, Finsupp.lapply_apply, LinearMap.smul_apply,
      Finsupp.single_apply, add_comm c b, add_right_inj]
    split_ifs with hc
    · rw [hc]
    · simp
  exact congrArg (fun f => f x) h

/-- Two generators commute when the two powers of `q` agree. -/
theorem e_mul_e_comm_of_eq {a b : Λ} (h : q ^ ω a b = q ^ ω b a) :
    e q ω a * e q ω b = e q ω b * e q ω a := by
  rw [e_mul_e, e_mul_e, h, add_comm]

/-- Over a nontrivial ring two generators commute only when the two powers of `q` agree. -/
theorem e_mul_e_comm_iff [Nontrivial R] {a b : Λ} :
    e q ω a * e q ω b = e q ω b * e q ω a ↔ q ^ ω a b = q ^ ω b a := by
  refine ⟨fun h => ?_, e_mul_e_comm_of_eq⟩
  have h' := congrArg (fun x => (basis q ω).repr x (b + a)) h
  simp only [repr_mul_e, repr_e_mul, repr_e, Finsupp.single_eq_same, mul_one] at h'
  exact Units.ext h'

/-- The generators attached to the central exponents are central. -/
theorem e_mem_center {a : Λ} (ha : a ∈ centralExponents q ω) :
    e q ω a ∈ Subalgebra.center R (Skein.QuantumTorus R q ω) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  have h : LinearMap.mulRight R (e q ω a) = LinearMap.mulLeft R (e q ω a) := by
    apply linearMap_ext
    intro b
    exact (e_mul_e_comm_of_eq (ha b)).symm
  exact congrArg (fun f => f x) h

/-- Over a domain the exponents of a central element are central. -/
theorem mem_centralExponents_of_mem_center [IsDomain R] {x : Skein.QuantumTorus R q ω}
    (hx : x ∈ Subalgebra.center R (Skein.QuantumTorus R q ω)) {a : Λ}
    (ha : (basis q ω).repr x a ≠ 0) : a ∈ centralExponents q ω := fun b => by
  have h := congrArg (fun x => (basis q ω).repr x (b + a)) (Subalgebra.mem_center_iff.1 hx (e q ω b))
  simp only [repr_mul_e, repr_e_mul] at h
  exact Units.ext (mul_right_cancel₀ ha h).symm

/-- Over a domain an element of the quantum torus is central exactly when its exponents are. -/
theorem mem_center_iff [IsDomain R] {x : Skein.QuantumTorus R q ω} :
    x ∈ Subalgebra.center R (Skein.QuantumTorus R q ω) ↔
      ∀ a, (basis q ω).repr x a ≠ 0 → a ∈ centralExponents q ω := by
  refine ⟨fun hx a ha => mem_centralExponents_of_mem_center hx ha, fun h => ?_⟩
  rw [← (basis q ω).linearCombination_repr x, Finsupp.linearCombination_apply]
  refine Subalgebra.sum_mem _ fun a ha => Subalgebra.smul_mem _ ?_ _
  rw [basis_apply]
  exact e_mem_center (h a (Finsupp.mem_support_iff.1 ha))

variable {s : Λ ⧸ centralExponents q ω → Λ}

/-- Over a domain, generators attached to representatives of different classes modulo the central
exponents are linearly independent over the centre. -/
theorem linearIndependent_e_section [IsDomain R] (hs : ∀ c, (s c : Λ ⧸ centralExponents q ω) = c) :
    LinearIndependent (Subalgebra.center R (Skein.QuantumTorus R q ω)) fun c => e q ω (s c) := by
  rw [linearIndependent_iff']
  intro t g hg c₀ hc₀
  refine Subtype.ext ((basis q ω).repr.injective (Finsupp.ext fun a => ?_))
  rw [ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
  by_contra ha
  have ha' := mem_centralExponents_of_mem_center (g c₀).2 ha
  have h := congrArg (fun x => (basis q ω).repr x (s c₀ + a)) hg
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_zero, Finsupp.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem c₀ hc₀ fun c _ hc => ?_] at h
  · rw [Subalgebra.smul_def, smul_eq_mul, repr_mul_e] at h
    exact ha ((Units.mul_right_eq_zero _).1 h)
  · have hsub : s c₀ + a = s c + (s c₀ + a - s c) := by abel
    rw [Subalgebra.smul_def, smul_eq_mul, hsub, repr_mul_e]
    refine mul_eq_zero_of_right _ ?_
    by_contra hne
    have hmem := mem_centralExponents_of_mem_center (g c).2 hne
    refine hc ?_
    rw [← hs c, ← hs c₀, QuotientAddGroup.eq]
    have : -s c + s c₀ = s c₀ + a - s c - a := by abel
    rw [this]
    exact sub_mem hmem ha'

/-- Generators attached to representatives of all classes modulo the central exponents span the
quantum torus over its centre. -/
theorem span_e_section (hs : ∀ c, (s c : Λ ⧸ centralExponents q ω) = c) :
    Submodule.span (Subalgebra.center R (Skein.QuantumTorus R q ω))
      (Set.range fun c => e q ω (s c)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← (basis q ω).linearCombination_repr x, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun b _ => Submodule.smul_of_tower_mem _ _ ?_
  have hb : b - s b ∈ centralExponents q ω := by
    have h := QuotientAddGroup.eq.1 (hs b)
    rwa [← sub_eq_neg_add] at h
  have h : basis q ω b = (q ^ (-ω (b - s b) (s b)) : Rˣ).1 •
      (⟨e q ω (b - s b), e_mem_center hb⟩ :
        Subalgebra.center R (Skein.QuantumTorus R q ω)) • e q ω (s b) := by
    rw [Subalgebra.smul_def, smul_eq_mul, e_mul_e, smul_smul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul, sub_add_cancel, basis_apply]
  rw [h]
  exact Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

end Published3.QuantumTorus
