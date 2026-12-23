/-
The presentation of `U_q(𝔤)` with torus the root lattice: generators `E_i`, `F_i`, `K_i^{±1}`.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.QuantumGroup.RootLattice
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Group.Units.Hom

/-!
# The presentation of `U_q(𝔤)` over the root lattice

For the root lattice datum the group-like generators `K μ` of `QuantumGroup.Uq` are the monomials
in the `K_i = K (single i 1)` and their inverses.  Hence an algebra map out of
`Uq k q (RootDatum.rootLattice C)` is given by elements `e i`, `f i` and pairwise commuting
*units* `κ i` that satisfy the relations in the form
`κ_i e_j κ_i⁻¹ = q_i ^ (a i j) e_j`, `κ_i f_j κ_i⁻¹ = q_i ^ (-a i j) f_j`,
`e_i f_j - f_j e_i = δ_ij (κ_i - κ_i⁻¹) / (q_i - q_i⁻¹)` and the quantum Serre relations.

## Main definitions

* `Uq.torusHom κ hκ`: the group homomorphism from the root lattice to the units that sends
  the `i`-th basis vector to `κ i`.
* `Uq.liftRootLattice`: the algebra map out of `Uq k q (RootDatum.rootLattice C)`.

## Main results

* `LatticeDatum.eq_rootLattice`: lattice data on `I →₀ ℤ` whose `root i` are the basis vectors are
  the root lattice datum.
* `Uq.liftRootLattice_E`, `Uq.liftRootLattice_F`, `Uq.liftRootLattice_K_single`: its values on
  the generators.
* `Uq.hom_ext_rootLattice`: algebra maps that agree on the `E i`, `F i` and `K_i` are equal.
-/

namespace QuantumGroup

/-- The basis vectors generate the free abelian group `I →₀ ℤ`. -/
theorem addSubgroup_closure_range_single_one (I : Type*) :
    AddSubgroup.closure (Set.range fun i : I => Finsupp.single i (1 : ℤ)) = ⊤ := by
  have key : ∀ μ : I →₀ ℤ,
      μ ∈ AddSubgroup.closure (Set.range fun i : I => Finsupp.single i (1 : ℤ)) := by
    intro μ
    induction μ using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | single i n =>
      have h : Finsupp.single i n = n • Finsupp.single i (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h]
      exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) n
  exact eq_top_iff.mpr fun μ _ => key μ

/-- The root lattice datum is determined by its elements `root i`: lattice data on the free
abelian group on `I` whose `root i` is the `i`-th basis vector are `RootDatum.rootLattice C`,
because the pairings are additive and their values on the `root i` are prescribed. -/
theorem LatticeDatum.eq_rootLattice {I : Type*} {C : CartanDatum I} (R : LatticeDatum C (I →₀ ℤ))
    (h : ∀ i, R.root i = Finsupp.single i 1) : R = RootDatum.rootLattice C := by
  refine Subtype.ext (Prod.ext (funext h) (funext fun j => ?_))
  refine Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int ?_
  have h1 := R.pairing_root i j
  have h2 := (RootDatum.rootLattice C).pairing_root i j
  rw [h] at h1
  exact h1.trans h2.symm

namespace Uq

variable {I : Type*} {A : Type*} [Monoid A]

open scoped IsMulCommutative in
/-- The group homomorphism from the free abelian group on `I` (written multiplicatively) to the
units of a monoid that sends the `i`-th basis vector to `κ i`, for pairwise commuting units
`κ i`. -/
noncomputable def torusHom (κ : I → Aˣ) (hκ : ∀ i j, κ i * κ j = κ j * κ i) :
    Multiplicative (I →₀ ℤ) →* Aˣ :=
  haveI : IsMulCommutative (Subgroup.closure (Set.range κ)) :=
    Subgroup.isMulCommutative_closure (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hκ i j)
  (Subgroup.closure (Set.range κ)).subtype.comp
    (AddMonoidHom.toMultiplicativeLeft
      (Finsupp.liftAddHom fun i =>
        zmultiplesHom (Additive (Subgroup.closure (Set.range κ)))
          (Additive.ofMul ⟨κ i, Subgroup.subset_closure ⟨i, rfl⟩⟩)))

/-- `torusHom` sends the `i`-th basis vector to `κ i`. -/
@[simp]
theorem torusHom_single (κ : I → Aˣ) (hκ : ∀ i j, κ i * κ j = κ j * κ i) (i : I) :
    torusHom κ hκ (Multiplicative.ofAdd (Finsupp.single i 1)) = κ i := by
  simp [torusHom]


/-- Transport of a commutation relation along `torusHom`: if each `κ i` commutes with `a` up to
the scalar `q ^ (p (single i 1))`, for an additive map `p` to the integers, then the image of
every `μ` commutes with `a` up to `q ^ (p μ)`. -/
theorem torusHom_mul_eq_smul {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
    (κ : I → Bˣ) (hκ : ∀ i j, κ i * κ j = κ j * κ i) (q : kˣ) (p : (I →₀ ℤ) →+ ℤ) (a : B)
    (h : ∀ i, (κ i : B) * a = ((q ^ p (Finsupp.single i 1) : kˣ) : k) • (a * (κ i : B)))
    (μ : I →₀ ℤ) :
    (torusHom κ hκ (Multiplicative.ofAdd μ) : B) * a =
      ((q ^ p μ : kˣ) : k) • (a * (torusHom κ hκ (Multiplicative.ofAdd μ) : B)) := by
  have hμ : μ ∈ AddSubgroup.closure (Set.range fun i : I => Finsupp.single i (1 : ℤ)) := by
    rw [addSubgroup_closure_range_single_one]
    trivial
  induction hμ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simpa using h i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [ofAdd_add, map_mul, Units.val_mul, mul_assoc, hy, mul_smul_comm, ← mul_assoc, hx,
      smul_mul_assoc, smul_smul, mul_assoc, map_add, zpow_add, Units.val_mul, mul_comm]
  | neg x _ hx =>
    rw [ofAdd_neg, map_inv, map_neg, zpow_neg]
    have h1 : a * ((torusHom κ hκ (Multiplicative.ofAdd x))⁻¹ : Bˣ) =
        ((q ^ p x : kˣ) : k) • (((torusHom κ hκ (Multiplicative.ofAdd x))⁻¹ : Bˣ) * a) := by
      have h2 : (((torusHom κ hκ (Multiplicative.ofAdd x))⁻¹ : Bˣ) : B) *
          ((torusHom κ hκ (Multiplicative.ofAdd x) : B) * a) *
            ((torusHom κ hκ (Multiplicative.ofAdd x))⁻¹ : Bˣ) =
          a * ((torusHom κ hκ (Multiplicative.ofAdd x))⁻¹ : Bˣ) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [← h2, hx, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
    rw [h1, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]


section lift

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {B : Type*} [Ring B] [Algebra k B]

/-- From the conjugation form `κ a κ⁻¹ = c a` of a relation to the form `κ a = c a κ`. -/
theorem units_mul_eq_smul_of_conj (κ : Bˣ) (a : B) (c : k)
    (h : (κ : B) * a * ((κ⁻¹ : Bˣ) : B) = c • a) : (κ : B) * a = c • (a * (κ : B)) := by
  rw [← smul_mul_assoc, ← h, mul_assoc, Units.inv_mul, mul_one]

/-- The universal property of `U_q(𝔤)` with torus the root lattice, in terms of the generators
`E_i`, `F_i` and the invertible `K_i`: elements `e i`, `f i` and pairwise commuting units `κ i`
of a `k`-algebra `B` with `κ_i e_j κ_i⁻¹ = q_i ^ (a i j) e_j`, `κ_i f_j κ_i⁻¹ = q_i ^ (-a i j) f_j`,
`e_i f_j - f_j e_i = δ_ij (κ_i - κ_i⁻¹) / (q_i - q_i⁻¹)` and the quantum Serre relations
determine an algebra map `Uq k q (RootDatum.rootLattice C) → B`. -/
noncomputable def liftRootLattice (e f : I → B) (κ : I → Bˣ)
    (hκ : ∀ i j, κ i * κ j = κ j * κ i)
    (hκe : ∀ i j, (κ i : B) * e j * (((κ i)⁻¹ : Bˣ) : B) =
      (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) • e j)
    (hκf : ∀ i j, (κ i : B) * f j * (((κ i)⁻¹ : Bˣ) : B) =
      (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) • f j)
    (hef : ∀ i, e i * f i - f i * e i =
      (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ •
        ((κ i : B) - (((κ i)⁻¹ : Bˣ) : B)))
    (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
    (hse : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (e i) (e j) = 0)
    (hsf : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (f i) (f j) = 0) :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] B :=
  Uq.lift e f (fun μ => ((torusHom κ hκ (Multiplicative.ofAdd μ) : Bˣ) : B))
    (by simp)
    (fun μ ν => by rw [← Units.val_mul, ← map_mul, ← ofAdd_add])
    (fun μ j => torusHom_mul_eq_smul κ hκ q ((RootDatum.rootLattice C).pairing j) (e j)
      (fun i => by
        have h := (RootDatum.rootLattice C).pairing_root i j
        rw [show (RootDatum.rootLattice C).root i = Finsupp.single i 1 from rfl] at h
        rw [h, zpow_mul, zpow_natCast]
        exact units_mul_eq_smul_of_conj _ _ _ (hκe i j)) μ)
    (fun μ j => by
      have key := torusHom_mul_eq_smul κ hκ q (-(RootDatum.rootLattice C).pairing j) (f j)
        (fun i => by
          have h := (RootDatum.rootLattice C).pairing_root i j
          rw [show (RootDatum.rootLattice C).root i = Finsupp.single i 1 from rfl] at h
          rw [AddMonoidHom.neg_apply, h, ← mul_neg, zpow_mul, zpow_natCast]
          exact units_mul_eq_smul_of_conj _ _ _ (hκf i j)) μ
      rwa [AddMonoidHom.neg_apply] at key)
    (fun i => by
      rw [show (RootDatum.rootLattice C).root i = Finsupp.single i 1 from rfl, ofAdd_neg,
        map_inv, torusHom_single]
      exact hef i)
    hef' hse hsf

variable (e f : I → B) (κ : I → Bˣ) (hκ : ∀ i j, κ i * κ j = κ j * κ i)
  (hκe : ∀ i j, (κ i : B) * e j * (((κ i)⁻¹ : Bˣ) : B) =
    (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) • e j)
  (hκf : ∀ i j, (κ i : B) * f j * (((κ i)⁻¹ : Bˣ) : B) =
    (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) • f j)
  (hef : ∀ i, e i * f i - f i * e i =
    (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ •
      ((κ i : B) - (((κ i)⁻¹ : Bˣ) : B)))
  (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
  (hse : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (e i) (e j) = 0)
  (hsf : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (f i) (f j) = 0)

/-- `liftRootLattice` sends `E i` to `e i`. -/
@[simp]
theorem liftRootLattice_E (i : I) :
    liftRootLattice e f κ hκ hκe hκf hef hef' hse hsf (E k q (RootDatum.rootLattice C) i) = e i :=
  lift_E _ _ _ _ _ _ _ _ _ _ _ i

/-- `liftRootLattice` sends `F i` to `f i`. -/
@[simp]
theorem liftRootLattice_F (i : I) :
    liftRootLattice e f κ hκ hκe hκf hef hef' hse hsf (F k q (RootDatum.rootLattice C) i) = f i :=
  lift_F _ _ _ _ _ _ _ _ _ _ _ i

/-- `liftRootLattice` sends `K μ` to the image of `μ` under `torusHom`. -/
theorem liftRootLattice_K (μ : I →₀ ℤ) :
    liftRootLattice e f κ hκ hκe hκf hef hef' hse hsf (K k q (RootDatum.rootLattice C) μ) =
      ((torusHom κ hκ (Multiplicative.ofAdd μ) : Bˣ) : B) :=
  lift_K _ _ _ _ _ _ _ _ _ _ _ μ

/-- `liftRootLattice` sends `K_i` to `κ i`. -/
@[simp]
theorem liftRootLattice_K_single (i : I) :
    liftRootLattice e f κ hκ hκe hκf hef hef' hse hsf
      (K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) = (κ i : B) := by
  rw [liftRootLattice_K, torusHom_single]

end lift

section ext

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {B : Type*} [Semiring B] [Algebra k B]

/-- Two algebra maps out of `U_q(𝔤)` with torus the root lattice that agree on the `E i`, the
`F i` and the `K_i` are equal. -/
theorem hom_ext_rootLattice {φ ψ : Uq k q (RootDatum.rootLattice C) →ₐ[k] B}
    (hE : ∀ i, φ (E k q _ i) = ψ (E k q _ i)) (hF : ∀ i, φ (F k q _ i) = ψ (F k q _ i))
    (hK : ∀ i, φ (K k q _ (Finsupp.single i 1)) = ψ (K k q _ (Finsupp.single i 1))) : φ = ψ := by
  refine hom_ext hE hF fun μ => ?_
  let toHom (χ : Uq k q (RootDatum.rootLattice C) →ₐ[k] B) : (I →₀ ℤ) →+ Additive B :=
    { toFun := fun ν => Additive.ofMul (χ (K k q _ ν))
      map_zero' := by rw [K_zero, map_one]; rfl
      map_add' := fun ν ν' => by rw [← K_mul_K, map_mul]; rfl }
  have h : toHom φ = toHom ψ := by
    refine Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int ?_
    exact congrArg Additive.ofMul (hK i)
  exact congrArg Additive.toMul (DFunLike.congr_fun h μ)

end ext

end Uq

end QuantumGroup
