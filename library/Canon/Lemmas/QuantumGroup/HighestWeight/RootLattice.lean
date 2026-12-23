/-
Weights of the root lattice datum in coordinates.
-/
import Canon.QuantumGroup.WeightModule
import Canon.QuantumGroup.RootLattice
import Canon.RootSystem.Alcove
import Canon.Lemmas.QuantumGroup.HighestWeight.Simple
import Canon.Lemmas.QuantumGroup.Reducibility.Vanishing

/-!
# Weights of the root lattice datum

For the root lattice datum of a Cartan datum `C`, the weights are the additive maps on the root
lattice `I →₀ ℤ`.  The map `C.weight` sends the coordinates `x : I → ℤ` of a weight in the basis
of fundamental weights to such a map.  This file collects the dictionary:

* `CartanDatum.weight` is additive and injective, and its image is the set of integral weights
  (`CartanDatum.exists_weight_eq`);
* the weight of the `i`-th simple root is `(RootDatum.rootLattice C).pairing i`
  (`LatticeDatum.rootLattice_pairing`);
* dominance of `C.weight x` for the root datum is dominance of `x`
  (`LatticeDatum.isDominant_weight_iff`);
* for a datum of finite type the root lattice datum separates the weights of words
  (`LatticeDatum.separates_rootLattice`).
-/

namespace QuantumGroup

variable {I : Type*} (C : CartanDatum I)

namespace CartanDatum

/-- The value of `C.weight x` on a basis vector of the root lattice. -/
@[simp] theorem weight_single (x : I → ℤ) (i : I) (n : ℤ) :
    C.weight x (Finsupp.single i n) = n * ((C.d i : ℤ) * x i) := by
  simp [CartanDatum.weight]

/-- The value of `C.weight x` on an element of the root lattice. -/
theorem weight_apply (x : I → ℤ) (μ : I →₀ ℤ) :
    C.weight x μ = μ.sum fun i n => n * ((C.d i : ℤ) * x i) := by
  rw [CartanDatum.weight, Finsupp.liftAddHom_apply]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [zmultiplesHom_apply, smul_eq_mul]

/-- Two weights of the root lattice datum that agree on the basis vectors are equal. -/
theorem weight_ext {wt wt' : (I →₀ ℤ) →+ ℤ}
    (h : ∀ i, wt (Finsupp.single i 1) = wt' (Finsupp.single i 1)) : wt = wt' := by
  refine Finsupp.addHom_ext fun i n => ?_
  have e : Finsupp.single i n = n • Finsupp.single i (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e, map_zsmul, map_zsmul, h]

/-- `C.weight` is additive. -/
theorem weight_add (x y : I → ℤ) : C.weight (x + y) = C.weight x + C.weight y :=
  weight_ext fun i => by simp [mul_add]

/-- `C.weight` maps zero to zero. -/
@[simp] theorem weight_zero : C.weight 0 = 0 :=
  weight_ext fun i => by simp

/-- `C.weight` commutes with negation. -/
theorem weight_neg (x : I → ℤ) : C.weight (-x) = -C.weight x :=
  weight_ext fun i => by simp

/-- `C.weight` commutes with subtraction. -/
theorem weight_sub (x y : I → ℤ) : C.weight (x - y) = C.weight x - C.weight y :=
  weight_ext fun i => by simp [mul_sub]

/-- `C.weight` commutes with integer multiples. -/
theorem weight_zsmul (m : ℤ) (x : I → ℤ) : C.weight (m • x) = m • C.weight x :=
  weight_ext fun i => by
    simp only [weight_single, Pi.smul_apply, smul_eq_mul, AddMonoidHom.smul_apply]
    ring

/-- `C.weight` is injective: a weight is determined by its coordinates. -/
theorem weight_injective : Function.Injective C.weight := by
  intro x y h
  funext i
  have h1 := congrArg (fun wt : (I →₀ ℤ) →+ ℤ => wt (Finsupp.single i 1)) h
  simp only [weight_single, one_mul] at h1
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  exact mul_left_cancel₀ hd h1

/-- Every integral weight of the root lattice datum is `C.weight x` for coordinates `x`. -/
theorem exists_weight_eq {wt : (I →₀ ℤ) →+ ℤ}
    (h : ∀ i, (C.d i : ℤ) ∣ wt (Finsupp.single i 1)) : ∃ x : I → ℤ, wt = C.weight x := by
  choose x hx using h
  exact ⟨x, weight_ext fun i => by rw [hx i, weight_single, one_mul]⟩

end CartanDatum

namespace LatticeDatum

/-- The roots of the root lattice datum are the basis vectors. -/
@[simp] theorem rootLattice_root (i : I) :
    (RootDatum.rootLattice C).root i = Finsupp.single i 1 := by
  simp [RootDatum.rootLattice]

/-- The pairing with the `i`-th root of the root lattice datum is the weight of the `i`-th
simple root. -/
theorem rootLattice_pairing (i : I) :
    (RootDatum.rootLattice C).pairing i = C.weight (C.simpleRoot i) :=
  CartanDatum.weight_ext fun j => by
    simp [RootDatum.rootLattice, CartanDatum.simpleRoot]

/-- The value of `C.weight x` on the `i`-th root is `d i * x i`. -/
theorem weight_rootLattice_root (x : I → ℤ) (i : I) :
    C.weight x ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * x i := by
  rw [rootLattice_root, CartanDatum.weight_single, one_mul]

/-- The weight `C.weight x` is dominant for the root lattice datum exactly when all coordinates
of `x` are nonnegative. -/
theorem isDominant_weight_iff [Fintype I] (x : I → ℤ) :
    (RootDatum.rootLattice C).IsDominant (C.weight x) ↔ C.IsDominant x := by
  have hd : ∀ i, (0 : ℤ) < C.d i := fun i => by exact_mod_cast C.d_pos i
  constructor
  · intro h i
    obtain ⟨n, hn⟩ := h i
    rw [weight_rootLattice_root] at hn
    have := mul_left_cancel₀ (hd i).ne' hn
    rw [this]
    exact Int.natCast_nonneg n
  · intro h i
    refine ⟨(x i).toNat, ?_⟩
    rw [weight_rootLattice_root, Int.toNat_of_nonneg (h i)]

/-- For a Cartan datum of finite type the root lattice datum separates the weights of the
nonempty words. -/
theorem separates_rootLattice [Fintype I] (hC : C.IsFiniteType) :
    (RootDatum.rootLattice C).Separates := by
  intro w hw
  have hν : (w : Multiset I) ≠ 0 := by
    intro h
    exact hw (Multiset.coe_eq_zero w |>.mp h)
  obtain ⟨i, -, hi⟩ := Words.exists_pairM_pos hC hν
  refine ⟨(RootDatum.rootLattice C).root i, ?_⟩
  have h1 : (w.map fun j =>
      (RootDatum.rootLattice C).pairing j ((RootDatum.rootLattice C).root i)).sum
      = Words.pairM C i (w : Multiset I) := by
    rw [Words.sum_pairing_root, Words.pair_eq_pairM]
  rw [h1]
  exact hi.ne'

end LatticeDatum

end QuantumGroup
