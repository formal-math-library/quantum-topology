import Canon.Skein.ChekhovFock
import Canon.Lemmas.QuantumTorus.Presentation
import Canon.Lemmas.Skein.WeylOrdering
import Canon.Lemmas.Surface.EdgeForm

/-!
# The Chekhov–Fock algebra: monomials, generators, balanced part, squares

Basic facts on the Chekhov–Fock algebra `Skein.ChekhovFock R q side` of a side labelling:

* the monomials multiply by `monomial k * monomial l = q ^ σ k l • monomial (k + l)`, form a
  basis, and are the Weyl quantum orderings of the products of powers of the generators
  (`Skein.ChekhovFock.monomial_eq_weylOrdering`);
* the generators satisfy `gen i * gen j = q ^ (2 * σ i j) • (gen j * gen i)` and, together with
  their inverses, generate the algebra when there are finitely many edges
  (`Skein.ChekhovFock.adjoin_gen`);
* with finitely many edges the algebra is presented by the generators, their inverses and these
  relations (`Skein.ChekhovFock.existsUnique_algHom_gen`), so it depends only on the square of
  the parameter (`Skein.ChekhovFock.exists_algEquiv_of_sq_eq`);
* a monomial lies in the balanced subalgebra exactly when its exponent is balanced;
* the map `Skein.ChekhovFock.squareHom` sends every generator to the square of the generator of
  the same edge, is injective, and its image lies in the balanced subalgebra;
* for every `N` there is a homomorphism from the algebra with parameter `q ^ N ^ 2` sending every
  generator to its `N`-th power (`Skein.ChekhovFock.exists_algHom_gen_pow`);
* when every edge is a side an even number of times and `q ^ 4 = 1`, the balanced subalgebra is
  central (`Skein.ChekhovFock.mul_comm_of_mem_balanced`);
* the algebra embeds in the Chekhov–Fock algebra of the triangles cut apart
  (`Skein.ChekhovFock.exists_injective_algHom_split`).
-/

namespace Skein

namespace ChekhovFock

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R] (q : Rˣ) (side : F → Fin 3 → E)

/-- The edge form on weights supported at single edges. -/
theorem edgeForm_single_single [DecidableEq E] (i j : E) (m n : ℤ) :
    Surface.edgeForm side (Pi.single i m) (Pi.single j n) =
      m * n * Surface.edgeForm side (Pi.single i 1) (Pi.single j 1) := by
  have hm : (Pi.single i m : E → ℤ) = m • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hn : (Pi.single j n : E → ℤ) = n • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hm, hn, map_zsmul, map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The powers of the generator of an edge `i` are the basis vectors of the quantum torus
attached to the weights supported at `i`. -/
theorem coe_gen_zpow_eq_e [DecidableEq E] (i : E) (n : ℤ) :
    ((gen q side i ^ n : (ChekhovFock R q side)ˣ) : ChekhovFock R q side) =
      QuantumTorus.e q (Surface.edgeForm side) (Pi.single i n) := by
  have h : n • (Pi.single i 1 : E → ℤ) = Pi.single i n := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h' : QuantumTorus.eUnit (R := R) q (Surface.edgeForm side) (Pi.single i 1) ^ n =
      QuantumTorus.eUnit q (Surface.edgeForm side) (n • Pi.single i 1) :=
    QuantumTorus.eUnit_zpow _ (Surface.edgeForm_self side _) n
  rw [h] at h'
  exact congrArg Units.val h'

/-- The basis vector of the quantum torus attached to a weight `k` on finitely many edges is the
Weyl quantum ordering of the product of the powers `Z (i u) ^ k (i u)` of the generators, for
any list `i` of all the edges without repetition. -/
theorem e_eq_weylOrdering_of_bijective [DecidableEq E] {n : ℕ} (i : Fin n → E)
    (hi : Function.Bijective i) (k : E → ℤ) :
    QuantumTorus.e q (Surface.edgeForm side) k =
      weylOrdering q
        (fun u v => k (i u) * k (i v) *
          Surface.edgeForm side (Pi.single (i u) 1) (Pi.single (i v) 1))
        (fun u => ((gen q side (i u) ^ k (i u) : (ChekhovFock R q side)ˣ) :
          ChekhovFock R q side)) := by
  have : Fintype E := Fintype.ofBijective i hi
  have hk : ∑ u, (Pi.single (i u) (k (i u)) : E → ℤ) = k :=
    ((Equiv.ofBijective i hi).sum_comp fun j => (Pi.single j (k j) : E → ℤ)).trans
      (Finset.univ_sum_single k)
  have h := QuantumTorus.e_sum_eq_weylOrdering (R := R) (q := q) (ω := Surface.edgeForm side)
    fun u => (Pi.single (i u) (k (i u)) : E → ℤ)
  rw [hk] at h
  rw [h]
  congr 1
  · funext u v
    exact edgeForm_single_single side (i u) (i v) (k (i u)) (k (i v))
  · funext u
    exact (coe_gen_zpow_eq_e q side (i u) (k (i u))).symm

/-- The monomial with exponent `k` is the basis vector of the quantum torus attached to `k`. -/
theorem monomial_eq_e (k : E → ℤ) :
    monomial q side k = QuantumTorus.e q (Surface.edgeForm side) k := by
  classical
  rw [monomial]
  split_ifs with h
  · exact (e_eq_weylOrdering_of_bijective q side _ (Finite.equivFin E).symm.bijective k).symm
  · rfl

/-- With finitely many edges, the monomial with exponent `k` is the Weyl quantum ordering of the
product of the powers `Z (i u) ^ k (i u)` of the generators, for any list `i` of all the edges
without repetition: the order in which the edges are listed does not matter. -/
theorem monomial_eq_weylOrdering_of_bijective [DecidableEq E] {n : ℕ} (i : Fin n → E)
    (hi : Function.Bijective i) (k : E → ℤ) :
    monomial q side k =
      weylOrdering q
        (fun u v => k (i u) * k (i v) *
          Surface.edgeForm side (Pi.single (i u) 1) (Pi.single (i v) 1))
        (fun u => ((gen q side (i u) ^ k (i u) : (ChekhovFock R q side)ˣ) :
          ChekhovFock R q side)) := by
  rw [monomial_eq_e]
  exact e_eq_weylOrdering_of_bijective q side i hi k

/-- The monomials are the basis vectors of the quantum torus. -/
theorem monomial_eq : monomial (R := R) q side = QuantumTorus.e q (Surface.edgeForm side) :=
  funext (monomial_eq_e q side)

/-- The monomial with exponent `0` is the unit. -/
theorem monomial_zero : monomial (R := R) q side 0 = 1 := by
  rw [monomial_eq_e]
  exact QuantumTorus.e_zero

/-- The product of two monomials. -/
theorem monomial_mul_monomial (k l : E → ℤ) :
    monomial q side k * monomial q side l =
      ((q ^ Surface.edgeForm side k l : Rˣ) : R) • monomial q side (k + l) := by
  rw [monomial_eq]
  exact QuantumTorus.e_mul_e k l

/-- Two monomials commute up to the scalar `q ^ (2 * σ k l)`. -/
theorem monomial_mul_comm (k l : E → ℤ) :
    monomial q side k * monomial q side l =
      ((q ^ (2 * Surface.edgeForm side k l) : Rˣ) : R) •
        (monomial q side l * monomial q side k) := by
  have h : Surface.edgeForm side k l - Surface.edgeForm side l k =
      2 * Surface.edgeForm side k l := by
    rw [Surface.edgeForm_antisymm side l k]
    ring
  rw [← h, monomial_eq]
  exact QuantumTorus.e_mul_e_comm k l

/-- The monomials are linearly independent. -/
theorem linearIndependent_monomial : LinearIndependent R (monomial (R := R) q side) := by
  rw [monomial_eq]
  exact QuantumTorus.linearIndependent_e

/-- The monomials span the Chekhov–Fock algebra. -/
theorem span_monomial : Submodule.span R (Set.range (monomial (R := R) q side)) = ⊤ := by
  rw [monomial_eq]
  exact QuantumTorus.span_e

/-- Monomials with different exponents are different, over a nontrivial ring. -/
theorem monomial_injective [Nontrivial R] : Function.Injective (monomial (R := R) q side) := by
  rw [monomial_eq]
  exact QuantumTorus.e_injective

/-- No monomial vanishes, over a nontrivial ring. -/
theorem monomial_ne_zero [Nontrivial R] (k : E → ℤ) : monomial (R := R) q side k ≠ 0 := by
  rw [monomial_eq]
  exact QuantumTorus.e_ne_zero k

/-- Every monomial is a unit. -/
theorem isUnit_monomial (k : E → ℤ) : IsUnit (monomial (R := R) q side k) := by
  rw [monomial_eq]
  exact QuantumTorus.isUnit_e k

/-- When `q ^ 2 = 1` the Chekhov–Fock algebra is commutative. -/
theorem mul_comm_of_sq_eq_one (hq : q ^ 2 = 1) (x y : ChekhovFock R q side) : x * y = y * x := by
  have hx : x ∈ Submodule.span R (Set.range (monomial (R := R) q side)) := by
    rw [span_monomial]
    trivial
  have hy : y ∈ Submodule.span R (Set.range (monomial (R := R) q side)) := by
    rw [span_monomial]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      rw [monomial_mul_comm, zpow_mul, zpow_ofNat, hq, one_zpow, Units.val_one, one_smul]
    · rw [mul_zero, zero_mul]
    · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
    · intro r u _ hu; rw [mul_smul_comm, smul_mul_assoc, hu]
  · rw [mul_zero, zero_mul]
  · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
  · intro r u _ hu; rw [mul_smul_comm, smul_mul_assoc, hu]

section Gen

variable [DecidableEq E]

/-- The generator of an edge is the monomial of its basis weight. -/
theorem coe_gen (i : E) :
    (gen q side i : ChekhovFock R q side) = monomial q side (Pi.single i 1) :=
  (monomial_eq_e q side _).symm

/-- The commutation relation of the generators: `Z i * Z j = q ^ (2 * σ i j) • (Z j * Z i)`, with
`σ i j` the value of the edge form on the basis weights of `i` and `j`. -/
theorem gen_mul_gen (i j : E) :
    (gen q side i : ChekhovFock R q side) * gen q side j =
      ((q ^ (2 * Surface.edgeForm side (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
        ((gen q side j : ChekhovFock R q side) * gen q side i) := by
  rw [coe_gen, coe_gen]
  exact monomial_mul_comm q side _ _

/-- The value of the edge form on the basis weights of two edges `i`, `j` is `a i j - a j i`,
where `a i j` is the number of corners `(f, k)` with `side f (k + 1) = i` and `side f k = j`:
the corners in which `i` comes first counterclockwise and `j` second. -/
theorem edgeForm_single_one_eq_card (i j : E) :
    Surface.edgeForm side (Pi.single i 1) (Pi.single j 1) =
      (Fintype.card {p : F × Fin 3 // side p.1 (p.2 + 1) = i ∧ side p.1 p.2 = j} : ℤ) -
        Fintype.card {p : F × Fin 3 // side p.1 (p.2 + 1) = j ∧ side p.1 p.2 = i} := by
  rw [Surface.edgeForm_apply, Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter,
    Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.single_apply]
  split_ifs <;> simp_all

/-- The commutation relation of the generators with the exponent written as a signed count of
corners: `Z i * Z j = q ^ (2 * (a i j - a j i)) • (Z j * Z i)`, where `a i j` is the number of
corners in which the edge `i` comes first counterclockwise and the edge `j` second. -/
theorem gen_mul_gen_card (i j : E) :
    (gen q side i : ChekhovFock R q side) * gen q side j =
      ((q ^ (2 * ((Fintype.card {p : F × Fin 3 // side p.1 (p.2 + 1) = i ∧ side p.1 p.2 = j} : ℤ) -
          Fintype.card {p : F × Fin 3 // side p.1 (p.2 + 1) = j ∧ side p.1 p.2 = i})) : Rˣ) : R) •
        ((gen q side j : ChekhovFock R q side) * gen q side i) := by
  rw [← edgeForm_single_one_eq_card]
  exact gen_mul_gen q side i j

/-- The powers of the generator of an edge `i` are the monomials with exponents supported at
`i`. -/
theorem coe_gen_zpow (i : E) (n : ℤ) :
    ((gen q side i ^ n : (ChekhovFock R q side)ˣ) : ChekhovFock R q side) =
      monomial q side (Pi.single i n) := by
  rw [monomial_eq_e, coe_gen_zpow_eq_e]

/-- The inverse of the generator of an edge `i` is the monomial with exponent `-1` at `i`. -/
theorem coe_gen_inv (i : E) :
    (((gen q side i)⁻¹ : (ChekhovFock R q side)ˣ) : ChekhovFock R q side) =
      monomial q side (Pi.single i (-1)) := by
  rw [← zpow_neg_one, coe_gen_zpow]

/-- The monomial whose exponent is a sum of weights supported at single edges is the Weyl
quantum ordering of the word formed by the corresponding powers of generators. -/
theorem monomial_eq_weylWord (L : List (E × ℤ)) :
    monomial q side (L.map fun p => (Pi.single p.1 p.2 : E → ℤ)).sum =
      weylWord q
        (fun p p' => p.2 * p'.2 * Surface.edgeForm side (Pi.single p.1 1) (Pi.single p'.1 1))
        (fun p => ((gen q side p.1 ^ p.2 : (ChekhovFock R q side)ˣ) : ChekhovFock R q side))
        L := by
  induction L with
  | nil => rw [List.map_nil, List.sum_nil, monomial_zero, weylWord_nil]
  | cons x L ih =>
    rw [weylWord_cons, ← ih, coe_gen_zpow, monomial_mul_monomial, smul_smul, ← Units.val_mul,
      ← zpow_add, List.map_cons, List.sum_cons]
    have h : Surface.edgeForm side (Pi.single x.1 x.2)
        (L.map fun p => (Pi.single p.1 p.2 : E → ℤ)).sum =
        (L.map fun p' => x.2 * p'.2 *
          Surface.edgeForm side (Pi.single x.1 1) (Pi.single p'.1 1)).sum := by
      rw [map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      exact edgeForm_single_single side x.1 p.1 x.2 p.2
    rw [h, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- The monomial with exponent `∑ u, n u` at the edges `i u` is the Weyl quantum ordering of
the product of the powers `Z (i u) ^ n u` of the generators, for the commutation exponents
`n u * n v * σ (i u) (i v)`. -/
theorem monomial_eq_weylOrdering {l : ℕ} (i : Fin l → E) (n : Fin l → ℤ) :
    monomial q side (∑ u, (Pi.single (i u) (n u) : E → ℤ)) =
      weylOrdering q
        (fun u v => n u * n v * Surface.edgeForm side (Pi.single (i u) 1) (Pi.single (i v) 1))
        (fun u => ((gen q side (i u) ^ n u : (ChekhovFock R q side)ˣ) :
          ChekhovFock R q side)) := by
  have h := monomial_eq_weylWord (R := R) q side ((List.finRange l).map fun u => (i u, n u))
  rw [weylWord_map, List.map_map] at h
  rw [weylOrdering_eq_weylWord, Fin.sum_univ_def]
  exact h

/-- The monomial with exponents `m` at the edge `i` and `n` at the edge `j` in terms of powers
of the generators: `[Z i ^ m * Z j ^ n] = q ^ (-(m * n * σ i j)) • (Z i ^ m * Z j ^ n)`. -/
theorem monomial_single_add_single (i j : E) (m n : ℤ) :
    monomial q side (Pi.single i m + Pi.single j n) =
      ((q ^ (-(m * n * Surface.edgeForm side (Pi.single i 1) (Pi.single j 1))) : Rˣ) : R) •
        (((gen q side i ^ m : (ChekhovFock R q side)ˣ) : ChekhovFock R q side) *
          ((gen q side j ^ n : (ChekhovFock R q side)ˣ) : ChekhovFock R q side)) := by
  rw [coe_gen_zpow, coe_gen_zpow, monomial_mul_monomial, edgeForm_single_single side i j m n,
    smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- Over a nontrivial ring the generators of different edges are different. -/
theorem gen_injective [Nontrivial R] : Function.Injective (gen (R := R) q side) := by
  intro i j h
  have h' : monomial (R := R) q side (Pi.single i 1) = monomial q side (Pi.single j 1) := by
    rw [← coe_gen, ← coe_gen, h]
  have h'' := congrFun (monomial_injective q side h') i
  rw [Pi.single_eq_same] at h''
  by_contra hij
  rw [Pi.single_eq_of_ne hij] at h''
  exact one_ne_zero h''

/-- Integer powers of a unit lie in a subalgebra containing the unit and its inverse. -/
theorem zpow_mem_of_mem {A : Type*} [Ring A] [Algebra R A] (S : Subalgebra R A) (u : Aˣ)
    (hu : (u : A) ∈ S) (hu' : ((u⁻¹ : Aˣ) : A) ∈ S) (n : ℤ) : ((u ^ n : Aˣ) : A) ∈ S := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact pow_mem hu m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem hu' (m + 1)

/-- When there are finitely many edges, the generators and their inverses generate the
Chekhov–Fock algebra. -/
theorem adjoin_gen [Finite E] :
    Algebra.adjoin R
      (Set.range (fun i => (gen q side i : ChekhovFock R q side)) ∪
        Set.range fun i => (((gen q side i)⁻¹ : (ChekhovFock R q side)ˣ) :
          ChekhovFock R q side)) = ⊤ := by
  cases nonempty_fintype E
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span R (Set.range (monomial (R := R) q side)) := by
    rw [span_monomial]
    trivial
  rw [← Subalgebra.mem_toSubmodule]
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨k, rfl⟩
  change monomial q side k ∈ Algebra.adjoin R _
  have hk : k = ((Finset.univ.toList.map fun i => (i, k i)).map
      fun p : E × ℤ => (Pi.single p.1 p.2 : E → ℤ)).sum := by
    rw [List.map_map]
    exact ((Finset.sum_map_toList Finset.univ fun i => (Pi.single i (k i) : E → ℤ)).trans
      (Finset.univ_sum_single k)).symm
  rw [hk, monomial_eq_weylWord, weylWord]
  refine Subalgebra.smul_mem _ (list_prod_mem ?_) _
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
  exact zpow_mem_of_mem _ (gen q side p.1)
    (Algebra.subset_adjoin (Or.inl ⟨p.1, rfl⟩)) (Algebra.subset_adjoin (Or.inr ⟨p.1, rfl⟩)) p.2

end Gen

section Presentation

variable {B : Type*} [Ring B] [Algebra R B] [DecidableEq E]

/-- The Chekhov–Fock algebra of finitely many edges maps to any algebra with units `u i`
satisfying the relations `u i * u j = q ^ (2 * σ i j) • (u j * u i)`, by an algebra map sending
the generator of every edge `i` to `u i`. -/
theorem exists_algHom_gen [Fintype E] (u : E → Bˣ)
    (hu : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * Surface.edgeForm side (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
        ((u j : B) * u i)) :
    ∃ φ : ChekhovFock R q side →ₐ[R] B, ∀ i, φ (gen q side i) = u i :=
  QuantumTorus.exists_algHom_single q (Surface.edgeForm side)
    (fun a b => Surface.edgeForm_antisymm side b a) u hu

/-- Two algebra maps out of the Chekhov–Fock algebra of finitely many edges that agree on the
generators are equal. -/
theorem algHom_ext_gen [Finite E] {φ ψ : ChekhovFock R q side →ₐ[R] B}
    (h : ∀ i, φ (gen q side i) = ψ (gen q side i)) : φ = ψ := by
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_gen q side) ?_
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact h i
  · have h' : Units.map (φ : ChekhovFock R q side →* B) (gen q side i) =
        Units.map (ψ : ChekhovFock R q side →* B) (gen q side i) := Units.ext (h i)
    have h'' := congrArg (fun v : Bˣ => ((v⁻¹ : Bˣ) : B)) h'
    simp only [← map_inv, Units.coe_map] at h''
    exact h''

/-- The presentation of the Chekhov–Fock algebra of finitely many edges: for units `u i` of an
algebra `B` with `u i * u j = q ^ (2 * σ i j) • (u j * u i)` there is exactly one algebra map to
`B` sending the generator of every edge `i` to `u i`. -/
theorem existsUnique_algHom_gen [Fintype E] (u : E → Bˣ)
    (hu : ∀ i j, (u i : B) * u j =
      ((q ^ (2 * Surface.edgeForm side (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
        ((u j : B) * u i)) :
    ∃! φ : ChekhovFock R q side →ₐ[R] B, ∀ i, φ (gen q side i) = u i := by
  obtain ⟨φ, hφ⟩ := exists_algHom_gen q side u hu
  exact ⟨φ, hφ, fun ψ hψ => algHom_ext_gen q side fun i => (hψ i).trans (hφ i).symm⟩

/-- The Chekhov–Fock algebra depends only on the square of its parameter: for two units with the
same square there is an isomorphism sending the generator of every edge to the generator of the
same edge. -/
theorem exists_algEquiv_of_sq_eq [Fintype E] {q q' : Rˣ} (h : q ^ 2 = q' ^ 2) :
    ∃ φ : ChekhovFock R q side ≃ₐ[R] ChekhovFock R q' side,
      ∀ i, φ (gen q side i) = gen q' side i := by
  have key : ∀ {p p' : Rˣ}, p ^ 2 = p' ^ 2 → ∀ i j,
      (gen p' side i : ChekhovFock R p' side) * gen p' side j =
        ((p ^ (2 * Surface.edgeForm side (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
          ((gen p' side j : ChekhovFock R p' side) * gen p' side i) := by
    intro p p' hp i j
    rw [zpow_mul, zpow_ofNat, hp, ← zpow_ofNat, ← zpow_mul]
    exact gen_mul_gen p' side i j
  obtain ⟨φ, hφ⟩ := exists_algHom_gen q side (gen q' side) (key h)
  obtain ⟨ψ, hψ⟩ := exists_algHom_gen q' side (gen q side) (key h.symm)
  refine ⟨AlgEquiv.ofAlgHom φ ψ (algHom_ext_gen q' side fun i => ?_)
    (algHom_ext_gen q side fun i => ?_), hφ⟩
  · rw [AlgHom.comp_apply, hψ, hφ, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hφ, hψ, AlgHom.id_apply]

end Presentation

/-- A monomial with a balanced exponent lies in the balanced subalgebra. -/
theorem monomial_mem_balanced {k : E → ℤ} (hk : k ∈ Surface.balancedExponents side) :
    monomial (R := R) q side k ∈ balanced q side := by
  rw [monomial_eq_e]
  exact QuantumTorus.e_mem_latticeSubalgebra hk

/-- Over a nontrivial ring, a monomial lies in the balanced subalgebra exactly when its exponent
is balanced. -/
theorem monomial_mem_balanced_iff [Nontrivial R] {k : E → ℤ} :
    monomial (R := R) q side k ∈ balanced q side ↔ k ∈ Surface.balancedExponents side := by
  rw [monomial_eq_e]
  exact QuantumTorus.e_mem_latticeSubalgebra_iff

/-- The balanced subalgebra is the span of the monomials with balanced exponents. -/
theorem mem_balanced_iff {x : ChekhovFock R q side} :
    x ∈ balanced q side ↔
      x ∈ Submodule.span R
        (monomial (R := R) q side '' (Surface.balancedExponents side : Set (E → ℤ))) := by
  rw [monomial_eq]
  exact Iff.rfl

/-- The balanced subalgebra as a quantum torus: the quantum torus of the lattice of balanced
exponents, with the restricted edge form, is the balanced subalgebra. -/
noncomputable def balancedEquiv (ω : Rˣ) (side : F → Fin 3 → E) :
    QuantumTorus R ω (((Surface.edgeForm side).compl₂
      (Surface.balancedExponents side).subtype).comp (Surface.balancedExponents side).subtype) ≃ₐ[R]
      balanced ω side :=
  QuantumTorus.latticeEquiv ω (Surface.edgeForm side) (Surface.balancedExponents side)

/-- `balancedEquiv` sends the generator of a balanced exponent to its monomial. -/
theorem coe_balancedEquiv_e (k : Surface.balancedExponents side) :
    (balancedEquiv (R := R) q side (QuantumTorus.e q _ k) : ChekhovFock R q side) =
      monomial q side (k : E → ℤ) := by
  rw [monomial_eq_e]
  exact QuantumTorus.coe_latticeEquiv_e _ k

/-- `squareHom` sends the monomial with exponent `k` to the monomial with exponent `2 • k`. -/
theorem squareHom_monomial (k : E → ℤ) :
    squareHom q side (monomial (R := R) (q ^ 4) side k) = monomial q side (2 • k) := by
  rw [monomial_eq_e, monomial_eq_e]
  exact QuantumTorus.lift_e _ _ _ k

/-- `squareHom` sends the generator of an edge to the square of the generator of that edge. -/
theorem squareHom_gen [DecidableEq E] (i : E) :
    squareHom q side (gen (R := R) (q ^ 4) side i) = (gen q side i : ChekhovFock R q side) ^ 2 := by
  have h : (2 : ℕ) • (Pi.single i 1 : E → ℤ) = Pi.single i ((2 : ℕ) : ℤ) := by
    rw [← Pi.single_smul, nsmul_eq_mul, mul_one]
  rw [coe_gen, squareHom_monomial, h, ← coe_gen_zpow, zpow_natCast, Units.val_pow_eq_pow_val]

/-- `squareHom` sends the inverse of the generator of an edge to the square of the inverse of the
generator of that edge. -/
theorem squareHom_gen_inv [DecidableEq E] (i : E) :
    squareHom q side (((gen (R := R) (q ^ 4) side i)⁻¹ : (ChekhovFock R (q ^ 4) side)ˣ) :
        ChekhovFock R (q ^ 4) side) =
      (((gen q side i)⁻¹ : (ChekhovFock R q side)ˣ) : ChekhovFock R q side) ^ 2 := by
  have h : (2 : ℕ) • (Pi.single i (-1) : E → ℤ) = Pi.single i (-2) := by
    rw [← Pi.single_smul]
    rfl
  rw [coe_gen_inv, squareHom_monomial, h, ← coe_gen_zpow, ← Units.val_pow_eq_pow_val, inv_pow,
    ← zpow_natCast, ← zpow_neg]
  rfl

/-- When there are finitely many edges, the image of `squareHom` is the subalgebra generated by
the squares of the generators and of their inverses. -/
theorem range_squareHom_eq_adjoin [DecidableEq E] [Finite E] :
    (squareHom q side : ChekhovFock R (q ^ 4) side →ₐ[R] ChekhovFock R q side).range =
      Algebra.adjoin R
        (Set.range (fun i => (gen q side i : ChekhovFock R q side) ^ 2) ∪
          Set.range fun i => (((gen q side i)⁻¹ : (ChekhovFock R q side)ˣ) :
            ChekhovFock R q side) ^ 2) := by
  rw [← Algebra.map_top, ← adjoin_gen (q ^ 4) side, AlgHom.map_adjoin, Set.image_union,
    ← Set.range_comp, ← Set.range_comp]
  congr 2
  · congr 1
    funext i
    exact squareHom_gen q side i
  · congr 1
    funext i
    exact squareHom_gen_inv q side i

/-- `squareHom` is injective. -/
theorem squareHom_injective : Function.Injective (squareHom (R := R) q side) :=
  QuantumTorus.injective_of_forall_e (squareHom (R := R) q side).toLinearMap (fun k => 2 • k)
    (fun k l h => by
      funext i
      have hi := congrFun h i
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hi
      omega)
    (fun k => by
      have h := squareHom_monomial (R := R) q side k
      rw [monomial_eq_e, monomial_eq_e] at h
      exact h)

/-- The image of `squareHom` is the span of the monomials with even exponents. -/
theorem mem_range_squareHom_iff {x : ChekhovFock R q side} :
    x ∈ (squareHom (R := R) q side).range ↔
      x ∈ Submodule.span R (Set.range fun k : E → ℤ => monomial (R := R) q side (2 • k)) := by
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ∈ Submodule.span R (Set.range (monomial (R := R) (q ^ 4) side)) := by
      rw [span_monomial]
      trivial
    change squareHom q side y ∈ _
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩
      rw [squareHom_monomial]
      exact Submodule.subset_span ⟨k, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ _ hu
  · intro hx
    rw [← Subalgebra.mem_toSubmodule]
    refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨k, rfl⟩
    exact ⟨monomial (q ^ 4) side k, squareHom_monomial q side k⟩

/-- The image of `squareHom` lies in the balanced subalgebra. -/
theorem range_squareHom_le_balanced : (squareHom (R := R) q side).range ≤ balanced q side := by
  intro x hx
  rw [mem_range_squareHom_iff] at hx
  rw [← Subalgebra.mem_toSubmodule]
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨k, rfl⟩
  refine monomial_mem_balanced q side ?_
  intro f
  refine ⟨k (side f 0) + k (side f 1) + k (side f 2), ?_⟩
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Over a nontrivial ring, a monomial lies in the span of a set of monomials only if its
exponent belongs to the set of their exponents. -/
theorem monomial_mem_span_image_iff [Nontrivial R] {S : Set (E → ℤ)} {k : E → ℤ} :
    monomial (R := R) q side k ∈ Submodule.span R (monomial (R := R) q side '' S) ↔ k ∈ S := by
  constructor
  · intro h
    by_contra hk
    exact (linearIndependent_monomial q side).notMem_span_image hk h
  · intro h
    exact Submodule.subset_span ⟨k, h, rfl⟩

/-- The square of the generator of an edge lies in the balanced subalgebra. -/
theorem gen_sq_mem_balanced [DecidableEq E] (i : E) :
    (gen q side i : ChekhovFock R q side) ^ 2 ∈ balanced q side := by
  rw [← squareHom_gen]
  exact range_squareHom_le_balanced q side ⟨_, rfl⟩

/-- The Frobenius homomorphism of Chekhov–Fock algebras: for every natural number `N` there is an
algebra homomorphism from the algebra with parameter `q ^ N ^ 2` to the algebra with parameter
`q` sending the generator of every edge to the `N`-th power of the generator of the same edge. -/
theorem exists_algHom_gen_pow [DecidableEq E] (N : ℕ) :
    ∃ φ : ChekhovFock R (q ^ N ^ 2) side →ₐ[R] ChekhovFock R q side,
      ∀ i : E, φ (gen (q ^ N ^ 2) side i) = (gen q side i : ChekhovFock R q side) ^ N := by
  have hmul : ∀ k l : E → ℤ,
      QuantumTorus.e q (Surface.edgeForm side) (N • k) * QuantumTorus.e q _ (N • l) =
        (((q ^ N ^ 2) ^ Surface.edgeForm side k l : Rˣ) : R) •
          QuantumTorus.e q (Surface.edgeForm side) (N • (k + l)) := by
    intro k l
    have h : Surface.edgeForm side (N • k) (N • l) =
        ((N ^ 2 : ℕ) : ℤ) * Surface.edgeForm side k l := by
      rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, smul_smul]
      simp [sq]
    rw [QuantumTorus.e_mul_e, h, smul_add, ← zpow_natCast q (N ^ 2), ← zpow_mul]
  refine ⟨QuantumTorus.lift (fun k => QuantumTorus.e q (Surface.edgeForm side) (N • k)) hmul
    (by rw [smul_zero]; exact QuantumTorus.e_zero), fun i => ?_⟩
  have h : N • (Pi.single i 1 : E → ℤ) = Pi.single i (N : ℤ) := by
    rw [← Pi.single_smul, nsmul_eq_mul, mul_one]
  rw [coe_gen, monomial_eq_e, QuantumTorus.lift_e, h, ← monomial_eq_e, ← coe_gen_zpow,
    zpow_natCast, Units.val_pow_eq_pow_val]

/-- When every edge is a side of the triangles an even number of times, as for the faces of an
ideal triangulation of a surface without boundary, where every edge is a side twice, the edge form
takes an even value on a balanced weight and any weight. -/
theorem even_edgeForm_of_mem_balancedExponents
    (hside : ∀ e : E, Even (Nat.card {p : F × Fin 3 // side p.1 p.2 = e}))
    {k : E → ℤ} (hk : k ∈ Surface.balancedExponents side) (l : E → ℤ) :
    Even (Surface.edgeForm side k l) := by
  classical
  have h1 : Surface.edgeForm side k l =
      ∑ f, (k (side f 0) + k (side f 1) + k (side f 2)) *
          (l (side f 0) + l (side f 1) + l (side f 2)) -
        ∑ p : F × Fin 3, k (side p.1 p.2) * l (side p.1 p.2) -
        2 * ∑ f, (k (side f 0) * l (side f 1) + k (side f 1) * l (side f 2) +
          k (side f 2) * l (side f 0)) := by
    rw [Surface.edgeForm_apply, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h01 : (0 : Fin 3) + 1 = 1 := rfl
    have h12 : (1 : Fin 3) + 1 = 2 := rfl
    have h20 : (2 : Fin 3) + 1 = 0 := rfl
    rw [h01, h12, h20]
    ring
  rw [h1]
  refine Even.sub (Even.sub ?_ ?_) (even_two_mul _)
  · exact Finset.even_sum _ fun f _ => (hk f).mul_right _
  · rw [Finset.sum_comp (fun e => k e * l e) (fun p : F × Fin 3 => side p.1 p.2)]
    refine Finset.even_sum _ fun e _ => ?_
    have hcard :
        Even (Finset.card {p ∈ (Finset.univ : Finset (F × Fin 3)) | side p.1 p.2 = e}) := by
      have := hside e
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    obtain ⟨m, hm⟩ := hcard
    rw [hm, add_smul]
    exact ⟨_, rfl⟩

/-- When every edge is a side of the triangles an even number of times, as for the faces of an
ideal triangulation of a surface without boundary, and `q ^ 4 = 1`, every element of the balanced
subalgebra commutes with every element of the Chekhov–Fock algebra; in particular the balanced
subalgebra is commutative. -/
theorem mul_comm_of_mem_balanced
    (hside : ∀ e : E, Even (Nat.card {p : F × Fin 3 // side p.1 p.2 = e})) (hq : q ^ 4 = 1)
    {x : ChekhovFock R q side} (hx : x ∈ balanced q side) (y : ChekhovFock R q side) :
    x * y = y * x := by
  rw [mem_balanced_iff] at hx
  have hy : y ∈ Submodule.span R (Set.range (monomial (R := R) q side)) := by
    rw [span_monomial]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, hk, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      obtain ⟨m, hm⟩ := even_edgeForm_of_mem_balancedExponents side hside hk l
      have h4 : 2 * Surface.edgeForm side k l = 4 * m := by rw [hm]; ring
      rw [monomial_mul_comm, h4, zpow_mul, zpow_ofNat, hq, one_zpow, Units.val_one, one_smul]
    · rw [mul_zero, zero_mul]
    · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
    · intro r u _ hu; rw [mul_smul_comm, smul_mul_assoc, hu]
  · rw [mul_zero, zero_mul]
  · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
  · intro r u _ hu; rw [mul_smul_comm, smul_mul_assoc, hu]

/-- The Chekhov–Fock algebra inside the algebra of the triangles cut apart. Let every side of
every triangle be an edge of its own. When every edge is a side, there is an injective algebra
homomorphism from the Chekhov–Fock algebra of `side` into that of the triangles cut apart which
sends the monomial of a weight `k` to the monomial of the weight assigning to every side the value
of `k` on its edge; so the generator of an edge goes to the Weyl ordered product of the
generators of the sides lying on it. -/
theorem exists_injective_algHom_split (hside : ∀ e : E, ∃ f k, side f k = e) :
    ∃ φ : ChekhovFock R q side →ₐ[R] ChekhovFock R q (fun (f : F) (k : Fin 3) => (f, k)),
      Function.Injective φ ∧ ∀ k : E → ℤ, φ (monomial q side k) =
        monomial q (fun (f : F) (k : Fin 3) => (f, k)) fun p => k (side p.1 p.2) := by
  let ψ : (E → ℤ) →+ (F × Fin 3 → ℤ) :=
    { toFun := fun k p => k (side p.1 p.2)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h : ∀ a b : E → ℤ,
      Surface.edgeForm (fun (f : F) (k : Fin 3) => (f, k)) (ψ a) (ψ b) =
        Surface.edgeForm side a b := fun _ _ => rfl
  have hψ : Function.Injective ψ := by
    intro a b hab
    funext e
    obtain ⟨f, k, rfl⟩ := hside e
    exact congrFun hab (f, k)
  refine ⟨QuantumTorus.map ψ h, QuantumTorus.map_injective ψ h hψ, fun k => ?_⟩
  rw [monomial_eq_e, monomial_eq_e]
  exact QuantumTorus.map_e ψ h k

end ChekhovFock

end Skein
