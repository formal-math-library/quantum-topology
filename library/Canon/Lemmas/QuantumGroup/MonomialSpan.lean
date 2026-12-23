/-
The pieces of given degree of the positive and the negative part of a quantum group: spans of
monomials in the generators.
-/
import Canon.Lemmas.QuantumGroup.PBW.Commute
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# Spans of monomials of a given degree

For a family `x` of elements of the quantum group `U_q(𝔤)` of the root lattice, indexed by the
simple roots, `Uq.monomialSpan k q C x ν` is the span of the products `x_{i₁} ⋯ x_{iₙ}` with
`α_{i₁} + ⋯ + α_{iₙ} = ν`.  For `x = E` it is the piece `U⁺_ν` of the positive part, for `x = F`
the piece `U⁻_ν` of the negative part.

* `Uq.monomialSpan_zero`, `Uq.monomialSpan_root`, `Uq.monomialSpan_eq_bot`: the pieces of degree
  zero, of the degree of a simple root and of a degree outside the positive cone.
* `Uq.K_mul_of_mem_monomialSpan_E`, `Uq.K_mul_of_mem_monomialSpan_F`: `K_μ` commutes with the
  pieces `U^±_ν` up to the scalar `q^(±(μ, ν))`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- The span of the monomials of degree `ν` in a family `x` of elements of `U_q(𝔤)` indexed by
the simple roots: the products `x_{i₁} ⋯ x_{iₙ}` with `α_{i₁} + ⋯ + α_{iₙ} = ν` in the root
lattice.  For `x = E` this is the piece `U⁺_ν` of degree `ν` of the positive part, for `x = F`
the piece `U⁻_ν` of degree `-ν` of the negative part; it is zero unless `ν` is a sum of simple
roots. -/
noncomputable def monomialSpan (x : I → Uq k q (RootDatum.rootLattice C)) (ν : I →₀ ℤ) :
    Submodule k (Uq k q (RootDatum.rootLattice C)) :=
  Submodule.span k {u | ∃ l : List I,
    (l.map (RootDatum.rootLattice C).root).sum = ν ∧ u = (l.map x).prod}

variable {k q C}

/-- The degree of a word is not negative. -/
theorem sum_map_root_nonneg (l : List I) : 0 ≤ (l.map (RootDatum.rootLattice C).root).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    refine add_nonneg ?_ ih
    rw [LatticeDatum.rootLattice_root]
    exact Finsupp.single_nonneg.mpr zero_le_one

/-- The height of the degree of a word is its length. -/
theorem height_list_sum_map_root (l : List I) :
    height ((l.map (RootDatum.rootLattice C).root).sum) = l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, height_root, List.length_cons]
    push_cast
    ring

/-- Only the empty word has degree zero. -/
theorem eq_nil_of_sum_map_root_eq_zero {l : List I}
    (h : (l.map (RootDatum.rootLattice C).root).sum = 0) : l = [] := by
  have h1 := height_list_sum_map_root (C := C) l
  rw [h, map_zero] at h1
  exact List.length_eq_zero_iff.mp (by exact_mod_cast h1.symm)

/-- Only the word `i` has the degree of the simple root `α_i`. -/
theorem eq_singleton_of_sum_map_root_eq_root {l : List I} {i : I}
    (h : (l.map (RootDatum.rootLattice C).root).sum = (RootDatum.rootLattice C).root i) :
    l = [i] := by
  have h1 := height_list_sum_map_root (C := C) l
  rw [h, height_root] at h1
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp (by exact_mod_cast h1.symm)
  rw [List.map_singleton, List.sum_singleton, LatticeDatum.rootLattice_root,
    LatticeDatum.rootLattice_root] at h
  rw [(Finsupp.single_left_injective one_ne_zero) h]

/-- The piece of degree zero is spanned by `1`. -/
theorem monomialSpan_zero (x : I → Uq k q (RootDatum.rootLattice C)) :
    monomialSpan k q C x 0 = Submodule.span k {1} := by
  unfold monomialSpan
  congr 1
  ext u
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [eq_nil_of_sum_map_root_eq_zero hl]
    simp
  · intro hu
    exact ⟨[], by simp, by simpa using hu⟩

/-- The piece of the degree of a simple root `α_i` is spanned by `x_i`. -/
theorem monomialSpan_root (x : I → Uq k q (RootDatum.rootLattice C)) (i : I) :
    monomialSpan k q C x ((RootDatum.rootLattice C).root i) = Submodule.span k {x i} := by
  unfold monomialSpan
  congr 1
  ext u
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [eq_singleton_of_sum_map_root_eq_root hl]
    simp
  · intro hu
    exact ⟨[i], by simp, by simpa using hu⟩

/-- The piece of a degree outside the positive cone is zero. -/
theorem monomialSpan_eq_bot (x : I → Uq k q (RootDatum.rootLattice C)) {ν : I →₀ ℤ}
    (hν : ¬ 0 ≤ ν) : monomialSpan k q C x ν = ⊥ := by
  unfold monomialSpan
  rw [Submodule.span_eq_bot]
  rintro u ⟨l, hl, rfl⟩
  exact absurd (hl ▸ sum_map_root_nonneg l) hν

/-- `K_μ` commutes with a monomial in the `E_i` up to the power of `q` given by its degree. -/
theorem K_mul_prod_map_E (μ : I →₀ ℤ) (l : List I) :
    K k q (RootDatum.rootLattice C) μ * (l.map (E k q (RootDatum.rootLattice C))).prod =
      ((q ^ ((l.map (RootDatum.rootLattice C).root).sum.sum fun j n =>
        n * (RootDatum.rootLattice C).pairing j μ) : kˣ) : k) •
        ((l.map (E k q (RootDatum.rootLattice C))).prod * K k q (RootDatum.rootLattice C) μ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, ← mul_assoc, List.map_cons, List.sum_cons,
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      LatticeDatum.rootLattice_root, Finsupp.sum_single_index (zero_mul _), one_mul, zpow_add,
      Units.val_mul]

/-- `K_μ` commutes with a monomial in the `F_i` up to the power of `q` given by its degree. -/
theorem K_mul_prod_map_F (μ : I →₀ ℤ) (l : List I) :
    K k q (RootDatum.rootLattice C) μ * (l.map (F k q (RootDatum.rootLattice C))).prod =
      ((q ^ (-(l.map (RootDatum.rootLattice C).root).sum.sum fun j n =>
        n * (RootDatum.rootLattice C).pairing j μ) : kˣ) : k) •
        ((l.map (F k q (RootDatum.rootLattice C))).prod * K k q (RootDatum.rootLattice C) μ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, ← mul_assoc, List.map_cons, List.sum_cons,
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      LatticeDatum.rootLattice_root, Finsupp.sum_single_index (zero_mul _), one_mul, neg_add,
      zpow_add, Units.val_mul]

/-- `K_μ y = q^(μ, ν) y K_μ` for `y` in the piece `U⁺_ν`. -/
theorem K_mul_of_mem_monomialSpan_E (μ : I →₀ ℤ) {ν : I →₀ ℤ}
    {y : Uq k q (RootDatum.rootLattice C)}
    (hy : y ∈ monomialSpan k q C (E k q (RootDatum.rootLattice C)) ν) :
    K k q (RootDatum.rootLattice C) μ * y =
      ((q ^ (ν.sum fun j n => n * (RootDatum.rootLattice C).pairing j μ) : kˣ) : k) •
        (y * K k q (RootDatum.rootLattice C) μ) := by
  induction hy using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, hl, rfl⟩ := hu
    rw [K_mul_prod_map_E, hl]
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add, hu, hv, add_mul, smul_add]
  | smul c u _ hu => rw [mul_smul_comm, hu, smul_mul_assoc, smul_comm]

/-- `K_μ x = q^(-(μ, ν)) x K_μ` for `x` in the piece `U⁻_ν`. -/
theorem K_mul_of_mem_monomialSpan_F (μ : I →₀ ℤ) {ν : I →₀ ℤ}
    {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ monomialSpan k q C (F k q (RootDatum.rootLattice C)) ν) :
    K k q (RootDatum.rootLattice C) μ * x =
      ((q ^ (-ν.sum fun j n => n * (RootDatum.rootLattice C).pairing j μ) : kˣ) : k) •
        (x * K k q (RootDatum.rootLattice C) μ) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, hl, rfl⟩ := hu
    rw [K_mul_prod_map_F, hl]
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add, hu, hv, add_mul, smul_add]
  | smul c u _ hu => rw [mul_smul_comm, hu, smul_mul_assoc, smul_comm]

end Uq

end QuantumGroup
