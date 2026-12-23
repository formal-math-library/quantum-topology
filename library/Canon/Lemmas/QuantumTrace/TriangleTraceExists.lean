/-
Algebra maps on the stated skein algebra of an ideal triangle that are given on the corner arcs.
-/
import Canon.Lemmas.QuantumTrace.CornerArcExists
import Canon.Lemmas.QuantumTrace.TriangleCornerTensor
import Canon.Lemmas.QuantumTrace.TriangleIso
import Canon.Lemmas.QuantumTrace.TrianglePresentation
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Skein.StatedAlgebra

/-!
# Algebra maps on the skein algebra of a triangle and the corner arcs

Lê's presented algebra of the ideal triangle has the twelve generators `α_k(ε, ε')`, the corner
arcs, and the stated skein algebra of an ideal triangle is this algebra
(`Skein.StatedSkein.exists_algEquiv_triangleAlgebra`).  This file collects what the relations
say about an algebra map that is prescribed on some of the corner arcs.

## Main results

* `Skein.TriangleAlgebra.algHom_ext_of_ne`: two algebra maps on the presented algebra that agree
  on the nine generators with other states than `(+, -)` are equal.
* `Skein.TriangleAlgebra.algebraMap_pow_sixteen_of_gen_pos_neg`: an algebra map on the presented
  algebra that sends the three generators with the states `(+, -)` to `0` exists only if
  `r ^ 16 = 1` in its target.
* `Skein.ChekhovFock.balancedInv`: the involution of the balanced Chekhov–Fock algebra that
  inverts the monomials.
* `Skein.ChekhovFock.transposeOp`: the Chekhov–Fock algebra at `q⁻¹` is the opposite of the
  Chekhov–Fock algebra at `q`, through the map that keeps the monomials.
* `Skein.exists_algHom_cornerValue`: on the stated skein algebra of a smooth ideal triangle, at
  the parameter `r`, there is an algebra map to the balanced Chekhov–Fock algebra at `r` with
  the corner values on the twelve corner arcs.
* `Skein.existsUnique_algHom_triangleValues`: there is exactly one such algebra map that sends
  the arcs with the states `(-, +)` to `0` and the arcs with equal states `ε` at the two ends to
  the monomials with the exponent `ε` on the two edges that the arc meets.
* `Skein.existsUnique_algHom_triangleValues_neg`: there is also exactly one algebra map that
  sends the arcs with the states `(-, +)` to `0` and the arcs with equal states to the inverse
  monomials.
* `Skein.coe_apply_eq_cornerValue_of_triangleValues`: these values force the values on all the
  twelve corner arcs.
-/

open MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace TriangleAlgebra

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The generators with the states `(+, -)` are redundant**: by relation (44), `r ^ 5` times
the generator `α_{k+2}(+, -)` is a combination of products of generators with other states. -/
theorem gen_pos_neg (k : Fin 3) :
    ((r ^ 5 : Rˣ) : R) • gen R r (k + 2, 1, -1) =
      ((r ^ 4 : Rˣ) : R) • (gen R r (k, 1, 1) * gen R r (k + 1, -1, -1)) -
        gen R r (k, -1, 1) * gen R r (k + 1, -1, 1) := by
  rw [gen_mul_gen_third R r k 1 (-1), sub_sub_cancel]

/-- Two algebra maps on the presented algebra that agree on the nine generators with other
states than `(+, -)` are equal. -/
theorem algHom_ext_of_ne {B : Type*} [Ring B] [Algebra R B] {φ ψ : TriangleAlgebra R r →ₐ[R] B}
    (h : ∀ (k : Fin 3) (ε ε' : ℤˣ), ¬ (ε = 1 ∧ ε' = -1) →
      φ (gen R r (k, ε, ε')) = ψ (gen R r (k, ε, ε'))) : φ = ψ := by
  refine algHom_ext fun g => ?_
  obtain ⟨k, ε, ε'⟩ := g
  by_cases hε : ε = 1 ∧ ε' = -1
  · obtain ⟨rfl, rfl⟩ := hε
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, k = j + 2 := ⟨k + 1, by omega⟩
    have key : ∀ χ : TriangleAlgebra R r →ₐ[R] B, χ (gen R r (j + 2, 1, -1)) =
        ((r⁻¹ ^ 5 : Rˣ) : R) • (((r ^ 4 : Rˣ) : R) •
          (χ (gen R r (j, 1, 1)) * χ (gen R r (j + 1, -1, -1))) -
            χ (gen R r (j, -1, 1)) * χ (gen R r (j + 1, -1, 1))) := by
      intro χ
      have h1 := congrArg χ (gen_pos_neg (R := R) (r := r) j)
      simp only [map_smul, map_sub, map_mul] at h1
      rw [← h1, smul_smul, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, one_smul]
    rw [key φ, key ψ, h j 1 1 (by decide), h (j + 1) (-1) (-1) (by decide),
      h j (-1) 1 (by decide), h (j + 1) (-1) 1 (by decide)]
  · exact h k ε ε' hε

/-- **The generators with the states `(+, -)` cannot all be sent to `0`.**  If an algebra map on
the presented algebra sends the three generators `α_k(+, -)` to `0`, then `r ^ 16 = 1` in its
target.  Indeed the images `a k` of the `α_k(+, +)` are then invertible, with the images of the
`α_k(-, -)` as inverses, the images of the `α_k(-, +)` are `-r⁻⁵ a_{k+1}⁻¹ a_{k+2}`, and
relations (41) and (44) give `a 1⁻¹ a 0 = r ^ 16 • a 1⁻¹ a 0`. -/
theorem algebraMap_pow_sixteen_of_gen_pos_neg {B : Type*} [Ring B] [Algebra R B]
    (φ : TriangleAlgebra R r →ₐ[R] B) (h : ∀ k : Fin 3, φ (gen R r (k, 1, -1)) = 0) :
    algebraMap R B ((r ^ 16 : Rˣ) : R) = 1 := by
  set a : Fin 3 → B := fun k => φ (gen R r (k, 1, 1)) with ha
  set b : Fin 3 → B := fun k => φ (gen R r (k, -1, -1)) with hb
  set x : Fin 3 → B := fun k => φ (gen R r (k, -1, 1)) with hx
  have hab : ∀ k, a k * b k = 1 := by
    intro k
    have h1 := congrArg φ (gen_mul_gen_first R r k 1 (-1))
    rw [map_mul, h k, mul_zero, map_sub, map_smul, map_mul, AlgHom.commutes, cup_one_neg_one,
      ← Units.val_mul, Algebra.algebraMap_eq_smul_one, eq_comm, sub_eq_zero] at h1
    have e : r ^ 5 * r⁻¹ = r ^ 4 := by
      rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one]
    rw [e] at h1
    exact (Units.isUnit (r ^ 4)).smul_left_cancel.1 h1
  have hba : ∀ k, b k * a k = 1 := by
    intro k
    have h1 := congrArg φ (gen_mul_gen_first R r k (-1) 1)
    rw [map_mul, map_sub, map_smul, map_mul, h k, zero_mul, smul_zero, zero_sub, AlgHom.commutes,
      cup_neg_one_one, mul_neg, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one, map_neg,
      map_one, neg_neg] at h1
    exact h1
  have hx3 : ∀ k, ((r ^ 5 : Rˣ) : R) • x (k + 2) = -(b k * a (k + 1)) := by
    intro k
    have h1 := congrArg φ (gen_mul_gen_third R r k (-1) 1)
    rw [map_mul, map_sub, map_smul, map_mul, h k, zero_mul, smul_zero, zero_sub, map_smul] at h1
    change b k * a (k + 1) = -(((r ^ 5 : Rˣ) : R) • x (k + 2)) at h1
    rw [h1, neg_neg]
  have hx4 : ∀ k, x k * x (k + 1) = ((r ^ 4 : Rˣ) : R) • (a k * b (k + 1)) := by
    intro k
    have h1 := congrArg φ (gen_mul_gen_third R r k 1 (-1))
    rw [map_mul, map_sub, map_smul, map_mul, map_smul, h (k + 2), smul_zero, sub_zero] at h1
    exact h1
  have hex : ∀ k, a (k + 1) * a k = ((r ^ 2 : Rˣ) : R) • (a k * a (k + 1)) := by
    intro k
    have h1 := congrArg φ (gen_mul_gen_exchange R r k 1 1 1 1)
    rw [map_mul, map_sub, map_smul, map_mul, cup_self, mul_zero, zero_smul, map_zero,
      sub_zero] at h1
    exact h1
  have h0 : ((r ^ 5 : Rˣ) : R) • x 0 = -(b 1 * a 2) := hx3 1
  have h1 : ((r ^ 5 : Rˣ) : R) • x 1 = -(b 2 * a 0) := hx3 2
  have h4 : x 0 * x 1 = ((r ^ 4 : Rˣ) : R) • (a 0 * b 1) := hx4 0
  have he : a 1 * a 0 = ((r ^ 2 : Rˣ) : R) • (a 0 * a 1) := hex 0
  have s1 : b 1 * a 0 = ((r ^ 14 : Rˣ) : R) • (a 0 * b 1) := by
    have e1 : (((r ^ 5 : Rˣ) : R) • x 0) * (((r ^ 5 : Rˣ) : R) • x 1) = b 1 * a 0 := by
      rw [h0, h1, neg_mul_neg, mul_assoc, ← mul_assoc (a 2), hab 2, one_mul]
    rw [← e1, smul_mul_smul_comm, h4, smul_smul, ← Units.val_mul, ← Units.val_mul]
    congr 2
    rw [← pow_add, ← pow_add]
  have s2 : a 0 * b 1 = ((r ^ 2 : Rˣ) : R) • (b 1 * a 0) := by
    have e2 : b 1 * (a 1 * a 0) * b 1 = a 0 * b 1 := by
      rw [← mul_assoc, hba 1, one_mul]
    rw [← e2, he, mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc (b 1 * a 0), hab 1,
      mul_one]
  have s3 : b 1 * a 0 = ((r ^ 16 : Rˣ) : R) • (b 1 * a 0) := by
    conv_lhs => rw [s1, s2, smul_smul, ← Units.val_mul]
    congr 2
    rw [← pow_add]
  have s4 := congrArg (fun m => a 1 * m * b 0) s3
  simp only [mul_smul_comm, smul_mul_assoc] at s4
  rw [← mul_assoc, hab 1, one_mul, hab 0] at s4
  rw [Algebra.algebraMap_eq_smul_one]
  exact s4.symm

end TriangleAlgebra

namespace ChekhovFock

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R]

/-- The involution of the Chekhov–Fock algebra that inverts the generators maps the balanced
subalgebra into itself. -/
theorem sigmaHom_mem_balanced (q : Rˣ) (side : F → Fin 3 → E) {x : ChekhovFock R q side}
    (hx : x ∈ balanced q side) :
    QuantumTorus.sigmaHom q (Surface.edgeForm side) x ∈ balanced q side := by
  rw [balanced, QuantumTorus.mem_latticeSubalgebra] at hx ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    rw [QuantumTorus.sigmaHom_e]
    exact Submodule.subset_span ⟨-a, (Surface.balancedExponents side).neg_mem ha, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ _ hu

/-- The involution of the balanced Chekhov–Fock algebra that inverts the monomials: the
restriction of the algebra map of the Chekhov–Fock algebra that sends the Weyl ordered monomial
with the exponent `k` to the one with the exponent `-k`. -/
def balancedInv (q : Rˣ) (side : F → Fin 3 → E) :
    balanced (R := R) q side →ₐ[R] balanced (R := R) q side :=
  ((QuantumTorus.sigmaHom q (Surface.edgeForm side)).comp (balanced q side).val).codRestrict
    (balanced q side) fun x => sigmaHom_mem_balanced q side x.2

/-- The involution of the balanced Chekhov–Fock algebra sends the Weyl ordered monomial with
the exponent `k` to the one with the exponent `-k`. -/
theorem coe_balancedInv_of_eq_monomial (q : Rˣ) (side : F → Fin 3 → E)
    {x : balanced (R := R) q side} {k : E → ℤ}
    (h : (x : ChekhovFock R q side) = monomial q side k) :
    (balancedInv q side x : ChekhovFock R q side) = monomial q side (-k) := by
  change QuantumTorus.sigmaHom q (Surface.edgeForm side) (x : ChekhovFock R q side) = _
  rw [h, monomial_eq_e, monomial_eq_e]
  exact QuantumTorus.sigmaHom_e k

/-- The *transposition* of the Chekhov–Fock algebra: the algebra map from the Chekhov–Fock
algebra at `q` to the opposite of the Chekhov–Fock algebra at `q⁻¹` that sends every Weyl
ordered monomial to the Weyl ordered monomial with the same exponent.  So the Chekhov–Fock
algebra at `q⁻¹` is the Chekhov–Fock algebra at `q` with the products taken in the other
order. -/
def transposeOp (q : Rˣ) (side : F → Fin 3 → E) :
    ChekhovFock R q side →ₐ[R] (ChekhovFock R q⁻¹ side)ᵐᵒᵖ :=
  QuantumTorus.lift (fun a => op (monomial q⁻¹ side a))
    (fun a b => by
      rw [← op_mul, monomial_mul_monomial, op_smul, Surface.edgeForm_antisymm side b a,
        inv_zpow, zpow_neg, inv_inv, add_comm])
    (by rw [monomial_zero, op_one])

/-- The transposition sends the Weyl ordered monomial with the exponent `k` to the Weyl ordered
monomial with the same exponent. -/
theorem transposeOp_monomial (q : Rˣ) (side : F → Fin 3 → E) (k : E → ℤ) :
    transposeOp (R := R) q side (monomial q side k) = op (monomial q⁻¹ side k) := by
  rw [monomial_eq_e]
  exact QuantumTorus.lift_e _ _ _ k

/-- The transposition maps the balanced subalgebra into the balanced subalgebra. -/
theorem unop_transposeOp_mem_balanced (q : Rˣ) (side : F → Fin 3 → E)
    {x : ChekhovFock R q side} (hx : x ∈ balanced q side) :
    (transposeOp q side x).unop ∈ balanced q⁻¹ side := by
  rw [mem_balanced_iff] at hx ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    rw [transposeOp_monomial, unop_op]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  · rw [map_zero, unop_zero]
    exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [map_add, unop_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [map_smul, unop_smul]
    exact Submodule.smul_mem _ _ hu

/-- An algebra map from the opposite of an algebra `A` to the balanced Chekhov–Fock algebra at
`q` gives, through the transposition, an algebra map from `A` to the balanced Chekhov–Fock
algebra at `q⁻¹`. -/
theorem exists_algHom_unop_transposeOp {A : Type*} [Ring A] [Algebra R A] (q : Rˣ)
    (side : F → Fin 3 → E) (f : Aᵐᵒᵖ →ₐ[R] balanced (R := R) q side) :
    ∃ g : A →ₐ[R] balanced (R := R) q⁻¹ side, ∀ x : A,
      (g x : ChekhovFock R q⁻¹ side) =
        (transposeOp q side (f (op x) : ChekhovFock R q side)).unop :=
  ⟨(AlgHom.unop ((transposeOp q side).comp ((balanced q side).val.comp f))).codRestrict
    (balanced q⁻¹ side) fun x => unop_transposeOp_mem_balanced q side (f (op x)).2,
    fun _ => rfl⟩

/-- The transposition sends a corner value to the corner value with the same states: `0` to
`0`, and a monomial to the monomial with the same exponent. -/
theorem transposeOp_cornerValue (q : Rˣ) (side : F → Fin 3 → E) (f : F) (k : Fin 3)
    (ε ε' : ℤˣ) :
    transposeOp (R := R) q side (IsQuantumTrace.cornerValue q side f k ε ε') =
      op (IsQuantumTrace.cornerValue q⁻¹ side f k ε ε') := by
  rw [IsQuantumTrace.cornerValue, IsQuantumTrace.cornerValue]
  split_ifs
  · rw [map_zero, op_zero]
  · exact transposeOp_monomial q side _

end ChekhovFock

section Triangle

open Surface

variable {R : Type*} [CommRing R] {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- The triangle trace of the presented algebra, read through an isomorphism `φ` from the
presented algebra onto the stated skein algebra of a triangle: if `φ` sends the generator
`α_k(ε, ε')` to the class of the stated tangle `K`, the class of `K` goes to the corner value
for `k`, `ε`, `ε'`. -/
theorem coe_cornerHom_op_symm_mk (w : Rˣ) (φ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein o R w⁻¹)
    {k : Fin 3} {ε ε' : ℤˣ} {K : StatedSurfaceTangle (𝓡∂ 2) D}
    (h : φ (TriangleAlgebra.gen R w⁻¹ (k, ε, ε')) = StatedSkein.mk o R w⁻¹ K) :
    (TriangleAlgebra.cornerHom w τ.side () (IdealTriangulation.side_unit_injective τ)
      (op (φ.symm (StatedSkein.mk o R w⁻¹ K))) : ChekhovFock R w τ.side) =
        IsQuantumTrace.cornerValue w τ.side () k ε ε' := by
  rw [← h, AlgEquiv.symm_apply_apply]
  exact TriangleAlgebra.cornerHom_op_gen w τ.side () _ k ε ε'

/-- **From the opposite algebra to the algebra.**  Let `T` be an algebra map from the opposite
of the stated skein algebra of a triangle, at the parameter `w⁻¹`, to the balanced
Chekhov–Fock algebra at `w`, with the corner values on the corner arcs.  Then the transposition
of `T` is an algebra map from the stated skein algebra itself to the balanced Chekhov–Fock
algebra at `w⁻¹`, again with the corner values on the corner arcs. -/
theorem exists_algHom_unop_transposeOp_of_cornerValue {w : Rˣ}
    (T : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w τ.side)
    (hT : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      (T (op (StatedSkein.mk o R w⁻¹ K)) : ChekhovFock R w τ.side) =
        IsQuantumTrace.cornerValue w τ.side () k ε ε') :
    ∃ g : StatedSkein o R w⁻¹ →ₐ[R] ChekhovFock.balanced (R := R) w⁻¹ τ.side,
      (∀ x : StatedSkein o R w⁻¹, (g x : ChekhovFock R w⁻¹ τ.side) =
        (ChekhovFock.transposeOp w τ.side (T (op x) : ChekhovFock R w τ.side)).unop) ∧
      ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
        p₂.1 ∈ τ.edgeSet (τ.side () k) →
        (g (StatedSkein.mk o R w⁻¹ K) : ChekhovFock R w⁻¹ τ.side) =
          IsQuantumTrace.cornerValue w⁻¹ τ.side () k ε ε' := by
  obtain ⟨g, hg⟩ := ChekhovFock.exists_algHom_unop_transposeOp w τ.side T
  refine ⟨g, hg, fun k ε ε' K p₁ p₂ hK h₁ h₂ => ?_⟩
  rw [hg, hT k ε ε' K p₁ p₂ hK h₁ h₂, ChekhovFock.transposeOp_cornerValue, unop_op]

/-- **The triangle trace exists.**  On the stated skein algebra of a smooth ideal triangle, at
the parameter `r`, there is an algebra map to the balanced Chekhov–Fock algebra of the
triangle at `r` which sends the class of every vertical arc from the side `k + 1`, with the
state `ε`, to the side `k`, with the state `ε'`, to its corner value: `0` for the states
`(-, +)`, and else the Weyl ordered monomial with the exponents `ε` and `ε'` at the two sides.
It is the transposition of the map of the presented algebra
(`Skein.TriangleAlgebra.cornerHom`) read through Lê's presentation. -/
theorem exists_algHom_cornerValue (r : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o) :
    ∃ trT : StatedSkein o R r →ₐ[R] ChekhovFock.balanced (R := R) r τ.side,
      ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
        p₂.1 ∈ τ.edgeSet (τ.side () k) →
        (trT (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
          IsQuantumTrace.cornerValue r τ.side () k ε ε' := by
  obtain ⟨w, rfl⟩ : ∃ w : Rˣ, r = w⁻¹ := ⟨r⁻¹, (inv_inv r).symm⟩
  obtain ⟨φ, hφ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o τ hτ ()
    (IdealTriangulation.side_unit_injective τ) R w⁻¹
  obtain ⟨g, -, hg⟩ := exists_algHom_unop_transposeOp_of_cornerValue
    ((TriangleAlgebra.cornerHom w τ.side ()
      (IdealTriangulation.side_unit_injective τ)).comp (AlgEquiv.op φ.symm).toAlgHom)
    fun k ε ε' K p₁ p₂ hK h₁ h₂ => coe_cornerHom_op_symm_mk w φ (hφ k ε ε' K p₁ p₂ hK h₁ h₂)
  exact ⟨g, hg⟩

/-- **An algebra map on the skein algebra of a triangle is determined by nine corner arcs.**
Two algebra maps on the stated skein algebra of a smooth ideal triangle are equal if they agree
on the class of every vertical arc from a side `i + 2` to the side `i + 1` whose states are
`(-, +)` or the same at both ends. -/
theorem algHom_ext_of_cornerArcs {r : Rˣ} (hτ : τ.IsSmooth (𝓡∂ 2) o)
    {B : Type*} [Ring B] [Algebra R B] {f g : StatedSkein o R r →ₐ[R] B}
    (h : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε : ℤˣ),
      p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) → p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
      (K.IsVerticalArc p₁ p₂ (-1) 1 → f (StatedSkein.mk o R r K) = g (StatedSkein.mk o R r K)) ∧
      (K.IsVerticalArc p₁ p₂ ε ε → f (StatedSkein.mk o R r K) = g (StatedSkein.mk o R r K))) :
    f = g := by
  obtain ⟨φ, hφ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o τ hτ ()
    (IdealTriangulation.side_unit_injective τ) R r
  have key : f.comp φ.toAlgHom = g.comp φ.toAlgHom := by
    refine TriangleAlgebra.algHom_ext_of_ne fun k ε ε' hε => ?_
    obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ k ε ε'
    have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (k + 2 + 2)) := by
      rwa [(by decide : ∀ k : Fin 3, k + 2 + 2 = k + 1) k]
    have h₂' : p₂.1 ∈ τ.edgeSet (τ.side () (k + 2 + 1)) := by
      rwa [(by decide : ∀ k : Fin 3, k + 2 + 1 = k) k]
    change f (φ (TriangleAlgebra.gen R r (k, ε, ε'))) = g (φ (TriangleAlgebra.gen R r (k, ε, ε')))
    rw [hφ k ε ε' K p₁ p₂ hK h₁ h₂]
    by_cases hεε : ε = ε'
    · subst hεε
      exact (h (k + 2) K p₁ p₂ ε h₁' h₂').2 hK
    · obtain ⟨rfl, rfl⟩ : ε = -1 ∧ ε' = 1 := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          rcases Int.units_eq_one_or ε' with rfl | rfl
        · exact absurd rfl hεε
        · exact absurd ⟨rfl, rfl⟩ hε
        · exact ⟨rfl, rfl⟩
        · exact absurd rfl hεε
      exact (h (k + 2) K p₁ p₂ 1 h₁' h₂').1 hK
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := φ.surjective x
  exact DFunLike.congr_fun key y

omit [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] in
/-- The corner value of an arc around the corner opposite to the side `i` with the same state
`ε` at both ends is the Weyl ordered monomial with the exponent `0` at the edge of the side `i`
and `ε` at the two other edges. -/
theorem IsQuantumTrace.cornerValue_self (w : Rˣ) (τ : IdealTriangulation D Unit (Fin 3))
    (i : Fin 3) (ε : ℤˣ) :
    IsQuantumTrace.cornerValue (R := R) w τ.side () (i + 1) ε ε =
      ChekhovFock.monomial w τ.side fun e => if e = τ.side () i then 0 else (ε : ℤ) := by
  classical
  have hs := IdealTriangulation.side_unit_injective τ
  have hne : ¬ (ε = -1 ∧ ε = 1) := by
    rintro ⟨rfl, h⟩
    exact absurd h (by decide)
  rw [IsQuantumTrace.cornerValue, if_neg hne]
  refine congrArg _ (funext fun e => ?_)
  obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 hs) e
  fin_cases i <;> fin_cases j <;> simp [hs.eq_iff]

/-- An algebra map with the corner values on the twelve corner arcs of a triangle takes, on the
vertical arcs from the side `i + 2` to the side `i + 1`, the value `0` for the states `(-, +)`,
and for the same state `ε` at both ends the Weyl ordered monomial with the exponent `0` at the
edge of the side `i` and `ε` at the two other edges. -/
theorem triangleValues_of_cornerValue {r : Rˣ}
    {trT : StatedSkein o R r →ₐ[R] ChekhovFock.balanced (R := R) r τ.side}
    (h : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      (trT (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
        IsQuantumTrace.cornerValue r τ.side () k ε ε')
    (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε : ℤˣ)
    (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2))) (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1))) :
    (K.IsVerticalArc p₁ p₂ (-1) 1 → trT (StatedSkein.mk o R r K) = 0) ∧
      (K.IsVerticalArc p₁ p₂ ε ε →
        (trT (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
          ChekhovFock.monomial r τ.side fun e => if e = τ.side () i then 0 else (ε : ℤ)) := by
  have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
  refine ⟨fun hK => Subtype.ext ?_, fun hK => ?_⟩
  · rw [h (i + 1) (-1) 1 K p₁ p₂ hK h₁' h₂, IsQuantumTrace.cornerValue, if_pos ⟨rfl, rfl⟩]
    rfl
  · rw [h (i + 1) ε ε K p₁ p₂ hK h₁' h₂, IsQuantumTrace.cornerValue_self]

/-- **The quantum trace of the triangle exists and is unique.**  On the stated skein algebra of
a smooth ideal triangle, at the parameter `r`, there is exactly one algebra map to the balanced
Chekhov–Fock algebra at `r` which, on the vertical arcs from the side `i + 2` to the side
`i + 1`, takes the value `0` for the states `(-, +)`, and for the same state `ε` at both ends
the Weyl ordered monomial with the exponent `0` at the edge of the side `i` and `ε` at the two
other edges. -/
theorem existsUnique_algHom_triangleValues (r : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o) :
    ∃! trT : StatedSkein o R r →ₐ[R] ChekhovFock.balanced (R := R) r τ.side,
      ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε : ℤˣ),
        p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) → p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
        (K.IsVerticalArc p₁ p₂ (-1) 1 → trT (StatedSkein.mk o R r K) = 0) ∧
        (K.IsVerticalArc p₁ p₂ ε ε →
          (trT (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
            ChekhovFock.monomial r τ.side fun e => if e = τ.side () i then 0 else (ε : ℤ)) := by
  obtain ⟨trT, h⟩ := exists_algHom_cornerValue (R := R) r hτ
  refine ⟨trT, triangleValues_of_cornerValue h, fun T hT => ?_⟩
  refine algHom_ext_of_cornerArcs hτ fun i K p₁ p₂ ε h₁ h₂ => ⟨fun hK => ?_, fun hK => ?_⟩
  · exact ((hT i K p₁ p₂ ε h₁ h₂).1 hK).trans
      ((triangleValues_of_cornerValue h i K p₁ p₂ ε h₁ h₂).1 hK).symm
  · exact Subtype.ext (((hT i K p₁ p₂ ε h₁ h₂).2 hK).trans
      ((triangleValues_of_cornerValue h i K p₁ p₂ ε h₁ h₂).2 hK).symm)

/-- **The inverse monomials are also the values of exactly one algebra map.**  On the stated
skein algebra of a smooth ideal triangle there is exactly one algebra map to the balanced
Chekhov–Fock algebra which, on the vertical arcs from the side `i + 2` to the side `i + 1`,
takes the value `0` for the states `(-, +)`, and for the same state `ε` at both ends the Weyl
ordered monomial with the exponent `0` at the edge of the side `i` and `-ε` at the two other
edges: the quantum trace of the triangle followed by the involution that inverts the
monomials. -/
theorem existsUnique_algHom_triangleValues_neg (r : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o) :
    ∃! trT : StatedSkein o R r →ₐ[R] ChekhovFock.balanced (R := R) r τ.side,
      ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε : ℤˣ),
        p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) → p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
        (K.IsVerticalArc p₁ p₂ (-1) 1 → trT (StatedSkein.mk o R r K) = 0) ∧
        (K.IsVerticalArc p₁ p₂ ε ε →
          (trT (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
            ChekhovFock.monomial r τ.side fun e => if e = τ.side () i then 0 else -(ε : ℤ)) := by
  obtain ⟨trT, h, -⟩ := existsUnique_algHom_triangleValues (R := R) r hτ
  have hv : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε : ℤˣ),
      p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) → p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
      (K.IsVerticalArc p₁ p₂ (-1) 1 →
        (ChekhovFock.balancedInv r τ.side).comp trT (StatedSkein.mk o R r K) = 0) ∧
      (K.IsVerticalArc p₁ p₂ ε ε →
        ((ChekhovFock.balancedInv r τ.side).comp trT (StatedSkein.mk o R r K) :
            ChekhovFock R r τ.side) =
          ChekhovFock.monomial r τ.side fun e => if e = τ.side () i then 0 else -(ε : ℤ)) := by
    refine fun i K p₁ p₂ ε h₁ h₂ => ⟨fun hK => ?_, fun hK => ?_⟩
    · rw [AlgHom.comp_apply, (h i K p₁ p₂ ε h₁ h₂).1 hK, map_zero]
    · rw [AlgHom.comp_apply,
        ChekhovFock.coe_balancedInv_of_eq_monomial r τ.side ((h i K p₁ p₂ ε h₁ h₂).2 hK)]
      refine congrArg _ (funext fun e => ?_)
      by_cases he : e = τ.side () i
      · simp [he]
      · simp [he]
  refine ⟨(ChekhovFock.balancedInv r τ.side).comp trT, hv, fun T hT => ?_⟩
  refine algHom_ext_of_cornerArcs hτ fun i K p₁ p₂ ε h₁ h₂ => ⟨fun hK => ?_, fun hK => ?_⟩
  · exact ((hT i K p₁ p₂ ε h₁ h₂).1 hK).trans ((hv i K p₁ p₂ ε h₁ h₂).1 hK).symm
  · exact Subtype.ext (((hT i K p₁ p₂ ε h₁ h₂).2 hK).trans ((hv i K p₁ p₂ ε h₁ h₂).2 hK).symm)

/-- **The values on all the corner arcs are forced.**  An algebra map from the stated skein
algebra of a smooth ideal triangle to the balanced Chekhov–Fock algebra which takes, on the
vertical arcs from the side `i + 2` to the side `i + 1`, the value `0` for the states `(-, +)`
and the monomials `Z ^ (ε k_i)` for the same state `ε` at both ends, sends every vertical arc
from the side `k + 1`, with the state `ε`, to the side `k`, with the state `ε'`, to its corner
value; for the states `(+, -)` this is the monomial with the exponent `1` at the side `k + 1`
and `-1` at the side `k`. -/
theorem coe_apply_eq_cornerValue_of_triangleValues {r : Rˣ} (hτ : τ.IsSmooth (𝓡∂ 2) o)
    {f : StatedSkein o R r →ₐ[R] ChekhovFock.balanced (R := R) r τ.side}
    (hf : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε : ℤˣ),
      p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) → p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
      (K.IsVerticalArc p₁ p₂ (-1) 1 → f (StatedSkein.mk o R r K) = 0) ∧
      (K.IsVerticalArc p₁ p₂ ε ε →
        (f (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
          ChekhovFock.monomial r τ.side fun e => if e = τ.side () i then 0 else (ε : ℤ)))
    {k : Fin 3} {ε ε' : ℤˣ} {K : StatedSurfaceTangle (𝓡∂ 2) D} {p₁ p₂ : D × ℝ}
    (hK : K.IsVerticalArc p₁ p₂ ε ε') (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) :
    (f (StatedSkein.mk o R r K) : ChekhovFock R r τ.side) =
      IsQuantumTrace.cornerValue r τ.side () k ε ε' := by
  obtain ⟨trT, h⟩ := exists_algHom_cornerValue (R := R) r hτ
  rw [(existsUnique_algHom_triangleValues r hτ).unique hf (triangleValues_of_cornerValue h)]
  exact h k ε ε' K p₁ p₂ hK h₁ h₂

end Triangle

end Skein
