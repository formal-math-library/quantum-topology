/-
Decompositions of summands into members of a family.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Summand
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Decompositions

A decomposition of a summand by a family of summands is a finite set of orthogonal inclusions and
projections, with degrees, that adds up to the identity.  It has graded multiplicities, elements of
`ℕ[q, q⁻¹]`; decompositions compose, and they split the graded dimensions of homomorphisms.

* `QuantumGroup.PositivityRoute.Decomposition`: a decomposition by a family.
* `QuantumGroup.PositivityRoute.Decomposition.multiplicity`: its graded multiplicities.
* `QuantumGroup.PositivityRoute.Decomposition.bind`: composition of decompositions.
* `QuantumGroup.PositivityRoute.Decomposition.finrank_corner_to`,
  `QuantumGroup.PositivityRoute.Decomposition.finrank_corner_from`.
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

variable {O O' A : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A} {J J' : Type}

/-- A decomposition of `X` into shifted members of the family `Y`. -/
structure Decomposition (Y : J → Summand H) (X : Summand H) where
  /-- The indices of the terms. -/
  Index : Type
  /-- There are finitely many terms. -/
  [fintype : Fintype Index]
  /-- The member that a term is a copy of. -/
  index : Index → J
  /-- The shift of a term. -/
  shift : Index → ℤ
  /-- The inclusion of a term. -/
  incl : ∀ k, Matrix X.Index (Y (index k)).Index A
  /-- The projection onto a term. -/
  proj : ∀ k, Matrix (Y (index k)).Index X.Index A
  /-- The degree of an inclusion is the shift. -/
  incl_mem : ∀ k, incl k ∈ (Y (index k)).corner X (shift k)
  /-- The degree of a projection is the opposite of the shift. -/
  proj_mem : ∀ k, proj k ∈ X.corner (Y (index k)) (-shift k)
  /-- A projection splits its inclusion. -/
  proj_mul_incl_self : ∀ k, proj k * incl k = (Y (index k)).idem
  /-- Different terms are orthogonal. -/
  proj_mul_incl : ∀ k l, k ≠ l → proj k * incl l = 0
  /-- The terms add up to the identity. -/
  sum_incl_mul_proj : ∑ k, incl k * proj k = X.idem

/-- The terms of a decomposition are finitely many. -/
instance {Y : J → Summand H} {X : Summand H} (d : Decomposition Y X) : Fintype d.Index :=
  d.fintype

namespace Decomposition

variable {Y : J → Summand H} {X : Summand H} (d : Decomposition Y X)

/-- The graded multiplicities of the members of the family. -/
noncomputable def multiplicity : J →₀ RatFunc ℚ :=
  ∑ k, Finsupp.single (d.index k) (RatFunc.X ^ d.shift k)

/-- Composition of decompositions. -/
abbrev bind {P : J' → Summand H} (e : ∀ k, Decomposition P (Y (d.index k))) :
    Decomposition P X where
  Index := Σ k, (e k).Index
  index p := (e p.1).index p.2
  shift p := (e p.1).shift p.2 + d.shift p.1
  incl p := d.incl p.1 * (e p.1).incl p.2
  proj p := (e p.1).proj p.2 * d.proj p.1
  incl_mem p := Summand.mul_mem_corner ((e p.1).incl_mem p.2) (d.incl_mem p.1)
  proj_mem p := Summand.mem_corner_of_eq
    (Summand.mul_mem_corner (d.proj_mem p.1) ((e p.1).proj_mem p.2)) (by ring)
  proj_mul_incl_self p := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (d.proj p.1), d.proj_mul_incl_self,
      Summand.idem_mul ((e p.1).incl_mem p.2), (e p.1).proj_mul_incl_self]
  proj_mul_incl := by
    rintro ⟨j, k⟩ ⟨j', l⟩ h
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (d.proj j)]
    by_cases hj : j = j'
    · subst hj
      rw [d.proj_mul_incl_self, Summand.idem_mul ((e j).incl_mem l)]
      exact (e j).proj_mul_incl k l fun hkl => h (by rw [hkl])
    · rw [d.proj_mul_incl j j' hj, Matrix.zero_mul, Matrix.mul_zero]
  sum_incl_mul_proj := by
    rw [Fintype.sum_sigma, ← d.sum_incl_mul_proj]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [← Summand.idem_mul (d.proj_mem k), ← (e k).sum_incl_mul_proj,
      Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.mul_assoc]

/-- The multiplicities of a composite decomposition. -/
theorem multiplicity_bind {P : J' → Summand H} (e : ∀ k, Decomposition P (Y (d.index k))) :
    (d.bind e).multiplicity =
      ∑ k, (RatFunc.X : RatFunc ℚ) ^ d.shift k • (e k).multiplicity := by
  simp only [multiplicity, Fintype.sum_sigma, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul,
    ← zpow_add₀ (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0), add_comm (d.shift _)]

/-- A decomposition by some members of a family, read as one by the family. -/
abbrev reindex {P : J' → Summand H} (g : J → J') (d : Decomposition (P ∘ g) X) :
    Decomposition P X where
  Index := d.Index
  index := g ∘ d.index
  shift := d.shift
  incl := d.incl
  proj := d.proj
  incl_mem := d.incl_mem
  proj_mem := d.proj_mem
  proj_mul_incl_self := d.proj_mul_incl_self
  proj_mul_incl := d.proj_mul_incl
  sum_incl_mul_proj := d.sum_incl_mul_proj

/-- The image of a decomposition under a map of objects that keeps homomorphisms. -/
abbrev map {H' : GradedHoms O' A} (φ : O → O')
    (hφ : ∀ u v N, H.hom u v N ≤ H'.hom (φ u) (φ v) N) :
    Decomposition (fun j => (Y j).map φ hφ) (X.map φ hφ) where
  Index := d.Index
  index := d.index
  shift := d.shift
  incl := d.incl
  proj := d.proj
  incl_mem k := Summand.mem_corner_map (d.incl_mem k)
  proj_mem k := Summand.mem_corner_map (d.proj_mem k)
  proj_mul_incl_self := d.proj_mul_incl_self
  proj_mul_incl := d.proj_mul_incl
  sum_incl_mul_proj := d.sum_incl_mul_proj

/-- Two maps into a summand that agree after every projection are equal. -/
theorem eq_of_proj_mul {Z : Summand H} {N : ℤ} {f g : Matrix X.Index Z.Index A}
    (hf : f ∈ Z.corner X N) (hg : g ∈ Z.corner X N) (h : ∀ k, d.proj k * f = d.proj k * g) :
    f = g := by
  rw [← Summand.idem_mul hf, ← Summand.idem_mul hg, ← d.sum_incl_mul_proj, Matrix.sum_mul,
    Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_assoc, Matrix.mul_assoc, h k]

/-- A decomposition splits the homomorphisms into its summand. -/
theorem finrank_corner_to (Z : Summand H) (N : ℤ) :
    Module.finrank ℝ (Z.corner X N) =
      ∑ k, Module.finrank ℝ (Z.corner (Y (d.index k)) (N - d.shift k)) := by
  classical
  let φ : Z.corner X N →ₗ[ℝ] ∀ k, Z.corner (Y (d.index k)) (N - d.shift k) :=
    { toFun := fun f k => ⟨d.proj k * f.1,
        Summand.mem_corner_of_eq (Summand.mul_mem_corner f.2 (d.proj_mem k)) (by ring)⟩
      map_add' := fun f g => funext fun k => Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun c f => funext fun k => Subtype.ext (Matrix.mul_smul _ _ _) }
  have hφ : Function.Bijective φ := by
    constructor
    · intro f g h
      exact Subtype.ext (d.eq_of_proj_mul f.2 g.2 fun k => congrArg Subtype.val (congrFun h k))
    · intro F
      refine ⟨⟨∑ k, d.incl k * (F k).1, sum_mem fun k _ =>
        Summand.mem_corner_of_eq (Summand.mul_mem_corner (F k).2 (d.incl_mem k)) (by ring)⟩,
        funext fun l => Subtype.ext ?_⟩
      change d.proj l * ∑ k, d.incl k * (F k).1 = _
      rw [Matrix.mul_sum, Finset.sum_eq_single l]
      · rw [← Matrix.mul_assoc, d.proj_mul_incl_self, Summand.idem_mul (F l).2]
      · intro k _ hk
        rw [← Matrix.mul_assoc, d.proj_mul_incl l k (Ne.symm hk), Matrix.zero_mul]
      · simp
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq, Module.finrank_pi_fintype]

/-- A decomposition splits the homomorphisms out of its summand. -/
theorem finrank_corner_from (Z : Summand H) (N : ℤ) :
    Module.finrank ℝ (X.corner Z N) =
      ∑ k, Module.finrank ℝ ((Y (d.index k)).corner Z (N + d.shift k)) := by
  classical
  let φ : X.corner Z N →ₗ[ℝ] ∀ k, (Y (d.index k)).corner Z (N + d.shift k) :=
    { toFun := fun f k => ⟨f.1 * d.incl k,
        Summand.mem_corner_of_eq (Summand.mul_mem_corner (d.incl_mem k) f.2) (by ring)⟩
      map_add' := fun f g => funext fun k => Subtype.ext (Matrix.add_mul _ _ _)
      map_smul' := fun c f => funext fun k => Subtype.ext (Matrix.smul_mul _ _ _) }
  have hφ : Function.Bijective φ := by
    constructor
    · intro f g h
      refine Subtype.ext ?_
      rw [← Summand.mul_idem f.2, ← Summand.mul_idem g.2, ← d.sum_incl_mul_proj, Matrix.mul_sum,
        Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact congrArg (· * d.proj k) (congrArg Subtype.val (congrFun h k))
    · intro F
      refine ⟨⟨∑ k, (F k).1 * d.proj k, sum_mem fun k _ =>
        Summand.mem_corner_of_eq (Summand.mul_mem_corner (d.proj_mem k) (F k).2) (by ring)⟩,
        funext fun l => Subtype.ext ?_⟩
      change (∑ k, (F k).1 * d.proj k) * d.incl l = _
      rw [Matrix.sum_mul, Finset.sum_eq_single l]
      · rw [Matrix.mul_assoc, d.proj_mul_incl_self, Summand.mul_idem (F l).2]
      · intro k _ hk
        rw [Matrix.mul_assoc, d.proj_mul_incl k l hk, Matrix.mul_zero]
      · simp
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq, Module.finrank_pi_fintype]

end Decomposition

end PositivityRoute

end QuantumGroup
