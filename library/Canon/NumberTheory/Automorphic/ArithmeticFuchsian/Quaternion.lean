import Canon.Algebra.Central.Simple
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.Lattice
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Topology.Algebra.Group.Matrix

open scoped Quaternion MatrixGroups UpperHalfPlane

noncomputable section

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R] {a b : R}

/-- The reduced norm `Nm(α) = α ᾱ = w² - a x² - b y² + a b z²` of `α = w + xi + yj + zk` in the
quaternion algebra `ℍ[R,a,b]` (`i² = a`, `j² = b`, `ij = -ji`), as a multiplicative map to `R`.
Original citation: Milne, Modular Functions and Modular Forms, p. 29.
See more: Sutherland, 18.786 Number Theory II, Lecture 4 (2024), §4.3.1, Definition 4.8 and following;
Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847, Remark 7.5;
Weibel, The K-book, Chapter III.
Catalogue: nt-con-quaternion-algebra-4. -/
def reducedNorm : ℍ[R,a,b] →* R where
  toFun x := (x * star x).re
  map_one' := by simp only [star_one, mul_one, re_one]
  map_mul' x y := by
    simp only [star_mul, re_mul, zero_mul, add_zero, re_star, imI_star, mul_neg, neg_mul, neg_neg,
      imJ_star, neg_zero, imK_star, imI_mul, imJ_mul, imK_mul, sub_neg_eq_add]
    ring

/-- An order in the quaternion algebra `B = ℍ[ℚ,a,b]`: a subring `O` which is finitely generated
as a `ℤ`-module and contains a `ℚ`-basis of `B` (so is free of rank `4` over `ℤ`).
Original citation: Milne, Modular Functions and Modular Forms, p. 29.
See more: Sutherland, 18.786 Number Theory II, Lecture 4 (2024), §4.3.1, Definition 4.8 and following;
Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847, Remark 7.5;
Weibel, The K-book, Chapter III.
Catalogue: nt-def-order-in-a-quaternion-algebra. -/
def IsOrder {a b : ℚ} (O : Subring ℍ[ℚ,a,b]) : Prop :=
  (Submodule.span ℤ (O : Set ℍ[ℚ,a,b])).IsLattice ℚ

/-- The group `Γ_{a,b} = {α ∈ O | Nm(α) = 1}` of norm-one units of a subring `O` (usually an
order) of the quaternion algebra `ℍ[R,a,b]`: the units `u` with `u, u⁻¹ ∈ O` and `Nm(u) = 1`.
Original citation: Milne, Modular Functions and Modular Forms, p. 29.
See more: Sutherland, 18.786 Number Theory II, Lecture 4 (2024), §4.3.1, Definition 4.8 and following;
Morris, Introduction to Arithmetic Groups, arXiv:math/0106063, §6.2.
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
def normOneGroup (O : Subring ℍ[R,a,b]) : Subgroup ℍ[R,a,b]ˣ where
  carrier := {u | (u : ℍ[R,a,b]) ∈ O ∧ ((u⁻¹ : ℍ[R,a,b]ˣ) : ℍ[R,a,b]) ∈ O ∧
    reducedNorm (u : ℍ[R,a,b]) = 1}
  mul_mem' := by
    rintro u v ⟨hu, hu', hn⟩ ⟨hv, hv', hm⟩
    refine ⟨O.mul_mem hu hv, ?_, ?_⟩
    · rw [mul_inv_rev, Units.val_mul]
      exact O.mul_mem hv' hu'
    · rw [Units.val_mul, map_mul, hn, hm, one_mul]
  one_mem' := ⟨O.one_mem, by simpa only [inv_one, Units.val_one] using O.one_mem, map_one _⟩
  inv_mem' := by
    rintro u ⟨hu, hu', hn⟩
    refine ⟨hu', by simpa only [inv_inv] using hu, ?_⟩
    have h := map_mul reducedNorm ((u⁻¹ : ℍ[R,a,b]ˣ) : ℍ[R,a,b]) u
    rw [Units.inv_mul, map_one, hn, mul_one] at h
    exact h.symm

/-- The principal congruence subgroup `Γ_O(N) = {u ∈ Γ_{a,b} | u ≡ 1 mod N O}` of the norm-one
group of a subring `O` of `ℍ[R,a,b]`, the quaternionic analogue of the principal congruence
subgroup `Γ(N)` (Mathlib's `CongruenceSubgroup.Gamma`): the `u ∈ normOneGroup O` with
`u - 1 = N x` and `u⁻¹ - 1 = N y` for some `x, y ∈ O` (for `u ∈ normOneGroup O` the second
follows from the first).
Original citation: Milne, Modular Functions and Modular Forms, p. 29.
See more: Sutherland, 18.786 Number Theory II, Lecture 4 (2024), §4.3.1, Definition 4.8 and following;
Morris, Introduction to Arithmetic Groups, arXiv:math/0106063, §6.2.
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
def principalCongruenceSubgroup (O : Subring ℍ[R,a,b]) (N : ℕ) : Subgroup ℍ[R,a,b]ˣ where
  carrier := {u | u ∈ normOneGroup O ∧ (∃ x ∈ O, (u : ℍ[R,a,b]) - 1 = N * x) ∧
    ∃ x ∈ O, ((u⁻¹ : ℍ[R,a,b]ˣ) : ℍ[R,a,b]) - 1 = N * x}
  mul_mem' := by
    have key : ∀ u v : ℍ[R,a,b], (∃ x ∈ O, u - 1 = N * x) → (∃ x ∈ O, v - 1 = N * x) →
        ∃ x ∈ O, u * v - 1 = N * x := by
      rintro u v ⟨x, hx, hu⟩ ⟨y, hy, hv⟩
      refine ⟨x * (N * y) + x + y, O.add_mem (O.add_mem (O.mul_mem hx
        (O.mul_mem (natCast_mem O N) hy)) hx) hy, ?_⟩
      rw [sub_eq_iff_eq_add] at hu hv
      rw [hu, hv]
      noncomm_ring
    rintro u v ⟨hu, hu₁, hu₂⟩ ⟨hv, hv₁, hv₂⟩
    refine ⟨(normOneGroup O).mul_mem hu hv, ?_, ?_⟩
    · rw [Units.val_mul]
      exact key _ _ hu₁ hv₁
    · rw [mul_inv_rev, Units.val_mul]
      exact key _ _ hv₂ hu₂
  one_mem' := ⟨(normOneGroup O).one_mem, ⟨0, O.zero_mem, by
    rw [Units.val_one, sub_self, mul_zero]⟩, ⟨0, O.zero_mem, by
    rw [inv_one, Units.val_one, sub_self, mul_zero]⟩⟩
  inv_mem' := by
    rintro u ⟨hu, hu₁, hu₂⟩
    refine ⟨(normOneGroup O).inv_mem hu, hu₂, ?_⟩
    rwa [inv_inv]

/-- A congruence subgroup of `Γ_{a,b}`: a subgroup `Γ ≤ normOneGroup O` containing the principal
congruence subgroup `Γ_O(N)` for some `N ≠ 0` (as Mathlib's
`CongruenceSubgroup.IsCongruenceSubgroup` for `SL₂(ℤ)`).
Original citation: Milne, Modular Functions and Modular Forms, p. 29.
See more: Sutherland, 18.786 Number Theory II, Lecture 4 (2024), §4.3.1, Definition 4.8 and following;
Morris, Introduction to Arithmetic Groups, arXiv:math/0106063, §6.2.
Catalogue: nt-con-arithmetic-fuchsian-group-from-a-quaternion-order. -/
def IsCongruenceSubgroup (O : Subring ℍ[R,a,b]) (Γ : Subgroup ℍ[R,a,b]ˣ) : Prop :=
  Γ ≤ normOneGroup O ∧ ∃ N ≠ 0, principalCongruenceSubgroup O N ≤ Γ

end QuaternionAlgebra

namespace Submodule

variable {A K B V : Type*} [CommRing A] [CommRing K] [Algebra A K] [Ring B] [AddCommGroup V]
  [Module A V] [Module K V] [IsScalarTower A K V] [SMul B V]

variable (K) in
/-- An `O_B`-lattice in `V`, for an order `O_B` of an algebra `B` acting on `V`: an `A`-lattice
`L` in the `K`-module `V` (finitely generated over `A`, spanning `V` over `K`; in the source
`A = ℤ_p`, `K = ℚ_p`) which is also an `O_B`-submodule: `b • v ∈ L` for `b ∈ O_B`, `v ∈ L`.
See more: Kottwitz, *Points on some Shimura varieties over finite fields* (JAMS 1992), §7, prose,
unnumbered (standing setup before Lemma 7.2).
Catalogue: nt-def-o-b-lattice-in-v. -/
def IsOrderLattice (O : Subring B) (L : Submodule A V) : Prop :=
  L.IsLattice K ∧ ∀ x ∈ O, ∀ v ∈ L, x • v ∈ L

variable {E : Type*} [CommRing E] [Algebra A E]

/-- The order `R_I = {α ∈ E | α I ⊆ I}` of a module `I` in `E` (an `O_F`-submodule, `O_F = A`):
the `O_F`-subalgebra of multipliers of `I`. For an order `R`, `R_R = R`; `R_0 = E`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §7, p. 124, prose.
Catalogue: nt-def-fractional-of-module-lattice-in-a-quadratic-extension. -/
def multiplierSubalgebra (I : Submodule A E) : Subalgebra A E where
  carrier := {x | ∀ y ∈ I, x * y ∈ I}
  mul_mem' hx hz y hy := by rw [mul_assoc]; exact hx _ (hz y hy)
  one_mem' y hy := by rwa [one_mul]
  add_mem' hx hz y hy := by rw [add_mul]; exact I.add_mem (hx y hy) (hz y hy)
  zero_mem' y _ := by rw [zero_mul]; exact I.zero_mem
  algebraMap_mem' r y hy := by rw [← Algebra.smul_def]; exact I.smul_mem r hy

/-- Two modules `I`, `J` in `E` are equivalent (homothetic) if `J = α I` for a unit `α ∈ E^×`.
See more: Jacquet–Langlands, *Automorphic Forms on GL(2)*, §7, p. 124, prose.
Catalogue: nt-def-equivalence-of-fractional-ideals-modules-homothety. -/
def IsHomothetic (I J : Submodule A E) : Prop :=
  ∃ α : Eˣ, J = I.map (LinearMap.mulLeft A (α : E))

end Submodule

namespace Matrix.SpecialLinearGroup

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The special orthogonal group `SO(n) = {g ∈ SL(n, ℝ) | g gᵀ = 1}`; for `n = 2` (the circle
group) it is `SO₂(ℝ) = {(cos θ, -sin θ; sin θ, cos θ) | θ ∈ ℝ}`, a closed subgroup of `SL₂(ℝ)`.
Original citation: Milne, Modular Functions and Modular Forms, p. 25.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §1.4.6; Exercise 1.4.12;
Freed, Differential geometry (lecture notes).
Catalogue: nt-def-special-orthogonal-group-so-2. -/
def specialOrthogonalGroup : Subgroup (SpecialLinearGroup n ℝ) where
  carrier := {g | (g : Matrix n n ℝ) ∈ Matrix.orthogonalGroup n ℝ}
  mul_mem' {g h} hg hh := by
    show ((g * h : SpecialLinearGroup n ℝ) : Matrix n n ℝ) ∈ Matrix.orthogonalGroup n ℝ
    rw [coe_mul]
    exact Submonoid.mul_mem _ hg hh
  one_mem' := by
    show ((1 : SpecialLinearGroup n ℝ) : Matrix n n ℝ) ∈ Matrix.orthogonalGroup n ℝ
    rw [coe_one]
    exact Submonoid.one_mem _
  inv_mem' {g} hg := by
    change (g : Matrix n n ℝ) ∈ Matrix.orthogonalGroup n ℝ at hg
    change ((g⁻¹ : SpecialLinearGroup n ℝ) : Matrix n n ℝ) ∈ Matrix.orthogonalGroup n ℝ
    rw [Matrix.mem_orthogonalGroup_iff'] at hg ⊢
    have h1 : ((g⁻¹ : SpecialLinearGroup n ℝ) : Matrix n n ℝ) = (g : Matrix n n ℝ)ᵀ := by
      calc ((g⁻¹ : SpecialLinearGroup n ℝ) : Matrix n n ℝ)
          = (g : Matrix n n ℝ)ᵀ * g * (g⁻¹ : SpecialLinearGroup n ℝ) := by rw [hg, one_mul]
        _ = (g : Matrix n n ℝ)ᵀ := by rw [Matrix.mul_assoc, ← coe_mul, mul_inv_cancel, coe_one,
              Matrix.mul_one]
    rw [h1, Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hg

end Matrix.SpecialLinearGroup

namespace Subgroup

/-- A Fuchsian group of the first kind: a discrete subgroup `Γ` of `SL(2, ℝ)` whose action on `ℍ`
(through its image in `PGL(2, ℝ)`, on which `±1` are identified) has a fundamental domain of
finite hyperbolic volume `∫ dx dy / y²`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 11,
prose.
Original citation: Milne, Modular Functions and Modular Forms, Remark 2.9.
See more: Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II.
Catalogue: nt-def-fuchsian-group-of-the-first-kind. -/
def IsFuchsianOfFirstKind (Γ : Subgroup SL(2, ℝ)) : Prop :=
  DiscreteTopology Γ ∧ ∃ F : Set ℍ, MeasureTheory.IsFundamentalDomain
    (Γ.map (Matrix.ProjGenLinGroup.mk.comp Matrix.SpecialLinearGroup.toGL)) F ∧
      MeasureTheory.volume F < ⊤

end Subgroup
