import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.QuadraticForm.Signature

open scoped TensorProduct
open LinearMap (BilinForm)

noncomputable section

namespace LinearMap.BilinForm

variable {L : Type*} [AddCommGroup L] [Module ℤ L] [Module.Free ℤ L] [Module.Finite ℤ L]

/-- A bilinear form `B` on a lattice `L` is even if `B(x, x)` is even for every `x ∈ L`. This is
Serre's type II. It does not require `B` to be symmetric or unimodular.
Original citation: Serre, A Course in Arithmetic; Borcherds, Automorphic forms with singularities on Grassmannians.
See more: Zhu, Finite quadratic modules and lattices, arXiv:2110.06783, Definition 3.1; Gritsenko,
Hulek, Sankaran, Abelianisation of orthogonal groups and the fundamental group of modular varieties,
arXiv:0810.1614; Borcherds 1998, §13.
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
def IsEven (B : BilinForm ℤ L) : Prop :=
  ∀ x, Even (B x x)

/-- An even lattice of signature `(p, q)`. Here `L` is a lattice over `ℤ` and `B`
is an even, symmetric, nondegenerate bilinear form on `L`. The real quadratic form
`x ↦ B(x, x)` on `ℝ ⊗[ℤ] L` must have `p` positive and `q` negative directions
(`sigPos = p`, `sigNeg = q`). Since `B` is nondegenerate over `ℤ`, it stays nondegenerate over
`ℝ`, so `p + q` is the rank of `L`. The case of signature `(2, n)` is
`B.IsEvenLatticeOfSignature 2 n`. Unimodularity is not assumed.
Original citation: Serre, A Course in Arithmetic; Borcherds, Automorphic forms with singularities on Grassmannians.
See more: Zhu, Finite quadratic modules and lattices, arXiv:2110.06783, Definition 3.1; Borcherds
1998, §13; Bayer-Fluckiger, Isometries of lattices and Hasse principles, arXiv:2001.07094.
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
def IsEvenLatticeOfSignature (B : BilinForm ℤ L) (p q : ℕ) : Prop :=
  IsEven B ∧ IsSymm B ∧ Nondegenerate B ∧
    sigPos (BilinMap.toQuadraticMap (B.baseChange ℝ)) = p ∧
    sigNeg (BilinMap.toQuadraticMap (B.baseChange ℝ)) = q

/-- The dual lattice `L' = {x ∈ ℚ ⊗ L | B(x, y) ∈ ℤ for all y ∈ L}`. It is a `ℤ`-submodule of
`ℚ ⊗[ℤ] L`, where `B` is extended to `ℚ ⊗ L` by base change and `L` is the image of
`y ↦ 1 ⊗ y`. It uses Mathlib's `LinearMap.BilinForm.dualSubmodule`. If `B` is integral, as every
`ℤ`-valued form is, then `L ⊆ L'`.
See more: Borcherds, Automorphic forms with singularities on Grassmannians, arXiv:alg-geom/9609022,
Section 4 (dual lattice: Zhu, arXiv:2110.06783, Definition 3.4) (after Nikulin, 1980).
Catalogue: nt-def-discriminant-form-of-a-lattice. -/
def dualLattice (B : BilinForm ℤ L) : Submodule ℤ (ℚ ⊗[ℤ] L) :=
  dualSubmodule (B.baseChange ℚ) (LinearMap.range (TensorProduct.mk ℤ ℚ L 1))

/-- The discriminant group `A_L = L'/L`: the dual lattice modulo the lattice `L`, where `L` is
the image of `y ↦ 1 ⊗ y`. For a nondegenerate `B` it is finite of order `|det B|`. It is trivial
when `B` is unimodular. The image of `L` is passed through `AddSubgroup.toIntSubmodule`, so that
it carries the same `ℤ`-module structure on `ℚ ⊗[ℤ] L` as the declared type of `dualLattice`.
See more: Borcherds, Automorphic forms with singularities on Grassmannians, arXiv:alg-geom/9609022;
Zhu, Finite quadratic modules and lattices, arXiv:2110.06783, Section 4 (after Nikulin, 1980).
Catalogue: nt-def-discriminant-form-of-a-lattice. -/
abbrev DiscriminantGroup (B : BilinForm ℤ L) : Type _ :=
  B.dualLattice ⧸
    (AddSubgroup.toIntSubmodule (LinearMap.range (TensorProduct.mk ℤ ℚ L 1)).toAddSubgroup).comap
      B.dualLattice.subtype

/-- The discriminant form of an even symmetric lattice: the `ℚ/ℤ`-valued map
`q(x + L) = B(x, x)/2 mod ℤ` on the discriminant group `L'/L`. It is well defined because
`B(x + y, x + y)/2 = B(x, x)/2 + B(x, y) + B(y, y)/2`, where `B(x, y) ∈ ℤ` for `x ∈ L'`, `y ∈ L`
and `B(y, y)/2 ∈ ℤ` since `B` is even. Symmetry and evenness are therefore hypotheses.
Nondegeneracy is not needed.
See more: Borcherds, Automorphic forms with singularities on Grassmannians, arXiv:alg-geom/9609022,
Section 4 (dual lattice: Zhu, arXiv:2110.06783, Definition 3.4) (after Nikulin, 1980).
Catalogue: nt-def-discriminant-form-of-a-lattice. -/
def discriminantForm (B : BilinForm ℤ L) (hs : IsSymm B) (he : IsEven B) :
    B.DiscriminantGroup → ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) :=
  Quotient.lift
    (fun x : B.dualLattice =>
      ((B.baseChange ℚ (x : ℚ ⊗[ℤ] L) x / 2 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))
    fun a b h => by
      obtain ⟨l, hl⟩ := (Submodule.quotientRel_def _).1 h
      obtain ⟨m, hm⟩ := Submodule.mem_one.1 (b.2 _ (LinearMap.mem_range_self _ l))
      obtain ⟨c, hc⟩ := he l
      have ha : (a : ℚ ⊗[ℤ] L) = b + (1 : ℚ) ⊗ₜ[ℤ] l := by
        simp only [TensorProduct.mk_apply, Submodule.coe_subtype, Submodule.coe_sub] at hl
        rw [hl]
        abel
      have hbl : B.baseChange ℚ (b : ℚ ⊗[ℤ] L) ((1 : ℚ) ⊗ₜ[ℤ] l) = m := by
        exact hm.symm.trans (eq_intCast _ m)
      have hlb : B.baseChange ℚ ((1 : ℚ) ⊗ₜ[ℤ] l) (b : ℚ ⊗[ℤ] L) = m := by
        rw [(isSymm_iff.2 (IsSymm.baseChange ℚ (isSymm_iff.1 hs))).eq]
        exact hbl
      have hll : B.baseChange ℚ ((1 : ℚ) ⊗ₜ[ℤ] l) ((1 : ℚ) ⊗ₜ[ℤ] l) = (c : ℚ) + c := by
        rw [baseChange_tmul, hc, mul_one, zsmul_eq_mul, mul_one, Int.cast_add]
      refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-(m + c), ?_⟩)
      rw [ha]
      simp only [map_add, LinearMap.add_apply, hbl, hlb, hll]
      ring

end LinearMap.BilinForm
