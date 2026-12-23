import Mathlib.Algebra.Ring.Subring.Units
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

open Matrix
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section Basis

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]

/-- A basis `(e_{±i})` of `M`, indexed by `ι ⊕ ι` with `Sum.inl i = e_i` and
`Sum.inr i = e_{-i}`, is symplectic for `ψ` when the matrix of `ψ` in it is
`fromBlocks 0 1 (-1) 0`: `ψ(e_i, e_{-j}) = δ_ij`, `ψ(e_{-i}, e_j) = -δ_ij`, and
`ψ(e_i, e_j) = ψ(e_{-i}, e_{-j}) = 0`. The whole Gram matrix is prescribed, so a form with a
symplectic basis is alternating and nondegenerate. Milne's ordering `e_1, …, e_n, e_{-n}, …,
e_{-1}` (anti-diagonal `J_g^0`) is a relabelling of `ι ⊕ ι`. For `ι` empty the empty basis of the
zero module is symplectic.
See more: milne-intro-shimura-varieties, p. 67, prose.
See more: clay-harmonic-analysis-trace-formula, p.315, prose.
Catalogue: nt-def-symplectic-basis. -/
def IsSymplecticBasis (ψ : BilinForm R M) (b : Module.Basis (ι ⊕ ι) R M) : Prop :=
  ∀ x y, ψ (b x) (b y) = (fromBlocks 0 1 (-1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) x y

end Basis

section Similitude

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The group `GSp(ψ)` of symplectic similitudes of `ψ`: pairs `(g, ν)` of an automorphism
`g ∈ GL(M)` and a unit `ν ∈ Rˣ` with `ψ(gu, gv) = ν ψ(u, v)` for all `u, v`. The multiplier
`ν` is part of the data, so it is a homomorphism without any hypothesis on `ψ`. When `ψ` is
nonzero symplectic over a field, `(g, ν) ↦ g` identifies this with the sources' subgroup of
`GL(V)`. For `M = 0` it is `Rˣ` (`GSp₀ = 𝔾_m`).
See more: milne-intro-shimura-varieties, p. 68, prose.
See more: clay-harmonic-analysis-trace-formula, p.315, prose.
See more: deligne-travaux-de-shimura, 1.6, Exemple 1.
Catalogue: nt-def-group-of-symplectic-similitudes. -/
def similitudeGroup (ψ : BilinForm R M) : Subgroup (GeneralLinearGroup R M × Rˣ) where
  carrier := {p | ∀ u v, ψ ((p.1 : Module.End R M) u) ((p.1 : Module.End R M) v) = p.2 * ψ u v}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro u v
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Module.End.mul_apply]
    rw [ha, hb, mul_assoc]
  one_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro u v
    simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    intro u v
    have hu : ∀ w, (a.1 : Module.End R M)
        (((a.1⁻¹ : GeneralLinearGroup R M) : Module.End R M) w) = w := fun w => by
      rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
    have h := ha (((a.1⁻¹ : GeneralLinearGroup R M) : Module.End R M) u)
      (((a.1⁻¹ : GeneralLinearGroup R M) : Module.End R M) v)
    rw [hu, hu] at h
    rw [Prod.fst_inv, Prod.snd_inv, h, ← mul_assoc, Units.inv_mul, one_mul]

/-- The multiplier `ν : GSp(ψ) → 𝔾_m`, `(g, ν) ↦ ν`, the homomorphism with
`ψ(gu, gv) = ν(g) ψ(u, v)`.
See more: milne-intro-shimura-varieties, p. 68, prose.
See more: clay-harmonic-analysis-trace-formula, p.315, prose.
See more: deligne-travaux-de-shimura, 1.6, Exemple 1.
Catalogue: nt-def-group-of-symplectic-similitudes. -/
def multiplier (ψ : BilinForm R M) : similitudeGroup ψ →* Rˣ :=
  (MonoidHom.snd _ _).comp (similitudeGroup ψ).subtype

/-- The symplectic group `Sp(ψ)`, the kernel of the multiplier `ν`, as a subgroup of `GL(M)`:
the `g` with `(g, 1) ∈ GSp(ψ)`, that is, `ψ(gu, gv) = ψ(u, v)` for all `u, v`. For `M = 0` it
is trivial. In the matrix case it is Mathlib's `Matrix.symplecticGroup` (the sign of `Matrix.J`
does not change the group).
See more: milne-intro-shimura-varieties, p. 68, prose.
See more: clay-harmonic-analysis-trace-formula, Example 1.3 (printed p. 380).
See more: clay-harmonic-analysis-trace-formula, p.315, prose.
See more: milne-intro-shimura-varieties, Example 1.2, prose.
See more: clay-harmonic-analysis-trace-formula, Example 1.3 (printed p. 643).
See more: clay-harmonic-analysis-trace-formula, §2.5, prose.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 178.
See more: Massuyeau, Lectures on mapping class groups, braid groups and formality, Definition 4.1;
Genestier, Ngô, Lectures on Shimura varieties; Arias-de-Reyna, Dieulefait, Wiese, Classification of
subgroups of symplectic groups over finite fields containing a transvection, arXiv:1405.1258.
See more: clay-harmonic-analysis-trace-formula, Example 1.2 (printed p. 271).
See more: stein-modular-forms-computational, Example A.3.
Catalogue: nt-def-symplectic-group-2. -/
def symplecticGroup (ψ : BilinForm R M) : Subgroup (GeneralLinearGroup R M) :=
  (similitudeGroup ψ).comap (MonoidHom.inl _ _)

end Similitude

section ComplexStructure

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M]

/-- The set `X⁺` of positive complex structures compatible with `ψ`: endomorphisms `J` with
`J² = -1`, `ψ(Ju, Jv) = ψ(u, v)` for all `u, v`, and `ψ_J(u, v) := ψ(u, Jv)` positive definite,
`ψ(u, Ju) > 0` for `u ≠ 0`. The sources take `M = V(ℝ)`; here `R` is any ordered commutative
ring. For `M = 0`, `X⁺ = {0}`.
See more: milne-intro-shimura-varieties, p. 68, prose.
See more: clay-harmonic-analysis-trace-formula, p.315, prose.
Catalogue: nt-con-positive-and-negative-complex-structures-x-on-a-symplectic-s. -/
def posComplexStructures (ψ : BilinForm R M) : Set (Module.End R M) :=
  {J | J * J = -1 ∧ (∀ u v, ψ (J u) (J v) = ψ u v) ∧ ∀ u, u ≠ 0 → 0 < ψ u (J u)}

/-- The set `X⁻` of negative complex structures compatible with `ψ`: as `X⁺`, but with
`ψ_J(u, v) := ψ(u, Jv)` negative definite, `ψ(u, Ju) < 0` for `u ≠ 0`. For `M = 0`,
`X⁻ = {0}`.
See more: milne-intro-shimura-varieties, p. 68, prose.
See more: clay-harmonic-analysis-trace-formula, p.315, prose.
Catalogue: nt-con-positive-and-negative-complex-structures-x-on-a-symplectic-s. -/
def negComplexStructures (ψ : BilinForm R M) : Set (Module.End R M) :=
  {J | J * J = -1 ∧ (∀ u v, ψ (J u) (J v) = ψ u v) ∧ ∀ u, u ≠ 0 → ψ u (J u) < 0}

/-- The set `X = X⁺ ⊔ X⁻` of compatible complex structures `J` with `ψ_J` definite. For
`M ≠ 0` the union is disjoint; for `M = 0` both are `{0}` and `X = {0}` (the union, not a formal
disjoint union of two points).
See more: milne-intro-shimura-varieties, p. 68, prose.
See more: clay-harmonic-analysis-trace-formula, p.315, prose.
Catalogue: nt-con-positive-and-negative-complex-structures-x-on-a-symplectic-s. -/
def definiteComplexStructures (ψ : BilinForm R M) : Set (Module.End R M) :=
  posComplexStructures ψ ∪ negComplexStructures ψ

/-- The subgroup `G(ℝ)⁺ = {g ∈ GSp(ψ) : ν(g) > 0}` of similitudes with positive multiplier,
the preimage of the positive units under `ν`. It need not be the stabiliser of `X⁺` in general:
for `M = 0`, `X⁺ = {0}` is fixed by all of `GSp = Rˣ`, and for `ψ = 0`, `M ≠ 0`,
`X⁺` is empty, so again every similitude stabilises it.
See more: milne-intro-shimura-varieties, p. 68, prose.
See more: clay-harmonic-analysis-trace-formula, p.315, prose.
Catalogue: nt-con-positive-and-negative-complex-structures-x-on-a-symplectic-s. -/
def similitudeGroupPos (ψ : BilinForm R M) : Subgroup (similitudeGroup ψ) :=
  (Units.posSubgroup R).comap (multiplier ψ)

end ComplexStructure

end LinearMap.BilinForm
