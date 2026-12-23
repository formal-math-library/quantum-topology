/-
Irreducible representations with a prescribed character on a central subalgebra and prescribed
scalars for central elements that are roots of a monic polynomial over it.
-/
import Canon.Lemmas.Algebra.MvPolynomialMonicReduction
import Canon.Lemmas.RepresentationTheory.CentralSubalgebraCharacter

/-!
# Prescribed scalars for central roots over a central subalgebra

Let `R` be an algebra over a field `k`, let `c` be a homomorphism from a commutative algebra `B`
to the centre of `R` over whose image `R` is a finitely generated module, and let `P v`, for `v`
in a finite type, be central elements of `R` with `T (P v) = c (b v)` for a monic polynomial `T`
of degree `N ≠ 0` over `k` and elements `b v` of `B`.  Suppose that the monomials `∏ v, P v ^ a v`
with all `a v < N` are independent over `B`.  Then for every character `χ` of `B` and all scalars
`p v` with `T (p v) = χ (b v)` there is a finite-dimensional irreducible representation of `R` in
which `c y` acts by `χ y` and `P v` acts by `p v`.

The character `χ`, `X v ↦ p v` of the polynomial algebra `B[X v]` kills the kernel of the
homomorphism `c`, `X v ↦ P v` to `R` (`MvPolynomial.eval₂_eq_zero_of_injective_sum`), so the
representation is given by `Representation.exists_irreducible_apply_eq_smul_one`.

## Main results

* `Representation.exists_irreducible_apply_eq_smul_one_of_injective_sum`: the representation.
-/

namespace Representation

universe u v w

variable {k : Type u} [Field k] {R : Type v} [Ring R] [Algebra k R]
  {B : Type w} [CommRing B] [Algebra k B] {σ : Type*} [Fintype σ]

/-- **Irreducible representations with prescribed scalars for central roots.**  Let `R` be an
algebra over a field `k`, `c` a homomorphism from a commutative algebra `B` to the centre of `R`
over whose image `R` is a finitely generated module, and `P v` central elements of `R` with
`T (P v) = c (b v)`, where `T` is a monic polynomial of degree `N ≠ 0` over `k`, such that the
monomials `∏ v, P v ^ a v` with all `a v < N` are independent over `B`.  For every character `χ`
of `B` and all scalars `p v` with `T (p v) = χ (b v)`, the algebra `R` has an irreducible
representation on a finite-dimensional space in which every `c y` acts by the scalar `χ y` and
every `P v` by the scalar `p v`. -/
theorem exists_irreducible_apply_eq_smul_one_of_injective_sum
    (c : B →ₐ[k] Subalgebra.center k R) (P : σ → Subalgebra.center k R)
    [Module.Finite ((Subalgebra.center k R).val.comp c).range R]
    {T : Polynomial k} (hT : T.Monic) {N : ℕ} (hdeg : T.natDegree = N) (hN : N ≠ 0)
    (b : σ → B) (hb : ∀ v, Polynomial.aeval (P v) T = c (b v))
    (hinj : Function.Injective fun x : (σ → Fin N) →₀ B =>
      x.sum fun a y => c y * ∏ v, P v ^ (a v : ℕ))
    (χ : B →ₐ[k] k) (p : σ → k) (hp : ∀ v, T.eval (p v) = χ (b v)) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
      (ρ : R →ₐ[k] Module.End k V), IsIrreducible (ρ : R →* Module.End k V) ∧
        (∀ y : B, ρ (c y) = χ y • (1 : Module.End k V)) ∧
        ∀ v, ρ (P v) = p v • (1 : Module.End k V) := by
  have hB : Nontrivial B := χ.toRingHom.domain_nontrivial
  -- the polynomial algebra over `B`, its homomorphism to `R` and its character
  let f' : MvPolynomial σ B →ₐ[k] Subalgebra.center k R := MvPolynomial.aevalTower c P
  let f : MvPolynomial σ B →ₐ[k] R := (Subalgebra.center k R).val.comp f'
  let χ' : MvPolynomial σ B →ₐ[k] k := MvPolynomial.aevalTower χ p
  have hf : ∀ z, f z ∈ Subalgebra.center k R := fun z => (f' z).2
  have hle : ((Subalgebra.center k R).val.comp c).range ≤ f.range := by
    rintro _ ⟨y, rfl⟩
    exact ⟨MvPolynomial.C y, by
      change ((MvPolynomial.aevalTower c P (MvPolynomial.C y) : Subalgebra.center k R) : R) = _
      rw [MvPolynomial.aevalTower_C]
      rfl⟩
  have hfin : Module.Finite f.range R := by
    let _ : SMul ((Subalgebra.center k R).val.comp c).range f.range :=
      ⟨fun a x => ⟨(a : R) * (x : R), f.range.mul_mem (hle a.2) x.2⟩⟩
    have : IsScalarTower ((Subalgebra.center k R).val.comp c).range f.range R :=
      ⟨fun a x r => mul_assoc (a : R) (x : R) r⟩
    exact Module.Finite.of_restrictScalars_finite ((Subalgebra.center k R).val.comp c).range _ R
  -- the relations `T (X v) = b v`
  let g : σ → Polynomial B := fun v => T.map (algebraMap k B) - Polynomial.C (b v)
  have hTdeg : (T.map (algebraMap k B)).natDegree = N := by
    rw [hT.natDegree_map, hdeg]
  have hg : ∀ v, (g v).Monic := fun v => by
    refine (hT.map _).sub_of_left (lt_of_le_of_lt Polynomial.degree_C_le ?_)
    exact Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [hTdeg]; exact Nat.pos_of_ne_zero hN)
  have hgdeg : ∀ v, (g v).natDegree = N := fun v => by
    rw [Polynomial.natDegree_sub_C, hTdeg]
  have hgP : ∀ v, (g v).eval₂ (c : B →+* Subalgebra.center k R) (P v) = 0 := fun v => by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_map, AlgHom.comp_algebraMap,
      ← Polynomial.aeval_def, hb v]
    exact sub_self _
  have hgp : ∀ v, (g v).eval₂ (χ : B →+* k) (p v) = 0 := fun v => by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_map, AlgHom.comp_algebraMap,
      Algebra.algebraMap_self, Polynomial.eval₂_id, hp v]
    exact sub_self _
  have hχ : ∀ z, f z = 0 → χ' z = 0 := fun z hz =>
    MvPolynomial.eval₂_eq_zero_of_injective_sum hN g hg hgdeg (c : B →+* Subalgebra.center k R) P
      hgP hinj (χ : B →+* k) p hgp z (Subtype.ext hz)
  obtain ⟨V, i1, i2, i3, ρ, hρ, hρf⟩ := exists_irreducible_apply_eq_smul_one f hf χ' hχ
  refine ⟨V, i1, i2, i3, ρ, hρ, fun y => ?_, fun v => ?_⟩
  · have h := hρf (MvPolynomial.C y)
    have h1 : f (MvPolynomial.C y) = c y :=
      congrArg Subtype.val (MvPolynomial.aevalTower_C c P y)
    have h2 : χ' (MvPolynomial.C y) = χ y := MvPolynomial.aevalTower_C χ p y
    rwa [h1, h2] at h
  · have h := hρf (MvPolynomial.X v)
    have h1 : f (MvPolynomial.X v) = P v :=
      congrArg Subtype.val (MvPolynomial.aevalTower_X c P v)
    have h2 : χ' (MvPolynomial.X v) = p v := MvPolynomial.aevalTower_X χ p v
    rwa [h1, h2] at h

end Representation
