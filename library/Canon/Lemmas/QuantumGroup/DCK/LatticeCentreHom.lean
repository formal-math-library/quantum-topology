/-
The `l`-centre of the specialised form of a lattice as an algebra of functions.
-/
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials
import Canon.Lemmas.RingTheory.LeadingExponent.Central

/-!
# The `l`-centre as an algebra of functions

Let a commutative ring `Z` embed into the specialised form of a lattice as the span of the monomials
with exponents and torus parts divisible by `l`, and let these be central.  Then `Z` is the algebra
of a monoid, and its elements are polynomials in the `l`-th powers of the root vectors and in the
torus elements `K_(l x)`.

## Main results

* `Uq.latticeSpecialization.exists_centralHom`: the parametrisation of `Z`, with the generators.
* `Uq.latticeSpecialization.apply_single_eq_zero`: where it vanishes.
-/

noncomputable section

open LeadingExponent Module

namespace QuantumGroup.Uq.latticeSpecialization

/-- If an algebra map on the monomials `F^a K_x E^b` vanishes at each factor `E`, then it vanishes
for `b ≠ 0`. -/
theorem apply_single_eq_zero {M Λ J k A : Type*} [AddCommMonoid M] [AddCommMonoid Λ] [DecidableEq J]
    [CommSemiring k] [Semiring A] [Algebra k A] {φ : AddMonoidAlgebra k (M × Λ × (J → ℕ)) →ₐ[k] A}
    (hφ : ∀ r, φ (.single (0, 0, Pi.single r 1) 1) = 0) (a : M) (x : Λ) {b : J → ℕ} (hb : b ≠ 0) :
    φ (.single (a, x, b) 1) = 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hb
  have h : (a, x, b) = (a, x, b - Pi.single r 1) + (0, 0, Pi.single r 1) := by
    refine Prod.ext (add_zero a).symm (Prod.ext (add_zero x).symm (funext fun j => ?_))
    obtain rfl | hj := eq_or_ne j r
    · simpa using (Nat.sub_add_cancel (Nat.pos_of_ne_zero hr)).symm
    · simp [hj]
  rw [h, ← one_mul (1 : k), ← AddMonoidAlgebra.single_mul_single, map_mul, hφ, mul_zero]

variable {I Λ k : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Λ] [Field k] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {ζ : kˣ} {l : ℕ} {w : List I} {hC : C.IsFiniteType} {hg : IsGoodValue C ζ}
  {hw : C.IsLongestWord w} {X : Type*} [AddCommGroup X]
  {cl : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) →+ X}
  {ρ : X → (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)}
  {div : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) →
    (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)}
  {b : Basis ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) k (latticeSpecialization k R ζ)}

variable (hC hg hw) in
/-- The monomial of a torus element. -/
theorem monomial_torus (x : Λ) : monomial R hC hg hw (0, x, 0) = K k R ζ x := by
  rw [monomial, specMonomial_torus, ofRootLattice_K, map_zero, K_zero, one_mul, mul_one]

/-- **The `l`-centre is the algebra of the monoid** of the central monomials. -/
theorem exists_centralHom (hb : ⇑b = monomial R hC hg hw) (h : IsCentralLattice b l cl ρ div)
    {Z : Type*} [CommRing Z] [Algebra k Z] [Algebra Z (latticeSpecialization k R ζ)]
    [IsScalarTower k Z (latticeSpecialization k R ζ)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization k R ζ)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization k R ζ)).range ↔
      x ∈ Submodule.span k (Set.range fun p => monomial R hC hg hw (l • p))) :
    ∃ g : AddMonoidAlgebra k ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) →ₐ[k] Z,
      Function.Surjective g ∧ (∀ f, algebraMap Z _ (g f) = h.latticeHom f) ∧
      (∀ x, algebraMap Z _ (g (.single (0, x, 0) 1)) = K k R ζ (l • x)) ∧
      (∀ r, algebraMap Z _ (g (.single (0, 0, Pi.single r 1) 1)) =
        ofRootLattice R (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l) ∧
      ∀ r, ∃ c : k, c ≠ 0 ∧ algebraMap Z _ (c • g (.single (Pi.single r 1, 0, 0) 1)) =
        ofRootLattice R (deConciniKacSpecialization.negRootVector k C ζ w r) ^ l := by
  let i := IsScalarTower.toAlgHom k Z (latticeSpecialization k R ζ)
  let g : AddMonoidAlgebra k ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) →ₐ[k] Z :=
    (AlgEquiv.ofInjective i hZ).symm.toAlgHom.comp
      (h.latticeHom.codRestrict i.range fun f => (hZ' _).2 <| by
        rw [← hb, ← h.range_latticeHom]
        exact ⟨f, rfl⟩)
  have hig f : algebraMap Z (latticeSpecialization k R ζ) (g f) = h.latticeHom f :=
    congrArg Subtype.val ((AlgEquiv.ofInjective i hZ).apply_symm_apply _)
  have h1 p : algebraMap Z (latticeSpecialization k R ζ) (g (.single p 1)) =
      monomial R hC hg hw (l • p) := by
    rw [hig, h.latticeHom_single, one_smul, hb]
  refine ⟨g, fun z => ?_, hig, fun x => ?_, fun r => ?_, fun r => ?_⟩
  · have h2 : algebraMap Z (latticeSpecialization k R ζ) z ∈
        Subalgebra.toSubmodule h.latticeHom.range := by
      rw [h.range_latticeHom, hb, ← hZ']
      exact ⟨z, rfl⟩
    obtain ⟨f, hf⟩ := h2
    exact ⟨f, hZ ((hig f).trans hf)⟩
  · rw [h1, Prod.smul_mk, Prod.smul_mk, smul_zero, monomial_torus]
  · have h2 := ofRootLattice_specMonomial (R := R) hC hg hw (0, 0, Pi.single r l)
    rw [specMonomial_single_pos, map_pow, map_zero] at h2
    rw [h1, h2, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, ← Pi.single_smul, smul_eq_mul,
      mul_one]
  · obtain ⟨c, hc, hc'⟩ := exists_negRootVector_eq_smul (k := k) hC hg w r
    have h2 := ofRootLattice_specMonomial (R := R) hC hg hw (Pi.single r l, 0, 0)
    rw [specMonomial_single_neg, map_pow, map_zero] at h2
    refine ⟨c ^ l, pow_ne_zero l hc, ?_⟩
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, h1, hc',
      map_smul, smul_pow, h2, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, ← Pi.single_smul,
      smul_eq_mul, mul_one]

end QuantumGroup.Uq.latticeSpecialization

end
