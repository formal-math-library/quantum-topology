/-
The rank of the specialised form with the torus of a lattice over its l-centre.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeCentral
import Canon.Lemmas.RingTheory.LeadingExponent.Central
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The rank over the `l`-centre

At a primitive `l`-th root of unity the specialised form of a lattice datum is free over the span of
the monomials with all exponents and the torus part divisible by `l`.

## Main result

* `Uq.latticeSpecialization.free_and_finite_and_finrank`: its rank is `l` to the number of roots
  plus the rank of the lattice.
-/

noncomputable section

open Module

namespace QuantumGroup.Uq.latticeSpecialization

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} [Fintype I] [DecidableEq I]
  {k : Type*} [Field k] {R : LatticeDatum C Λ} {ζ : kˣ} {l : ℕ} {w : List I}
  (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ) (hw : C.IsLongestWord w)

include hl hodd hd hζ in
/-- **The specialised form is free** over its `l`-centre `Z`. -/
theorem free_and_finite_and_finrank [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hR : Function.Injective (rootSum R)) {Z : Type*} [CommRing Z]
    [Algebra Z (latticeSpecialization k R ζ)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization k R ζ)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization k R ζ)).range ↔
      x ∈ Submodule.span k (Set.range fun p => monomial R hC hg hw (l • p))) :
    Module.Free Z (latticeSpecialization k R ζ) ∧ Module.Finite Z (latticeSpecialization k R ζ) ∧
      finrank Z (latticeSpecialization k R ζ) = l ^ (2 * w.length + finrank ℤ Λ) := by
  have : NeZero l := ⟨by omega⟩
  let β := Module.Free.chooseBasis ℤ Λ
  obtain ⟨b, hb⟩ := exists_basis_monomial (R := R) hC hg hw hR
  have hlat := isCentralLattice_monomial hC hl hodd hd hζ hg hw β hR b hb
  have hZ'' (x) : x ∈ (algebraMap Z (latticeSpecialization k R ζ)).range ↔
      x ∈ hlat.latticeHom.range := by
    rw [hZ', ← hb, ← hlat.range_latticeHom, Subalgebra.mem_toSubmodule]
  obtain ⟨e, -⟩ := hlat.exists_basis_range _ rfl
  let f : Z ≃+* hlat.latticeHom.range := RingEquiv.ofBijective
    ((algebraMap Z (latticeSpecialization k R ζ)).codRestrict hlat.latticeHom.range fun z =>
      (hZ'' _).1 ⟨z, rfl⟩)
    ⟨fun z z' hz => hZ (congrArg Subtype.val hz), fun x =>
      ((hZ'' x).2 x.2).imp fun z hz => Subtype.ext hz⟩
  let e' := e.mapCoeffs f.symm fun x a => by
    obtain ⟨z, rfl⟩ := f.surjective x
    rw [f.symm_apply_apply, Algebra.smul_def]
    rfl
  have : Nontrivial (latticeSpecialization k R ζ) := ⟨b 0, 0, b.ne_zero 0⟩
  have : Nontrivial Z := (algebraMap Z (latticeSpecialization k R ζ)).domain_nontrivial
  refine ⟨.of_basis e', .of_basis e', ?_⟩
  rw [finrank_eq_card_basis e', Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, finrank_eq_card_chooseBasisIndex, ← pow_add,
    ← pow_add]
  congr 1
  ring

end QuantumGroup.Uq.latticeSpecialization
