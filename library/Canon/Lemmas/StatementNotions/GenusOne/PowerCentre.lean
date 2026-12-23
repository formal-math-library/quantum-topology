/-
The l-centre of the specialised form of a quantum group as a commutative ring.
-/
import Canon.Lemmas.QuantumGroup.DCK.DecreasingMonomials
import Canon.Lemmas.QuantumGroup.DCK.LatticeCentral
import Canon.Lemmas.RingTheory.LeadingExponent.Central
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrix
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# The `l`-centre of the specialised form

At a primitive `l`-th root of unity the monomials `F^a K_x E^b` with all exponents and `x` divisible
by `l` span a central subalgebra, the `l`-centre.  It is the ring of functions on a big cell.

## Main results

* `QuantumGroup.Uq.latticeSpecialization.exists_powerCentre`: the `l`-centre as a commutative ring.
* `StatementNotions.GenusOne.toSubmodule_powerPart`: for a reductive group it is `powerPart`.
-/

noncomputable section

open Module QuantumGroup LeadingExponent

namespace QuantumGroup.Uq.latticeSpecialization

/-- **The `l`-centre** as a commutative ring. -/
theorem exists_powerCentre {I Λ k : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {C : CartanDatum I} [Fintype I] [DecidableEq I] [Field k] {ζ : kˣ} {l : ℕ} {w : List I}
    (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ) (hw : C.IsLongestWord w)
    {R : LatticeDatum C Λ} (hR : Function.Injective (rootSum R)) :
    ∃ (Z : Type) (_ : CommRing Z) (_ : Algebra k Z) (_ : Algebra Z (latticeSpecialization k R ζ)),
      IsScalarTower k Z (latticeSpecialization k R ζ) ∧
      Function.Injective (algebraMap Z (latticeSpecialization k R ζ)) ∧
      ∀ x, x ∈ (algebraMap Z (latticeSpecialization k R ζ)).range ↔
        x ∈ Submodule.span k (Set.range fun p => monomial R hC hg hw (l • p)) := by
  have : NeZero l := ⟨by omega⟩
  obtain ⟨b, hb⟩ := exists_basis_monomial (R := R) hC hg hw hR
  have h := isCentralLattice_monomial hC hl hodd hd hζ hg hw (Module.Free.chooseBasis ℤ Λ) hR b hb
  let := h.latticeHom.toRingHom.toAlgebra' h.latticeHom_commute
  refine ⟨_, inferInstance, inferInstance, inferInstance,
    .of_algebraMap_eq' h.latticeHom.comp_algebraMap.symm, h.latticeHom_injective, fun x => ?_⟩
  rw [← hb, ← h.range_latticeHom]
  rfl

end QuantumGroup.Uq.latticeSpecialization

namespace StatementNotions.GenusOne

open Uq Uq.latticeSpecialization

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {w : List I}

/-- **The `l`-centre of the quantum group** is the span of the monomials with exponents divisible by
`l`. -/
theorem toSubmodule_powerPart (hq : G.IsFrobeniusOrder q) (hw : G.cartan.IsLongestWord w)
    (hg : IsGoodValue G.cartan q) : Subalgebra.toSubmodule (powerPart G q) = Submodule.span ℂ
      (Set.range fun p => monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)) := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have : NeZero (orderOf q) := ⟨by have := hq.one_lt; omega⟩
  obtain ⟨b, hb⟩ := exists_basis_monomial (R := G.weightDatum) G.isFiniteType hg hw
    (injective_rootSum_weightDatum G)
  have h := isCentralLattice_monomial G.isFiniteType hq.one_lt hq.odd hq.coprime hζ hg hw
    (Module.Free.chooseBasis ℤ Λ)
    (injective_rootSum_weightDatum G) b hb
  have hS (p) : monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p) ∈
      h.latticeHom.range :=
    ⟨.single p 1, (h.latticeHom_single p 1).trans (by rw [one_smul, hb])⟩
  have h1 : specMonomial G.isFiniteType hg hw (0, 0, 0) = 1 := by
    rw [specMonomial_torus G.isFiniteType hg hw, ← specHom_K hg, Uq.K_zero, map_one]
  have hpos (n : Fin w.length → ℕ) :
      monomial G.weightDatum G.isFiniteType hg hw (0, 0, n) =
        ofRootLattice G.weightDatum (specMonomial G.isFiniteType hg hw (0, 0, n)) := by
    simp only [monomial, h1, map_one, latticeSpecialization.K_zero, one_mul]
  have hneg (n : Fin w.length → ℕ) :
      monomial G.weightDatum G.isFiniteType hg hw (n, 0, 0) =
        ofRootLattice G.weightDatum (specMonomial G.isFiniteType hg hw (n, 0, 0)) := by
    simp only [monomial, h1, map_one, latticeSpecialization.K_zero, mul_one]
  have hE (n : Fin w.length → ℕ) (hn : ∀ r, orderOf q ∣ n r) :
      ofRootLattice G.weightDatum (specE G.cartan q w n) ∈ h.latticeHom.range := by
    rw [specE, map_list_prod]
    refine Subalgebra.list_prod_mem _ fun x hx => ?_
    obtain ⟨r, rfl⟩ : ∃ r, ofRootLattice G.weightDatum
        (deConciniKacSpecialization.posRootVector ℂ G.cartan q w r ^ n r) = x := by
      simpa using hx
    obtain ⟨m, hm⟩ := hn r
    have h2 := hS (0, 0, Pi.single r m)
    simp only [Prod.smul_mk, smul_zero] at h2
    rwa [← Pi.single_smul, smul_eq_mul, ← hm, hpos,
      specMonomial_single_pos G.isFiniteType hg hw] at h2
  have hF (n : Fin w.length → ℕ) (hn : ∀ r, orderOf q ∣ n r) :
      ofRootLattice G.weightDatum (specF G.cartan q w n) ∈ h.latticeHom.range := by
    rw [specF, specE, map_list_prod, map_list_prod]
    refine Subalgebra.list_prod_mem _ fun x hx => ?_
    obtain ⟨r, rfl⟩ : ∃ r, ofRootLattice G.weightDatum (chevalleySpec ℂ G.cartan q
        (deConciniKacSpecialization.posRootVector ℂ G.cartan q w r ^ n r)) = x := by
      simpa using hx
    obtain ⟨m, hm⟩ := hn r
    have h2 := hS (Pi.single r m, 0, 0)
    simp only [Prod.smul_mk, smul_zero] at h2
    rwa [← Pi.single_smul, smul_eq_mul, ← hm, hneg,
      specMonomial_single_neg G.isFiniteType hg hw, ← map_pow] at h2
  rw [← hb, ← h.range_latticeHom]
  congr 1
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) ?_
  · rw [← Subalgebra.toSubmodule.le_iff_le, ← span_specE_powers G.isFiniteType hw hq.one_lt
      hq.odd hq.coprime hζ G.weightDatum (injective_rootSum_weightDatum G), Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    exact hE n hn
  · rw [← Subalgebra.toSubmodule.le_iff_le, ← span_specF_powers G.isFiniteType hw hq.one_lt
      hq.odd hq.coprime hζ G.weightDatum (injective_rootSum_weightDatum G), Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    exact hF n hn
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨x, rfl⟩
    have h2 := hS (0, x, 0)
    simp only [Prod.smul_mk, smul_zero] at h2
    simpa only [monomial, h1, map_one, one_mul, mul_one, SetLike.mem_coe] using h2
  · have hadj (n : Fin w.length → ℕ) : ofRootLattice G.weightDatum
        (specMonomial G.isFiniteType hg hw (0, 0, n)) ∈
          Algebra.adjoin ℂ (Set.range (latticeSpecialization.E ℂ G.weightDatum q)) ∧
        ofRootLattice G.weightDatum (specMonomial G.isFiniteType hg hw (n, 0, 0)) ∈
          Algebra.adjoin ℂ (Set.range (latticeSpecialization.F ℂ G.weightDatum q)) := by
      have h2 : specMonomial G.isFiniteType hg hw (0, 0, n) ∈ Algebra.adjoin ℂ
          (Set.range (deConciniKacSpecialization.E ℂ G.cartan q)) :=
        (adjoin_E_eq_span_specMonomial G.isFiniteType hg hw).ge (Submodule.subset_span ⟨n, rfl⟩)
      constructor
      · have h3 : _ ∈ (Algebra.adjoin ℂ _).map (ofRootLattice G.weightDatum) := ⟨_, h2, rfl⟩
        rw [AlgHom.map_adjoin, ← Set.range_comp] at h3
        simpa [Function.comp_def] using h3
      · have h3 : _ ∈ (Algebra.adjoin ℂ _).map
          ((latticeSpecialization.ofRootLattice G.weightDatum).comp (chevalleySpec ℂ G.cartan q)) :=
          ⟨_, h2, rfl⟩
        rw [AlgHom.map_adjoin, ← Set.range_comp] at h3
        simpa [Function.comp_def, chevalleySpec_specMonomial_pos G.isFiniteType hw hg,
          chevalleySpec_E] using h3
    have hcen (p) : monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p) ∈
        Subalgebra.center ℂ (latticeSpecialization ℂ G.weightDatum q) := by
      have h2 := h.latticeHom_mem_center (.single p 1)
      rwa [h.latticeHom_single, one_smul, hb] at h2
    rw [← Subalgebra.toSubmodule.le_iff_le, h.range_latticeHom, hb, Submodule.span_le]
    rintro _ ⟨⟨m, x, n⟩, rfl⟩
    have h2 := hcen (m, 0, 0)
    have h3 := hcen (0, 0, n)
    simp only [Prod.smul_mk, smul_zero, hpos, hneg] at h2 h3
    have hF' : _ ∈ powerPart G q := (le_sup_right.trans le_sup_left : _ ≤ powerPart G q)
      ⟨(hadj _).2, h2⟩
    have hK' : _ ∈ powerPart G q := (le_sup_right : _ ≤ powerPart G q)
      (Algebra.subset_adjoin ⟨x, rfl⟩)
    exact (powerPart G q).mul_mem ((powerPart G q).mul_mem hF' hK')
      ((le_sup_left.trans le_sup_left : _ ≤ powerPart G q) ⟨(hadj _).1, h3⟩)

end StatementNotions.GenusOne

end
