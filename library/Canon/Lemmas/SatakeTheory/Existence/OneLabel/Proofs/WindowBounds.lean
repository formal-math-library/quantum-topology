import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelCodimension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalEquivalence
import Canon.Lemmas.SatakeTheory.Values.Proofs.OpenCharts
import Canon.Lemmas.SatakeTheory.Values.Proofs.StandardPoints

/-!
# Crystals of modules placed in the degree of a level

The lattice ambient of level `N` has dimension at most `e N`, so the crystal of a D-module on it in
degree `e N` is coconnective for the perverse t-structure.

## Main results

* `SatakeTheory.OneLabel.topologicalKrullDim_latticeAmbient_le`: the dimension.
* `SatakeTheory.OneLabel.mem_perverseCoconnective_of_chartsVanish`: coconnective crystals.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsTheory
  LanglandsStatement Opposite Simplicial SSet TopologicalSpace
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (schemePrestack)

namespace SatakeTheory.OneLabel

attribute [local instance] sectionsAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- The parts of the lattice ambient have dimension at most `e N`. -/
theorem le_levelDegree {x : (ρ.latticeAmbient N k).left} {q : ℕ}
    (hx : x ∈ dimensionLocus (ρ.latticeAmbient N k) q) : q ≤ levelDegree ρ N := by
  obtain ⟨d, J, hJ, h⟩ := ρ.exists_mem_range_standardChart N k x
  rw [dimensionLocus_unique hx (ρ.mem_dimensionLocus_of_mem_standardChart N hJ h), levelDegree,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨e, he⟩ := Nat.le.dest (Nat.lt_succ_iff.1 (d j).2)
  have hm : Fintype.card (ρ.Slots j N) = 2 * (N * ρ.size j) := by
    simp only [Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [show Fintype.card (ρ.Slots j N) - (d j : ℕ) = e by omega, ← mul_pow]
  have : (d j : ℕ) + e = 2 * (N * ρ.size j) := he.trans hm
  nlinarith [sq_nonneg ((d j : ℤ) - e)]

variable [CharZero k]

/-- **The dimension of the lattice ambient.** -/
theorem topologicalKrullDim_latticeAmbient_le :
    topologicalKrullDim (ρ.latticeAmbient N k).left ≤ levelDegree ρ N := by
  have := ρ.smooth_latticeAmbient N k
  choose m V hVm hxV hV c using fun x : (ρ.latticeAmbient N k).left =>
    exists_coordinateChart (X := ρ.latticeAmbient N k) (U := ⊤) (x := x) trivial
  refine topologicalKrullDim_le_of_isOpenEmbedding_cover (fun x => (hV x).fromSpec.base)
    (fun x => (hV x).fromSpec.isOpenEmbedding)
    (fun x => ⟨x, by rw [(hV x).range_fromSpec]; exact hxV x⟩) fun x => ?_
  have : Algebra.Smooth k Γ((ρ.latticeAmbient N k).left, V x) := smooth_sections (k := k) (hV x)
  exact ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le
    (c x).some.ringKrullDim_le).trans (by exact_mod_cast le_levelDegree ρ N (hVm x (hxV x)).2)

omit [CharZero k] in
/-- Charts have at most the dimension of the scheme. -/
theorem ringKrullDim_le_of_isOpenImmersion {X : Over (Spec (CommRingCat.of k))}
    (c : ReductionPoint X) [IsReduced c.1.obj] [IsOpenImmersion c.2.left] :
    ringKrullDim c.1.obj ≤ topologicalKrullDim X.left := by
  let e : (c.1.obj ⧸ nilradical c.1.obj) ≃+* c.1.obj :=
    (Ideal.quotEquivOfEq (nilradical_eq_zero c.1.obj)).trans (RingEquiv.quotientBot _)
  let j : Spec (CommRingCat.of (c.1.obj ⧸ nilradical c.1.obj)) ⟶ X.left := c.2.left
  have : IsOpenImmersion j := ‹_›
  exact ((ringKrullDim_eq_of_ringEquiv e.symm).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm).trans_le
      j.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- **Crystals of modules in the degree of the level are coconnective.** -/
theorem mem_perverseCoconnective_of_chartsVanish [IsAlgClosed k]
    {F : (QCoh (windowPoints ρ N).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : ∀ n : ℤ, -(levelDegree ρ N : ℤ) < n → ChartsVanish F n) :
    F ∈ perverseCoconnective (windowPoints ρ N) := by
  have := ρ.smooth_latticeAmbient N k
  refine (mem_perverseCoconnective_iff F).2 fun z hs hd hfin b hb n hn => ?_
  refine homologyVanishes_of_openCharts (U := ⊤) (fun _ _ => trivial) (s := 0)
    (fun c a hcs hcd hco _ ha n hn => hF n ?_ c hcs hco) hfin hb (by omega)
  have h : a ≤ levelDegree ρ N := by
    exact_mod_cast ha.symm.trans_le ((ringKrullDim_le_of_isOpenImmersion c).trans
      (topologicalKrullDim_latticeAmbient_le ρ N))
  omega

end SatakeTheory.OneLabel

end
