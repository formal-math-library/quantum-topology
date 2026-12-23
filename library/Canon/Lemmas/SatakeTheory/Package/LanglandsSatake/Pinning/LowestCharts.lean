import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.FibreDimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.CellChartTrace
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.LowestClassChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.OppositeBorel

/-!
# The charts at the highest and at the lowest translation of an orbit

Let `μ` be dominant and `y` the antidominant translation in its orbit. The big-cell charts at
`t^μ` and at `t^y` are affine spaces in which the cell of `μ` is the same number of coordinates
set to zero, with the centres as origins; the boundary of the cell misses both, they lie in one
dimension, and they share a point of the cell.
For the chart at `t^y` these are the coordinates of the opposite Borel subgroup.

## Main results

* `LanglandsSatake.exists_chart_of_cell`: the coordinates of one chart as an isomorphism.
* `LanglandsSatake.exists_lowestCharts`: the two charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation
  HopfAlgebra

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H)
  (P : BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG

/-- The chart at a dominant translation as affine space, the cell being `σ = 0`. -/
theorem exists_chart_of_cell (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {ν : X →+ ℤ}
    (hν : P.IsDominant ν) (hb : ρ.IsBounded N (P.loopPoint ν))
    {U : (ρ.latticeAmbient N k).left.Opens} (hU : cellOpen F ν N = U)
    {Y : Set (ρ.latticeAmbient N k).left} (hY : ρ.schubertCell P N ν = Y)
    {x₀ : (ρ.latticeAmbient N k).left} (hx₀ : ρ.loopClosedPoint N (P.loopPoint ν) = x₀) :
    ∃ (d p : ℕ) (φ : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] Γ((ρ.latticeAmbient N k).left, U)),
      (d : ℤ) = ν P.twoRho ∧ U ≤ dimensionLocus (ρ.latticeAmbient N k) (d + p) ∧
      (∀ i, x₀ ∉ (ρ.latticeAmbient N k).left.basicOpen (φ (MvPolynomial.X i))) ∧
      (U : Set (ρ.latticeAmbient N k).left) ⊆ coborder Y ∧
      ∀ x ∈ U, x ∈ Y ↔ ∀ j,
        x ∉ (ρ.latticeAmbient N k).left.basicOpen (φ (MvPolynomial.X (Sum.inr j))) := by
  subst hU hY hx₀
  obtain ⟨d, p, c, hd, hc, -, horigin, hcob, -, hS, -⟩ := exists_cellChartTrace hG P ρ F hν hb
  have hU := isAffineOpen_cellOpen F ν N
  have hφ : ∀ i, (AlgEquiv.ofBijective _ hc) (MvPolynomial.X i) = c.coord i :=
    fun i => MvPolynomial.aeval_X _ i
  refine ⟨d, p, AlgEquiv.ofBijective _ hc, hd, ?_, fun i => hφ i ▸ horigin i, hcob, fun x hx => ?_⟩
  · have : Algebra.Smooth k Γ((ρ.latticeAmbient N k).left, cellOpen F ν N) :=
      smooth_sections (k := k) hU
    exact le_dimensionLocus_of_coordinateSystem hU (c.reindex finSumFinEquiv)
  · simp only [hS x hx, hφ, Set.forall_mem_range]

/-- **The two charts.** -/
theorem exists_lowestCharts (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
    {μ y : X →+ ℤ} (hμ : P.IsDominant μ)
    (hy : P.IsDominant (-y)) (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ)
    (hbμ : ρ.IsBounded N (P.loopPoint μ)) (hby : ρ.IsBounded N (P.loopPoint y)) :
    ∃ (d q : ℕ) (φ : MvPolynomial (Fin d ⊕ Fin q) k ≃ₐ[k]
        Γ((ρ.latticeAmbient N k).left, cellOpen F μ N))
      (φ' : MvPolynomial (Fin d ⊕ Fin q) k ≃ₐ[k]
        Γ((ρ.latticeAmbient N k).left, cellOpen F y N)),
      ((d + q : ℕ) : ℤ) + y P.twoRho = q ∧
      cellOpen F μ N ≤ dimensionLocus (ρ.latticeAmbient N k) (d + q) ∧
      cellOpen F y N ≤ dimensionLocus (ρ.latticeAmbient N k) (d + q) ∧
      (∀ i, ρ.loopClosedPoint N (P.loopPoint y) ∉
        (ρ.latticeAmbient N k).left.basicOpen (φ' (MvPolynomial.X i))) ∧
      (cellOpen F μ N : Set (ρ.latticeAmbient N k).left) ⊆ coborder (ρ.schubertCell P N μ) ∧
      (cellOpen F y N : Set (ρ.latticeAmbient N k).left) ⊆ coborder (ρ.schubertCell P N μ) ∧
      (∀ x ∈ cellOpen F μ N, x ∈ ρ.schubertCell P N μ ↔ ∀ j,
        x ∉ (ρ.latticeAmbient N k).left.basicOpen (φ (MvPolynomial.X (Sum.inr j)))) ∧
      (∀ x ∈ cellOpen F y N, x ∈ ρ.schubertCell P N μ ↔ ∀ j,
        x ∉ (ρ.latticeAmbient N k).left.basicOpen (φ' (MvPolynomial.X (Sum.inr j)))) ∧
      ∃ x ∈ ρ.schubertCell P N μ, x ∈ cellOpen F μ N ⊓ cellOpen F y N := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨P', hT, -, htwo, hdom, -, -, -⟩ := exists_oppositeBorel hG P
  obtain ⟨F', hF'⟩ := exists_cellOpen_eq_of_torus_eq ρ hT F
  have hy' : P'.IsDominant y := (hdom y).2 hy
  have hcell : ρ.schubertCell P' N y = ρ.schubertCell P N μ :=
    (schubertCell_eq_of_torus_eq ρ hT N y).trans <| by
      simp only [schubertCell, schubertVariety, schubertPoints, arcOrbit_eq_of_mem P hyμ]
  obtain ⟨d, q, φ, hd, hn, -, hcob, hS⟩ := exists_chart_of_cell hG P ρ F hμ hbμ rfl rfl rfl
  obtain ⟨d', q', φ', hd', hn', horigin', hcob', hS'⟩ :=
    exists_chart_of_cell hG P' ρ F' hy' (by rwa [loopPoint_eq_of_torus_eq hT]) (hF' y N) hcell
      (x₀ := ρ.loopClosedPoint N (P.loopPoint y)) (by rw [loopPoint_eq_of_torus_eq hT])
  have hμmem : ρ.loopClosedPoint N (P.loopPoint μ) ∈ ρ.schubertCell P N μ :=
    ((ρ.schubertCell_inter_closedPoints hG P hμ).superset ⟨_, ⟨hbμ, 1, by simp⟩, rfl⟩).1
  have hymem : ρ.loopClosedPoint N (P.loopPoint y) ∈ ρ.schubertCell P N μ :=
    ((ρ.schubertCell_inter_closedPoints hG P hμ).superset ⟨_, ⟨hby, hyμ⟩, rfl⟩).1
  obtain ⟨z, hz, hzU⟩ := (ρ.isIrreducible_schubertCell hG P hμ hbμ).2 _ _
    (cellOpen F μ N).2 (cellOpen F y N).2
    ⟨_, hμmem, loopClosedPoint_mem_cellOpen F μ hbμ⟩
    ⟨_, hymem, loopClosedPoint_mem_cellOpen F y hby⟩
  have hlow := (lowest_translation hG P hμ hy hyμ).1
  obtain rfl : d' = d := by
    rw [htwo, map_neg, hlow, neg_neg, ← hd] at hd'
    exact_mod_cast hd'
  obtain rfl : q' = q := Nat.add_left_cancel (dimensionLocus_unique (hn' hzU.2) (hn hzU.1))
  exact ⟨d', q', φ, φ', by rw [hlow, ← hd]; push_cast; ring, hn, hn', horigin', hcob, hcob', hS,
    hS', z, hz, hzU⟩

end SatakePackage.LanglandsSatake
