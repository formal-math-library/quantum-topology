import Canon.Lemmas.SatakeTheory.PointWindow.RationalLoops
import Canon.Lemmas.SatakeTheory.PointWindow.ReducedLoops
import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriChart

/-!
# Families of loops in a big-cell chart

The points of a family of loops over an algebra of finite type lie in a big-cell chart of the
lattice model if those of its values do.  The family is then given by the polynomial functions that
give the coordinates of the values.

## Main definitions

* `SatakeTheory.MainEquivalence.cellChart`: the chart in its variables.

## Main results

* `SatakeTheory.MainEquivalence.exists_chartHom`: the functions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

open LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- An open set that contains the rational points of an algebra of finite type is everything. -/
theorem eq_univ_of_rational_mem {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] {U : Set (PrimeSpectrum R)} (hU : IsOpen U)
    (h : ∀ ψ : R →ₐ[k] k, PrimeSpectrum.comap ψ.toRingHom (IsLocalRing.closedPoint k) ∈ U) :
    U = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.2.ne_top
  obtain ⟨ψ, hψ⟩ := Unicity.exists_algHom_ker_eq (k := k) m
  have e : PrimeSpectrum.comap ψ.toRingHom (IsLocalRing.closedPoint k) = ⟨m, hm.isPrime⟩ :=
    PrimeSpectrum.ext (Eq.trans (by
      ext r
      simp [IsLocalRing.closedPoint, Ideal.mem_comap]) hψ)
  have h1 := h ψ
  rw [e] at h1
  exact ((PrimeSpectrum.le_iff_specializes p ⟨m, hm.isPrime⟩).1 hpm).mem_open hU h1

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (l : X →+ ℤ) (N : ℕ)

/-- The big-cell chart at a translation, in its variables. -/
def cellChart : Spec (.of (MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k)) ⟶
    (ρ.latticeAmbient N k).left :=
  Spec.map (CommRingCat.ofHom
    (MvPolynomial.renameEquiv k (cellVariables Fw l N)).toRingEquiv.toRingHom) ≫
    ρ.frameChart N k (cellColumns_injective Fw l N) (cellFrame Fw N)

instance : IsOpenImmersion (cellChart Fw l N) := by
  have : IsIso (CommRingCat.ofHom
    (MvPolynomial.renameEquiv k (cellVariables Fw l N)).toRingEquiv.toRingHom) :=
    (MvPolynomial.renameEquiv k (cellVariables Fw l N)).toRingEquiv.toCommRingCatIso.isIso_hom
  unfold cellChart
  infer_instance

/-- The chart is one over the ground field. -/
theorem cellChart_hom : cellChart Fw l N ≫ (ρ.latticeAmbient N k).hom =
    Spec.map (CommRingCat.ofHom (algebraMap k
      (MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k))) := by
  rw [cellChart, Category.assoc, frameChart_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun c => (MvPolynomial.renameEquiv k (cellVariables Fw l N)).commutes c

/-- The rational points of the chart. -/
theorem cellChart_pointToPoint (y : (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) → k) :
    cellChart Fw l N (MvPolynomial.pointToPoint y) = cellChartPoint N Fw l y := by
  refine (Scheme.Hom.comp_apply _ _ _).trans (congrArg
    (ρ.frameChart N k (cellColumns_injective Fw l N) (cellFrame Fw N)) ?_)
  refine PrimeSpectrum.ext (Ideal.ext fun f => ?_)
  change MvPolynomial.rename (cellVariables Fw l N) f ∈ MvPolynomial.vanishingIdeal k {y} ↔
    f ∈ MvPolynomial.vanishingIdeal k {y ∘ cellVariables Fw l N}
  simp [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.aeval_rename]

/-- **Loops with values in a chart** are polynomial points of it. -/
theorem exists_chartHom {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (h : ∀ ψ : R →ₐ[k] k, ∃ y, ρ.loopClosedPoint N (pointsMap k H (mapCoeffAlgHom ψ) g) =
      cellChartPoint N Fw l y) :
    ∃ Θ : MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k →ₐ[k] R,
      Spec.map (CommRingCat.ofHom Θ.toRingHom) ≫ cellChart Fw l N = windowPoint hg ∧
      ∀ (ψ : R →ₐ[k] k) y, ρ.loopClosedPoint N (pointsMap k H (mapCoeffAlgHom ψ) g) =
        cellChartPoint N Fw l y → ψ.comp Θ = MvPolynomial.aeval y := by
  have hpt (ψ : R →ₐ[k] k) : windowPoint hg (PrimeSpectrum.comap ψ.toRingHom
      (IsLocalRing.closedPoint k)) =
      ρ.loopClosedPoint N (pointsMap k H (mapCoeffAlgHom ψ) g) := by
    rw [loopClosedPoint, ← windowPoint_eq_loopPoint (hg.map ψ), ← map_windowPoint hg ψ]
    rfl
  have hrange : Set.range (windowPoint hg) ⊆ Set.range (cellChart Fw l N) := by
    have h1 := eq_univ_of_rational_mem (k := k)
      (((cellChart Fw l N).opensRange.2).preimage (windowPoint hg).continuous) fun ψ => by
        obtain ⟨y, hy⟩ := h ψ
        exact ⟨MvPolynomial.pointToPoint y, (cellChart_pointToPoint Fw l N y).trans
          (hy.symm.trans (hpt ψ).symm)⟩
    rintro _ ⟨x, rfl⟩
    exact (h1 ▸ Set.mem_univ x : x ∈ (windowPoint hg) ⁻¹' _)
  obtain ⟨θ, hθ⟩ := Spec.map_surjective
    (IsOpenImmersion.lift (cellChart Fw l N) (windowPoint hg) hrange)
  have hfac : Spec.map θ ≫ cellChart Fw l N = windowPoint hg := by
    rw [hθ, IsOpenImmersion.lift_fac]
  have hw := congrArg (· ≫ (ρ.latticeAmbient N k).hom) hfac
  simp only [Category.assoc, cellChart_hom, windowPoint_hom] at hw
  rw [← Spec.map_comp] at hw
  have hc := Spec.map_injective hw
  let Θ : MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k →ₐ[k] R :=
    { θ.hom with commutes' := fun c => RingHom.congr_fun (congrArg CommRingCat.Hom.hom hc) c }
  refine ⟨Θ, hfac, fun ψ y hy => ?_⟩
  have e := MvPolynomial.aeval_unique (ψ.comp Θ)
  rw [e]
  congr 1
  refine MvPolynomial.pointToPoint_injective (k := k)
    ((cellChart Fw l N).isOpenEmbedding.injective ?_)
  refine Eq.trans ?_ ((hpt ψ).trans (hy.trans (cellChart_pointToPoint Fw l N y).symm))
  rw [← hfac]
  refine Eq.trans (congrArg (cellChart Fw l N) (PrimeSpectrum.ext (Ideal.ext fun f => ?_)))
    (Scheme.Hom.comp_apply _ _ _).symm
  change f ∈ MvPolynomial.vanishingIdeal k _ ↔ ψ (Θ f) ∈ IsLocalRing.maximalIdeal k
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, ← e]
  simp

end SatakeTheory.MainEquivalence
