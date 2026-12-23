import Canon.Lemmas.LanglandsStatement.Satake.CellAttractor
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.SatakeTheory.SchubertCells.RootFlow

/-!
# Charts of the slots of a lattice and fields of root vectors

A chart of the lattice ambient whose columns are the slots of the lattice of `t^ν`, in any order,
has the pairs of a slot of the lattice and another slot as variables. Closed sets in the chart are
given by the polynomials that vanish at their points, and the polynomials that vanish on a set
stable under arcs are stable under the fields of root vectors.

## Main definitions

* `MainEquivalence.slotVariables`: the variables by slots.
* `MainEquivalence.slotTrace`: the coordinates of the points of a set.

## Main results

* `MainEquivalence.ringKrullDim_quotient_slotTrace_le`: dimensions.
* `MainEquivalence.blockField_mem_vanishingIdeal`: sets stable under arcs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement
open LanglandsStatement.MatrixRealisation
open Grassmannian (ProductVariables)
open MvPolynomial hiding IsHomogeneous

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {σ : MatrixRealisation k H} {N : ℕ} {ν : Λ →+ ℤ}
  (F : ∀ j, FDComod.WeightFrame T.torus (σ.coeff j)) {d : σ.AmbientDim N}
  {J : ∀ j, Fin (d j) → σ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
  (hJν : ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot ν (F j).weight N p)

/-- The variables of a chart whose columns are the slots of a lattice, by slots. -/
def slotVariables : ProductVariables J ≃ Σ j, LatticeSlot F ν N j × OtherSlot F ν N j :=
  Equiv.sigmaCongrRight fun j =>
    ((Equiv.ofInjective (J j) (hJ j)).trans (Equiv.subtypeEquivRight (hJν j))).prodCongr
      (Equiv.subtypeEquivRight fun p => not_congr (hJν j p))

/-- The point of a loop in such a chart, by rows for the slots of the lattice. -/
theorem loopClosedPoint_eq_slotChart_iff (x : LoopGroup k H k)
    (y : (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) → k) :
    σ.loopClosedPoint N x = σ.frameChart N k hJ (weightSlotFrame F N)
        (pointToPoint (y ∘ slotVariables F hJ hJν)) ↔
      ∀ j, frameWindow F N x j = Submodule.span k (Set.range fun p : LatticeSlot F ν N j =>
        fun q => if hq : InLatticeSlot ν (F j).weight N q then if p.1 = q then 1 else 0
          else y ⟨j, p, ⟨q, hq⟩⟩) := by
  classical
  refine (σ.loopClosedPoint_eq_frameChart_iff hJ _ x _).trans (forall_congr' fun j => ?_)
  refine (window_eq_span_iff F fun a => σ.pointMatrix J _ j a).trans ?_
  let e : Fin (d j) ≃ LatticeSlot F ν N j :=
    (Equiv.ofInjective (J j) (hJ j)).trans (Equiv.subtypeEquivRight (hJν j))
  have h : (fun a => σ.pointMatrix J (y ∘ slotVariables F hJ hJν) j a) =
      (fun p : LatticeSlot F ν N j => fun q => if hq : InLatticeSlot ν (F j).weight N q then
        if p.1 = q then 1 else 0 else y ⟨j, p, ⟨q, hq⟩⟩) ∘ e := by
    funext a q
    by_cases hq : InLatticeSlot ν (F j).weight N q
    · obtain ⟨b, rfl⟩ := (hJν j q).2 hq
      have h1 := congrFun (congrFun (σ.pointMatrix_submatrix hJ
        (y ∘ slotVariables F hJ hJν) j) a) b
      rw [Function.comp_apply, dif_pos hq]
      exact h1.trans ((Matrix.one_apply ..).trans (if_congr (hJ j).eq_iff.symm rfl rfl))
    · have hq' : q ∉ Set.range (J j) := fun h => hq ((hJν j q).1 h)
      rw [Function.comp_apply, dif_neg hq, MatrixRealisation.pointMatrix, Matrix.map_apply,
        Grassmannian.productNormal_apply J j _ hq', eval_X]
      rfl
  rw [h, e.surjective.range_comp]

/-- The coordinates of the points of a set in such a chart. -/
def slotTrace (C : Set (σ.latticeAmbient N k).left) :
    Set ((Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) → k) :=
  {y | σ.frameChart N k hJ (weightSlotFrame F N) (pointToPoint (y ∘ slotVariables F hJ hJν)) ∈ C}

/-- The points of a chart are closed. -/
theorem frameChart_pointToPoint_mem_closedPoints (y : ProductVariables J → k) :
    σ.frameChart N k hJ (weightSlotFrame F N) (pointToPoint y) ∈
      closedPoints (σ.latticeAmbient N k).left := by
  have := jacobsonSpace_latticeAmbient σ (N := N)
  exact (σ.frameChart N k hJ (weightSlotFrame F N)).isOpenEmbedding.preimage_closedPoints.superset
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
      (isMaximal_iff_eq_vanishingIdeal_singleton.2 ⟨y, rfl⟩))

variable {C : Set (σ.latticeAmbient N k).left}

/-- A closed set in a chart is given by the polynomials that vanish at its points. -/
theorem frameChart_comap_mem (hC : IsClosed C)
    {p : PrimeSpectrum (MvPolynomial (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k)}
    (hp : vanishingIdeal k (slotTrace F hJ hJν C) ≤ p.asIdeal) :
    σ.frameChart N k hJ (weightSlotFrame F N)
      (PrimeSpectrum.comap (rename (slotVariables F hJ hJν)).toRingHom p) ∈ C := by
  have h := hC.preimage (σ.frameChart N k hJ (weightSlotFrame F N)).continuous
  refine h.closure_subset ((PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).subset
    fun f hf => hp fun y hy => ?_)
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  exact (PrimeSpectrum.mem_vanishingIdeal _ _).1 hf _ hy _ rfl

/-- The coordinates of the points of a closed set are closed. -/
theorem zeroLocus_vanishingIdeal_slotTrace_subset (hC : IsClosed C) :
    zeroLocus k (vanishingIdeal k (slotTrace F hJ hJν C)) ⊆ slotTrace F hJ hJν C := fun y hy => by
  have h := frameChart_comap_mem F hJ hJν hC (p := pointToPoint y)
    fun f hf => (mem_vanishingIdeal_singleton_iff ..).2 (hy f hf)
  rwa [show PrimeSpectrum.comap (rename (slotVariables F hJ hJν)).toRingHom (pointToPoint y) =
    pointToPoint (y ∘ slotVariables F hJ hJν) from PrimeSpectrum.ext (Ideal.ext fun f =>
      (mem_vanishingIdeal_singleton_iff _ _).trans ((aeval_rename _ _ _).congr_left.trans
        (mem_vanishingIdeal_singleton_iff _ _).symm))] at h

/-- The dimension of the part of a closed set where some coordinates vanish. -/
theorem ringKrullDim_quotient_slotTrace_le (hC : IsClosed C)
    (S : Set (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j)) :
    ringKrullDim (MvPolynomial (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k ⧸
        vanishingIdeal k (slotTrace F hJ hJν C) ⊔ Ideal.span (X '' S)) ≤
      topologicalKrullDim ↥(σ.frameZeroLocus N hJ (weightSlotFrame F N)
        (slotVariables F hJ hJν ⁻¹' S) ∩ C) := by
  set K := vanishingIdeal k (slotTrace F hJ hJν C) ⊔ Ideal.span (X '' S)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  refine (((σ.frameChart N k hJ (weightSlotFrame F N)).isOpenEmbedding.isInducing.comp
    (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _
      ((Ideal.Quotient.mk K).comp (rename (slotVariables F hJ hJν)).toRingHom)
      (Ideal.Quotient.mk_surjective.comp (rename_surjective _
        (slotVariables F hJ hJν).surjective))).isInducing).codRestrict
          fun q => ?_).topologicalKrullDim_le
  have hq : K ≤ (PrimeSpectrum.comap (Ideal.Quotient.mk K) q).asIdeal := fun x hx => by
    change Ideal.Quotient.mk K x ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact zero_mem _
  refine ⟨⟨⟨_, rfl⟩, fun h => ?_⟩, frameChart_comap_mem F hJ hJν hC (le_sup_left.trans hq)⟩
  obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 h
  refine (mem_basicOpen_chartSections_iff (σ.frameChart N k hJ (weightSlotFrame F N)) (X i) _).1 h
    (?_ : Ideal.Quotient.mk K (rename (slotVariables F hJ hJν) (X i)) ∈ q.asIdeal)
  rw [rename_X]
  exact hq (Ideal.mem_sup_right (Ideal.subset_span ⟨_, hi, rfl⟩))

variable {μ : Λ →+ ℤ} (h : ArcGroup k H k) {g : LoopGroup k H k} (hg : σ.IsBounded N g)

include hg

/-- Arcs keep the Schubert varieties. -/
theorem loopClosedPoint_arc_mul_mem_schubertVariety
    (hC : σ.loopClosedPoint N g ∈ σ.schubertVariety T N μ) :
    σ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * g) ∈ σ.schubertVariety T N μ := by
  rw [← σ.jetTranslation_loopClosedPoint N h fun j => ((σ.isBounded_iff N).1 hg j).1]
  exact map_mem_closure (σ.jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom.left.continuous hC
    fun z hz => σ.jetTranslation_mem_levelPoints T h hz

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- Arcs keep the Schubert cells. -/
theorem loopClosedPoint_arc_mul_mem_schubertCell (hμ : T.IsDominant μ)
    (hC : σ.loopClosedPoint N g ∈ σ.schubertCell T N μ) :
    σ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * g) ∈ σ.schubertCell T N μ := by
  have h1 := σ.jetTranslation_mem_levelPoints T h
    ((σ.schubertCell_inter_closedPoints hH T hμ).subset ⟨hC, σ.isClosed_loopClosedPoint g⟩)
  rw [σ.jetTranslation_loopClosedPoint N h fun j => ((σ.isBounded_iff N).1 hg j).1] at h1
  exact ((σ.schubertCell_inter_closedPoints hH T hμ).superset h1).1

omit hg

/-- **The polynomials that vanish on a set stable under arcs** in a chart are stable under the
fields of root vectors. -/
theorem blockField_mem_vanishingIdeal [Algebra.FiniteType k H] (hCμ : C ⊆ σ.schubertVariety T N μ)
    (hC : ∀ (h : ArcGroup k H k) (g : LoopGroup k H k), σ.IsBounded N g →
      σ.loopClosedPoint N g ∈ C → σ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * g) ∈ C)
    {ξ : PointDerivation k H} (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0) {α : Λ}
    (hξα : ξ ∈ T.weightSpace α) {s : ℕ} (hs : (s : ℤ) ≤ ν α)
    {f : MvPolynomial (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k}
    (hf : f ∈ vanishingIdeal k (slotTrace F hJ hJν C)) :
    GrassmannianChart.blockField (cellBlock F ν N ξ s) f ∈
      vanishingIdeal k (slotTrace F hJ hJν C) := by
  intro y hy
  obtain ⟨g, ⟨hg, -⟩, hgy⟩ := (σ.schubertVariety_inter_closedPoints hH T
    (closure_nonempty_iff.1 ⟨_, hCμ hy⟩)).subset
      ⟨hCμ hy, frameChart_pointToPoint_mem_closedPoints F hJ _⟩
  have hiff (x y) := (loopClosedPoint_eq_slotChart_iff F (cellColumns_injective F ν N)
    (fun j p => not_iff_not.1 (not_mem_range_cellColumns_iff F ν N)) x y).trans
      (loopClosedPoint_eq_slotChart_iff F hJ hJν x y).symm
  obtain ⟨Φ, h0, hd, hc⟩ := exists_rootFlow hξ F ν hξα hs
    (fun j => ((σ.isBounded_iff N).1 hg j).1) ((hiff g y).2 hgy)
  have hΦ : Φ f = 0 := Polynomial.funext fun c => by
    have h1 : (Polynomial.aeval c).comp Φ = aeval fun i => (Φ (X i)).eval c :=
      algHom_ext fun i => by simp [Polynomial.coe_aeval_eq_eval]
    have h2 := hf (fun i => (Φ (X i)).eval c) (by
      rw [slotTrace, Set.mem_ofPred_eq, ← (hiff _ _).1 (hc c)]
      exact hC _ _ hg (hgy ▸ hy))
    rw [← h1] at h2
    simpa [Polynomial.coe_aeval_eq_eval] using h2
  rw [aeval_eq_eval, ← h0, ← hd, hΦ, Polynomial.derivative_zero, Polynomial.eval_zero]

end MainEquivalence
