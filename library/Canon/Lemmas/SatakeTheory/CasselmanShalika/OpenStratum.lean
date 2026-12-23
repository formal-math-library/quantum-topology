import Canon.Lemmas.LanglandsStatement.Satake.CellAttractor
import Canon.Lemmas.SatakeTheory.ArcOrbits.ClosedArcs
import Canon.Lemmas.SatakeTheory.CasselmanShalika.Coefficients

/-!
# The open stratum of a Schubert variety is an orbit of arcs

Let `ν` be a dominant cocharacter.  The semi-infinite orbit of `t^ν` meets the closure of the orbit
of `t^ν` under all arcs in its orbit under the arcs in the unipotent radical, which is an affine
space, and this part is open in the closure.

## Main results

* `SatakeTheory.range_loopPointOver_arcLoop`: the affine space.
* `SatakeTheory.exists_opens_inter_schubertVariety`: it is open.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra LanglandsStatement
  PositiveGradedBialgebra TopologicalSpace
open SatakeTheory.OneLabel (HasLevel loopPointOver)

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  {ρ : MatrixRealisation k H} {N : ℕ} {ν : X →+ ℤ}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Translates of `t^ν` by arcs in the unipotent radical. -/
theorem loopQuotientPoint_arcLoop_mem (ν : X →+ ℤ) (n : Points k (H ⧸ P.radical) (PowerSeries k)) :
    loopQuotientPoint k H (.of k k) (P.arcLoop (R := .of k k) ν n) ∈
      P.semiInfiniteOrbit ν ∩ P.arcOrbit ν := by
  rw [BorelTorus.arcLoop_ground]
  exact ⟨⟨_, fun b hb ↦ (congrArg (HahnSeries.ofPowerSeries ℤ k)
    (subgroupPoints_vanish P.radical n hb)).trans (map_zero _), rfl⟩, _, rfl⟩

include hH

/-- The part of the semi-infinite orbit of `t^ν` in the closure of its orbit under all arcs. -/
theorem exists_arcLoop_eq (hν : P.IsDominant ν) {z : (loopQuotient k H).obj (.of k k)}
    (hz : z ∈ P.semiInfiniteOrbit ν) (hz' : z ∈ closure (P.arcOrbit ν)) :
    ∃ n : Points k (H ⧸ P.radical) (PowerSeries k),
      loopQuotientPoint k H (.of k k) (P.arcLoop (R := .of k k) ν n) = z := by
  have := hH.1
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨a, rfl⟩ := BorelTorus.mem_range_of_mul_loopPoint_mem hH hν hu hz'
  obtain ⟨n, rfl⟩ := exists_subgroupPoints_eq P.radical (g := a) fun b hb ↦
    HahnSeries.ofPowerSeries_injective ((hu b hb).trans (map_zero _).symm)
  exact ⟨n, by rw [BorelTorus.arcLoop_ground]⟩

/-- **The open stratum is an affine space**, the orbit of `t^ν` under the arcs in the unipotent
radical. -/
theorem range_loopPointOver_arcLoop (hν : P.IsDominant ν) {m : ℕ}
    {v : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m))}
    (hv : IsUniversalArc P.radicalGrading ν v) (h : HasLevel ρ N (P.arcLoop ν v)) :
    Set.range (loopPointOver h).left = ρ.semiInfiniteCell P N ν ∩ ρ.schubertVariety P N ν := by
  have := hH.1
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have hi := BorelTorus.isImmersion_windowPoint_arcLoop hH hν hv h
  have hr : IsLocallyClosed (ρ.semiInfiniteCell P N ν ∩ ρ.schubertVariety P N ν) :=
    (ρ.isLocallyClosed_semiInfiniteCell P N ν).inter isClosed_closure.isLocallyClosed
  let n (a : Fin m → k) : Points k (H ⧸ P.radical) (PowerSeries k) :=
    pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom (MvPolynomial.aeval a)) v
  have e (a : Fin m → k) := P.pointsMap_arcLoop (CommAlgCat.ofHom (MvPolynomial.aeval a)) ν v
  have hb (a : Fin m → k) : ρ.IsBounded N (P.arcLoop (R := .of k k) ν (n a)) :=
    e a ▸ OneLabel.hasLevel_iff_isBounded.1 (h.map (MvPolynomial.aeval a))
  have hp (a : Fin m → k) : OneLabel.windowPoint h (MvPolynomial.pointToPoint a) =
      ρ.loopClosedPoint N (P.arcLoop (R := .of k k) ν (n a)) :=
    (OneLabel.windowPoint_pointToPoint h a).trans (congrArg (ρ.loopClosedPoint N) (e a))
  refine (hi.isLocallyClosed_range.subset_of_closedPoints hr ?_).antisymm
    (hr.subset_of_closedPoints hi.isLocallyClosed_range ?_)
  · rintro _ ⟨⟨q, rfl⟩, hq⟩
    have hq' := IsClosed.preimage hi.isEmbedding.continuous hq
    rw [← Set.image_singleton, hi.isEmbedding.injective.preimage_image] at hq'
    obtain ⟨a, rfl⟩ := MvPolynomial.exists_pointToPoint hq'
    obtain ⟨h₁, h₂⟩ := loopQuotientPoint_arcLoop_mem ν (n a)
    rw [hp a]
    exact ⟨((ρ.semiInfiniteCell_inter_closedPoints hH P ν).superset ⟨_, ⟨hb a, h₁⟩, rfl⟩).1,
      subset_closure ⟨_, ⟨hb a, h₂⟩, rfl⟩⟩
  · rintro _ ⟨⟨h₁, h₂⟩, hc⟩
    obtain ⟨g, ⟨hg, hgs⟩, rfl⟩ := (ρ.semiInfiniteCell_inter_closedPoints hH P ν).subset ⟨h₁, hc⟩
    obtain ⟨n', hn'⟩ := exists_arcLoop_eq hH hν hgs ((ρ.loopClosedPoint_mem_levelPoints hH P hg).1
      ((ρ.closure_levelPoints_inter_closedPoints_eq hH P isClosed_closure).subset
        ⟨ρ.schubertVariety_subset_closure_levelPoints P ν h₂, hc⟩))
    obtain ⟨φ, hφ, -⟩ := hv k n'
    obtain ⟨a, rfl⟩ : ∃ a : Fin m → k, MvPolynomial.aeval a = φ :=
      ⟨fun i ↦ φ (.X i), MvPolynomial.algHom_ext fun i ↦ MvPolynomial.aeval_X _ i⟩
    obtain ⟨b, hb'⟩ := OneLabel.loopTorsorClass_eq_iff.1
      ((BorelTorus.loopTorsorClass_arcLoop_eq_iff (R := .of k k) hH hν).2 hφ)
    refine ⟨MvPolynomial.pointToPoint a, (hp a).trans
      ((ρ.loopClosedPoint_eq_iff_class hH P (hb a) hg).2 (hn' ▸ ?_))⟩
    exact loopQuotientPoint_ground_eq_iff.2 ⟨b, eq_inv_mul_iff_mul_eq.2 hb'⟩

omit [P.radical.IsHopfIdeal k] in
/-- **The open stratum is open** in the Schubert variety. -/
theorem exists_opens_inter_schubertVariety (hν : P.IsDominant ν) :
    ∃ W : (ρ.latticeAmbient N k).left.Opens,
      (W : Set (ρ.latticeAmbient N k).left) ∩ ρ.schubertVariety P N ν =
        ρ.semiInfiniteCell P N ν ∩ ρ.schubertVariety P N ν := by
  refine ⟨⟨(ρ.semiInfiniteBoundary P N ν)ᶜ, isClosed_closure.isOpen_compl⟩, ?_⟩
  have h : ρ.schubertVariety P N ν ⊆ ρ.semiInfiniteClosure P N ν := by
    refine closure_mono (Set.image_mono fun g hg ↦ ⟨hg.1, ?_⟩)
    obtain ⟨l, hl⟩ := P.exists_mem_semiInfiniteOrbit hH (loopQuotientPoint k H (.of k k) g)
    rw [P.closure_semiInfiniteOrbit_eq hH]
    exact Set.mem_biUnion (P.dominanceLE_of_grassmannianPoint_mem hH hν
      ((P.semiInfiniteOrbit_inter_closure_arcOrbit hH l hν).1.1 ⟨_, hl, subset_closure hg.2⟩)) hl
  ext x
  exact ⟨fun hx ↦ ⟨⟨h hx.2, hx.1⟩, hx.2⟩, fun hx ↦ ⟨hx.1.2, hx.2⟩⟩

end SatakeTheory

end
