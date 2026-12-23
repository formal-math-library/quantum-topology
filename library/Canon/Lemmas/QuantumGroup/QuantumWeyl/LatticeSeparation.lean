/-
The lattice representations separate the h-adic quantum group and its completed tensor square.
-/
import Canon.Lemmas.Hadic.Slice
import Canon.Lemmas.Hadic.TensorBasis
import Canon.Lemmas.QuantumGroup.HadicPBW.TorsionFree
import Canon.Lemmas.QuantumGroup.UhVectorInvariant

/-!
# Separation by lattice representations

An element of `U_h(𝔤)` that is killed by the lattice representations on the simple modules of all
dominant highest weights is zero: its coordinates in the topological PBW basis are killed by the
tests of `QuantumGroup.UhB.exists_tests_latticeRep`.  An element of the completed tensor square is
then zero when it is killed by the tensor products of two lattice representations, as its slices
along the matrix entries of either factor vanish.

## Main results

* `QuantumGroup.UhB.eq_zero_of_forall_latticeRep`: separation of `U_h(𝔤)`.
* `QuantumGroup.UhB.eq_zero_of_forall_tensorRep_latticeRep`: separation of the completed tensor
  square.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The lattice representations separate `U_h(𝔤)`.** -/
theorem eq_zero_of_forall_latticeRep (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    {u : UhB k C t}
    (h : ∀ (x : I → ℕ) (d : ℕ)
      (b : Module.Basis (Fin d) (FractionRing k⟦X⟧)
        (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))))
      (y : Fin d → I → ℤ) (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin d) (Fin d) k⟦X⟧),
      (∀ a, b a ∈ weightSpace (qFrac k t) (RootDatum.rootLattice C)
        (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
        (C.weight (y a))) →
      (∀ i, ρ (UhB.H k C t i) = Matrix.diagonal fun a => ((y a i : ℤ) : k⟦X⟧)) →
      (∀ i, (ρ (UhB.E k C t i)).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) =
        LinearMap.toMatrix b b (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
          (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i))) →
      (∀ i, (ρ (UhB.F k C t i)).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) =
        LinearMap.toMatrix b b (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
          (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i))) →
      ρ u = 0) : u = 0 := by
  classical
  have : CharZero k := algebraRat.charZero k
  have hq := qFrac_pow_ne_one k t ht
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨hdeg, -, hE, hF⟩ :=
    Uq.linearIndependent_pbwMonomial (k := FractionRing k⟦X⟧) hC hq hw
  have he := isTopologicalBasis_pbwFamily_of_constantCoeff_ne_zero k C t hC ht w hw
  have := he.isAdicComplete
  -- the coordinates of `u` are killed by the tests, which vanish on the line of `u`
  let π := (Submodule.span k⟦X⟧ {u}).mkQ
  have hsum : Hadic.HasSum k (fun σ => he.coord u σ • π (pbwFamily k C t w σ)) 0 := by
    have hu : π u = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self u)
    simpa only [map_smul, hu] using (he.hasSum_coord u).map k π
  have h0 : he.coord u = 0 := by
    refine Hadic.eq_zero_of_hasSum_zero_of_tests (fun σ => π (pbwFamily k C t w σ)) (pbwDeg C w)
      C.d (fun j => (C.d_pos j).ne') (fun m₀ n₀ => ?_) _ (he.isZeroConvergent_coord u) hsum
    obtain ⟨bound, hbound⟩ := exists_tests_latticeRep k C t hC hq w hw hE hF hdeg m₀ n₀
    refine ⟨bound, fun x hx => ?_⟩
    obtain ⟨d, b, y, ρ, hb, hH, hρE, hρF⟩ := exists_latticeRep k C t hC hq x
    obtain ⟨T, 𝒥, σ, c, hT⟩ := hbound x hx d b y ρ hb hH hρE hρF
    have hρu := h x d b y ρ hb hH hρE hρF
    refine ⟨T, 𝒥, fun j => (Submodule.span k⟦X⟧ {u}).liftQ
      ((Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ (σ j).1 (σ j).2).comp ρ.toLinearMap)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_), c, hT⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hρu, map_zero]
  exact he.coord_injective (h0.trans (map_zero he.coord).symm)

/-- **The tensor products of two lattice representations separate the completed tensor square
of `U_h(𝔤)`.** -/
theorem eq_zero_of_forall_tensorRep_latticeRep (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    {Z : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (h : ∀ (x x' : I → ℕ) (d d' : ℕ)
      (b : Module.Basis (Fin d) (FractionRing k⟦X⟧)
        (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))))
      (b' : Module.Basis (Fin d') (FractionRing k⟦X⟧)
        (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x' i : ℤ))))
      (y : Fin d → I → ℤ) (y' : Fin d' → I → ℤ)
      (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin d) (Fin d) k⟦X⟧)
      (ρ' : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin d') (Fin d') k⟦X⟧),
      (∀ a, b a ∈ weightSpace (qFrac k t) (RootDatum.rootLattice C)
        (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
        (C.weight (y a))) →
      (∀ i, ρ (UhB.H k C t i) = Matrix.diagonal fun a => ((y a i : ℤ) : k⟦X⟧)) →
      (∀ i, (ρ (UhB.E k C t i)).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) =
        LinearMap.toMatrix b b (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
          (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i))) →
      (∀ i, (ρ (UhB.F k C t i)).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) =
        LinearMap.toMatrix b b (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
          (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i))) →
      (∀ a, b' a ∈ weightSpace (qFrac k t) (RootDatum.rootLattice C)
        (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x' i : ℤ)))
        (C.weight (y' a))) →
      (∀ i, ρ' (UhB.H k C t i) = Matrix.diagonal fun a => ((y' a i : ℤ) : k⟦X⟧)) →
      (∀ i, (ρ' (UhB.E k C t i)).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) =
        LinearMap.toMatrix b' b' (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
          (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x' i : ℤ)))
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i))) →
      (∀ i, (ρ' (UhB.F k C t i)).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) =
        LinearMap.toMatrix b' b' (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
          (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x' i : ℤ)))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i))) →
      Hadic.tensorRep k ρ ρ' Z = 0) : Z = 0 := by
  classical
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have he := isTopologicalBasis_pbwFamily_of_constantCoeff_ne_zero k C t hC ht w hw
  have := he.isAdicComplete
  refine Hadic.IsTopologicalBasis.eq_zero_of_tensorCoord_eq_zero he he fun p => ?_
  have hleft : Hadic.completedTensorSliceLeft ((LinearMap.proj p.2).comp he.coord) Z = 0 := by
    refine eq_zero_of_forall_latticeRep k C t hC ht fun x d b y ρ hb hH hρE hρF => ?_
    refine Matrix.ext fun a₁ a₂ => ?_
    have hright : Hadic.completedTensorSliceRight
        (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a₁ a₂ ∘ₗ ρ.toLinearMap) Z = 0 := by
      refine eq_zero_of_forall_latticeRep k C t hC ht fun x' d' b' y' ρ' hb' hH' hρE' hρF' => ?_
      refine Matrix.ext fun c₁ c₂ => ?_
      have h1 := Hadic.apply_completedTensorSliceRight
        (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a₁ a₂ ∘ₗ ρ.toLinearMap)
        (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ c₁ c₂ ∘ₗ ρ'.toLinearMap) Z
      rw [Hadic.completedTensorForm_entry_tensorRep,
        h x x' d d' b b' y y' ρ ρ' hb hH hρE hρF hb' hH' hρE' hρF'] at h1
      simpa using h1
    have h2 := Hadic.apply_completedTensorSliceRight
      (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a₁ a₂ ∘ₗ ρ.toLinearMap)
      ((LinearMap.proj p.2).comp he.coord) Z
    rw [hright, map_zero, ← Hadic.apply_completedTensorSliceLeft] at h2
    simpa using h2.symm
  rw [Hadic.IsTopologicalBasis.tensorCoord, ← Hadic.apply_completedTensorSliceLeft, hleft,
    map_zero]

end UhB

end QuantumGroup
