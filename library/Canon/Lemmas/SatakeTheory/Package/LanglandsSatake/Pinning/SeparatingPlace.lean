import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellOrder

/-!
# Translations are told apart in some place

In a faithful realisation of any shape, two different translations `t^ν`, `t^ν'` of level `N`
have different windows in some place; no place with the adjoint representation is needed.  To use
all places at once one takes a combination: finitely many non-zero tuples of vectors over an
infinite field have one coefficient vector at which no combination vanishes.

## Main results

* `LanglandsSatake.exists_window_loopPoint_ne`: the separating place.
* `LanglandsSatake.exists_forall_sum_smul_ne_zero`: the generic combination.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open SatakePackage

/-- **Different translations of level `N` differ in some window.** -/
theorem exists_window_loopPoint_ne {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
    (P : BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {ν ν' : X →+ ℤ}
    (hν : ρ.IsBounded N (P.loopPoint ν)) (hν' : ρ.IsBounded N (P.loopPoint ν')) (hne : ν ≠ ν') :
    ∃ j, ρ.window N (P.loopPoint ν) j ≠ ρ.window N (P.loopPoint ν') j := by
  obtain ⟨R, hR⟩ := P.exists_radicalLoops
  have hmem : ∀ m : X →+ ℤ, loopQuotientPoint k H (CommAlgCat.of k k) (P.loopPoint m) ∈
      P.semiInfiniteOrbit m := fun m => ⟨1, (hR 1).1 R.one_mem, by simp⟩
  by_contra! h
  have hcl := (ρ.loopClosedPoint_eq_iff_class hG P hν hν').1
    ((ρ.loopClosedPoint_eq_iff_window_eq (N := N)).2 h)
  exact hne (P.eq_of_mem_semiInfiniteOrbit hG (hcl ▸ hmem ν) (hmem ν'))

/-- **A combination vanishing at none of finitely many non-zero tuples.** -/
theorem exists_forall_sum_smul_ne_zero {k : Type*} [Field k] [Infinite k] {ι J : Type*}
    [Finite ι] [Fintype J] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (v : ∀ i, J → W i) (h : ∀ i, ∃ j, v i j ≠ 0) :
    ∃ a : J → k, ∀ i, ∑ j, a j • v i j ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i => LinearMap.ker (Fintype.linearCombination k (v i))) fun i htop => by
      obtain ⟨j, hj⟩ := h i
      have hmem : Pi.single j (1 : k) ∈ LinearMap.ker (Fintype.linearCombination k (v i)) :=
        htop ▸ Submodule.mem_top
      simp at hmem
      exact hj hmem
  exact ⟨a, fun i hi => ha i (by simpa [Fintype.linearCombination_apply] using hi)⟩

end SatakePackage.LanglandsSatake

end
