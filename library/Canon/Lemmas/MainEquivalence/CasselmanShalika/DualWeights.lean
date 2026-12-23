import Canon.Lemmas.ClassicalLanglands.Representation.StableLine
import Canon.Lemmas.SatakeCategory.DualGroup.DualPinnedEquivalence

/-!
# Weights of a dual group

## Main results

* `HopfAlgebra.Pinning.IsDual.isDominantWeight_iff`: the dominant weights are the dominant
  cocharacters.
* `HopfAlgebra.Pinning.IsDual.mem_closure_positiveRoots`: sums of positive coroots are sums of
  positive roots of the dual group.
-/

open Set

universe u

namespace HopfAlgebra.Pinning

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X} {A : Type u} [CommRing A]
  [HopfAlgebra k A] {Pd : Pinning k A (Module.Dual ℤ X)}

include hH

/-- Sums of positive coroots are sums of positive roots of the dual group. -/
theorem IsDual.mem_closure_positiveRoots (hd : P.IsDual Pd) {l : Module.Dual ℤ X}
    (hl : P.DominanceLE 0 l.toAddMonoidHom) : l ∈ AddSubmonoid.closure Pd.positiveRoots := by
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hd
  have h := (P.toBorelTorus.cocharacter_data hH hev hR).2.2 0 l hl
  rw [sub_zero] at h
  refine AddSubmonoid.closure_mono ?_ h
  exact hRd.image_support.subset.trans Pd.simpleRoots_subset

/-- **The dominant weights of the dual group** are the dominant cocharacters. -/
theorem IsDual.isDominantWeight_iff [ConnectedSpace (PrimeSpectrum A)] (hA : IsReductive k A)
    (hd : P.IsDual Pd) {l : Module.Dual ℤ X} :
    Pd.IsDominantWeight l ↔ P.IsDominant l.toAddMonoidHom := by
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hd
  have := hA.1
  have : Algebra.FiniteType k A := inferInstance
  obtain ⟨ι', _, D, b', F, -, -, -, _, hev', -, -, -, hbrd, hpos⟩ :=
    Pd.toBorelTorus.exists_cellDatum hA
  rw [BorelTorus.isDominantWeight_iff hbrd hpos,
    (P.toBorelTorus.cocharacter_data hH hev hR).2.1 l]
  have hsupp : R.coroot '' b.support = D.P.root '' b'.support :=
    hRd.image_support.trans hbrd.image_support.symm
  have key {i : ι} {j : ι'} (h : R.coroot i = D.P.root j) : D.P.coroot' j l = l (R.root i) :=
    (DFunLike.congr_fun (BorelTorus.IsCoroot.unique _ (hbrd.isCoroot j)
      (h ▸ hRd.isCoroot i)) l).trans (hev _ _)
  refine ⟨fun h i => ?_, fun h j hj => ?_⟩
  · obtain ⟨j, hj, he⟩ := hsupp.le (mem_image_of_mem _ i.2)
    exact key he.symm ▸ h j hj
  · obtain ⟨i, hi, he⟩ := hsupp.ge (mem_image_of_mem _ hj)
    exact key he ▸ h ⟨i, hi⟩

end HopfAlgebra.Pinning
