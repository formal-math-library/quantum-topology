/-
The part of a graded complex in low degrees.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Equivalence

/-!
# The part of a graded complex in low degrees

A set of generators which contains all those of low degree and is closed under the differential and
the action spans a complex.  Its inclusion is an equivalence in low degrees.

## Main results

* `MonopoleFloer.lmapDomain_comm`: endomorphisms with the same entries.
* `MonopoleFloer.isEquivalenceBelow_lmapDomain`: the inclusion.
-/

open Finsupp

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {G G' : Type*}

/-- The inclusion of a part of the generators commutes with an endomorphism whose values on the part
lie in it. -/
theorem lmapDomain_comm {i : G → G'} (hi : Function.Injective i) {δ : Module.End R (G →₀ R)}
    {δ' : Module.End R (G' →₀ R)} (h : ∀ x y, δ (single x 1) y = δ' (single (i x) 1) (i y))
    (h' : ∀ x, ∀ y ∉ Set.range i, δ' (single (i x) 1) y = 0) (x : G →₀ R) :
    lmapDomain R R i (δ x) = δ' (lmapDomain R R i x) := by
  refine LinearMap.congr_fun (f := lmapDomain R R i ∘ₗ δ) (g := δ' ∘ₗ lmapDomain R R i)
    (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)) x
  simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single]
  by_cases hy : y ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hy
    rw [mapDomain_apply hi, h]
  · rw [mapDomain_of_notMem_range _ _ hy, h' x y hy]

/-- **The inclusion of the generators of low degree** is an equivalence in low degrees. -/
theorem isEquivalenceBelow_lmapDomain {N : ℤ} {deg : G → ℤ} {δ V : Module.End R (G →₀ R)}
    {deg' : G' → ℤ} {δ' V' : Module.End R (G' →₀ R)} (h : IsGradedComplex deg' δ' V') {i : G → G'}
    (hi : Function.Injective i) (hd : ∀ x, deg' (i x) = deg x) (hN : ∀ x, deg x ≤ N)
    (hN' : ∀ y, deg' y ≤ N → y ∈ Set.range i)
    (hδ : ∀ x y, δ (single x 1) y = δ' (single (i x) 1) (i y))
    (hV : ∀ x y, V (single x 1) y = V' (single (i x) 1) (i y)) :
    IsEquivalenceBelow N deg δ V deg' δ' V' (lmapDomain R R i) := by
  have h1 := lmapDomain_comm hi hδ fun x y hy => not_not.1 fun h0 => hy (hN' y (by
    have h1 : deg' y = deg' (i x) + -1 := h.hasDegree_differential (i x) (mem_support_iff.2 h0)
    linarith [hd x, hN x]))
  have h2 := lmapDomain_comm hi hV fun x y hy => not_not.1 fun h0 => hy (hN' y (by
    have h1 : deg' y = deg' (i x) + -2 := h.hasDegree_action (i x) (mem_support_iff.2 h0)
    linarith [hd x, hN x]))
  have h3 : Function.Injective (lmapDomain R R i) := mapDomain_injective hi
  have h4 {s : Set ℤ} (hs : ∀ n ∈ s, n ≤ N) {y : G' →₀ R}
      (hy : y ∈ supported R R {y | deg' y ∈ s}) :
      ∃ x ∈ supported R R {x | deg x ∈ s}, lmapDomain R R i x = y := by
    rw [← Submodule.mem_map, lmapDomain_supported]
    refine supported_mono (fun y (hy : deg' y ∈ s) => ?_) hy
    obtain ⟨x, rfl⟩ := hN' y (hs _ hy)
    exact ⟨x, show deg x ∈ s from hd x ▸ hy, rfl⟩
  exact
  { hasDegree := fun x => by
      rw [lmapDomain_apply, mapDomain_single]
      exact single_mem_supported R _ (by simp [hd])
    map_differential := fun x _ => h1 x
    mem_range := fun x hx _ ⟨y, hy⟩ => by
      have h5 : lmapDomain R R i x ∈ supported R R {y | deg' y ∈ Set.Iio N} := by
        refine supported_mono ?_ ((lmapDomain_supported R R i _).le (Submodule.mem_map_of_mem hx))
        rintro _ ⟨a, ha, rfl⟩
        exact (hd a).trans_lt ha
      obtain ⟨z, hz, hzy⟩ := h.hasDegree_differential.exists_apply_eq (x := y) (hy ▸ h5)
      obtain ⟨z, -, rfl⟩ := h4 (s := Set.Iic N) (fun n hn => hn) (supported_mono
        (fun a (ha : deg' a + -1 < N) => show deg' a ≤ N by omega) hz)
      exact ⟨z, h3 (by rw [h1, hzy, hy])⟩
    exists_sub_mem_range := fun y hy hy0 => by
      obtain ⟨x, hx, rfl⟩ := h4 (s := Set.Iio N) (fun n hn => le_of_lt hn) hy
      exact ⟨x, hx, h3 (by rw [h1, hy0, map_zero]), by simp⟩
    map_action := fun x _ _ => by simp [h2] }

end MonopoleFloer
