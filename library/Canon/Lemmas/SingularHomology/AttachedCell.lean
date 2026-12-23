/-
Classes of singular simplices that carry the homology of a space, and attached cells.
-/
import Canon.Lemmas.SingularHomology.AttachedCellBoxes
import Canon.Lemmas.SingularHomology.AttachedCellPush

/-!
# Classes of simplices and attached cells

A class of singular simplices carries the homology of a subset `Q` if in `Q` every chain whose
boundary lies in the class is homologous to a chain of the class.  A class that carries the homology
of a closed set, and is closed under the piecewise-linear families of maps of a cell attached to it,
carries the homology of the union.

## Main definitions

* `SingularSubdivision.CarriesHomology A Q`: the class `A` carries the homology of `Q`.

## Main results

* `SingularSubdivision.carriesHomology_empty`: the empty set.
* `SingularSubdivision.CarriesHomology.attach`: attaching a cell.
-/

open Set Finsupp Manifold.DeRhamPeriods PLBlob

namespace SingularSubdivision

variable {Y : Type*} [TopologicalSpace Y] {A : ∀ n, Set C(Splx n, Y)} {Q : Set Y}

/-- The class `A` of singular simplices carries the homology of `Q`: in `Q` every chain whose
boundary lies in the class is homologous to a chain of the class. -/
def CarriesHomology (A : ∀ n, Set C(Splx n, Y)) (Q : Set Y) : Prop :=
  ∀ n, ∀ c ∈ chainsIn Q (n + 1), sbdry Y n c ∈ supported ℤ ℤ (A n) →
    ∃ b ∈ chainsIn Q (n + 2), c - sbdry Y (n + 1) b ∈ supported ℤ ℤ (A (n + 1))

/-- Every class carries the homology of the empty set. -/
theorem carriesHomology_empty : CarriesHomology A ∅ := fun n c hc _ =>
  ⟨0, zero_mem _, by
    rw [map_zero, sub_zero, support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun σ hσ =>
      (hc hσ ⟨stdSimplex.vertex 0, rfl⟩).elim]
    exact zero_mem _⟩

/-- If a chain is homologous to another one, relative to a class that contains its boundary, then
the class contains the boundary of the other one. -/
theorem sbdry_mem_of_sub_sub_mem (hA : IsAffineStable A) {n : ℕ} {c c' : SChain Y (n + 1)}
    {b : SChain Y (n + 2)} (hc : sbdry Y n c ∈ supported ℤ ℤ (A n))
    (h : c - sbdry Y (n + 1) b - c' ∈ supported ℤ ℤ (A (n + 1))) :
    sbdry Y n c' ∈ supported ℤ ℤ (A n) := by
  have h' := hA.sbdry_mem h
  rw [map_sub, map_sub, sbdry_sbdry, sub_zero] at h'
  simpa using sub_mem hc h'

/-- A class carries the homology of a larger set if chains there can be moved into the smaller one,
relative to the class. -/
theorem CarriesHomology.of_exists_sub_mem (h : CarriesHomology A Q) (hA : IsAffineStable A)
    {P : Set Y} (hQP : Q ⊆ P)
    (hP : ∀ n, ∀ c ∈ chainsIn P (n + 1), sbdry Y n c ∈ supported ℤ ℤ (A n) →
      ∃ b ∈ chainsIn P (n + 2), ∃ c' ∈ chainsIn Q (n + 1),
        c - sbdry Y (n + 1) b - c' ∈ supported ℤ ℤ (A (n + 1))) : CarriesHomology A P := by
  intro n c hc hcA
  obtain ⟨b, hb, c', hc', hbc⟩ := hP n c hc hcA
  obtain ⟨b', hb', hbc'⟩ := h n c' hc' (sbdry_mem_of_sub_sub_mem hA hcA hbc)
  refine ⟨b + b', add_mem hb (chainsIn_mono hQP hb'), ?_⟩
  rw [map_add, show c - (sbdry Y (n + 1) b + sbdry Y (n + 1) b') =
    (c - sbdry Y (n + 1) b - c') + (c' - sbdry Y (n + 1) b') by abel]
  exact add_mem hbc hbc'

/-- **Attaching a cell**: if the class `A` carries the homology of the closed set `Q` and is closed
under the piecewise-linear families of maps of the cube `χ` that is attached to `Q` along its
boundary, then it carries the homology of the union. -/
theorem CarriesHomology.attach [T2Space Y] (hA : IsAffineStable A) (hc : ∀ n y, .const _ y ∈ A n)
    (hQ : IsClosed Q) (h : CarriesHomology A Q) {d : ℕ} (χ : C(cube d, Y))
    (hbd : ∀ x, χ x ∈ Q ↔ ∃ i, x.1 i = 0 ∨ x.1 i = 1) (hinj : InjOn χ {x | χ x ∉ Q})
    (hχ : ∀ ⦃n : ℕ⦄ ⦃σ : C(Splx n, Y)⦄, σ ∈ A n → range σ ⊆ Q ∪ range χ →
      ∀ ⦃m : ℕ⦄ (w : Fin (m + 1) → Splx n) (r : Splx m → cube d → cube d),
        IsPLFamily r → ∀ τ : C(Splx m, Y),
        (∀ t, σ (affine w t) ∈ Q → τ t = σ (affine w t)) →
        (∀ t x, χ x ∉ Q → σ (affine w t) = χ x → τ t = χ (r t x)) → τ ∈ A m) :
    CarriesHomology A (Q ∪ range χ) := by
  refine h.of_exists_sub_mem hA subset_union_left fun n c hcQ hcA => ?_
  obtain ⟨b, hb, c', hc', hbc⟩ :=
    exists_sub_sbdry_sub_mem_of_cell hA hc hQ hbd hinj hχ hcQ hcA
  obtain ⟨b', hb', c'', hc'', hbc'⟩ := exists_chain_of_collar hA hQ χ hbd hinj hχ hc'
    (sbdry_mem_of_sub_sub_mem hA hcA hbc)
  refine ⟨b + b', add_mem hb hb', c'', hc'', ?_⟩
  rw [map_add, show c - (sbdry Y (n + 1) b + sbdry Y (n + 1) b') - c'' =
    (c - sbdry Y (n + 1) b - c') + (c' - sbdry Y (n + 1) b' - c'') by abel]
  exact add_mem hbc hbc'

end SingularSubdivision
