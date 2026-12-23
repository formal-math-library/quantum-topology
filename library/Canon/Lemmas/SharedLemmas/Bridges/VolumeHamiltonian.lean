/-
The Hamiltonians of a sequence of volumes and those of an interaction.
-/
import Canon.Lemmas.LatticeDynamics.SetTerms
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet

/-!
# The two Hamiltonians of a finite volume

`LatticeDynamics.volumeHamiltonian` is the sum, in any C*-algebra, of the members of a family of
terms whose supports lie in the `n`th volume of a sequence, `Quantum.Lattice.volumeHamiltonian` the
sum of the terms of an interaction over the subsets of a volume.  In a quasi-local algebra they are
the same: local terms make up exactly one interaction, its term on a set being the sum of those with
this support, and the terms of an interaction of finite range are such a family.

* `SharedLemmas.volumeHamiltonian_eq`: the Hamiltonians of the interaction that local terms make up.
* `SharedLemmas.existsUnique_interaction`: this interaction exists and is unique.
* `SharedLemmas.volumeHamiltonian_smallSetSequence`: the Hamiltonians of an interaction of finite
  range.
-/

open LatticeDynamics Quantum.Lattice

namespace SharedLemmas

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {G : SiteGeometry V} {κ : Type*}

/-- The terms with a given support inside a volume are all the terms with this support. -/
theorem finsum_supp_eq (E : VolumeSequence G κ) (h : κ → A) {n : ℕ} {X : Finset V}
    (hX : X ⊆ E.volume n) :
    ∑ᶠ (i) (_ : E.supp i = X), h i = ∑ i ∈ E.terms n with E.supp i = X, h i := by
  refine finsum_mem_eq_sum_of_inter_support_eq h (s := {i | E.supp i = X}) (Set.ext fun i => ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_filter, E.mem_terms]
  exact and_congr_left fun _ => ⟨fun h => ⟨h ▸ hX, h⟩, And.right⟩

/-- **The Hamiltonians agree.** If the term of the interaction `Φ` on every set is the sum of the
terms `h i` with this support, the Hamiltonian of the terms in the `n`th volume is that of `Φ`. -/
theorem volumeHamiltonian_eq (hι : IsQuasiLocalAlgebra d ι) (E : VolumeSequence G κ) (h : κ → A)
    (Φ : ∀ X : Finset V, VolumeOp d X) (hΦ : ∀ X, ι X (Φ X) = ∑ᶠ (i) (_ : E.supp i = X), h i)
    (n : ℕ) : LatticeDynamics.volumeHamiltonian G E h n =
      ι (E.volume n) (Quantum.Lattice.volumeHamiltonian Φ (E.volume n)) := by
  rw [hι.apply_volumeHamiltonian, LatticeDynamics.volumeHamiltonian, Finset.sum_coe_sort,
    ← Finset.sum_fiberwise_of_maps_to (t := (E.volume n).powerset) (g := E.supp) fun i hi =>
      Finset.mem_powerset.2 ((E.mem_terms n i).1 hi)]
  exact Finset.sum_congr rfl fun X hX => by
    rw [hΦ, finsum_supp_eq E h (Finset.mem_powerset.1 hX)]

/-- Local terms make up exactly one interaction. -/
theorem existsUnique_interaction (hι : IsQuasiLocalAlgebra d ι) (E : VolumeSequence G κ)
    {h : κ → A} (hh : ∀ i, h i ∈ localRange ι (E.supp i)) :
    ∃! Φ : ∀ X : Finset V, VolumeOp d X, ∀ X, ι X (Φ X) = ∑ᶠ (i) (_ : E.supp i = X), h i := by
  have hX : ∀ X, ∑ᶠ (i) (_ : E.supp i = X), h i ∈ localRange ι X := fun X => by
    obtain ⟨n, hn⟩ := E.exists_subset_volume X
    rw [finsum_supp_eq E h (hn n le_rfl)]
    exact sum_mem fun i hi => (Finset.mem_filter.1 hi).2 ▸ hh i
  choose Φ hΦ using hX
  exact ⟨Φ, hΦ, fun Φ' h' => funext fun X => hι.injective X ((h' X).trans (hΦ X).symm)⟩

/-- **The Hamiltonians agree.** The Hamiltonian of an interaction of finite range in a volume of an
exhausting sequence is that of the family of its terms, up to its term on the empty set. -/
theorem volumeHamiltonian_smallSetSequence (hι : IsQuasiLocalAlgebra d ι)
    (Φ : ∀ X : Finset V, VolumeOp d X) {R : ℕ}
    (hΦ : ∀ X, (∃ x ∈ X, ∃ y ∈ X, R < G.dist x y) → Φ X = 0) {Λ : ℕ → Finset V} (hΛ : Monotone Λ)
    (hΛ' : ∀ x, ∃ n, x ∈ Λ n) (n : ℕ) :
    ι (Λ n) (Quantum.Lattice.volumeHamiltonian Φ (Λ n)) = ι ∅ (Φ ∅) +
      LatticeDynamics.volumeHamiltonian G (smallSetSequence G R Λ hΛ hΛ')
        (fun X => ι X.1 (Φ X.1)) n := by
  rw [hι.apply_volumeHamiltonian, LatticeDynamics.volumeHamiltonian,
    sum_powerset_eq_add_sum_smallSetsIn (G := G) (R := R) (Λ n) (fun X => ι X (Φ X)) fun X hX => by
      rw [hΦ X hX, map_zero]]
  exact congrArg (ι ∅ (Φ ∅) + ·) (Finset.sum_coe_sort _ _).symm

end SharedLemmas
