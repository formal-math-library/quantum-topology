/-
A lattice system of commuting projections with a conserved charge, in coordinates of a plane.
-/
import Canon.Lemmas.Quantum.CommutingProjector.Locality
import Canon.Lemmas.Quantum.CommutingProjector.SpectralCalculus
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet

/-!
# Commuting projections with a conserved charge in the plane

The hypotheses shared by the lemmas on the Hall conductance of commuting projections: the terms
of an interaction are commuting projections of bounded diameter in two integer coordinates, and
each keeps the integer charge of its own sites.

* `Quantum.CommutingProjector.IsConservingSystem`: these hypotheses.
* `Quantum.CommutingProjector.current`: `i [Φ Z, Q]` for the charge `Q` of the part of `Z` in a
  half plane.
* `Quantum.CommutingProjector.IsConservingSystem.range`: the terms meeting a finite set stay in a
  finite set.
* `Quantum.CommutingProjector.IsConservingSystem.current_eq_zero`: only crossing terms carry a
  current.
* `Quantum.CommutingProjector.IsConservingSystem.aeval_fallPoly`: sums of terms have integer
  spectrum.
-/

open Finset CommutingProjector
open Quantum.Lattice (VolumeOp IsQuasiLocalAlgebra localRange)

namespace Quantum.CommutingProjector

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]

/-- The terms `Φ` are commuting projections of diameter at most `r` in the coordinates `c₁`,
`c₂`, whose squares are finite, and each keeps the charge, with integer eigenvalues `q j` at the
site `j`, of its own sites. -/
structure IsConservingSystem (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset V, VolumeOp d X) (q : ∀ j : V, VolumeOp d {j}) (c₁ c₂ : V → ℤ) (r : ℕ) :
    Prop where
  quasiLocal : IsQuasiLocalAlgebra d ι
  isStarProjection : ∀ Z, IsStarProjection (Φ Z)
  commute : ∀ Z W, Commute (ι Z (Φ Z)) (ι W (Φ W))
  diam₁ : ∀ Z, Φ Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z, |c₁ x - c₁ y| ≤ r
  diam₂ : ∀ Z, Φ Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z, |c₂ x - c₂ y| ≤ r
  finite_box : ∀ n : ℤ, {x | |c₁ x| ≤ n ∧ |c₂ x| ≤ n}.Finite
  isSelfAdjoint_charge : ∀ j, IsSelfAdjoint (q j)
  spectrum_charge : ∀ j, ∀ z ∈ spectrum ℂ (ι {j} (q j)), ∃ n : ℤ, z = n
  conserve : ∀ Z, Commute (chargeSum (fun j => ι {j} (q j)) Z) (ι Z (Φ Z))

/-- The current `i [Φ Z, Q]` through the boundary of the half plane `0 ≤ c` in the term of `Z`,
for the charge `Q` of the part of `Z` in the half plane. -/
noncomputable def current (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset V, VolumeOp d X) (q : ∀ j : V, VolumeOp d {j}) (c : V → ℤ) (Z : Finset V) :
    A :=
  Complex.I • (ι Z (Φ Z) * chargeSum (fun j => ι {j} (q j)) (Z.filter fun x => 0 ≤ c x) -
    chargeSum (fun j => ι {j} (q j)) (Z.filter fun x => 0 ≤ c x) * ι Z (Φ Z))

variable {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {q : ∀ j : V, VolumeOp d {j}} {c₁ c₂ : V → ℤ} {r : ℕ}

namespace IsConservingSystem

variable (h : IsConservingSystem ι Φ q c₁ c₂ r)
include h

/-- The square `|c₁|, |c₂| ≤ n` as a finite set. -/
noncomputable def box (n : ℤ) : Finset V := (h.finite_box n).toFinset

/-- Membership of a square. -/
theorem mem_box {n : ℤ} {x : V} : x ∈ h.box n ↔ |c₁ x| ≤ n ∧ |c₂ x| ≤ n :=
  (h.finite_box n).mem_toFinset

/-- The squares grow with their size. -/
theorem box_mono {m n : ℤ} (hmn : m ≤ n) : h.box m ⊆ h.box n := fun x hx => by
  rw [h.mem_box] at hx ⊢; exact ⟨hx.1.trans hmn, hx.2.trans hmn⟩

/-- Every finite set lies in a square. -/
theorem exists_subset_box (X : Finset V) : ∃ n : ℕ, X ⊆ h.box n := by
  refine ⟨X.sup fun x => max (c₁ x).natAbs (c₂ x).natAbs, fun x hx => h.mem_box.2 ?_⟩
  have hle : max (c₁ x).natAbs (c₂ x).natAbs ≤ X.sup fun x => max (c₁ x).natAbs (c₂ x).natAbs :=
    le_sup (f := fun x => max (c₁ x).natAbs (c₂ x).natAbs) hx
  obtain ⟨h1, h2⟩ := max_le_iff.1 hle
  constructor <;> · rw [Int.abs_eq_natAbs]; exact_mod_cast ‹_›

/-- A nonzero term meeting a square lies in the square enlarged by `r`. -/
theorem subset_box_add {n : ℤ} {Z : Finset V} (hne : Φ Z ≠ 0) (hd : ¬ Disjoint Z (h.box n)) :
    Z ⊆ h.box (n + r) := by
  obtain ⟨u, hu, hu'⟩ := not_disjoint_iff.1 hd
  rw [h.mem_box, abs_le, abs_le] at hu'
  intro x hx
  have h1 := abs_le.1 (h.diam₁ Z hne x hx u hu)
  have h2 := abs_le.1 (h.diam₂ Z hne x hx u hu)
  exact h.mem_box.2 ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

/-- The terms meeting a finite set stay in a finite set. -/
theorem range (X : Finset V) :
    ∃ N, ∀ Y : Finset V, ¬ Disjoint Y X → ¬ Y ⊆ N → Φ Y = 0 := by
  obtain ⟨n, hn⟩ := h.exists_subset_box X
  exact ⟨h.box ((n : ℤ) + r), fun Y hY hYN => by_contra fun hne =>
    hYN (h.subset_box_add hne fun hd => hY (hd.mono_right hn))⟩

/-- A term is the image of a star projection. -/
theorem isStarProjection_term (Z : Finset V) : IsStarProjection (ι Z (Φ Z)) :=
  (h.isStarProjection Z).map (ι Z)

omit h in
/-- The charge of a site belongs to the site. -/
theorem charge_mem (j : V) : ι {j} (q j) ∈ localRange ι {j} :=
  Quantum.Lattice.apply_mem_localRange _ _

/-- A current lives on the sites of its term. -/
theorem current_mem (c : V → ℤ) (Z : Finset V) : current ι Φ q c Z ∈ localRange ι Z := by
  have hQ : chargeSum (fun j => ι {j} (q j)) (Z.filter fun x => 0 ≤ c x) ∈ localRange ι Z :=
    h.quasiLocal.monotone_localRange (filter_subset _ _)
      (chargeSum_mem h.quasiLocal.isLocalNet_localRange charge_mem _)
  have hp := Quantum.Lattice.apply_mem_localRange (ι := ι) Z (Φ Z)
  exact Subalgebra.smul_mem _ (sub_mem (mul_mem hp hQ) (mul_mem hQ hp)) _

/-- Only terms crossing the boundary of the half plane carry a current. -/
theorem current_eq_zero (c : V → ℤ) {Z : Finset V}
    (hZ : Φ Z = 0 ∨ (∀ x ∈ Z, 0 ≤ c x) ∨ ∀ x ∈ Z, c x < 0) : current ι Φ q c Z = 0 := by
  suffices hcm : Commute (ι Z (Φ Z))
      (chargeSum (fun j => ι {j} (q j)) (Z.filter fun x => 0 ≤ c x)) by
    rw [current, hcm.eq, sub_self, smul_zero]
  rcases hZ with hz | hz | hz
  · rw [hz, map_zero]; exact Commute.zero_left _
  · rw [filter_true_of_mem hz]; exact (h.conserve Z).symm
  · rw [filter_false_of_mem fun x hx => not_le.2 (hz x hx)]
    simp [chargeSum]

/-- A finite sum of terms has integer spectrum. -/
theorem aeval_fallPoly (s : Finset (Finset V)) :
    Polynomial.aeval (∑ Z ∈ s, ι Z (Φ Z)) (fallPoly s.card) = 0 :=
  aeval_fallPoly_sum s _ (fun Z _ => (h.isStarProjection_term Z).isIdempotentElem)
    fun Z _ W _ => h.commute Z W

/-- The Hamiltonian of a volume has integer spectrum. -/
theorem aeval_fallPoly_volume (Λ : Finset V) :
    Polynomial.aeval (ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) (fallPoly Λ.powerset.card)
      = 0 := by
  rw [h.quasiLocal.apply_volumeHamiltonian]
  exact h.aeval_fallPoly _

end IsConservingSystem

end Quantum.CommutingProjector
