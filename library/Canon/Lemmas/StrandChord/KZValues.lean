/-
The Knizhnik–Zamolodchikov series at the chords: values of the cabling maps, pentagon and hexagon.
-/
import Canon.StrandChord.Completion
import Canon.KZ.Associator
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.KZAssociator.Pentagon
import Canon.Lemmas.KZAssociator.Hexagon

/-!
# The Knizhnik–Zamolodchikov series in the algebra of chord diagrams

The series `KZ.phi` is the ratio `KZAssociator.kzPhi` of the two normalised solutions of the
reduced Knizhnik–Zamolodchikov equation in the completed free algebra on two letters.  The ratio
is natural, so the value `φ(c u₁₂, c u₂₃)` of the series at the scaled chords is the ratio
`Φ(c u₁₂, c u₂₃)` formed in the completed algebra of chord diagrams on three strands, and every
cabling map sends it to the ratio of the images of the two chords.

## Main results

* `KZAssociator.phi_eq_kzPhi`: `KZ.phi` is `kzPhi` of the two letters.
* `KZAssociator.kzPhi_pentagon`: the pentagon equation for elements that satisfy the
  infinitesimal braid relations on four strands, from the five-cycle relation.
* `KZAssociator.map_lift_phi`: the value of the series at two elements of degree one.
* `StrandChord.delete_zero_kzPhi_chordPart` and the ten lemmas after it: the images of
  `Φ(c u₁₂, c u₂₃)` under the deletions, permutations, insertions and doublings of strands that
  occur in the axioms of an associator.
* `StrandChord.rMatrix_val_eq_expS`: the element `R_ij` as an exponential series.
-/

namespace KZAssociator

/-- The Knizhnik–Zamolodchikov associator `KZ.phi` is the ratio `kzPhi` of the two normalised
solutions in the completed free algebra on two letters. -/
theorem phi_eq_kzPhi : KZ.phi = kzPhi (letter (0 : Fin 2)) (letter 1) := by
  rw [KZ.phi, KZ.exists_isSolutionAtZero.choose_spec.1.eq_kzG0 half_mem_lens,
    KZ.exists_isSolutionAtOne.choose_spec.1.eq_kzG1 half_mem_lens]
  exact inverse_kzG1_mul_kzG0 _ _ half_mem_lens

section Pentagon

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The Knizhnik–Zamolodchikov series is natural: the algebra map from the noncommutative
polynomials that sends the two letters to elements `a` and `b` of degree one carries `KZ.phi`,
term by term, to the ratio `Φ(a, b)` of the two normalised solutions. -/
theorem map_lift_phi (a b : 𝒜 1)
    (h : ∀ d, ∀ x ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d,
      FreeAlgebra.lift ℂ ![(a : A), (b : A)] x ∈ 𝒜 d) :
    GradedCompletion.map (FreeAlgebra.lift ℂ ![(a : A), (b : A)]) h KZ.phi = kzPhi a b := by
  rw [phi_eq_kzPhi, map_kzPhi]
  congr 1
  · apply Subtype.ext
    rw [coe_mapPart]
    unfold letter
    rw [FreeAlgebra.lift_ι_apply]
    rfl
  · apply Subtype.ext
    rw [coe_mapPart]
    unfold letter
    rw [FreeAlgebra.lift_ι_apply]
    rfl

/-- The pentagon equation for the associator `kzPhi` on elements `t₁₂, t₁₃, t₂₃, t₂₄, t₃₄` of
degree one that satisfy the infinitesimal braid relations on four strands. It is the five-cycle
relation for `δ₀ = t₁₂`, `δ₁ = t₁₂ + t₁₃ + t₂₃`, `δ₂ = t₂₃`, `δ₃ = t₂₃ + t₂₄ + t₃₄` and
`δ₄ = t₃₄`: consecutive elements commute and the cyclic sum of the commutators
`[δ_i, δ_{i+2}]` vanishes. -/
theorem kzPhi_pentagon (t01 t02 t12 t13 t23 : 𝒜 1) (r1 : (t01 : A) * t23 = t23 * t01)
    (r2 : (t02 : A) * t13 = t13 * t02) (r3 : (t01 : A) * (t02 + t12) = (t02 + t12) * t01)
    (r4 : (t12 : A) * (t01 + t02) = (t01 + t02) * t12)
    (r5 : (t12 : A) * (t13 + t23) = (t13 + t23) * t12)
    (r6 : (t23 : A) * (t12 + t13) = (t12 + t13) * t23) :
    kzPhi t12 t23 * kzPhi (t01 + t02) (t13 + t23) * kzPhi t01 t12 =
      kzPhi t01 (t12 + t13) * kzPhi (t02 + t12) t23 := by
  have e0 : kzPhi (t02 + t12) t23 = kzPhi (t02 + t12 + t01) t23 :=
    (kzPhi_add_left _ _ _ (by rw [Submodule.coe_add]; exact r3) r1).symm
  have e2 : kzPhi t01 (t12 + t13) = kzPhi t01 (t12 + t13 + t23) :=
    (kzPhi_add_right _ _ _ r1.symm (by rw [Submodule.coe_add]; exact r6)).symm
  have e1 : kzPhi (t01 + t02) (t13 + t23) = kzPhi (t02 + t12 + t01) (t12 + t13 + t23) := by
    have h1 := kzPhi_add_left (t01 + t02) (t13 + t23) t12
      (by rw [Submodule.coe_add]; exact r4) (by rw [Submodule.coe_add]; exact r5)
    have h2 := kzPhi_add_right (t01 + t02 + t12) (t13 + t23) t12
      (by simp only [Submodule.coe_add]; linear_combination (norm := noncomm_ring) r4)
      (by rw [Submodule.coe_add]; exact r5)
    rw [← h1, ← h2]
    congr 1 <;> abel
  have h := kzPhi_five_cycle t01 (t02 + t12 + t01) t12 (t12 + t13 + t23) t23
    (by simp only [Submodule.coe_add]; linear_combination (norm := noncomm_ring) r3)
    (by simp only [Submodule.coe_add]; linear_combination (norm := noncomm_ring) -r4)
    (by simp only [Submodule.coe_add]; linear_combination (norm := noncomm_ring) r5)
    (by simp only [Submodule.coe_add]; linear_combination (norm := noncomm_ring) -r6)
    r1.symm
    (by simp only [Submodule.coe_add]; linear_combination (norm := noncomm_ring) r5 - r4 - r1 + r2)
  have s1 := kzPhi_swap_mul t23 (t02 + t12 + t01)
  have s2 := kzPhi_swap_mul (t12 + t13 + t23) t01
  rw [e0, e1, e2]
  generalize kzPhi (t02 + t12 + t01) t23 = Q1' at s1 ⊢
  generalize kzPhi t23 (t02 + t12 + t01) = Q1 at s1 h
  generalize kzPhi t01 (t12 + t13 + t23) = Q2' at s2 ⊢
  generalize kzPhi (t12 + t13 + t23) t01 = Q2 at s2 h
  generalize kzPhi t12 t23 = P1 at h ⊢
  generalize kzPhi (t02 + t12 + t01) (t12 + t13 + t23) = P2 at h ⊢
  generalize kzPhi t01 t12 = P3 at h ⊢
  calc P1 * P2 * P3 = Q2' * (Q1' * Q1) * Q2 * (P1 * P2 * P3) := by
        rw [s1, mul_one, s2, one_mul]
    _ = Q2' * Q1' * (Q1 * Q2 * P1 * P2 * P3) := by simp only [mul_assoc]
    _ = Q2' * Q1' := by rw [h, mul_one]

end Pentagon

end KZAssociator

namespace StrandChord

open KZAssociator CompletedChordAlgebra

namespace ChordAlgebra

/-- On finitely many strands the parts of the algebra of chord diagrams over the complex
numbers are finite-dimensional. -/
instance finiteDimensional_degreePart (ι : Type*) [DecidableEq ι] [Finite ι] (d : ℕ) :
    FiniteDimensional ℂ (degreePart ℂ ι d) :=
  finite_degreePart ℂ ι d

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The multiple by the scalar `c` of the class of the diagram with one chord between the
strands `i` and `j`, as an element of degree one of the algebra of chord diagrams. -/
noncomputable def chordPart (c : R) (i j : ι) : degreePart R ι 1 :=
  ⟨c • of R ι (Diagram.chord i j), Submodule.smul_mem _ c (of_chord_mem_degreePart R i j)⟩

/-- The underlying element of a scaled chord. -/
theorem coe_chordPart (c : R) (i j : ι) :
    (chordPart R c i j : ChordAlgebra R ι) = c • of R ι (Diagram.chord i j) := rfl

variable {R}

/-- The scaled chord does not depend on the order of its two strands. -/
theorem chordPart_comm (c : R) {i j : ι} (h : i ≠ j) : chordPart R c i j = chordPart R c j i := by
  unfold chordPart
  simp only [Diagram.chord_comm h]

/-- Scaled chords on disjoint pairs of strands commute. -/
theorem chordPart_mul_comm (c : R) {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (chordPart R c i j : ChordAlgebra R ι) * chordPart R c k l =
      chordPart R c k l * chordPart R c i j := by
  rw [coe_chordPart, coe_chordPart, smul_mul_smul_comm, smul_mul_smul_comm,
    of_chord_mul_comm hij hkl hik hil hjk hjl]

/-- The four-term relation for scaled chords on three different strands. -/
theorem chordPart_mul_add (c : R) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (chordPart R c i j : ChordAlgebra R ι) * (chordPart R c i k + chordPart R c j k) =
      (chordPart R c i k + chordPart R c j k) * chordPart R c i j := by
  rw [coe_chordPart, coe_chordPart, coe_chordPart, ← smul_add, smul_mul_smul_comm,
    smul_mul_smul_comm, of_chord_mul_add hij hik hjk]

end ChordAlgebra

namespace CompletedChordAlgebra

open ChordAlgebra

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- A cabling map sends a scaled chord between two different strands to the sum of the scaled
chords between a copy of the first strand and a copy of the second one. -/
theorem mapPart_pull_chordPart (f : κ → Option ι) (c : ℂ) {i j : ι} (h : i ≠ j)
    {s t : Finset κ} (hs : Finset.univ.filter (fun a => f a = some i) = s)
    (ht : Finset.univ.filter (fun b => f b = some j) = t) :
    mapPart (ChordAlgebra.pull ℂ f) (ChordAlgebra.pull_mem_degreePart ℂ f) 1 (chordPart ℂ c i j) =
      ∑ a ∈ s, ∑ b ∈ t, chordPart ℂ c a b := by
  subst hs ht
  apply Subtype.ext
  rw [coe_mapPart, coe_chordPart, map_smul, pull_of_chord ℂ f h, Submodule.coe_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Submodule.coe_sum, Finset.smul_sum]
  rfl

variable [Finite ι]

/-- A cabling map sends the associator of two elements of degree one to the associator of
their images. -/
theorem pull_kzPhi (f : κ → Option ι) (a b : degreePart ℂ ι 1) :
    pull ℂ f (kzPhi a b) =
      kzPhi (mapPart (ChordAlgebra.pull ℂ f) (ChordAlgebra.pull_mem_degreePart ℂ f) 1 a)
        (mapPart (ChordAlgebra.pull ℂ f) (ChordAlgebra.pull_mem_degreePart ℂ f) 1 b) :=
  map_kzPhi _ _ a b

omit [Finite ι] in
/-- A cabling map sends the exponential series of an element of degree one to the exponential
series of its image. -/
theorem pull_expS (f : κ → Option ι) (a : degreePart ℂ ι 1) (s : ℂ) :
    pull ℂ f (expS a s) =
      expS (mapPart (ChordAlgebra.pull ℂ f) (ChordAlgebra.pull_mem_degreePart ℂ f) 1 a) s :=
  map_expS _ _ a s

/-- The image of the associator of two scaled chords under a cabling map, in terms of the
copies of the strands. -/
theorem pull_kzPhi_chordPart (f : κ → Option ι) (c : ℂ) {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    {s₁ s₂ s₃ s₄ : Finset κ} (h₁ : Finset.univ.filter (fun a => f a = some i) = s₁)
    (h₂ : Finset.univ.filter (fun a => f a = some j) = s₂)
    (h₃ : Finset.univ.filter (fun a => f a = some k) = s₃)
    (h₄ : Finset.univ.filter (fun a => f a = some l) = s₄) :
    pull ℂ f (kzPhi (chordPart ℂ c i j) (chordPart ℂ c k l)) =
      kzPhi (∑ a ∈ s₁, ∑ b ∈ s₂, chordPart ℂ c a b) (∑ a ∈ s₃, ∑ b ∈ s₄, chordPart ℂ c a b) := by
  rw [pull_kzPhi, mapPart_pull_chordPart f c hij h₁ h₂, mapPart_pull_chordPart f c hkl h₃ h₄]

end CompletedChordAlgebra

section Cabled

open ChordAlgebra CompletedChordAlgebra

variable (c : ℂ)

/-- Deleting the first of three strands sends `Φ(c u₁₂, c u₂₃)` to `1`. -/
theorem delete_zero_kzPhi_chordPart :
    delete ℂ 0 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) = 1 := by
  unfold delete
  rw [pull_kzPhi_chordPart _ c (by decide) (by decide) (s₁ := ∅) (s₂ := {0}) (s₃ := {0})
    (s₄ := {1}) (by decide) (by decide) (by decide) (by decide), Finset.sum_empty]
  exact kzPhi_of_commute _ _ (by rw [ZeroMemClass.coe_zero, zero_mul, mul_zero])

/-- Deleting the second of three strands sends `Φ(c u₁₂, c u₂₃)` to `1`. -/
theorem delete_one_kzPhi_chordPart :
    delete ℂ 1 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) = 1 := by
  unfold delete
  rw [pull_kzPhi_chordPart _ c (by decide) (by decide) (s₁ := {0}) (s₂ := ∅) (s₃ := ∅)
    (s₄ := {1}) (by decide) (by decide) (by decide) (by decide), Finset.sum_empty]
  exact kzPhi_of_commute _ _ (by rw [ZeroMemClass.coe_zero, zero_mul, mul_zero])

/-- Deleting the third of three strands sends `Φ(c u₁₂, c u₂₃)` to `1`. -/
theorem delete_two_kzPhi_chordPart :
    delete ℂ 2 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) = 1 := by
  unfold delete
  rw [pull_kzPhi_chordPart _ c (by decide) (by decide) (s₁ := {0}) (s₂ := {1}) (s₃ := {1})
    (s₄ := ∅) (by decide) (by decide) (by decide) (by decide)]
  simp only [Finset.sum_singleton, Finset.sum_empty]
  exact kzPhi_of_commute _ _ (by rw [ZeroMemClass.coe_zero, mul_zero, zero_mul])

/-- Exchanging the first and the last of three strands sends `Φ(c u₁₂, c u₂₃)` to
`Φ(c u₂₃, c u₁₂)`. -/
theorem permute_swap_zero_two_kzPhi_chordPart :
    permute ℂ (Equiv.swap 0 2) (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) =
      kzPhi (chordPart ℂ c 1 2) (chordPart ℂ c 0 1) := by
  unfold permute
  rw [pull_kzPhi_chordPart _ c (by decide) (by decide) (s₁ := {2}) (s₂ := {1}) (s₃ := {1})
    (s₄ := {0}) (by decide) (by decide) (by decide) (by decide)]
  simp only [Finset.sum_singleton]
  rw [chordPart_comm c (by decide : (2 : Fin 3) ≠ 1),
    chordPart_comm c (by decide : (1 : Fin 3) ≠ 0)]

/-- The cyclic permutation of three strands sends `Φ(c u₁₂, c u₂₃)` to `Φ(c u₂₃, c u₁₃)`. -/
theorem permute_finRotate_kzPhi_chordPart :
    permute ℂ (finRotate 3) (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) =
      kzPhi (chordPart ℂ c 1 2) (chordPart ℂ c 0 2) := by
  unfold permute
  rw [pull_kzPhi_chordPart _ c (by decide) (by decide) (s₁ := {1}) (s₂ := {2}) (s₃ := {2})
    (s₄ := {0}) (by decide) (by decide) (by decide) (by decide)]
  simp only [Finset.sum_singleton]
  rw [chordPart_comm c (by decide : (2 : Fin 3) ≠ 0)]

/-- Exchanging the first two of three strands sends `Φ(c u₁₂, c u₂₃)` to `Φ(c u₁₂, c u₁₃)`. -/
theorem permute_swap_zero_one_kzPhi_chordPart :
    permute ℂ (Equiv.swap 0 1) (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) =
      kzPhi (chordPart ℂ c 0 1) (chordPart ℂ c 0 2) := by
  unfold permute
  rw [pull_kzPhi_chordPart _ c (by decide) (by decide) (s₁ := {1}) (s₂ := {0}) (s₃ := {0})
    (s₄ := {2}) (by decide) (by decide) (by decide) (by decide)]
  simp only [Finset.sum_singleton]
  rw [chordPart_comm c (by decide : (1 : Fin 3) ≠ 0)]

/-- Adding a strand in front sends `Φ(c u₁₂, c u₂₃)` to `Φ(c u₂₃, c u₃₄)`. -/
theorem addStrand_zero_kzPhi_chordPart :
    addStrand ℂ 0 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) =
      kzPhi (chordPart ℂ c (1 : Fin 4) 2) (chordPart ℂ c 2 3) := by
  unfold addStrand
  rw [pull_kzPhi_chordPart _ c (by decide) (by decide) (s₁ := {1}) (s₂ := {2}) (s₃ := {2})
    (s₄ := {3}) (by decide) (by decide) (by decide) (by decide)]
  simp only [Finset.sum_singleton]

/-- Adding a strand behind sends `Φ(c u₁₂, c u₂₃)` to `Φ(c u₁₂, c u₂₃)` on four strands. -/
theorem addStrand_three_kzPhi_chordPart :
    addStrand ℂ 3 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) =
      kzPhi (chordPart ℂ c (0 : Fin 4) 1) (chordPart ℂ c 1 2) := by
  unfold addStrand
  rw [pull_kzPhi_chordPart _ c (by decide) (by decide) (s₁ := {0}) (s₂ := {1}) (s₃ := {1})
    (s₄ := {2}) (by decide) (by decide) (by decide) (by decide)]
  simp only [Finset.sum_singleton]

/-- Doubling the first strand sends `Φ(c u₁₂, c u₂₃)` to `Φ(c u₁₃ + c u₂₃, c u₃₄)`. -/
theorem double_zero_kzPhi_chordPart :
    double ℂ 0 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) =
      kzPhi (chordPart ℂ c (0 : Fin 4) 2 + chordPart ℂ c 1 2) (chordPart ℂ c 2 3) := by
  unfold double
  rw [pull_kzPhi_chordPart _ c (by decide) (by decide) (s₁ := {0, 1}) (s₂ := {2}) (s₃ := {2})
    (s₄ := {3}) (by decide) (by decide) (by decide) (by decide)]
  simp only [Finset.sum_singleton]
  rw [Finset.sum_pair (by decide)]

/-- Doubling the second strand sends `Φ(c u₁₂, c u₂₃)` to `Φ(c u₁₂ + c u₁₃, c u₂₄ + c u₃₄)`. -/
theorem double_one_kzPhi_chordPart :
    double ℂ 1 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) =
      kzPhi (chordPart ℂ c (0 : Fin 4) 1 + chordPart ℂ c 0 2)
        (chordPart ℂ c 1 3 + chordPart ℂ c 2 3) := by
  unfold double
  rw [pull_kzPhi_chordPart _ c (by decide) (by decide) (s₁ := {0}) (s₂ := {1, 2}) (s₃ := {1, 2})
    (s₄ := {3}) (by decide) (by decide) (by decide) (by decide)]
  simp only [Finset.sum_singleton]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]

/-- Doubling the third strand sends `Φ(c u₁₂, c u₂₃)` to `Φ(c u₁₂, c u₂₃ + c u₂₄)`. -/
theorem double_two_kzPhi_chordPart :
    double ℂ 2 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) =
      kzPhi (chordPart ℂ c (0 : Fin 4) 1) (chordPart ℂ c 1 2 + chordPart ℂ c 1 3) := by
  unfold double
  rw [pull_kzPhi_chordPart _ c (by decide) (by decide) (s₁ := {0}) (s₂ := {1}) (s₃ := {1})
    (s₄ := {2, 3}) (by decide) (by decide) (by decide) (by decide)]
  simp only [Finset.sum_singleton]
  rw [Finset.sum_pair (by decide)]

end Cabled

section Values

open ChordAlgebra CompletedChordAlgebra

variable {ι : Type*} [DecidableEq ι]

/-- Half a chord is a multiple of the scaled chord, as elements of the completed algebra. -/
theorem smul_ofHomogeneous_chordPart {c s : ℂ} (h : s * c = 2⁻¹) (i j : ι) :
    s • GradedCompletion.ofHomogeneous (degreePart ℂ ι) 1 (chordPart ℂ c i j) =
      halfChord ℂ i j := by
  refine GradedCompletion.ext fun d => ?_
  rw [map_smul, GradedCompletion.component_ofHomogeneous, component_halfChord]
  by_cases hd : d = 1
  · rw [if_pos hd, if_pos hd, coe_chordPart, smul_smul, h, map_inv₀, map_ofNat]
  · rw [if_neg hd, if_neg hd, smul_zero]

/-- The element `R_ij` is the exponential series of the scaled chord. -/
theorem rMatrix_val_eq_expS {c s : ℂ} (h : s * c = 2⁻¹) (i j : ι) :
    (rMatrix ℂ i j).val = expS (chordPart ℂ c i j) s := by
  rw [expS_eq_exp, smul_ofHomogeneous_chordPart h]
  rfl

/-- Doubling the second of two strands sends the exponential series of the scaled chord to
that of the sum of the two scaled chords from the first strand. -/
theorem double_one_expS_chordPart (c s : ℂ) :
    double ℂ 1 (expS (chordPart ℂ c (0 : Fin 2) 1) s) =
      expS (chordPart ℂ c (0 : Fin 3) 1 + chordPart ℂ c 0 2) s := by
  unfold double
  rw [pull_expS, mapPart_pull_chordPart _ c (by decide) (s := {0}) (t := {1, 2}) (by decide)
    (by decide), Finset.sum_singleton, Finset.sum_pair (by decide)]

end Values


section Assembly

open ChordAlgebra CompletedChordAlgebra

/-- The pentagon relation for `Φ(c u₁₂, c u₂₃)`: the scaled chords on four strands satisfy the
infinitesimal braid relations, by the four-term relations. -/
theorem pentagon_kzPhi_chordPart (c : ℂ) :
    addStrand ℂ 0 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) *
        double ℂ 1 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) *
        addStrand ℂ 3 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) =
      double ℂ 2 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) *
        double ℂ 0 (kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2)) := by
  rw [addStrand_zero_kzPhi_chordPart, double_one_kzPhi_chordPart, addStrand_three_kzPhi_chordPart,
    double_two_kzPhi_chordPart, double_zero_kzPhi_chordPart]
  refine kzPhi_pentagon _ _ _ _ _
    (chordPart_mul_comm c (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (chordPart_mul_comm c (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (chordPart_mul_add c (by decide) (by decide) (by decide)) ?_
    (chordPart_mul_add c (by decide) (by decide) (by decide)) ?_
  · have h := chordPart_mul_add c (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 0)
      (by decide : (2 : Fin 4) ≠ 0)
    rwa [chordPart_comm c (by decide : (1 : Fin 4) ≠ 0),
      chordPart_comm c (by decide : (2 : Fin 4) ≠ 0)] at h
  · have h := chordPart_mul_add c (by decide : (2 : Fin 4) ≠ 3) (by decide : (2 : Fin 4) ≠ 1)
      (by decide : (3 : Fin 4) ≠ 1)
    rwa [chordPart_comm c (by decide : (2 : Fin 4) ≠ 1),
      chordPart_comm c (by decide : (3 : Fin 4) ≠ 1)] at h

/-- The hexagon identity of the associator `kzPhi` at the three scaled chords of the algebra of
chord diagrams on three strands, whose sum is central by the four-term relations. -/
theorem hexagon_kzPhi_chordPart (c : ℂ) :
    kzPhi (chordPart ℂ c (1 : Fin 3) 2) (chordPart ℂ c 0 2) *
        expS (chordPart ℂ c (0 : Fin 3) 1 + chordPart ℂ c 0 2) (Real.pi * Complex.I) *
        kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 1 2) =
      expS (chordPart ℂ c (0 : Fin 3) 2) (Real.pi * Complex.I) *
        kzPhi (chordPart ℂ c (0 : Fin 3) 1) (chordPart ℂ c 0 2) *
        expS (chordPart ℂ c (0 : Fin 3) 1) (Real.pi * Complex.I) := by
  have r1 := chordPart_mul_add c (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2)
  have r2 := chordPart_mul_add c (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
    (by decide : (2 : Fin 3) ≠ 0)
  rw [chordPart_comm c (by decide : (1 : Fin 3) ≠ 0),
    chordPart_comm c (by decide : (2 : Fin 3) ≠ 0)] at r2
  have r3 := chordPart_mul_add c (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (2 : Fin 3) ≠ 1)
  rw [chordPart_comm c (by decide : (2 : Fin 3) ≠ 1)] at r3
  refine kzPhi_hexagon _ _ _ ?_ ?_ ?_
  · show _ * _ = _ * _
    linear_combination (norm := noncomm_ring) -r1
  · show _ * _ = _ * _
    linear_combination (norm := noncomm_ring) -r2
  · show _ * _ = _ * _
    linear_combination (norm := noncomm_ring) -r3

end Assembly

end StrandChord
