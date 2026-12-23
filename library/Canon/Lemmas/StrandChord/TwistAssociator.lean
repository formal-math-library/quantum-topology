/-
Twisting an associator by a symmetric invertible element on two strands gives an associator;
every associator satisfies the hexagon relation with the inverse of `R`.
-/
import Canon.StrandChord.Associator
import Canon.Lemmas.StrandChord.Sliding
import Canon.Lemmas.StrandChord.Chords

/-!
# Twisting an associator gives an associator

The twist of an associator by an invertible symmetric element of the completed algebra on two
strands, which becomes a scalar when a strand is deleted, is an associator; twisting by a
product is twisting twice.

The proofs use sliding and locality: the image of the twist under a cabling map is a product of
five factors (`CompletedChordAlgebra.pull_twist`), and the factors that have to be exchanged
commute because one of them is placed on strands that all lie over one strand of the other.
The diagram with one chord is central on two strands, hence so is `R = exp(u / 2)`.

## Main results

* `ChordAlgebra.commute_of_chord`, `CompletedChordAlgebra.commute_rMatrix`: centrality of the
  chord and of `R` on two strands;
* `twist_one`, `twist_mul`: twisting by `1` and by a product;
* `delete_zero_twist`, `delete_one_twist`, `delete_two_twist`, `twist_mul_permute_twist`,
  `permute_twist_mul_twist`, `pentagon_twist`, `hexagon_twist`: each axiom of an associator
  passes to the twist;
* `isAssociator_twist`: the twist of an associator is an associator;
* `CompletedChordAlgebra.permute_rMatrix_inv`: a permutation `σ` of the strands carries the
  inverse of the element `R_ij` to the inverse of `R_{σ i, σ j}`;
* `IsAssociator.hexagon_inv`: every associator satisfies the hexagon relation in which `R`,
  `R₁₃` and `R₁₂` are replaced by their inverses.
-/

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The exponential of an element without a term of degree `0` commutes with every element that
commutes with it. -/
theorem commute_exp_left {x y : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0)
    (h : Commute x y) : Commute (exp x) y := by
  have hX := constantCoeff_coe_of_component_zero hx
  have hXY : Commute (x : PowerSeries A) (y : PowerSeries A) := congrArg Subtype.val h.eq
  refine Subtype.ext ?_
  show (exp x : PowerSeries A) * (y : PowerSeries A) = (y : PowerSeries A) * exp x
  rw [coe_exp]
  exact commute_evalSeries_left hX hXY (PowerSeries.exp ℚ)

end GradedCompletion

namespace StrandChord

open CompletedChordAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R]

open Diagram in
/-- The diagram with one chord joining the two strands is central in the algebra of chord
diagrams on two strands. -/
theorem ChordAlgebra.commute_of_chord (x : ChordAlgebra R (Fin 2)) :
    Commute (ChordAlgebra.of R (Fin 2) (Diagram.chord 0 1)) x := by
  -- The chord on one strand is doubled, and placed on the first and on the second strand.
  have hx : ChordAlgebra.pull R (some : Fin 2 → Option (Fin 2)) x = x := by
    rw [ChordAlgebra.pull_some]
    rfl
  have h1 : ChordAlgebra.pull R ![some 0, some 0] (ChordAlgebra.of R (Fin 1) (chord 0 0)) =
      ChordAlgebra.of R (Fin 2) (chord 0 0) + (ChordAlgebra.of R (Fin 2) (chord 0 1) +
        (ChordAlgebra.of R (Fin 2) (chord 0 1) + (ChordAlgebra.of R (Fin 2) (chord 1 1) + 0))) := by
    rw [ChordAlgebra.pull_of, show lifts ![some 0, some 0] (chord (0 : Fin 1) 0) =
      {chord (0 : Fin 2) 0, chord 0 1, chord 0 1, chord 1 1} by decide]
    rfl
  have h2 : ChordAlgebra.pull R ![some 0, none] (ChordAlgebra.of R (Fin 1) (chord 0 0)) =
      ChordAlgebra.of R (Fin 2) (chord 0 0) + 0 := by
    rw [ChordAlgebra.pull_of, show lifts ![some 0, none] (chord (0 : Fin 1) 0) =
      {chord (0 : Fin 2) 0} by decide]
    rfl
  have h3 : ChordAlgebra.pull R ![none, some 0] (ChordAlgebra.of R (Fin 1) (chord 0 0)) =
      ChordAlgebra.of R (Fin 2) (chord 1 1) + 0 := by
    rw [ChordAlgebra.pull_of, show lifts ![none, some 0] (chord (0 : Fin 1) 0) =
      {chord (1 : Fin 2) 1} by decide]
    rfl
  have c1 := ChordAlgebra.commute_pull_pull_of_fibre R ![some 0, some 0]
    (some : Fin 2 → Option (Fin 2)) (0 : Fin 1) (by decide)
    (ChordAlgebra.of R (Fin 1) (chord 0 0)) x
  have c2 := ChordAlgebra.commute_pull_pull_of_fibre R (some : Fin 2 → Option (Fin 2))
    ![some 0, none] (0 : Fin 2) (by decide) x (ChordAlgebra.of R (Fin 1) (chord 0 0))
  have c3 := ChordAlgebra.commute_pull_pull_of_fibre R (some : Fin 2 → Option (Fin 2))
    ![none, some 0] (1 : Fin 2) (by decide) x (ChordAlgebra.of R (Fin 1) (chord 0 0))
  rw [hx, h1, add_zero] at c1
  rw [hx, h2, add_zero] at c2
  rw [hx, h3, add_zero] at c3
  set u := ChordAlgebra.of R (Fin 2) (chord 0 1)
  set a := ChordAlgebra.of R (Fin 2) (chord 0 0)
  set b := ChordAlgebra.of R (Fin 2) (chord 1 1)
  -- Twice the chord between the strands is the doubled chord minus the two placed chords.
  have c4 : Commute (u + u) x := by
    have e : u + u = a + (u + (u + b)) - a - b := by abel
    rw [e]
    exact (c1.sub_left c2.symm).sub_left c3.symm
  have e2 : u = algebraMap ℚ R 2⁻¹ • (u + u) := by
    have h2 : algebraMap ℚ R 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num
    rw [← two_smul R u, smul_smul, h2, one_smul]
  rw [e2]
  exact c4.smul_left _

/-- The element `R = exp(u / 2)` is central in the completed algebra on two strands. -/
theorem CompletedChordAlgebra.commute_rMatrix (x : CompletedChordAlgebra R (Fin 2)) :
    Commute (rMatrix R (0 : Fin 2) 1).val x := by
  refine GradedCompletion.commute_exp_left (component_zero_halfChord R 0 1) ?_
  refine GradedCompletion.commute_of_forall_component fun i j => ?_
  rw [component_halfChord]
  split_ifs
  · exact (ChordAlgebra.commute_of_chord R _).smul_left _
  · exact Commute.zero_left _

omit [Algebra ℚ R] in
/-- Twisting by `1` changes nothing. -/
theorem twist_one (Φ : CompletedChordAlgebra R (Fin 3)) : twist R 1 Φ = Φ := by
  unfold twist
  rw [inv_one, Units.val_one, map_one, map_one, map_one, map_one, one_mul, one_mul, mul_one,
    mul_one]

omit [Algebra ℚ R] in
/-- Twisting by a product is twisting by the first factor and then by the second. -/
theorem twist_mul (F G : (CompletedChordAlgebra R (Fin 2))ˣ)
    (Φ : CompletedChordAlgebra R (Fin 3)) : twist R (F * G) Φ = twist R G (twist R F Φ) := by
  have c1 : Commute (double R 1 G⁻¹.val) (addStrand R 0 F⁻¹.val) :=
    commute_pull_pull_of_fibre R _ _ (1 : Fin 2) (by decide) _ _
  have c2 : Commute (double R 0 G.val) (addStrand R 2 F.val) :=
    commute_pull_pull_of_fibre R _ _ (0 : Fin 2) (by decide) _ _
  unfold twist
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul, map_mul]
  simp only [mul_assoc]
  rw [c1.symm.left_comm, c2.left_comm]

namespace CompletedChordAlgebra

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

omit [Algebra ℚ R] in
/-- The image of a twist under a cabling map is a product of five factors: images of the
twisting element and of its inverse under four cabling maps, around the image of the twisted
element. -/
theorem pull_twist (g : κ → Option (Fin 3)) (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (Φ : CompletedChordAlgebra R (Fin 3)) {g₁ g₂ g₄ g₅ : κ → Option (Fin 2)}
    (h₁ : (fun c => (g c).bind (Fin.insertNth 0 none fun a => some a)) = g₁)
    (h₂ : (fun c => (g c).bind fun a => some ((1 : Fin 2).predAbove a)) = g₂)
    (h₄ : (fun c => (g c).bind fun a => some ((0 : Fin 2).predAbove a)) = g₄)
    (h₅ : (fun c => (g c).bind (Fin.insertNth 2 none fun a => some a)) = g₅) :
    pull R g (twist R F Φ) =
      pull R g₁ F⁻¹.val * pull R g₂ F⁻¹.val * pull R g Φ * pull R g₄ F.val * pull R g₅ F.val := by
  subst h₁ h₂ h₄ h₅
  unfold twist addStrand double
  rw [map_mul, map_mul, map_mul, map_mul, pull_pull, pull_pull, pull_pull, pull_pull]

omit [Algebra ℚ R] in
/-- A cabling map sends the inverse of a unit to a left inverse of the image of the unit. -/
theorem pull_inv_mul_pull (g : κ → Option ι) (F : (CompletedChordAlgebra R ι)ˣ) :
    pull R g F⁻¹.val * pull R g F.val = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

omit [Algebra ℚ R] in
/-- A cabling map sends the inverse of a unit to a right inverse of the image of the unit. -/
theorem pull_mul_pull_inv (g : κ → Option ι) (F : (CompletedChordAlgebra R ι)ˣ) :
    pull R g F.val * pull R g F⁻¹.val = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

omit [Algebra ℚ R] in
/-- In front of a product, the image of the inverse of a unit under a cabling map cancels
against the image of the unit. -/
theorem pull_inv_mul_pull_mul (g : κ → Option ι) (F : (CompletedChordAlgebra R ι)ˣ)
    (z : CompletedChordAlgebra R κ) : pull R g F⁻¹.val * (pull R g F.val * z) = z := by
  rw [← mul_assoc, pull_inv_mul_pull, one_mul]

omit [Algebra ℚ R] in
/-- In front of a product, the image of a unit under a cabling map cancels against the image of
its inverse. -/
theorem pull_mul_pull_inv_mul (g : κ → Option ι) (F : (CompletedChordAlgebra R ι)ˣ)
    (z : CompletedChordAlgebra R κ) : pull R g F.val * (pull R g F⁻¹.val * z) = z := by
  rw [← mul_assoc, pull_mul_pull_inv, one_mul]

omit [Algebra ℚ R] in
/-- On an element fixed by a permutation of the strands, a cabling map may be composed with the
permutation. -/
theorem pull_bind_of_permute_eq [Fintype ι] {σ : Equiv.Perm ι} {x : CompletedChordAlgebra R ι}
    (h : permute R σ x = x) (g : κ → Option ι) :
    pull R (fun c => (g c).bind fun a => some (σ.symm a)) x = pull R g x := by
  have h1 : pull R g (permute R σ x) = pull R (fun c => (g c).bind fun a => some (σ.symm a)) x :=
    pull_pull R _ g x
  rw [← h1, h]

omit [Algebra ℚ R] in
/-- A permutation of the strands that fixes a unit fixes its inverse. -/
theorem permute_inv_of_permute_eq [Fintype ι] {σ : Equiv.Perm ι}
    {F : (CompletedChordAlgebra R ι)ˣ} (h : permute R σ F.val = F.val) :
    permute R σ F⁻¹.val = F⁻¹.val := by
  have h1 : permute R σ F⁻¹.val * F.val = 1 := by
    rw [← map_mul_eq_one (permute R σ) F.inv_mul, h]
  calc permute R σ F⁻¹.val = permute R σ F⁻¹.val * F.val * F⁻¹.val := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ = F⁻¹.val := by rw [h1, one_mul]

omit [Algebra ℚ R] in
/-- If deleting the strand `i` makes an element a scalar, then every cabling map that gives the
strand `i` no copy sends the element to this scalar. -/
theorem pull_eq_algebraMap_of_delete {n : ℕ} (i : Fin (n + 1))
    {x : CompletedChordAlgebra R (Fin (n + 1))} {c : R}
    (h : delete R i x = algebraMap R (CompletedChordAlgebra R (Fin n)) c)
    (g : κ → Option (Fin n)) :
    pull R (fun a => (g a).bind fun b => some (i.succAbove b)) x =
      algebraMap R (CompletedChordAlgebra R κ) c := by
  rw [← AlgHom.commutes (pull R g) c, ← h]
  unfold delete
  rw [pull_pull]

omit [Algebra ℚ R] in
/-- Deleting either strand of an element on two strands that is fixed by the exchange of the
strands gives the same result. -/
theorem delete_one_eq_delete_zero_of_permute_eq {x : CompletedChordAlgebra R (Fin 2)}
    (hsym : permute R (Equiv.swap 0 1) x = x) : delete R 1 x = delete R 0 x := by
  have h : delete R 0 (permute R (Equiv.swap 0 1) x) = delete R 1 x := by
    unfold delete permute
    rw [pull_pull]
    exact congrArg (fun f => pull R f x) (by decide)
  rw [← h, hsym]

open Diagram in
/-- A cabling map along which the chord between the strands `i` and `j` has a single lifting,
the chord between the strands `a` and `b`, sends `R_ij` to `R_ab`. -/
theorem pull_rMatrix_of_lifts {f : κ → Option ι} {i j : ι} {a b : κ}
    (h : lifts f (chord i j) = {chord a b}) :
    pull R f (rMatrix R i j).val = (rMatrix R a b).val := by
  have h1 : pull R f (halfChord R i j) = halfChord R a b := by
    unfold halfChord
    rw [map_smul, pull_ofDiagram, h]
    show _ • (ofDiagram R (chord a b) + 0) = _
    rw [add_zero]
  rw [pull_rMatrix, h1]
  rfl

end CompletedChordAlgebra

section StrongInvertibility

omit [Algebra ℚ R]

/-- Deleting the first strand of the twist of `Φ` by `F` gives `1` when it does so for `Φ` and
deleting the first strand of `F` gives a scalar. -/
theorem delete_zero_twist {Φ : CompletedChordAlgebra R (Fin 3)} (hΦ : delete R 0 Φ = 1)
    (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (h0 : ∃ c : R, delete R 0 F.val = algebraMap R (CompletedChordAlgebra R (Fin 1)) c) :
    delete R 0 (twist R F Φ) = 1 := by
  obtain ⟨c, hc⟩ := h0
  have s2 := pull_eq_algebraMap_of_delete R 0 hc (fun _ : Fin 2 => some (0 : Fin 1))
  have s5 := pull_eq_algebraMap_of_delete R 0 hc ![some (0 : Fin 1), none]
  have i2 := pull_inv_mul_pull R
    (fun a : Fin 2 => (some (0 : Fin 1)).bind fun b => some ((0 : Fin 2).succAbove b)) F
  rw [s2] at i2
  have hd : delete R 0 (twist R F Φ) =
      pull R (fun a : Fin 2 => some ((0 : Fin 3).succAbove a)) (twist R F Φ) := rfl
  have hΦ' : pull R (fun a : Fin 2 => some ((0 : Fin 3).succAbove a)) Φ = 1 := hΦ
  rw [hd, pull_twist R _ F Φ (g₁ := some)
    (g₂ := fun a => (some (0 : Fin 1)).bind fun b => some ((0 : Fin 2).succAbove b)) (g₄ := some)
    (g₅ := fun a => (![some (0 : Fin 1), none] a).bind fun b => some ((0 : Fin 2).succAbove b))
    (by decide) (by decide) (by decide) (by decide),
    pull_some, pull_some, hΦ', s5, mul_one, mul_assoc, ← Algebra.commutes c F.val, ← mul_assoc,
    mul_assoc _ _ (algebraMap R _ c), i2, mul_one, Units.inv_mul]

/-- Deleting the last strand of the twist of `Φ` by `F` gives `1` when it does so for `Φ` and
deleting the last strand of `F` gives a scalar. -/
theorem delete_two_twist {Φ : CompletedChordAlgebra R (Fin 3)} (hΦ : delete R 2 Φ = 1)
    (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (h1 : ∃ c : R, delete R 1 F.val = algebraMap R (CompletedChordAlgebra R (Fin 1)) c) :
    delete R 2 (twist R F Φ) = 1 := by
  obtain ⟨c, hc⟩ := h1
  have s1 := pull_eq_algebraMap_of_delete R 1 hc ![none, some (0 : Fin 1)]
  have s4 := pull_eq_algebraMap_of_delete R 1 hc (fun _ : Fin 2 => some (0 : Fin 1))
  have i1 := pull_inv_mul_pull R
    (fun a : Fin 2 => (![none, some (0 : Fin 1)] a).bind
      fun b => some ((1 : Fin 2).succAbove b)) F
  rw [s1] at i1
  have hd : delete R 2 (twist R F Φ) =
      pull R (fun a : Fin 2 => some ((2 : Fin 3).succAbove a)) (twist R F Φ) := rfl
  have hΦ' : pull R (fun a : Fin 2 => some ((2 : Fin 3).succAbove a)) Φ = 1 := hΦ
  rw [hd, pull_twist R _ F Φ
    (g₁ := fun a => (![none, some (0 : Fin 1)] a).bind fun b => some ((1 : Fin 2).succAbove b))
    (g₂ := some)
    (g₄ := fun a => (some (0 : Fin 1)).bind fun b => some ((1 : Fin 2).succAbove b)) (g₅ := some)
    (by decide) (by decide) (by decide) (by decide),
    pull_some, pull_some, hΦ', s4, mul_one, mul_assoc _ F⁻¹.val, ← Algebra.commutes c F⁻¹.val,
    ← mul_assoc, i1, one_mul, Units.inv_mul]

/-- Deleting the middle strand of the twist of `Φ` by `F` gives `1` when it does so for `Φ`,
the exchange of the two strands fixes `F`, and deleting a strand of `F` gives a scalar. -/
theorem delete_one_twist {Φ : CompletedChordAlgebra R (Fin 3)} (hΦ : delete R 1 Φ = 1)
    (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val)
    (h0 : ∃ c : R, delete R 0 F.val = algebraMap R (CompletedChordAlgebra R (Fin 1)) c) :
    delete R 1 (twist R F Φ) = 1 := by
  obtain ⟨c, hc⟩ := h0
  have hc' : delete R 1 F.val = algebraMap R (CompletedChordAlgebra R (Fin 1)) c := by
    rw [delete_one_eq_delete_zero_of_permute_eq R hsym, hc]
  have s1 := pull_eq_algebraMap_of_delete R 0 hc ![none, some (0 : Fin 1)]
  have s5 := pull_eq_algebraMap_of_delete R 1 hc' ![some (0 : Fin 1), none]
  have i1 := pull_inv_mul_pull R
    (fun a : Fin 2 => (![none, some (0 : Fin 1)] a).bind
      fun b => some ((0 : Fin 2).succAbove b)) F
  rw [s1] at i1
  have hd : delete R 1 (twist R F Φ) =
      pull R (fun a : Fin 2 => some ((1 : Fin 3).succAbove a)) (twist R F Φ) := rfl
  have hΦ' : pull R (fun a : Fin 2 => some ((1 : Fin 3).succAbove a)) Φ = 1 := hΦ
  rw [hd, pull_twist R _ F Φ
    (g₁ := fun a => (![none, some (0 : Fin 1)] a).bind fun b => some ((0 : Fin 2).succAbove b))
    (g₂ := some) (g₄ := some)
    (g₅ := fun a => (![some (0 : Fin 1), none] a).bind fun b => some ((1 : Fin 2).succAbove b))
    (by decide) (by decide) (by decide) (by decide),
    pull_some, pull_some, hΦ', s5, mul_one, mul_assoc _ F⁻¹.val, Units.inv_mul, mul_one, i1]

end StrongInvertibility

section SkewSymmetry

omit [Algebra ℚ R]

/-- The image under the exchange of the outer strands of the twist of `Φ` by an element `F`
fixed by the exchange of the two strands:
`(F⁻¹ ⊗ id) * Δ₁ (F⁻¹) * Φ^{321} * Δ₂ F * (id ⊗ F)`. -/
theorem permute_swap_twist (Φ : CompletedChordAlgebra R (Fin 3))
    (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) :
    permute R (Equiv.swap 0 2) (twist R F Φ) =
      addStrand R 2 F⁻¹.val * double R 0 F⁻¹.val * permute R (Equiv.swap 0 2) Φ *
        double R 1 F.val * addStrand R 0 F.val := by
  have hsym' := permute_inv_of_permute_eq R hsym
  have h := pull_twist R (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) F Φ
    (g₁ := fun c => ((Fin.insertNth 2 none fun a => some a : Fin 3 → Option (Fin 2)) c).bind
      fun a => some ((Equiv.swap (0 : Fin 2) 1).symm a))
    (g₂ := fun c => (some ((0 : Fin 2).predAbove c)).bind
      fun a => some ((Equiv.swap (0 : Fin 2) 1).symm a))
    (g₄ := fun c => (some ((1 : Fin 2).predAbove c)).bind
      fun a => some ((Equiv.swap (0 : Fin 2) 1).symm a))
    (g₅ := fun c => ((Fin.insertNth 0 none fun a => some a : Fin 3 → Option (Fin 2)) c).bind
      fun a => some ((Equiv.swap (0 : Fin 2) 1).symm a))
    (by decide) (by decide) (by decide) (by decide)
  rw [pull_bind_of_permute_eq R hsym' (Fin.insertNth 2 none fun a => some a),
    pull_bind_of_permute_eq R hsym' (fun c => some ((0 : Fin 2).predAbove c)),
    pull_bind_of_permute_eq R hsym (fun c => some ((1 : Fin 2).predAbove c)),
    pull_bind_of_permute_eq R hsym (Fin.insertNth 0 none fun a => some a)] at h
  exact h

/-- If `Φ * Φ^{321} = 1` and the exchange of the two strands fixes `F`, then the twist of `Φ`
by `F` times its image under the exchange of the outer strands is `1`. -/
theorem twist_mul_permute_twist {Φ : CompletedChordAlgebra R (Fin 3)}
    (hΦ : Φ * permute R (Equiv.swap 0 2) Φ = 1) (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) :
    twist R F Φ * permute R (Equiv.swap 0 2) (twist R F Φ) = 1 := by
  have hΦ' : ∀ z, Φ * (permute R (Equiv.swap 0 2) Φ * z) = z := fun z => by
    rw [← mul_assoc, hΦ, one_mul]
  rw [permute_swap_twist R Φ F hsym]
  unfold twist addStrand double
  simp only [mul_assoc]
  rw [pull_mul_pull_inv_mul, pull_mul_pull_inv_mul, hΦ', pull_inv_mul_pull_mul, pull_inv_mul_pull]

/-- If `Φ^{321} * Φ = 1` and the exchange of the two strands fixes `F`, then the image under the
exchange of the outer strands of the twist of `Φ` by `F`, times this twist, is `1`. -/
theorem permute_twist_mul_twist {Φ : CompletedChordAlgebra R (Fin 3)}
    (hΦ : permute R (Equiv.swap 0 2) Φ * Φ = 1) (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) :
    permute R (Equiv.swap 0 2) (twist R F Φ) * twist R F Φ = 1 := by
  have hΦ' : ∀ z, permute R (Equiv.swap 0 2) Φ * (Φ * z) = z := fun z => by
    rw [← mul_assoc, hΦ, one_mul]
  rw [permute_swap_twist R Φ F hsym]
  unfold twist addStrand double
  simp only [mul_assoc]
  rw [pull_mul_pull_inv_mul, pull_mul_pull_inv_mul, hΦ', pull_inv_mul_pull_mul, pull_inv_mul_pull]

end SkewSymmetry

omit [Algebra ℚ R] in
/-- The twist by an invertible element of an element that satisfies the pentagon relation
satisfies the pentagon relation. -/
theorem pentagon_twist {Φ : CompletedChordAlgebra R (Fin 3)}
    (hΦ : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ)
    (F : (CompletedChordAlgebra R (Fin 2))ˣ) :
    addStrand R 0 (twist R F Φ) * double R 1 (twist R F Φ) * addStrand R 3 (twist R F Φ) =
      double R 2 (twist R F Φ) * double R 0 (twist R F Φ) := by
  -- The five terms as products of five factors; `![none, some 0, some 1, some 1]` places the
  -- first strand of `F` on the second of the four strands and doubles its second strand onto
  -- the last two.
  have hA : addStrand R 0 (twist R F Φ) =
      pull R ![none, none, some 0, some 1] F⁻¹.val *
        pull R ![none, some 0, some 1, some 1] F⁻¹.val * addStrand R 0 Φ *
        pull R ![none, some 0, some 0, some 1] F.val *
        pull R ![none, some 0, some 1, none] F.val :=
    pull_twist R _ F Φ (by decide) (by decide) (by decide) (by decide)
  have hB : double R 1 (twist R F Φ) =
      pull R ![none, some 0, some 0, some 1] F⁻¹.val *
        pull R ![some 0, some 1, some 1, some 1] F⁻¹.val * double R 1 Φ *
        pull R ![some 0, some 0, some 0, some 1] F.val *
        pull R ![some 0, some 1, some 1, none] F.val :=
    pull_twist R _ F Φ (by decide) (by decide) (by decide) (by decide)
  have hC : addStrand R 3 (twist R F Φ) =
      pull R ![none, some 0, some 1, none] F⁻¹.val *
        pull R ![some 0, some 1, some 1, none] F⁻¹.val * addStrand R 3 Φ *
        pull R ![some 0, some 0, some 1, none] F.val *
        pull R ![some 0, some 1, none, none] F.val :=
    pull_twist R _ F Φ (by decide) (by decide) (by decide) (by decide)
  have hD : double R 2 (twist R F Φ) =
      pull R ![none, some 0, some 1, some 1] F⁻¹.val *
        pull R ![some 0, some 1, some 1, some 1] F⁻¹.val * double R 2 Φ *
        pull R ![some 0, some 0, some 1, some 1] F.val *
        pull R ![some 0, some 1, none, none] F.val :=
    pull_twist R _ F Φ (by decide) (by decide) (by decide) (by decide)
  have hE : double R 0 (twist R F Φ) =
      pull R ![none, none, some 0, some 1] F⁻¹.val *
        pull R ![some 0, some 0, some 1, some 1] F⁻¹.val * double R 0 Φ *
        pull R ![some 0, some 0, some 0, some 1] F.val *
        pull R ![some 0, some 0, some 1, none] F.val :=
    pull_twist R _ F Φ (by decide) (by decide) (by decide) (by decide)
  -- Sliding: in each pair, one element is placed on strands over one strand of the other.
  have c1 : Commute (pull R ![none, some 0, some 1, none] F.val) (double R 1 (twist R F Φ)) :=
    (commute_pull_pull_of_fibre R _ _ (1 : Fin 3) (by decide) _ _).symm
  have c2 : Commute (addStrand R 0 Φ) (pull R ![some 0, some 1, some 1, some 1] F⁻¹.val) :=
    (commute_pull_pull_of_fibre R _ _ (1 : Fin 2) (by decide) _ _).symm
  have c3 : Commute (pull R ![some 0, some 0, some 0, some 1] F.val) (addStrand R 3 Φ) :=
    commute_pull_pull_of_fibre R _ _ (0 : Fin 2) (by decide) _ _
  have c4 : Commute (double R 2 (twist R F Φ)) (pull R ![none, none, some 0, some 1] F⁻¹.val) :=
    commute_pull_pull_of_fibre R _ _ (2 : Fin 3) (by decide) _ _
  have c5 : Commute (pull R ![some 0, some 1, none, none] F.val)
      (pull R ![some 0, some 0, some 1, some 1] F⁻¹.val) :=
    (commute_pull_pull_of_fibre R _ _ (0 : Fin 2) (by decide) _ _).symm
  have c6 : Commute (pull R ![some 0, some 1, none, none] F.val) (double R 0 Φ) :=
    (commute_pull_pull_of_fibre R _ _ (0 : Fin 3) (by decide) _ _).symm
  have c7 : Commute (pull R ![some 0, some 1, none, none] F.val)
      (pull R ![some 0, some 0, some 0, some 1] F.val) :=
    (commute_pull_pull_of_fibre R _ _ (0 : Fin 2) (by decide) _ _).symm
  have c8 : Commute (pull R ![some 0, some 1, none, none] F.val)
      (pull R ![some 0, some 0, some 1, none] F.val) :=
    (commute_pull_pull_of_fibre R _ _ (0 : Fin 2) (by decide) _ _).symm
  have hΦ' : ∀ z, addStrand R 0 Φ * (double R 1 Φ * (addStrand R 3 Φ * z)) =
      double R 2 Φ * (double R 0 Φ * z) := fun z => by
    rw [← mul_assoc, ← mul_assoc, hΦ, mul_assoc]
  -- Both sides are brought to the same product.
  have hL : addStrand R 0 (twist R F Φ) * double R 1 (twist R F Φ) *
      addStrand R 3 (twist R F Φ) =
      pull R ![none, none, some 0, some 1] F⁻¹.val *
        (pull R ![none, some 0, some 1, some 1] F⁻¹.val *
          (pull R ![some 0, some 1, some 1, some 1] F⁻¹.val *
            (double R 2 Φ * (double R 0 Φ *
              (pull R ![some 0, some 0, some 0, some 1] F.val *
                (pull R ![some 0, some 0, some 1, none] F.val *
                  pull R ![some 0, some 1, none, none] F.val)))))) := by
    rw [hA, hC]
    simp only [mul_assoc]
    rw [c1.left_comm, pull_mul_pull_inv_mul, hB]
    simp only [mul_assoc]
    rw [pull_mul_pull_inv_mul, pull_mul_pull_inv_mul, c2.left_comm, c3.left_comm, hΦ']
  have hR : double R 2 (twist R F Φ) * double R 0 (twist R F Φ) =
      pull R ![none, none, some 0, some 1] F⁻¹.val *
        (pull R ![none, some 0, some 1, some 1] F⁻¹.val *
          (pull R ![some 0, some 1, some 1, some 1] F⁻¹.val *
            (double R 2 Φ * (double R 0 Φ *
              (pull R ![some 0, some 0, some 0, some 1] F.val *
                (pull R ![some 0, some 0, some 1, none] F.val *
                  pull R ![some 0, some 1, none, none] F.val)))))) := by
    rw [hE]
    simp only [mul_assoc]
    rw [c4.left_comm, hD]
    simp only [mul_assoc]
    rw [c5.left_comm, c6.left_comm, c7.left_comm, c8.eq, pull_mul_pull_inv_mul]
  rw [hL, hR]

/-- The twist, by an invertible element fixed by the exchange of the two strands, of an element
that satisfies the hexagon relation satisfies the hexagon relation. -/
theorem hexagon_twist {Φ : CompletedChordAlgebra R (Fin 3)}
    (hΦ : permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ =
      (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ *
        (rMatrix R (0 : Fin 3) 1).val)
    (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) :
    permute R (finRotate 3) (twist R F Φ) * double R 1 (rMatrix R (0 : Fin 2) 1).val *
        twist R F Φ =
      (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) (twist R F Φ) *
        (rMatrix R (0 : Fin 3) 1).val := by
  have hsym' := permute_inv_of_permute_eq R hsym
  -- The two permuted twists as products of five factors.
  have hA : permute R (finRotate 3) (twist R F Φ) =
      pull R ![some 0, none, some 1] F⁻¹.val * pull R ![some 1, some 0, some 1] F⁻¹.val *
        permute R (finRotate 3) Φ * pull R (fun a => some ((1 : Fin 2).predAbove a)) F.val *
        pull R (Fin.insertNth 0 none fun a => some a) F.val := by
    have h := pull_twist R (fun a => some ((finRotate 3).symm a)) F Φ
      (g₁ := fun c => (![some 0, none, some 1] c : Option (Fin 2)).bind
        fun a => some ((Equiv.swap (0 : Fin 2) 1).symm a))
      (g₂ := ![some 1, some 0, some 1])
      (g₄ := fun c => (some ((1 : Fin 2).predAbove c)).bind
        fun a => some ((Equiv.swap (0 : Fin 2) 1).symm a))
      (g₅ := Fin.insertNth 0 none fun a => some a)
      (by decide) (by decide) (by decide) (by decide)
    rw [pull_bind_of_permute_eq R hsym' ![some 0, none, some 1],
      pull_bind_of_permute_eq R hsym (fun c => some ((1 : Fin 2).predAbove c))] at h
    exact h
  have hB : permute R (Equiv.swap 0 1) (twist R F Φ) =
      pull R ![some 0, none, some 1] F⁻¹.val * pull R ![some 1, some 0, some 1] F⁻¹.val *
        permute R (Equiv.swap 0 1) Φ * pull R (fun a => some ((0 : Fin 2).predAbove a)) F.val *
        pull R (Fin.insertNth 2 none fun a => some a) F.val := by
    have h := pull_twist R (fun a => some ((Equiv.swap (0 : Fin 3) 1).symm a)) F Φ
      (g₁ := ![some 0, none, some 1])
      (g₂ := ![some 1, some 0, some 1])
      (g₄ := fun a => some ((0 : Fin 2).predAbove a))
      (g₅ := fun c => ((Fin.insertNth 2 none fun a => some a : Fin 3 → Option (Fin 2)) c).bind
        fun a => some ((Equiv.swap (0 : Fin 2) 1).symm a))
      (by decide) (by decide) (by decide) (by decide)
    rw [pull_bind_of_permute_eq R hsym (Fin.insertNth 2 none fun a => some a)] at h
    exact h
  have hT : twist R F Φ = pull R (Fin.insertNth 0 none fun a => some a) F⁻¹.val *
      pull R (fun a => some ((1 : Fin 2).predAbove a)) F⁻¹.val * Φ *
      pull R (fun a => some ((0 : Fin 2).predAbove a)) F.val *
      pull R (Fin.insertNth 2 none fun a => some a) F.val := rfl
  -- The elements `R₁₃` and `R₁₂` are `R` placed on two of the three strands.
  have hR13 : (rMatrix R (0 : Fin 3) 2).val =
      pull R ![some 0, none, some 1] (rMatrix R (0 : Fin 2) 1).val :=
    (pull_rMatrix_of_lifts R (by decide)).symm
  have hR12 : (rMatrix R (0 : Fin 3) 1).val =
      pull R (Fin.insertNth 2 none fun a => some a) (rMatrix R (0 : Fin 2) 1).val :=
    (pull_rMatrix_of_lifts R (by decide)).symm
  -- Sliding, and `R` is central on two strands.
  have k1 : Commute (pull R (Fin.insertNth 0 none fun a => some a) F.val)
      (double R 1 (rMatrix R (0 : Fin 2) 1).val) :=
    (commute_pull_pull_of_fibre R _ _ (1 : Fin 2) (by decide) _ _).symm
  have k2 : Commute (pull R (fun a => some ((1 : Fin 2).predAbove a)) F.val)
      (double R 1 (rMatrix R (0 : Fin 2) 1).val) :=
    ((commute_rMatrix R F.val).map (double R 1)).symm
  have m1 : Commute (rMatrix R (0 : Fin 3) 2).val (pull R ![some 0, none, some 1] F⁻¹.val) := by
    rw [hR13]
    exact (commute_rMatrix R F⁻¹.val).map (pull R ![some 0, none, some 1])
  have m2 : Commute (rMatrix R (0 : Fin 3) 2).val
      (pull R ![some 1, some 0, some 1] F⁻¹.val) := by
    rw [hR13]
    exact (commute_pull_pull_of_fibre R _ _ (1 : Fin 2) (by decide) _ _).symm
  have m3 : Commute (pull R (Fin.insertNth 2 none fun a => some a) F.val)
      (rMatrix R (0 : Fin 3) 1).val := by
    rw [hR12]
    exact ((commute_rMatrix R F.val).map (pull R (Fin.insertNth 2 none fun a => some a))).symm
  have m4 : Commute (pull R (fun a => some ((0 : Fin 2).predAbove a)) F.val)
      (rMatrix R (0 : Fin 3) 1).val := by
    rw [hR12]
    exact commute_pull_pull_of_fibre R _ _ (0 : Fin 2) (by decide) _ _
  have hΦ' : ∀ z, permute R (finRotate 3) Φ * (double R 1 (rMatrix R (0 : Fin 2) 1).val *
      (Φ * z)) = (rMatrix R (0 : Fin 3) 2).val * (permute R (Equiv.swap 0 1) Φ *
        ((rMatrix R (0 : Fin 3) 1).val * z)) := fun z => by
    rw [← mul_assoc, ← mul_assoc, hΦ, mul_assoc, mul_assoc]
  rw [hA, hB, hT]
  simp only [mul_assoc]
  rw [k1.left_comm, pull_mul_pull_inv_mul, k2.left_comm, pull_mul_pull_inv_mul, hΦ',
    m1.left_comm, m2.left_comm, m3.eq, m4.left_comm]

/-- The twist of an associator by an invertible symmetric element that becomes a scalar when
either strand is deleted is an associator. -/
theorem isAssociator_twist {Φ : CompletedChordAlgebra R (Fin 3)} (hΦ : IsAssociator R Φ)
    (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val)
    (h0 : ∃ c : R, delete R 0 F.val = algebraMap R (CompletedChordAlgebra R (Fin 1)) c)
    (h1 : ∃ c : R, delete R 1 F.val = algebraMap R (CompletedChordAlgebra R (Fin 1)) c) :
    IsAssociator R (twist R F Φ) where
  delete_zero := delete_zero_twist R hΦ.delete_zero F h0
  delete_one := delete_one_twist R hΦ.delete_one F hsym h0
  delete_two := delete_two_twist R hΦ.delete_two F h1
  mul_permute := twist_mul_permute_twist R hΦ.mul_permute F hsym
  permute_mul := permute_twist_mul_twist R hΦ.permute_mul F hsym
  pentagon := pentagon_twist R hΦ.pentagon F
  hexagon := hexagon_twist R hΦ.hexagon F hsym

end StrandChord

/-!
### The second hexagon relation

A permutation of the strands carries the element `R_ij` to `R_{σ i, σ j}`.  Inverting the hexagon
relation of an associator, replacing the inverse of the associator by its image under the
exchange of the first and the third strand, and exchanging the second and the third strand
gives the hexagon relation in which `R`, `R₁₃` and `R₁₂` are replaced by their inverses.
-/

namespace StrandChord

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A permutation of the strands carries half the chord between two strands to half the chord
between their images. -/
theorem permute_halfChord (σ : Equiv.Perm ι) {i j : ι} (h : i ≠ j) :
    permute R σ (halfChord R i j) = halfChord R (σ i) (σ j) := by
  apply GradedCompletion.ext
  intro d
  unfold permute
  rw [component_pull, component_halfChord, component_halfChord]
  split_ifs with hd
  · have h1 : ∀ k : ι, Finset.univ.filter (fun a => some (σ.symm a) = some k) = {σ k} := by
      intro k
      ext a
      rw [Finset.mem_filter, Finset.mem_singleton, Option.some_inj, Equiv.symm_apply_eq]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    rw [map_smul, ChordAlgebra.pull_of_chord R _ h, h1, h1, Finset.sum_singleton,
      Finset.sum_singleton]
  · rw [map_zero]

/-- A permutation of the strands carries the inverse of `R_ij` to the inverse of
`R_{σ i, σ j}`. -/
theorem permute_rMatrix_inv (σ : Equiv.Perm ι) {i j : ι} (h : i ≠ j) :
    permute R σ (rMatrix R i j)⁻¹.val = (rMatrix R (σ i) (σ j))⁻¹.val := by
  have h1 : permute R σ (rMatrix R i j)⁻¹.val =
      GradedCompletion.exp (permute R σ (-halfChord R i j)) :=
    GradedCompletion.map_exp (ChordAlgebra.pull R _) (ChordAlgebra.pull_mem_degreePart R _) _
  rw [h1, map_neg, permute_halfChord R σ h]
  rfl

end CompletedChordAlgebra

open CompletedChordAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- An associator satisfies the hexagon relation in which `R`, `R₁₃` and `R₁₂` are replaced by
their inverses. -/
theorem IsAssociator.hexagon_inv {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) :
    permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1)⁻¹.val * Φ =
      (rMatrix R (0 : Fin 3) 2)⁻¹.val * permute R (Equiv.swap 0 1) Φ *
        (rMatrix R (0 : Fin 3) 1)⁻¹.val := by
  -- the inverse of the hexagon relation
  have hA : permute R (finRotate 3) Φ * permute R (finRotate 3) (permute R (Equiv.swap 0 2) Φ)
      = 1 := by rw [← map_mul, h.mul_permute, map_one]
  have hB : double R 1 (rMatrix R (0 : Fin 2) 1).val * double R 1 (rMatrix R (0 : Fin 2) 1)⁻¹.val
      = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hD : permute R (Equiv.swap 0 1) (permute R (Equiv.swap 0 2) Φ) *
      permute R (Equiv.swap 0 1) Φ = 1 := by rw [← map_mul, h.permute_mul, map_one]
  have key : permute R (Equiv.swap 0 2) Φ * double R 1 (rMatrix R (0 : Fin 2) 1)⁻¹.val *
      permute R (finRotate 3) (permute R (Equiv.swap 0 2) Φ) =
      (rMatrix R (0 : Fin 3) 1)⁻¹.val * permute R (Equiv.swap 0 1) (permute R (Equiv.swap 0 2) Φ) *
        (rMatrix R (0 : Fin 3) 2)⁻¹.val := by
    have e1 : (permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ) *
        (permute R (Equiv.swap 0 2) Φ * double R 1 (rMatrix R (0 : Fin 2) 1)⁻¹.val *
          permute R (finRotate 3) (permute R (Equiv.swap 0 2) Φ)) = 1 := by
      calc _ = permute R (finRotate 3) Φ * (double R 1 (rMatrix R (0 : Fin 2) 1).val *
            ((Φ * permute R (Equiv.swap 0 2) Φ) * double R 1 (rMatrix R (0 : Fin 2) 1)⁻¹.val)) *
            permute R (finRotate 3) (permute R (Equiv.swap 0 2) Φ) := by simp only [mul_assoc]
        _ = 1 := by rw [h.mul_permute, one_mul, hB, mul_one, hA]
    have e2 : ((rMatrix R (0 : Fin 3) 1)⁻¹.val *
        permute R (Equiv.swap 0 1) (permute R (Equiv.swap 0 2) Φ) *
          (rMatrix R (0 : Fin 3) 2)⁻¹.val) *
        ((rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ *
          (rMatrix R (0 : Fin 3) 1).val) = 1 := by
      calc _ = (rMatrix R (0 : Fin 3) 1)⁻¹.val *
            (permute R (Equiv.swap 0 1) (permute R (Equiv.swap 0 2) Φ) *
              (((rMatrix R (0 : Fin 3) 2)⁻¹.val * (rMatrix R (0 : Fin 3) 2).val) *
                permute R (Equiv.swap 0 1) Φ)) * (rMatrix R (0 : Fin 3) 1).val := by
            simp only [mul_assoc]
        _ = 1 := by rw [Units.inv_mul, one_mul, hD, mul_one, Units.inv_mul]
    rw [← h.hexagon] at e2
    exact (left_inv_eq_right_inv e2 e1).symm
  -- exchange the second and the third strand
  have key' := congrArg (permute R (Equiv.swap (1 : Fin 3) 2)) key
  have p1 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 2 = finRotate 3 := by decide
  have p2 : Equiv.swap (1 : Fin 3) 2 * finRotate 3 * Equiv.swap 0 2 = 1 := by decide
  have p3 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * Equiv.swap 0 2 = Equiv.swap 0 1 := by
    decide
  have p4 : permute R (Equiv.swap (1 : Fin 3) 2) (double R 1 (rMatrix R (0 : Fin 2) 1)⁻¹.val) =
      double R 1 (rMatrix R (0 : Fin 2) 1)⁻¹.val := by
    have hf : (fun c : Fin 3 => (some ((Equiv.swap (1 : Fin 3) 2).symm c)).bind
        fun a => some ((1 : Fin 2).predAbove a)) = fun a => some ((1 : Fin 2).predAbove a) :=
      funext (by decide)
    unfold permute double
    rw [pull_pull, hf]
  have p5 : permute R (Equiv.swap (1 : Fin 3) 2) (rMatrix R (0 : Fin 3) 1)⁻¹.val =
      (rMatrix R (0 : Fin 3) 2)⁻¹.val := permute_rMatrix_inv R _ (by decide)
  have p6 : permute R (Equiv.swap (1 : Fin 3) 2) (rMatrix R (0 : Fin 3) 2)⁻¹.val =
      (rMatrix R (0 : Fin 3) 1)⁻¹.val := permute_rMatrix_inv R _ (by decide)
  rw [map_mul, map_mul, map_mul, map_mul, permute_permute, permute_permute, permute_permute,
    permute_permute, permute_permute, p1, p2, p3, p4, p5, p6, permute_one] at key'
  exact key'

end StrandChord
