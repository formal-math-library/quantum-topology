/-
The stabilisation identity on all numbers of strands, from three strands.
-/
import Canon.Lemmas.StrandChord.ClosureStabilise
import Canon.Lemmas.StrandChord.GlueCabling
import Canon.Lemmas.StrandChord.GlueChord
import Canon.Lemmas.StrandChord.BraidRepSymbol

/-!
# The stabilisation identity on all numbers of strands

The image of the last generator of the braid group on `n + 2` strands in the braid
representation of an associator is the image of the last generator on three strands, cabled
along the first strand (`StrandChord.BraidRep.pull_cab_letter`), and gluing the last strand
below the strand before it commutes with this cabling (`StrandChord.glue_glueLast_pull_cab`).
So an identity for the glued image of the generator on three strands, times a copy of an
element `ν` on one strand cabled along all strands, gives the same identity on any number of
strands (`StrandChord.BraidRep.glue_glueLast_braidRep_σ_mul`,
`StrandChord.BraidRep.glue_glueLast_braidRep_σ_inv_mul`): this is the form in which the
invariance under stabilisation of the corrected closure of the image of a braid is used.
-/

namespace StrandChord

open CompletedChordAlgebra Braid BraidGroup

variable {R : Type*} [CommRing R] [Algebra ℚ R]

namespace BraidRep

/-- The image of a generator in the braid representation is the factor of its letter. -/
theorem val_left_braidRep_σ {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ)
    (n : ℕ) (i : Fin (n - 1)) :
    ((braidRep h n (σ i)).left).val = letter R Φ n i true := by
  have e : (σ i : BraidGroup n) = mk n (FreeGroup.mk [(i, true)]) := rfl
  have e1 : mk n (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := map_one _
  rw [e, val_left_braidRep_mk_cons n h i true [], e1, map_one]
  simp

/-- The image of the inverse of a generator in the braid representation is the factor of its
letter. -/
theorem val_left_braidRep_σ_inv {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ)
    (n : ℕ) (i : Fin (n - 1)) :
    ((braidRep h n (σ i)⁻¹).left).val = letter R Φ n i false := by
  have e : (σ i : BraidGroup n)⁻¹ = mk n (FreeGroup.mk [(i, false)]) := by
    have e0 : (σ i : BraidGroup n) = mk n (FreeGroup.mk [(i, true)]) := rfl
    rw [e0, ← map_inv, FreeGroup.inv_mk]
    rfl
  have e1 : mk n (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := map_one _
  rw [e, val_left_braidRep_mk_cons n h i false [], e1, map_one]
  simp

/-- The factor of the letter of the last generator on `n + 2` strands is the factor of the
letter of the last generator on three strands, cabled along the first strand. -/
theorem pull_cab_letter (Φ : CompletedChordAlgebra R (Fin 3)) (n : ℕ) (i : Fin (n + 2 - 1))
    (hi : i.val = n) (b : Bool) :
    pull R (cab (n + 2) n) (letter R Φ 3 (1 : Fin 2) b) =
      letter R Φ (n + 2) i b := by
  have hcab : ∀ o : Option (Fin 3), o.bind (cab 3 1) = o := by decide
  have hc : ∀ c : Fin (n + 2), c.val < n ∨ c.val = n ∨ c.val = n + 1 := fun c => by omega
  -- the associators
  have h1 : ∀ x : CompletedChordAlgebra R (Fin 3),
      pull R (cab (n + 2) n) (pull R (cab 3 (1 : Fin 2).val) x) =
        pull R (cab (n + 2) i.val) x := by
    intro x
    rw [pull_pull, hi]
    exact congrArg (fun f => pull R f x) (funext fun c => hcab _)
  -- the element `R`
  have hU : pullU R (cab (n + 2) n)
      (rMatrix R (⟨(1 : Fin 2).val, by decide⟩ : Fin 3) ⟨(1 : Fin 2).val + 1, by decide⟩) =
      rMatrix R (⟨i.val, by omega⟩ : Fin (n + 2)) ⟨i.val + 1, by omega⟩ := by
    refine pullU_rMatrix_of_filter R (cab (n + 2) n) (by decide) ?_ ?_
    · ext c
      simp only [Finset.mem_singleton, Fin.ext_iff, cab]
      rcases hc c with h1 | h1 | h1
      · simp [h1, hi]; omega
      · simp [h1, hi]
      · simp [h1, hi]
    · ext c
      simp only [Finset.mem_singleton, Fin.ext_iff, cab]
      rcases hc c with h1 | h1 | h1
      · simp [h1, hi]; omega
      · simp [h1, hi]
      · simp [h1, hi]
  have h2 : pull R (cab (n + 2) n)
      (if b then (rMatrix R (⟨(1 : Fin 2).val, by decide⟩ : Fin 3)
          ⟨(1 : Fin 2).val + 1, by decide⟩).val
        else ((rMatrix R (⟨(1 : Fin 2).val, by decide⟩ : Fin 3)
          ⟨(1 : Fin 2).val + 1, by decide⟩)⁻¹ : (CompletedChordAlgebra R (Fin 3))ˣ).val) =
      (if b then (rMatrix R (⟨i.val, by omega⟩ : Fin (n + 2)) ⟨i.val + 1, by omega⟩).val
        else ((rMatrix R (⟨i.val, by omega⟩ : Fin (n + 2)) ⟨i.val + 1, by omega⟩)⁻¹ :
          (CompletedChordAlgebra R (Fin (n + 2)))ˣ).val) := by
    cases b with
    | true => exact congrArg Units.val hU
    | false =>
      have := congrArg (fun u : (CompletedChordAlgebra R (Fin (n + 2)))ˣ => u⁻¹.val) hU
      simp only [← map_inv] at this
      exact this
  -- the permuted associator
  have h3 : pull R (cab (n + 2) n)
      (permute R (adjSwap 3 (1 : Fin 2)) (pull R (cab 3 (1 : Fin 2).val) Φ)) =
      permute R (adjSwap (n + 2) i) (pull R (cab (n + 2) i.val) Φ) := by
    have hT : ∀ a : Fin 3, cab 3 (1 : Fin 2).val ((adjSwap 3 (1 : Fin 2)).symm a) =
        ![some 0, some 2, some 1] a := by decide
    have hT' : ∀ o : Option (Fin 3),
        (o.bind fun a => cab 3 (1 : Fin 2).val ((adjSwap 3 (1 : Fin 2)).symm a)) =
          o.map ![0, 2, 1] := by decide
    show pull R _ (pull R _ (pull R _ Φ)) = pull R _ (pull R _ Φ)
    rw [pull_pull, pull_pull, pull_pull]
    refine congrArg (fun f => pull R f Φ) (funext fun c => ?_)
    have hs := adjSwap_symm_apply (n + 2) i c
    have e2 : ((cab (n + 2) n c).bind fun a =>
        some ((adjSwap 3 (1 : Fin 2)).symm a)).bind (cab 3 (1 : Fin 2).val) =
        (cab (n + 2) n c).map ![0, 2, 1] := by
      rw [← hT', Option.bind_assoc]
      rfl
    rw [e2]
    show _ = cab (n + 2) i.val ((adjSwap (n + 2) i).symm c)
    unfold cab
    rw [hs, hi]
    rcases hc c with h1 | h1 | h1
    · have h2 : ¬ c.val = n := by omega
      have h3 : ¬ c.val = n + 1 := by omega
      simp [h1, h2, h3]
    · simp [h1]
    · simp [h1]
  unfold letter
  rw [map_mul, map_mul, h1, h2, h3]

end BraidRep

/-- The gluing of the last of `n + 2` strands below the strand before it, in terms of the
numbers of the strands. -/
theorem glueLast_last_apply (n : ℕ) (c : Fin (n + 2)) :
    glueLast (Fin.last n) c = (⟨min c.val n, by omega⟩, if c.val = n then 1 else 0) := by
  induction c using Fin.lastCases with
  | last =>
    rw [glueLast_last]
    simp [Fin.ext_iff]
  | cast i =>
    rw [glueLast_castSucc]
    have := i.isLt
    simp [Fin.ext_iff]
    omega

omit [Algebra ℚ R] in
/-- Merging the last strand below the strand before it, after a cabling of three strands along
the first one, is the merging on three strands followed by the cabling of the first of the two
strands. -/
theorem glue_glueLast_pull_cab (n : ℕ) (x : CompletedChordAlgebra R (Fin 3)) :
    glue R (glueLast (Fin.last n)) (fun _ => false) (pull R (BraidRep.cab (n + 2) n) x) =
      pull R (fun c : Fin (n + 1) => if c.val < n then some 0 else some 1)
        (glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false] x) := by
  have hc : ∀ c : Fin (n + 2), c.val < n ∨ c.val = n ∨ c.val = n + 1 := fun c => by omega
  refine (pull_glue R (p := ![((0 : Fin 2), 0), (1, 1), (1, 0)]) (r := ![false, false, false])
    (by decide) (glueLast_injective (Fin.last n)) ?_ ?_ x).symm
  · intro a s has
    unfold BraidRep.cab at has
    rw [glueLast_last_apply]
    rcases hc a with h1 | h1 | h1
    · rw [if_pos h1] at has
      obtain rfl := Option.some.inj has
      have h2 : ¬ a.val = n := by omega
      simp [h1, h2, Nat.min_eq_left h1.le]
    · rw [if_neg (by omega), if_pos h1] at has
      obtain rfl := Option.some.inj has
      simp [h1]
    · rw [if_neg (by omega), if_neg (by omega), if_pos h1] at has
      obtain rfl := Option.some.inj has
      simp [h1]
  · intro s k hk
    have hk' : k.val < n ∨ k.val = n := by omega
    fin_cases s
    · rcases hk' with h1 | h1
      · refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
        · simp [BraidRep.cab, h1]
        · rw [glueLast_last_apply]
          simp [Nat.min_eq_left h1.le]
      · simp [h1] at hk
    · rcases hk' with h1 | h1
      · simp [h1] at hk
      · refine ⟨⟨n, by omega⟩, ?_, ?_⟩
        · simp [BraidRep.cab]
        · rw [glueLast_last_apply]
          exact Fin.ext (by simp [h1])
    · rcases hk' with h1 | h1
      · simp [h1] at hk
      · refine ⟨⟨n + 1, by omega⟩, ?_, ?_⟩
        · simp [BraidRep.cab]
        · rw [glueLast_last_apply]
          exact Fin.ext (by simp [h1])

/-- The cabling of the first of two strands sends `R₁₁` to `R_{nn}`, the strands being numbered
from `0`. -/
theorem pullU_rMatrix_one_one (n : ℕ) :
    pullU R (fun c : Fin (n + 1) => if c.val < n then some (0 : Fin 2) else some 1)
        (rMatrix R (1 : Fin 2) 1) = rMatrix R (Fin.last n) (Fin.last n) := by
  refine pullU_rMatrix_self_of_filter R _ ?_
  ext a
  have := a.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    Fin.val_last]
  by_cases h : a.val < n
  · rw [if_pos h]
    exact ⟨fun e => absurd (Option.some.inj e) (by decide), fun e => by omega⟩
  · rw [if_neg h]
    exact ⟨fun _ => by omega, fun _ => rfl⟩

omit [Algebra ℚ R] in
/-- The cabling of the first of two strands sends the copy of an element on one strand cabled
along both strands to its copy cabled along all strands. -/
theorem pull_ite_lt_pull_const (n : ℕ) (ν : CompletedChordAlgebra R (Fin 1)) :
    pull R (fun c : Fin (n + 1) => if c.val < n then some (0 : Fin 2) else some 1)
        (pull R (fun _ => some 0) ν) = pull R (fun _ => some 0) ν := by
  rw [pull_pull]
  refine congrArg (fun f => pull R f ν) (funext fun c => ?_)
  split_ifs <;> rfl

namespace BraidRep

/-- The gluing of the last of `n + 2` strands below the strand before it, on the factor of the
last letter times a copy of an element on one strand cabled along all strands, is the same on
three strands followed by the cabling of the first of the two strands. -/
theorem glue_glueLast_letter_mul_pull (Φ : CompletedChordAlgebra R (Fin 3))
    (ν : CompletedChordAlgebra R (Fin 1)) (n : ℕ) (i : Fin (n + 2 - 1)) (hi : i.val = n)
    (b : Bool) :
    glue R (glueLast (Fin.last n)) (fun _ => false)
        (letter R Φ (n + 2) i b * pull R (fun _ => some 0) ν) =
      pull R (fun c : Fin (n + 1) => if c.val < n then some 0 else some 1)
        (glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
          (letter R Φ 3 (1 : Fin 2) b * pull R (fun _ => some 0) ν)) := by
  have hν : pull R (fun _ : Fin (n + 2) => some (0 : Fin 1)) ν =
      pull R (cab (n + 2) n) (pull R (fun _ : Fin 3 => some (0 : Fin 1)) ν) := by
    rw [pull_pull]
    refine congrArg (fun f => pull R f ν) (funext fun c => ?_)
    have := c.isLt
    unfold cab
    split_ifs <;> first | rfl | omega
  rw [hν, ← pull_cab_letter Φ n i hi b, ← map_mul, glue_glueLast_pull_cab]

variable {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **Stabilisation on any number of strands, from three strands.**  Let `ν` be an element on
one strand.  If merging the last of three strands below the middle one sends the image of the
generator of the last two strands times `ν` cabled along all strands to `R₁₁` times `ν` cabled
along both strands, then for every `n ≥ 1` gluing the last of `n + 1` strands below the strand
`i` before it sends the image of the last generator times `ν` cabled along all strands to
`R_{ii}` times `ν` cabled along all strands. -/
theorem glue_glueLast_braidRep_σ_mul (h : IsAssociator R Φ) {ν : CompletedChordAlgebra R (Fin 1)}
    (hK3 : glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
        ((braidRep h 3 (σ (1 : Fin 2))).left.val * pull R (fun _ => some 0) ν) =
      (rMatrix R (1 : Fin 2) 1).val * pull R (fun _ => some 0) ν)
    (n : ℕ) (i : Fin n) (hi : i.val + 1 = n) :
    glue R (glueLast i) (fun _ => false)
        ((braidRep h (n + 1) (σ (n := n + 1) i)).left.val * pull R (fun _ => some 0) ν) =
      (rMatrix R i i).val * pull R (fun _ => some 0) ν := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain rfl : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
  have e1 : (braidRep h (m + 1 + 1) (σ (n := m + 1 + 1) (Fin.last m))).left.val =
      letter R Φ (m + 2) (Fin.last m) true := val_left_braidRep_σ h (m + 2) (Fin.last m)
  have hR : pull R (fun c : Fin (m + 1) => if c.val < m then some (0 : Fin 2) else some 1)
      (rMatrix R (1 : Fin 2) 1).val = (rMatrix R (Fin.last m) (Fin.last m)).val :=
    congrArg Units.val (pullU_rMatrix_one_one m)
  rw [e1, glue_glueLast_letter_mul_pull Φ ν m (Fin.last m) (Fin.val_last m) true,
    ← val_left_braidRep_σ h 3 (1 : Fin 2), hK3, map_mul, pull_ite_lt_pull_const, hR]

/-- **Stabilisation on any number of strands, from three strands**, for the inverse of the
generator: if merging the last of three strands below the middle one sends the image of the
inverse of the generator of the last two strands times `ν` cabled along all strands to the
inverse of `R₁₁` times `ν` cabled along both strands, then for every `n ≥ 1` gluing the last of
`n + 1` strands below the strand `i` before it sends the image of the inverse of the last
generator times `ν` cabled along all strands to the inverse of `R_{ii}` times `ν` cabled along
all strands. -/
theorem glue_glueLast_braidRep_σ_inv_mul (h : IsAssociator R Φ)
    {ν : CompletedChordAlgebra R (Fin 1)}
    (hK3 : glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
        ((braidRep h 3 (σ (1 : Fin 2))⁻¹).left.val * pull R (fun _ => some 0) ν) =
      ((rMatrix R (1 : Fin 2) 1)⁻¹).val * pull R (fun _ => some 0) ν)
    (n : ℕ) (i : Fin n) (hi : i.val + 1 = n) :
    glue R (glueLast i) (fun _ => false)
        ((braidRep h (n + 1) (σ (n := n + 1) i)⁻¹).left.val * pull R (fun _ => some 0) ν) =
      ((rMatrix R i i)⁻¹).val * pull R (fun _ => some 0) ν := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain rfl : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
  have e1 : (braidRep h (m + 1 + 1) (σ (n := m + 1 + 1) (Fin.last m))⁻¹).left.val =
      letter R Φ (m + 2) (Fin.last m) false := val_left_braidRep_σ_inv h (m + 2) (Fin.last m)
  have hR : pull R (fun c : Fin (m + 1) => if c.val < m then some (0 : Fin 2) else some 1)
      ((rMatrix R (1 : Fin 2) 1)⁻¹).val = ((rMatrix R (Fin.last m) (Fin.last m))⁻¹).val := by
    rw [← pullU_rMatrix_one_one, ← map_inv]
    rfl
  rw [e1, glue_glueLast_letter_mul_pull Φ ν m (Fin.last m) (Fin.val_last m) false,
    ← val_left_braidRep_σ_inv h 3 (1 : Fin 2), hK3, map_mul, pull_ite_lt_pull_const, hR]

end BraidRep

end StrandChord
