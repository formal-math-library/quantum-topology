/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingFlip
import Canon.Lemmas.OblomkovRozansky.PathReversal
import Canon.Lemmas.OblomkovRozansky.PathComplexPoints
import Canon.Lemmas.OblomkovRozansky.Potential

/-!
# The images of paths of crossings in `𝒳_2`

The locus of one crossing is the image of the paths of length one. Over the image of the paths
along a word, the fibre product with one more crossing maps onto the image of the longer word.
The images carry `X` to upper triangular matrices in both frames, so the potential vanishes on
them. Crossings of disjoint pairs of strands give one image, and the two sides of the cubic
relation give images with the same vanishing invariant functions.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.crossingLocus_eq_pathLocus`.
* `OblomkovRozansky.proj13_mem_pathLocus`, `OblomkovRozansky.exists_mem_equationLocus`.
* `OblomkovRozansky.forall_pathLocus_cubic_iff`.
* `OblomkovRozansky.potential_eq_zero_of_mem_pathLocus`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

section Paths

variable {A : Type*} [CommRing A] {n : ℕ} {w : List ℕ} {j : ℕ}
  {X c c' g g' : Matrix (Fin n) (Fin n) A}

/-- The end of a path is upper triangular. -/
theorem IsPath.conj_isUpperTriangular (h : IsPath w X c c') :
    (c' * X * c).IsUpperTriangular := by
  induction h with
  | nil hX => rwa [Matrix.one_mul, Matrix.mul_one]
  | @cons i w X g g' c c' _ _ ih => simpa [Matrix.mul_assoc] using ih

/-- The last crossing of a path. -/
theorem IsPath.exists_of_append (h : IsPath (w ++ [j]) X c c') :
    ∃ d d' g g', IsPath w X d d' ∧ IsCrossing j (d' * X * d) g g' ∧ c = d * g ∧ c' = g' * d' := by
  induction w generalizing X c c' with
  | nil =>
    obtain ⟨g, g', d, d', hg, hd, rfl, rfl⟩ := IsPath.cons_iff.1 h
    obtain ⟨-, rfl, rfl⟩ := IsPath.nil_iff.1 hd
    exact ⟨1, 1, g, g', .nil hg.upper, by simpa using hg, by simp, by simp⟩
  | cons i w ih =>
    obtain ⟨g₀, g₀', d, d', h₀, hd, rfl, rfl⟩ := IsPath.cons_iff.1 h
    obtain ⟨e, e', g, g', he, hg, rfl, rfl⟩ := ih hd
    exact ⟨g₀ * e, e' * g₀', g, g', .cons h₀ he, by simpa [Matrix.mul_assoc] using hg,
      (Matrix.mul_assoc _ _ _).symm, Matrix.mul_assoc _ _ _⟩

end Paths

variable {n : ℕ} {i : ℕ} {w : List ℕ} {j : Fin (n - 1)}

/-- The locus of a crossing is the image of the paths of one crossing. -/
theorem crossingLocus_eq_pathLocus (i : Fin (n - 1)) : crossingLocus i = pathLocus i.val [] := by
  refine SetLike.ext fun z => ?_
  rw [mem_pathLocus, mem_crossingLocus_iff_isCrossing, IsPath.cons_iff]
  refine ⟨fun h => ⟨_, _, 1, 1, h, .nil h.conj_isUpperTriangular, by simp, by simp⟩, ?_⟩
  rintro ⟨g, g', d, d', hg, hd, e, e'⟩
  obtain ⟨-, rfl, rfl⟩ := IsPath.nil_iff.1 hd
  rw [Matrix.mul_one] at e
  rw [Matrix.one_mul] at e'
  rwa [e, e']

theorem framedX_upper_of_mem_pathLocus {z : (configurationSpace n 2).Point}
    (hz : z ∈ pathLocus i w) (k l : Fin n) (hlk : l < k) : framedX z k l = 0 :=
  IsPath.upper hz hlk

theorem conj_framedX_eq (z : (configurationSpace n 2).Point) :
    transitionInv z * framedX z * transition z = ((z.g 1)⁻¹).val * z.X * (z.g 1).val := by
  simp [framedX, transition, transitionInv, Matrix.mul_assoc]

theorem conj_upper_of_mem_pathLocus {z : (configurationSpace n 2).Point}
    (hz : z ∈ pathLocus i w) (k l : Fin n) (hlk : l < k) :
    (((z.g 1)⁻¹).val * z.X * (z.g 1).val) k l = 0 := by
  rw [← conj_framedX_eq]
  exact IsPath.conj_isUpperTriangular hz hlk

/-- The potential vanishes on the images of paths. -/
theorem potential_eq_zero_of_mem_pathLocus {z : (configurationSpace n 2).Point}
    (hz : z ∈ pathLocus i w) : potential n z = 0 := by
  rw [potential_eq_trace, framedDifference, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  have h₀ : (framedX z * z.Y 0).trace = 0 := by
    have := trace_eq_zero_of_upper (X := framedX z) (a := 1) (a' := 1) (z.Y_strict 0)
      fun k l hlk => by simpa using IsPath.upper hz hlk
    simpa using this
  rw [h₀, trace_eq_zero_of_upper (z.Y_strict 1)
    fun k l hlk => IsPath.conj_isUpperTriangular hz hlk, sub_zero]

/-! ### One more crossing -/

/-- The middle frame and the two transitions of a point of `𝒳_3` multiply to the outer ones. -/
theorem transition_proj13 (z : (configurationSpace n 3).Point) :
    transition ((proj13 n).toMorphism.toFun z) =
        transition ((proj12 n).toFun z) * transition ((proj23 n).toFun z) ∧
      transitionInv ((proj13 n).toMorphism.toFun z) =
        transitionInv ((proj23 n).toFun z) * transitionInv ((proj12 n).toFun z) ∧
      framedX ((proj13 n).toMorphism.toFun z) = framedX ((proj12 n).toFun z) ∧
      framedX ((proj23 n).toFun z) = transitionInv ((proj12 n).toFun z) *
        framedX ((proj12 n).toFun z) * transition ((proj12 n).toFun z) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · show ((z.g 0)⁻¹ * z.g 2).val = ((z.g 0)⁻¹ * z.g 1).val * ((z.g 1)⁻¹ * z.g 2).val
    rw [← Units.val_mul]
    simp [mul_assoc]
  · show (((z.g 0)⁻¹ * z.g 2)⁻¹).val =
      (((z.g 1)⁻¹ * z.g 2)⁻¹).val * (((z.g 0)⁻¹ * z.g 1)⁻¹).val
    rw [← Units.val_mul]
    simp [mul_assoc]
  · rw [conj_framedX_eq ((proj12 n).toFun z)]
    rfl

/-- The fibre product with one more crossing maps into the image of the longer word. -/
theorem proj13_mem_pathLocus {z : (configurationSpace n 3).Point}
    (hz : z ∈ equationLocus (pathLocus i w) j) :
    (proj13 n).toMorphism.toFun z ∈ pathLocus i (w ++ [j.val]) := by
  obtain ⟨⟨h₁, -⟩, h₂⟩ := hz
  have hc : IsCrossing j.val (framedX ((proj23 n).toFun z)) (transition ((proj23 n).toFun z))
      (transitionInv ((proj23 n).toFun z)) := mem_crossingLocus_iff_isCrossing.1 h₂
  obtain ⟨e, e', eX, e₂⟩ := transition_proj13 z
  rw [e₂] at hc
  rw [mem_pathLocus, e, e', eX, ← List.cons_append]
  exact IsPath.concat h₁ hc

/-- The fibre product with one more crossing maps onto the image of the longer word. -/
theorem exists_mem_equationLocus {p : (configurationSpace n 2).Point}
    (hp : p ∈ pathLocus i (w ++ [j.val])) :
    ∃ z ∈ equationLocus (pathLocus i w) j, (proj13 n).toMorphism.toFun z = p := by
  rw [mem_pathLocus, ← List.cons_append] at hp
  obtain ⟨d, d', g, g', hd, hg, e, e'⟩ := IsPath.exists_of_append hp
  let D : GL (Fin n) ℂ := ⟨d, d', hd.mul_eq_one.1, hd.mul_eq_one.2⟩
  let z : (configurationSpace n 3).Point :=
    (⟨p.X, ![p.g 0, p.g 0 * D, p.g 1], ![p.Y 0, 0, p.Y 1], fun m k l h => by
      fin_cases m
      · exact p.Y_strict 0 k l h
      · rfl
      · exact p.Y_strict 1 k l h⟩ : ConfigPoint n 3)
  have h13 : (proj13 n).toMorphism.toFun z = p :=
    ConfigPoint.ext rfl (funext fun m => by fin_cases m <;> rfl)
      (funext fun m => by fin_cases m <;> rfl)
  have t12 : transition ((proj12 n).toFun z) = d := by
    show ((p.g 0)⁻¹ * (p.g 0 * D)).val = d
    rw [inv_mul_cancel_left]
  have i12 : transitionInv ((proj12 n).toFun z) = d' := by
    show (((p.g 0)⁻¹ * (p.g 0 * D))⁻¹).val = d'
    rw [inv_mul_cancel_left]
    rfl
  obtain ⟨e₁, e₁', eX, e₂⟩ := transition_proj13 z
  rw [h13, t12, e] at e₁
  rw [h13, i12, e'] at e₁'
  have t23 : transition ((proj23 n).toFun z) = g := by
    have := congrArg (d' * ·) e₁
    simpa [← Matrix.mul_assoc, hd.mul_eq_one.2] using this.symm
  have i23 : transitionInv ((proj23 n).toFun z) = g' := by
    have := congrArg (· * d) e₁'
    simpa [Matrix.mul_assoc, hd.mul_eq_one.2] using this.symm
  rw [t12, i12, ← eX, h13] at e₂
  have hcross : (proj23 n).toFun z ∈ crossingLocus j := by
    rw [mem_crossingLocus_iff_isCrossing, t23, i23, e₂]
    exact hg
  refine ⟨z, ⟨⟨?_, crossingLocus_le_parabolicLocus hcross, rfl⟩, hcross⟩, h13⟩
  show IsPath _ (framedX ((proj12 n).toFun z)) (transition ((proj12 n).toFun z))
    (transitionInv ((proj12 n).toFun z))
  rw [t12, i12, ← eX, h13]
  exact hd

/-! ### The relations -/

/-- Crossings of disjoint pairs of strands have one image in both orders. -/
theorem pathLocus_far_comm {j : ℕ} (hij : i + 2 ≤ j ∨ j + 2 ≤ i) :
    pathLocus (n := n) i [j] = pathLocus j [i] :=
  SetLike.ext fun _ => ⟨fun h => IsPath.far_comm h hij, fun h => IsPath.far_comm h hij.symm⟩

open MvPolynomial in
/-- An invariant function vanishing on the image of one side of the cubic relation vanishes on
that of the other side. -/
theorem forall_pathLocus_cubic {a b : ℕ} {v v' : List ℕ} {m : ℕ} (h : m + 3 ≤ n)
    (hw : a :: v = [m, m + 1, m] ∧ b :: v' = [m + 1, m, m + 1] ∨
      a :: v = [m + 1, m, m + 1] ∧ b :: v' = [m, m + 1, m])
    {f : (configurationSpace n 2).Point → ℂ} (hf : f ∈ (configurationSpace n 2).leftInvariants)
    (hv : ∀ z ∈ pathLocus a v, f z = 0) : ∀ z ∈ pathLocus b v', f z = 0 := by
  intro z hz
  obtain ⟨hreg, hinv⟩ := BorelSpace.mem_leftInvariants.1 hf
  obtain ⟨k, q, hq⟩ := exists_mul_det_pow hreg
  have hev : ∀ z' : (configurationSpace n 2).Point,
      f z' * (transition z').det ^ k = eval (fun v => invariantValue v z') q := fun z' => by
    rw [← hq z']
    congr 1
    exact (hinv _ z').symm
  let sub : InvariantVar n → MvPolynomial (MatrixEntries n) ℂ :=
    Sum.elim (fun p => .X (.inl p)) (Sum.elim (fun p => .X (.inr (.inl p)))
      fun r => .C (z.Y r.copy r.row r.col))
  have hsub : ∀ z' : (configurationSpace n 2).Point, z'.Y = z.Y →
      MvPolynomial.aeval (entriesAt (framedX z') (transition z') (transitionInv z'))
          (MvPolynomial.bind₁ sub q) = eval (fun v => invariantValue v z') q := fun z' hY => by
    rw [MvPolynomial.aeval_bind₁]
    refine congrArg (fun φ : InvariantVar n → ℂ => MvPolynomial.aeval φ q) (funext fun u => ?_)
    rcases u with p | p | r
    · simp [sub, invariantValue, entriesAt]
    · simp [sub, invariantValue, entriesAt]
    · simp [sub, invariantValue, hY]
  have key := aeval_eq_zero_cubic_complex h hw (MvPolynomial.bind₁ sub q)
    (fun Y d d' hp => by
      let D : GL (Fin n) ℂ := ⟨d, d', hp.mul_eq_one.1, hp.mul_eq_one.2⟩
      let z' : (configurationSpace n 2).Point :=
        (⟨Y, ![1, D], z.Y, z.Y_strict⟩ : ConfigPoint n 2)
      have eX : framedX z' = Y := by simp [framedX, z']
      have et : transition z' = d := by simp [transition, z', D]
      have ei : transitionInv z' = d' := by simp [transitionInv, z', D]
      have hz' : z' ∈ pathLocus a v := by rw [mem_pathLocus, eX, et, ei]; exact hp
      rw [← eX, ← et, ← ei, hsub z' rfl, ← hev z', hv z' hz', zero_mul]) hz
  rw [hsub z rfl, ← hev z] at key
  exact (mul_eq_zero.1 key).resolve_right (pow_ne_zero _
    ((Matrix.isUnit_iff_isUnit_det _).1 ((z.g 0)⁻¹ * z.g 1).isUnit).ne_zero)

/-- The two sides of the cubic relation have images with the same vanishing invariant functions. -/
theorem forall_pathLocus_cubic_iff {m : ℕ} (h : m + 3 ≤ n)
    {f : (configurationSpace n 2).Point → ℂ} (hf : f ∈ (configurationSpace n 2).leftInvariants) :
    (∀ z ∈ pathLocus m [m + 1, m], f z = 0) ↔ ∀ z ∈ pathLocus (m + 1) [m, m + 1], f z = 0 :=
  ⟨forall_pathLocus_cubic h (.inl ⟨rfl, rfl⟩) hf, forall_pathLocus_cubic h (.inr ⟨rfl, rfl⟩) hf⟩

end OblomkovRozansky
