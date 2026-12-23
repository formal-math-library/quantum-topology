import Canon.LinearAlgebra.RootSystem.ExtremalSequence
import Canon.Lemmas.RootSystem.IntegralExamples
import Mathlib.Tactic

/-!
# Tests for the sequence of divided powers of a word of simple reflections

* The sequence of a word lists the word, and its powers are the pairings of the successively
  reflected weight with the simple coroots: `extremalSequence_map_fst`, `extremalSequence_append`,
  `extremalSequence_singleton`.
* The weight `s_{i_k} ⋯ s_{i_1} λ` is `λ` minus the simple roots of the word taken with their
  powers: `foldl_reflection_eq_sub_sum`.
* The source's example for `sl₃`: the word `(1, 2, 1)` at a weight with `λ¹ = a`, `λ² = b` has the
  powers `a, a + b, b`, proved for every pair of simple roots with Cartan integers `-1`
  (`extremalSequence_of_pairing_eq_neg_one`) and in the root datum of `GL₃`
  (`gl3_extremalSequence`).
* Powers may be negative: `extremalSequence_self_self`, `gl3_extremalSequence_self_self`.
-/

namespace RootPairing.ExtremalSequenceSanity

open RootPairing RootPairingExamples

section General

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y} (b : P.Base)

/-- The entries of the sequence of a word are the simple roots of the word, in order. -/
theorem extremalSequence_map_fst (w : List b.support) (μ : X) :
    (b.extremalSequence w μ).map Prod.fst = w := by
  induction w generalizing μ with
  | nil => rfl
  | cons i w ih => simp [Base.extremalSequence, ih]

/-- The sequence of a one-letter word: the simple root with the pairing of the weight and the
simple coroot. -/
theorem extremalSequence_singleton (i : b.support) (μ : X) :
    b.extremalSequence [i] μ = [(i, P.toLinearMap μ (P.coroot i))] :=
  rfl

/-- The entries after an initial part `w₁` of the word are those of the rest of the word at the
weight `s_{i_j} ⋯ s_{i_1} μ`, the reflections of `w₁` applied one after another, the first one
first. -/
theorem extremalSequence_append (w₁ w₂ : List b.support) (μ : X) :
    b.extremalSequence (w₁ ++ w₂) μ = b.extremalSequence w₁ μ ++
      b.extremalSequence w₂ (w₁.foldl (fun ν (i : b.support) => P.reflection i ν) μ) := by
  induction w₁ generalizing μ with
  | nil => rfl
  | cons i w ih => simp [Base.extremalSequence, ih]

/-- The weight `s_{i_k} ⋯ s_{i_1} μ` is `μ` minus the sum of the simple roots of the word, each
multiplied by its power. -/
theorem foldl_reflection_eq_sub_sum (w : List b.support) (μ : X) :
    w.foldl (fun ν (i : b.support) => P.reflection i ν) μ =
      μ - ((b.extremalSequence w μ).map fun p => p.2 • P.root p.1).sum := by
  induction w generalizing μ with
  | nil => simp [Base.extremalSequence]
  | cons i w ih =>
    simp only [List.foldl_cons, Base.extremalSequence, List.map_cons, List.sum_cons, ih]
    rw [RootPairing.reflection_apply]
    simp only [RootPairing.coroot', LinearMap.flip_apply]
    abel

/-- Repeating a simple reflection: the second power is the negative of the first. -/
theorem extremalSequence_self_self (i : b.support) (μ : X) :
    b.extremalSequence [i, i] μ =
      [(i, P.toLinearMap μ (P.coroot i)), (i, -P.toLinearMap μ (P.coroot i))] := by
  simp only [Base.extremalSequence, RootPairing.reflection_apply, RootPairing.coroot',
    LinearMap.flip_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, P.root_coroot_two i]
  congr 3
  ring

/-- The source's example for `sl₃`: for simple roots `i`, `j` with Cartan integers `-1` and a
weight with pairings `a`, `b`, the word `(i, j, i)` has the powers `a`, `a + b`, `b`. -/
theorem extremalSequence_of_pairing_eq_neg_one (i j : b.support) (hij : P.pairing i j = -1)
    (hji : P.pairing j i = -1) (μ : X) :
    b.extremalSequence [i, j, i] μ =
      [(i, P.toLinearMap μ (P.coroot i)),
        (j, P.toLinearMap μ (P.coroot i) + P.toLinearMap μ (P.coroot j)),
        (i, P.toLinearMap μ (P.coroot j))] := by
  have hii : P.toLinearMap (P.root i) (P.coroot i) = 2 := P.root_coroot_two i
  rw [← RootPairing.root_coroot_eq_pairing] at hij hji
  simp only [Base.extremalSequence, RootPairing.reflection_apply, RootPairing.coroot',
    LinearMap.flip_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hii, hij, hji]
  refine congrArg₂ List.cons rfl (congrArg₂ List.cons (Prod.ext rfl ?_)
    (congrArg₂ List.cons (Prod.ext rfl ?_) rfl))
  · change _ - _ * (-1 : ℤ) = _
    ring
  · change _ - _ * (-1 : ℤ) - _ * (2 - -1 * -1 : ℤ) = _
    ring

end General

section GL3

/-- The root datum of `GL₃`, with simple roots `e₁ - e₂` and `e₂ - e₃`: at the weight `(x, y, z)`
the pairings with the simple coroots are `a = x - y` and `b = y - z`, and the word `(1, 2, 1)`
has the powers `a`, `a + b`, `b`. -/
theorem gl3_extremalSequence (i j : gl3Base.support) (hi : (i : Fin 6) = 0)
    (hj : (j : Fin 6) = 1) (x y z : ℤ) :
    gl3Base.extremalSequence [i, j, i] (x, y, z) = [(i, x - y), (j, x - z), (i, y - z)] := by
  obtain ⟨i, hi'⟩ := i
  obtain ⟨j, hj'⟩ := j
  subst hi hj
  simp [Base.extremalSequence, RootPairing.reflection_apply, RootPairing.coroot', gl3, gl3Root]
  exact ⟨by ring, by ring, by ring⟩

/-- In the root datum of `GL₃` the word `(1, 1)` at the weight `(x, y, z)` has the powers `x - y`
and `y - x`: one of them is negative unless both vanish. -/
theorem gl3_extremalSequence_self_self (i : gl3Base.support) (hi : (i : Fin 6) = 0) (x y z : ℤ) :
    gl3Base.extremalSequence [i, i] (x, y, z) = [(i, x - y), (i, y - x)] := by
  obtain ⟨i, hi'⟩ := i
  subst hi
  simp [Base.extremalSequence, RootPairing.reflection_apply, RootPairing.coroot', gl3, gl3Root]
  exact ⟨by ring, by ring⟩

end GL3

end RootPairing.ExtremalSequenceSanity
