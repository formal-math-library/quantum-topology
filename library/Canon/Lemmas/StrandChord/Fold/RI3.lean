/-
The cap fold and the cup fold of an associator around the image of a generator.
-/
import Canon.Lemmas.StrandChord.Fold.RI
import Canon.Lemmas.StrandChord.GlueSlide
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.Lemmas.StrandChord.GluePull

/-!
# The folds of an associator around the image of a generator

Let `Φ` be an element of the completed algebra of chord diagrams on three strands, `ω` and `ω'`
its folds `StrandChord.capFold` and `StrandChord.cupFold`.  On three strands `A, x, s` take
the product of `ω` cabled along its first strand, on `(Ax), s`, of an element `g` and of `ω'`
cabled along its first strand, on `(As), x`, and merge the strand `s` below the strand `x`.

* `StrandChord.glue_capFold_mul_cupFold`: the result is the gluing of
  `Φ^{(Ax),s,z} * g^{A,x,s} * Φ^{z,x,(As)}` on the four strands `A, x, s, z` that makes of `s`,
  of `z` turned upside down and of `x`, in this order from the bottom, one strand.
* `StrandChord.glue_capFold_gen_cupFold`, `StrandChord.glue_capFold_gen_inv_cupFold`: for an
  associator `Φ` and `g` the image of the generator of the braid group on the last two strands,
  or of its inverse, this is the twisted zigzag: the result is `R₁₁`, or its inverse, times the
  zigzag of `Φ` on the second strand.
-/

namespace StrandChord

open CompletedChordAlgebra Braid BraidGroup

variable {R : Type*} [CommRing R]

/-- The merging of the last of three strands below the middle one, on a product of the cap fold
of `Φ` cabled along its first strand, any element `g` and the cup fold of `Φ` cabled along its
first strand, is the gluing of `Φ^{(Ax),s,z} * g^{A,x,s} * Φ^{z,x,(As)}` on the four strands
`A, x, s, z` that makes of `s`, of `z` turned upside down and of `x`, in this order from the
bottom, one strand. -/
theorem glue_capFold_mul_cupFold (Φ g : CompletedChordAlgebra R (Fin 3)) :
    glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
        (pull R ![some 0, some 0, some 1] (capFold R Φ) * g *
          pull R ![some 0, some 1, some 0] (cupFold R Φ)) =
      glue R ![((0 : Fin 2), 0), (1, 2), (1, 0), (1, 1)] ![false, false, false, true]
        (pull R ![some 0, some 0, some 1, some 2] Φ * pull R ![some 0, some 1, some 2, none] g *
          pull R ![some 2, some 1, some 2, some 0] Φ) := by
  -- five strands `A, x, s, z₁, z₂`
  set n : Fin 5 → Fin 3 × ℕ := ![(0, 0), (1, 1), (2, 0), (2, 1), (1, 0)] with hn
  set rn : Fin 5 → Bool := ![false, false, false, true, true] with hrn
  set X : CompletedChordAlgebra R (Fin 5) := pull R ![some 0, some 0, some 1, some 2, none] Φ
    with hX
  set G : CompletedChordAlgebra R (Fin 5) := pull R ![some 0, some 1, some 2, none, none] g
    with hG
  set Y : CompletedChordAlgebra R (Fin 5) := pull R ![some 2, some 1, some 2, none, some 0] Φ
    with hY
  have hninj : Function.Injective n := by decide
  have sX : SupportedOn R {a | ![some (0 : Fin 3), some 0, some 1, some 2, none] a ≠ none} X :=
    supportedOn_pull _ _
  have sG : SupportedOn R {a | ![some (0 : Fin 3), some 1, some 2, none, none] a ≠ none} G :=
    supportedOn_pull _ _
  have sY : SupportedOn R {a | ![some (2 : Fin 3), some 1, some 2, none, some 0] a ≠ none} Y :=
    supportedOn_pull _ _
  -- the product of the three factors is glued factor by factor
  have mul3 : ∀ {κ : Type} [DecidableEq κ] (p : Fin 5 → κ × ℕ) (r : Fin 5 → Bool),
      Function.Injective p →
      (∀ a ∈ ({a | ![some (0 : Fin 3), some 0, some 1, some 2, none] a ≠ none} : Set (Fin 5)),
        ∀ b ∈ ({a | ![some (0 : Fin 3), some 1, some 2, none, some 0] a ≠ none} : Set (Fin 5)),
          (p a).1 = (p b).1 → (p b).2 < (p a).2 ∨ (a = b ∧ r a = false)) →
      glue R p r (X * G * Y) = glue R p r X * glue R p r G * glue R p r Y := by
    intro κ _ p r hp h
    have sG' : SupportedOn R
        ({a | ![some (0 : Fin 3), some 0, some 1, some 2, none] a ≠ none} : Set (Fin 5)) G :=
      sG.mono (fun a => by revert a; decide)
    have sG'' : SupportedOn R
        ({a | ![some (0 : Fin 3), some 1, some 2, none, some 0] a ≠ none} : Set (Fin 5)) G :=
      sG.mono (fun a => by revert a; decide)
    have sY' : SupportedOn R
        ({a | ![some (0 : Fin 3), some 1, some 2, none, some 0] a ≠ none} : Set (Fin 5)) Y :=
      sY.mono (fun a => by revert a; decide)
    rw [glue_mul_of_supportedOn hp h (sX.mul sG') sY', glue_mul_of_supportedOn hp h sX sG'']
  -- the three factors under the gluing `n`
  have eX : glue R n rn X = pull R ![some 0, some 0, some 1] (capFold R Φ) := by
    have h1 : glue R n rn X =
        glue R ![((0 : Fin 3), 0), (1, 0), (2, 0), (2, 1), (1, 1)] rn X :=
      glue_congr_of_supportedOn (by decide) hninj (by decide) (by decide) (fun _ _ => rfl) sX
    rw [h1]
    unfold capFold
    exact (pull_glue R (p := ![((0 : Fin 2), 0), (1, 0), (1, 1)]) (r := ![false, false, true])
      (p' := ![((0 : Fin 3), 0), (1, 0), (2, 0), (2, 1), (1, 1)]) (r' := rn)
      (f := ![some 0, some 0, some 1, some 2, none]) (g := ![some 0, some 0, some 1])
      (by decide) (by decide) (by decide) (by decide) Φ).symm
  have eG : glue R n rn G = g := by
    rw [hG, glue_pull_of_injective (e := ![(0 : Fin 5), 1, 2]) (by decide) hninj rn g]
    have e1 : (fun s : Fin 3 => n (![(0 : Fin 5), 1, 2] s)) = fun s => (s, ![0, 1, 0] s) := by
      funext s
      fin_cases s <;> rfl
    have e2 : (fun s : Fin 3 => rn (![(0 : Fin 5), 1, 2] s)) = fun _ => false := by
      funext s
      fin_cases s <;> rfl
    rw [e1, e2, glue_self]
  have eY : glue R n rn Y = pull R ![some 0, some 1, some 0] (cupFold R Φ) := by
    have h1 : Y = pull R ![some 0, some 1, some 0, none, some 2]
        (permute R (Equiv.swap 0 2) Φ) := by
      rw [hY]
      show _ = pull R _ (pull R _ Φ)
      rw [pull_pull]
      exact congrArg (fun f => pull R f Φ) (by decide)
    rw [h1]
    unfold cupFold
    exact (pull_glue R (p := ![((0 : Fin 2), 0), (1, 1), (1, 0)]) (r := ![false, false, true])
      (p' := n) (r' := rn)
      (f := ![some 0, some 1, some 0, none, some 2]) (g := ![some 0, some 1, some 0])
      (by decide) hninj (by decide) (by decide) _).symm
  -- the merge of `z₁` on top of `z₂`
  set m : Fin 5 → Fin 4 × ℕ := ![(0, 0), (1, 0), (2, 0), (3, 1), (3, 0)] with hm
  have hminj : Function.Injective m := by decide
  have fX : glue R m (fun _ => false) X = pull R ![some 0, some 0, some 1, some 2] Φ := by
    have h1 : X = pull R ![some 0, some 1, some 2, some 3, none]
        (pull R ![some 0, some 0, some 1, some 2] Φ) := by
      rw [hX, pull_pull]
      exact congrArg (fun f => pull R f Φ) (by decide)
    rw [h1, glue_pull_of_injective (e := ![(0 : Fin 5), 1, 2, 3]) (by decide) hminj]
    have e1 : (fun s : Fin 4 => m (![(0 : Fin 5), 1, 2, 3] s)) =
        fun s => (s, ![0, 0, 0, 1] s) := by
      funext s
      fin_cases s <;> rfl
    rw [e1, glue_self]
  have fG : glue R m (fun _ => false) G = pull R ![some 0, some 1, some 2, none] g := by
    have h1 : G = pull R ![some 0, some 1, some 2, some 3, none]
        (pull R ![some 0, some 1, some 2, none] g) := by
      rw [hG, pull_pull]
      exact congrArg (fun f => pull R f g) (by decide)
    rw [h1, glue_pull_of_injective (e := ![(0 : Fin 5), 1, 2, 3]) (by decide) hminj]
    have e1 : (fun s : Fin 4 => m (![(0 : Fin 5), 1, 2, 3] s)) =
        fun s => (s, ![0, 0, 0, 1] s) := by
      funext s
      fin_cases s <;> rfl
    rw [e1, glue_self]
  have fY : glue R m (fun _ => false) Y = pull R ![some 2, some 1, some 2, some 0] Φ := by
    have h1 : Y = pull R ![some 0, some 1, some 2, none, some 3]
        (pull R ![some 2, some 1, some 2, some 0] Φ) := by
      rw [hY, pull_pull]
      exact congrArg (fun f => pull R f Φ) (by decide)
    rw [h1, glue_pull_of_injective (e := ![(0 : Fin 5), 1, 2, 4]) (by decide) hminj]
    have e1 : (fun s : Fin 4 => m (![(0 : Fin 5), 1, 2, 4] s)) =
        fun s => (s, ![0, 0, 0, 0] s) := by
      funext s
      fin_cases s <;> rfl
    rw [e1, glue_self]
  -- both sides are one gluing of the product on five strands
  have hL := glue_glue R hninj (p' := ![((0 : Fin 2), 0), (1, 1), (1, 0)]) (by decide) rn
    ![false, false, false] (q := ![((0 : Fin 2), 0), (1, 3), (1, 0), (1, 1), (1, 2)])
    (by decide) (t := rn) (by decide) (by decide) (by decide) (X * G * Y)
  have hR := glue_glue R hminj (p' := ![((0 : Fin 2), 0), (1, 2), (1, 0), (1, 1)]) (by decide)
    (fun _ => false) ![false, false, false, true]
    (q := ![((0 : Fin 2), 0), (1, 3), (1, 0), (1, 1), (1, 2)])
    (by decide) (t := rn) (by decide) (by decide) (by decide) (X * G * Y)
  rw [mul3 n rn hninj (by decide), eX, eG, eY] at hL
  rw [mul3 m (fun _ => false) hminj (by decide), fX, fG, fY] at hR
  rw [hL, hR]

variable [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- For an associator `Φ`, merging the last of three strands below the middle one sends the
product of the cap fold of `Φ`, the image of the generator of the braid group on the last two
strands and the cup fold of `Φ`, both folds cabled along their first strand, to `R₁₁` times the
zigzag of `Φ` on the second strand, the strands being numbered from `0`. -/
theorem glue_capFold_gen_cupFold (h : IsAssociator R Φ) :
    glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
        (pull R ![some 0, some 0, some 1] (capFold R Φ) *
          ((braidRep h 3 (σ (1 : Fin 2))).left : CompletedChordAlgebra R (Fin 3)) *
          pull R ![some 0, some 1, some 0] (cupFold R Φ)) =
      (rMatrix R (1 : Fin 2) 1).val * pull R ![none, some 0] (zigzag R Φ) := by
  rw [glue_capFold_mul_cupFold, glue_zigzag_gen h]

/-- For an associator `Φ`, merging the last of three strands below the middle one sends the
product of the cap fold of `Φ`, the image of the inverse of the generator of the braid group on
the last two strands and the cup fold of `Φ`, both folds cabled along their first strand, to
the inverse of `R₁₁` times the zigzag of `Φ` on the second strand. -/
theorem glue_capFold_gen_inv_cupFold (h : IsAssociator R Φ) :
    glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
        (pull R ![some 0, some 0, some 1] (capFold R Φ) *
          ((braidRep h 3 (σ (1 : Fin 2))⁻¹).left : CompletedChordAlgebra R (Fin 3)) *
          pull R ![some 0, some 1, some 0] (cupFold R Φ)) =
      ((rMatrix R (1 : Fin 2) 1)⁻¹).val * pull R ![none, some 0] (zigzag R Φ) := by
  rw [glue_capFold_mul_cupFold, glue_zigzag_gen_inv h]

end StrandChord
