/-
The local stabilisation identity on three strands, from the doubling identity of the zigzag.
-/
import Canon.Lemmas.StrandChord.GlueCabling
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.Lemmas.StrandChord.MarkovValue

/-!
# The local stabilisation identity on three strands

The closure of the image of a braid under the braid representation of an associator becomes
invariant under stabilisation once the image is multiplied by the cabled inverse `ν` of the
zigzag `l` of the associator.  Locally this is an identity on three strands `a, x, s`: the image
`g` of the last generator times `ν` cabled on the three strands, with the strand `s` glued below
the strand `x`, is the exponential `ρ` of the isolated chord on `x` times `ν` cabled on the two
strands that are left.

This file derives the identity, for arbitrary elements `l`, `ν`, `ω`, `ω'`, `g`, `ρ`, from the
three facts that hold for the zigzag `l` of an associator and its folds `ω`, `ω'`
(`StrandChord.glue_mul_pull_of_doubling`):

* the doubling identity `ω' * ω * Δ(l) = l_a * l_u` on two strands `a, u`;
* the transport of `ω`: under the gluing, `ω` placed on `(a s), x` as a lower factor is `ω`
  placed on `(a x), s` as an upper factor;
* the twisted zigzag: the gluing of `ω^{(a x), s} * g * ω'^{(a s), x}` is `ρ * l_x`.

Here `Δ` is the cabling on all strands, `l_a` is `l` placed on the strand `a`, and a bracket
marks strands that are cabled together.
-/

namespace StrandChord

open CompletedChordAlgebra

namespace CompletedChordAlgebra

variable {R : Type*} [CommRing R] {ι μ : Type*} [DecidableEq ι] [DecidableEq μ] [Fintype μ]

/-- An element placed on the single strand `j` is central. -/
theorem commute_pull_single (e : μ → Option ι) (j : μ) (h : ∀ a, e a ≠ none → a = j)
    (x : CompletedChordAlgebra R ι) (y : CompletedChordAlgebra R μ) :
    Commute (pull R e x) y := by
  have key := commute_pull_pull_of_fibre R (some : μ → Option μ) e j
    (fun a ha => congrArg some (h a ha)) y x
  rw [pull_some] at key
  exact key.symm

end CompletedChordAlgebra

variable {R : Type*} [CommRing R]

/-- **The local stabilisation identity from the doubling identity.**  Let `ν` be inverse to the
element `l` on one strand and let `ω`, `ω'` on two strands `a, u` satisfy
`ω' * ω * Δ(l) = l_a * l_u`.  Glue the last of three strands `a, x, s` below the middle one.  If
under this gluing `ω` placed on `(a s), x` as a lower factor is `ω` placed on `(a x), s` as an
upper factor, and the gluing of `ω^{(a x), s} * g * ω'^{(a s), x}` is `ρ * l_x`, then the gluing
of `g` times `ν` cabled on the three strands is `ρ` times `ν` cabled on the two strands. -/
theorem glue_mul_pull_of_doubling {l ν : CompletedChordAlgebra R (Fin 1)}
    (hνl : ν * l = 1) (hlν : l * ν = 1) {ω ω' : CompletedChordAlgebra R (Fin 2)}
    (hΩ : ω' * ω * pull R ![some 0, some 0] l =
      pull R ![some 0, none] l * pull R ![none, some 0] l)
    (g : CompletedChordAlgebra R (Fin 3)) (ρ : CompletedChordAlgebra R (Fin 2))
    (hb : ∀ Y : CompletedChordAlgebra R (Fin 3),
      glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
          (Y * pull R ![some 0, some 1, some 0] ω) =
        glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
          (pull R ![some 0, some 0, some 1] ω * Y))
    (hc : glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
        (pull R ![some 0, some 0, some 1] ω * g * pull R ![some 0, some 1, some 0] ω') =
      ρ * pull R ![none, some 0] l) :
    glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
        (g * pull R (fun _ => some 0) ν) =
      ρ * pull R (fun _ => some 0) ν := by
  have hp : Function.Injective ![((0 : Fin 2), 0), (1, 1), (1, 0)] := by decide
  have e1 : (fun c => (![some (0 : Fin 2), some 1, some 0] c).bind ![some (0 : Fin 1), some 0]) =
      fun _ => some 0 := by
    funext c
    fin_cases c <;> rfl
  have e2 : (fun c => (![some (0 : Fin 2), some 1, some 0] c).bind ![some (0 : Fin 1), none]) =
      ![some 0, none, some 0] := by
    funext c
    fin_cases c <;> rfl
  have e3 : (fun c => (![some (0 : Fin 2), some 1, some 0] c).bind ![none, some (0 : Fin 1)]) =
      ![none, some 0, none] := by
    funext c
    fin_cases c <;> rfl
  -- the doubling identity on three strands
  have h1 : pull R ![some 0, some 1, some 0] ω' * pull R ![some 0, some 1, some 0] ω *
      pull R (fun _ => some 0) l =
      pull R ![some 0, none, some 0] l * pull R ![none, some 0, none] l := by
    have := congrArg (pull R ![some (0 : Fin 2), some 1, some 0]) hΩ
    rwa [map_mul, map_mul, map_mul, pull_pull, pull_pull, pull_pull, e1, e2, e3] at this
  have hA : pull R ![some 0, none, some 0] ν * pull R ![some 0, none, some 0] l = 1 := by
    rw [← map_mul, hνl, map_one]
  have hO : pull R ![none, some 0, none] ν * pull R ![none, some 0, none] l = 1 := by
    rw [← map_mul, hνl, map_one]
  have hD : pull R (fun _ : Fin 3 => some (0 : Fin 1)) l *
      pull R (fun _ : Fin 3 => some (0 : Fin 1)) ν = 1 := by
    rw [← map_mul, hlν, map_one]
  have hOc : ∀ y : CompletedChordAlgebra R (Fin 3),
      Commute (pull R ![none, some 0, none] ν) y :=
    commute_pull_single ![none, some 0, none] 1 (by decide) ν
  have hAc : ∀ z : CompletedChordAlgebra R (Fin 2),
      Commute (pull R ![some 0, some 1, some 0] z) (pull R ![some 0, none, some 0] ν) :=
    fun z => commute_pull_pull_of_fibre R _ _ 0 (by decide) z ν
  -- the cabled `ν` in terms of the folds
  have h2 : pull R (fun _ : Fin 3 => some (0 : Fin 1)) ν =
      pull R ![none, some 0, none] ν * pull R ![some 0, none, some 0] ν *
        pull R ![some 0, some 1, some 0] ω' * pull R ![some 0, some 1, some 0] ω := by
    calc pull R (fun _ : Fin 3 => some (0 : Fin 1)) ν
        = pull R ![none, some 0, none] ν *
            (pull R ![some 0, none, some 0] ν * pull R ![some 0, none, some 0] l) *
            pull R ![none, some 0, none] l * pull R (fun _ : Fin 3 => some (0 : Fin 1)) ν := by
          rw [hA, mul_one, hO, one_mul]
      _ = pull R ![none, some 0, none] ν * pull R ![some 0, none, some 0] ν *
            (pull R ![some 0, none, some 0] l * pull R ![none, some 0, none] l) *
            pull R (fun _ : Fin 3 => some (0 : Fin 1)) ν := by
          simp only [mul_assoc]
      _ = pull R ![none, some 0, none] ν * pull R ![some 0, none, some 0] ν *
            pull R ![some 0, some 1, some 0] ω' * pull R ![some 0, some 1, some 0] ω *
            (pull R (fun _ : Fin 3 => some (0 : Fin 1)) l *
              pull R (fun _ : Fin 3 => some (0 : Fin 1)) ν) := by
          rw [← h1]
          simp only [mul_assoc]
      _ = _ := by rw [hD, mul_one]
  have h3 : g * pull R (fun _ : Fin 3 => some (0 : Fin 1)) ν =
      pull R ![none, some 0, none] ν *
        (g * pull R ![some 0, some 1, some 0] ω' * pull R ![some 0, some 1, some 0] ω) *
        pull R ![some 0, none, some 0] ν := by
    rw [h2]
    calc g * (pull R ![none, some 0, none] ν * pull R ![some 0, none, some 0] ν *
            pull R ![some 0, some 1, some 0] ω' * pull R ![some 0, some 1, some 0] ω)
        = g * pull R ![none, some 0, none] ν *
            (pull R ![some 0, none, some 0] ν * pull R ![some 0, some 1, some 0] ω') *
            pull R ![some 0, some 1, some 0] ω := by
          simp only [mul_assoc]
      _ = pull R ![none, some 0, none] ν * g *
            (pull R ![some 0, some 1, some 0] ω' * pull R ![some 0, none, some 0] ν) *
            pull R ![some 0, some 1, some 0] ω := by
          rw [(hOc g).eq, (hAc ω').eq]
      _ = pull R ![none, some 0, none] ν * g * pull R ![some 0, some 1, some 0] ω' *
            (pull R ![some 0, none, some 0] ν * pull R ![some 0, some 1, some 0] ω) := by
          simp only [mul_assoc]
      _ = pull R ![none, some 0, none] ν * g * pull R ![some 0, some 1, some 0] ω' *
            (pull R ![some 0, some 1, some 0] ω * pull R ![some 0, none, some 0] ν) := by
          rw [(hAc ω).eq]
      _ = _ := by simp only [mul_assoc]
  -- the gluing of the factors on one piece
  have hSA : ∀ b : Fin 3, ![some (0 : Fin 1), none, some 0] b ≠ none →
      ![false, false, false] b = false ∧
      ∀ a, a ≠ b → (![((0 : Fin 2), 0), (1, 1), (1, 0)] a).1 =
          (![((0 : Fin 2), 0), (1, 1), (1, 0)] b).1 →
        (![((0 : Fin 2), 0), (1, 1), (1, 0)] b).2 < (![((0 : Fin 2), 0), (1, 1), (1, 0)] a).2 := by
    decide
  have hSO : ∀ b : Fin 3, ![none, some (0 : Fin 1), none] b ≠ none →
      ![false, false, false] b = false ∧
      ∀ a, a ≠ b → (![((0 : Fin 2), 0), (1, 1), (1, 0)] a).1 =
          (![((0 : Fin 2), 0), (1, 1), (1, 0)] b).1 →
        (![((0 : Fin 2), 0), (1, 1), (1, 0)] a).2 < (![((0 : Fin 2), 0), (1, 1), (1, 0)] b).2 := by
    decide
  have hGA : glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
      (pull R ![some 0, none, some 0] ν) = pull R (fun _ : Fin 2 => some (0 : Fin 1)) ν := by
    rw [← pull_glue R (p := fun s : Fin 1 => (s, 0)) (r := fun _ => false)
      (g := fun _ : Fin 2 => some (0 : Fin 1)) (fun a b h => congrArg Prod.fst h) hp
      (by decide) (by decide) ν, glue_self R (fun _ => 0) ν]
  have hGO : glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
      (pull R ![none, some 0, none] ν) = pull R ![none, some 0] ν := by
    rw [← pull_glue R (p := fun s : Fin 1 => (s, 1)) (r := fun _ => false)
      (g := ![none, some (0 : Fin 1)]) (fun a b h => congrArg Prod.fst h) hp
      (by decide) (by decide) ν, glue_self R (fun _ => 1) ν]
  -- the element on the last of the two strands is central
  have hLc : ∀ y : CompletedChordAlgebra R (Fin 2), Commute (pull R ![none, some 0] ν) y :=
    commute_pull_single ![none, some 0] 1 (by decide) ν
  have hL : pull R ![none, some 0] ν * pull R ![none, some 0] l = 1 := by
    rw [← map_mul, hνl, map_one]
  have hG : glue R ![((0 : Fin 2), 0), (1, 1), (1, 0)] ![false, false, false]
      (g * pull R ![some 0, some 1, some 0] ω' * pull R ![some 0, some 1, some 0] ω) =
      ρ * pull R ![none, some 0] l := by
    rw [hb, ← mul_assoc, hc]
  rw [h3, glue_mul_of_first hp (S := {a | ![some (0 : Fin 1), none, some 0] a ≠ none}) hSA _
      (supportedOn_pull _ ν),
    glue_mul_of_last hp (S := {a | ![none, some (0 : Fin 1), none] a ≠ none}) hSO
      (supportedOn_pull _ ν), hGO, hGA, hG, ← mul_assoc, (hLc ρ).eq, mul_assoc ρ, hL, mul_one]

end StrandChord
