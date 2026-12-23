/-
The axioms of an associator, cabled along an arbitrary map of strands.
-/
import Canon.Lemmas.StrandChord.BraidRep

/-!
# Cabled forms of the axioms of an associator

Cabling is an algebra map, so every axiom of an associator `Φ` holds after cabling along any map
of strands.  The statements here take the maps of strands of the factors as
arguments, with the equations that say that they are the composites with the places of the
axiom, so that for strands `Fin k` and explicit maps these equations are decided.

* `StrandChord.IsAssociator.pull_eq_one`: `Φ` placed so that one of its three places gets no
  strand is `1`.
* `StrandChord.IsAssociator.pull_swap_mul`, `StrandChord.IsAssociator.mul_pull_swap`: skew
  symmetry, `Φ^{k,j,i} * Φ^{i,j,k} = 1`.
* `StrandChord.IsAssociator.pull_pentagon`: `Φ^{x,y,z} * Φ^{w,xy,z} * Φ^{w,x,y} =
  Φ^{w,x,yz} * Φ^{wx,y,z}`.
-/

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- An associator placed so that one of its three places gets no strand is `1`. -/
theorem IsAssociator.pull_eq_one (h : IsAssociator R Φ) (f : κ → Option (Fin 3)) (j : Fin 3)
    (hj : ∀ c, f c ≠ some j) : pull R f Φ = 1 := by
  classical
  have hex : ∀ b : Fin 3, b ≠ j → ∃ a : Fin 2, j.succAbove a = b := fun b hb =>
    Fin.exists_succAbove_eq hb
  let f' : κ → Option (Fin 2) := fun c =>
    (f c).bind fun b => if hb : b = j then none else some (hex b hb).choose
  have hf : f = fun c => (f' c).bind fun a => some (j.succAbove a) := by
    funext c
    show f c = ((f c).bind _).bind _
    cases hc : f c with
    | none => rfl
    | some b =>
      have hb : b ≠ j := fun hb => hj c (hb ▸ hc)
      simp only [Option.bind_some, dif_neg hb]
      rw [(hex b hb).choose_spec]
  have hdel : delete R j Φ = 1 := by
    fin_cases j
    · exact h.delete_zero
    · exact h.delete_one
    · exact h.delete_two
  rw [hf, ← pull_pull R (fun a => some (j.succAbove a)) f' Φ]
  show pull R f' (delete R j Φ) = 1
  rw [hdel, map_one]

/-- Skew symmetry of an associator, cabled: `Φ^{k,j,i} * Φ^{i,j,k} = 1`. -/
theorem IsAssociator.pull_swap_mul (h : IsAssociator R Φ) {f f' : κ → Option (Fin 3)}
    (hf : ∀ c, f' c = (f c).map (Equiv.swap (0 : Fin 3) 2)) :
    pull R f' Φ * pull R f Φ = 1 := by
  have hfun : f' = fun c => (f c).bind fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a) := by
    funext c
    rw [hf c, Equiv.symm_swap]
    cases f c <;> rfl
  have e : pull R f' Φ = pull R f (permute R (Equiv.swap 0 2) Φ) := by
    rw [hfun]
    exact (pull_pull R (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) f Φ).symm
  rw [e, ← map_mul, h.permute_mul, map_one]

/-- Skew symmetry of an associator, cabled: `Φ^{i,j,k} * Φ^{k,j,i} = 1`. -/
theorem IsAssociator.mul_pull_swap (h : IsAssociator R Φ) {f f' : κ → Option (Fin 3)}
    (hf : ∀ c, f' c = (f c).map (Equiv.swap (0 : Fin 3) 2)) :
    pull R f Φ * pull R f' Φ = 1 := by
  have hfun : f' = fun c => (f c).bind fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a) := by
    funext c
    rw [hf c, Equiv.symm_swap]
    cases f c <;> rfl
  have e : pull R f' Φ = pull R f (permute R (Equiv.swap 0 2) Φ) := by
    rw [hfun]
    exact (pull_pull R (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) f Φ).symm
  rw [e, ← map_mul, h.mul_permute, map_one]

/-- The pentagon relation, cabled along a map `g` of the strands to the four places
`w, x, y, z = 0, 1, 2, 3`: `Φ^{x,y,z} * Φ^{w,xy,z} * Φ^{w,x,y} = Φ^{w,x,yz} * Φ^{wx,y,z}`. -/
theorem IsAssociator.pull_pentagon (h : IsAssociator R Φ) (g : κ → Option (Fin 4))
    {f₁ f₂ f₃ f₄ f₅ : κ → Option (Fin 3)}
    (h₁ : ∀ c, f₁ c = (g c).bind ![none, some 0, some 1, some 2])
    (h₂ : ∀ c, f₂ c = (g c).bind ![some 0, some 1, some 1, some 2])
    (h₃ : ∀ c, f₃ c = (g c).bind ![some 0, some 1, some 2, none])
    (h₄ : ∀ c, f₄ c = (g c).bind ![some 0, some 1, some 2, some 2])
    (h₅ : ∀ c, f₅ c = (g c).bind ![some 0, some 0, some 1, some 2]) :
    pull R f₁ Φ * pull R f₂ Φ * pull R f₃ Φ = pull R f₄ Φ * pull R f₅ Φ := by
  have e1 : addStrand R (0 : Fin 4) Φ = pull R ![none, some 0, some 1, some 2] Φ :=
    congrArg (fun f => pull R f Φ) (by decide)
  have e2 : double R (1 : Fin 3) Φ = pull R ![some 0, some 1, some 1, some 2] Φ :=
    congrArg (fun f => pull R f Φ) (by decide)
  have e3 : addStrand R (3 : Fin 4) Φ = pull R ![some 0, some 1, some 2, none] Φ :=
    congrArg (fun f => pull R f Φ) (by decide)
  have e4 : double R (2 : Fin 3) Φ = pull R ![some 0, some 1, some 2, some 2] Φ :=
    congrArg (fun f => pull R f Φ) (by decide)
  have e5 : double R (0 : Fin 3) Φ = pull R ![some 0, some 0, some 1, some 2] Φ :=
    congrArg (fun f => pull R f Φ) (by decide)
  have key := congrArg (pull R g) h.pentagon
  rw [e1, e2, e3, e4, e5, map_mul, map_mul, map_mul, pull_pull, pull_pull, pull_pull, pull_pull,
    pull_pull] at key
  rw [funext h₁, funext h₂, funext h₃, funext h₄, funext h₅]
  exact key

end StrandChord
