/-
Identities between associators placed on strands: pentagons, hexagons and the exchange of two
doubled strands.
-/
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.ChordSum
import Canon.Lemmas.RingTheory.GradedCompletionExpMul

/-!
# Identities between associators placed on strands

An associator `Φ` placed on the slots `i, j, k` of a set of strands, each slot a set of strands
along which `Φ` is cabled, is written `(i, j, k)`; in the code it is `pullU R f Φ` for the map `f`
that sends every strand to its slot.  This file collects the consequences of the pentagon and
hexagon relations, of skew symmetry and of the commutation of cabled elements that are used to
fold products of associators.

## Main results

* `IsBraidingPair.pentagon_of_place`, `IsBraidingPair.hexagon_of_place`: the pentagon and the
  hexagon relation on any strands placed over four, respectively three, slots.
* `IsAssociator.isBraidingPair_inv`: an associator with the inverse of `R` is a braiding pair.
* `IsAssociator.pullU_skew`, `IsAssociator.pullU_eq_one`: skew symmetry and strong invertibility
  of a placed associator.
* `IsBraidingPair.generator_four`: the generator of the braid representation between two
  associators, on four strands.
* `tripleTwist`: the exponential of half the sum of the chords between three strands; it
  commutes with the elements placed on these strands (`commute_tripleTwist_pullU`).
* `IsAssociator.swap_four`: the exchange of two doubled strands, on four strands.
-/

namespace StrandChord

open CompletedChordAlgebra

section Pair

variable {R : Type*} [CommRing R] {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
  {r : (CompletedChordAlgebra R (Fin 2))ˣ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The pentagon relation on any strands placed over four slots: the five associators are given
by the maps `f₁, …, f₅` that the placing `g` induces. -/
theorem IsBraidingPair.pentagon_of_place
    (h : IsBraidingPair R Φ r) (g : κ → Option (Fin 4)) (f₁ f₂ f₃ f₄ f₅ : κ → Option (Fin 3))
    (h₁ : ∀ c, (g c).bind ![none, some 0, some 1, some 2] = f₁ c)
    (h₂ : ∀ c, (g c).bind ![some 0, some 1, some 1, some 2] = f₂ c)
    (h₃ : ∀ c, (g c).bind ![some 0, some 1, some 2, none] = f₃ c)
    (h₄ : ∀ c, (g c).bind ![some 0, some 1, some 2, some 2] = f₄ c)
    (h₅ : ∀ c, (g c).bind ![some 0, some 0, some 1, some 2] = f₅ c) :
    pullU R f₁ Φ * pullU R f₂ Φ * pullU R f₃ Φ = pullU R f₄ Φ * pullU R f₅ Φ := by
  have hp := congrArg (pullU R g) h.pentagon
  rw [map_mul, map_mul, map_mul, pullU_pullU_eq R _ _ f₁ h₁, pullU_pullU_eq R _ _ f₂ h₂,
    pullU_pullU_eq R _ _ f₃ h₃, pullU_pullU_eq R _ _ f₄ h₄, pullU_pullU_eq R _ _ f₅ h₅] at hp
  exact hp

/-- The hexagon relation on any strands placed over three slots `1, 2, 3` by `g`:
`Φ^{2,3,1} * R_{1,(23)} * Φ^{1,2,3} = R_{13} * Φ^{2,1,3} * R_{12}`, the placed elements being
given by the maps that `g` induces. -/
theorem IsBraidingPair.hexagon_of_place
    (h : IsBraidingPair R Φ r) (g : κ → Option (Fin 3)) (f₁ f₃ : κ → Option (Fin 3))
    (e₁ e₂ e₃ : κ → Option (Fin 2))
    (h₁ : ∀ c, (g c).bind ![some 2, some 0, some 1] = f₁ c)
    (k₁ : ∀ c, (g c).bind ![some 0, some 1, some 1] = e₁ c)
    (k₂ : ∀ c, (g c).bind ![some 0, none, some 1] = e₂ c)
    (h₃ : ∀ c, (g c).bind ![some 1, some 0, some 2] = f₃ c)
    (k₃ : ∀ c, (g c).bind ![some 0, some 1, none] = e₃ c) :
    pullU R f₁ Φ * pullU R e₁ r * pullU R g Φ = pullU R e₂ r * pullU R f₃ Φ * pullU R e₃ r := by
  have hp := congrArg (pullU R g) h.hexagon
  rw [map_mul, map_mul, map_mul, map_mul, pullU_pullU_eq R _ _ f₁ h₁,
    pullU_pullU_eq R _ _ e₁ k₁, pullU_pullU_eq R _ _ e₂ k₂, pullU_pullU_eq R _ _ f₃ h₃,
    pullU_pullU_eq R _ _ e₃ k₃] at hp
  exact hp

/-- The element `r` of a braiding pair placed on two slots does not depend on their order. -/
theorem IsBraidingPair.pullU_swap (h : IsBraidingPair R Φ r) (e e' : κ → Option (Fin 2))
    (he : ∀ c, (e c).bind ![some 1, some 0] = e' c) : pullU R e' r = pullU R e r := by
  conv_rhs => rw [← h.symm]
  exact (pullU_pullU_eq R _ _ e' he r).symm

/-- The braid generator between two associators, on four strands `a, s, x, z`: with `(i, j, k)`
the associator placed on the slots `i, j, k`,
`(as,x,z) (a,s,x)⁻¹ R_{xs} (a,x,s) (ax,s,z)⁻¹ = (a,s,xz)⁻¹ R_{xz}⁻¹ (s,z,x) R_{x,(sz)} (a,x,sz)`. -/
theorem IsBraidingPair.generator_four (h : IsBraidingPair R Φ r) :
    pullU R ![some 0, some 0, some 1, some 2] Φ *
        (pullU R ![some 0, some 1, some 2, none] Φ)⁻¹ *
        pullU R ![none, some 1, some 0, none] r *
        pullU R ![some 0, some 2, some 1, none] Φ *
        (pullU R ![some 0, some 1, some 0, some 2] Φ)⁻¹ =
      (pullU R ![some 0, some 1, some 2, some 2] Φ)⁻¹ *
        (pullU R ![none, none, some 0, some 1] r)⁻¹ *
        pullU R ![none, some 0, some 2, some 1] Φ *
        pullU R ![none, some 1, some 0, some 1] r *
        pullU R ![some 0, some 2, some 1, some 2] Φ := by
  -- the pentagon on the slots `a, s, x, z`
  have P1 := h.pentagon_of_place ![some 0, some 1, some 2, some 3]
    ![none, some 0, some 1, some 2] ![some 0, some 1, some 1, some 2]
    ![some 0, some 1, some 2, none] ![some 0, some 1, some 2, some 2]
    ![some 0, some 0, some 1, some 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  -- the pentagon on the slots `a, x, s, z`
  have P2 := h.pentagon_of_place ![some 0, some 2, some 1, some 3]
    ![none, some 1, some 0, some 2] ![some 0, some 1, some 1, some 2]
    ![some 0, some 2, some 1, none] ![some 0, some 2, some 1, some 2]
    ![some 0, some 1, some 0, some 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  -- the hexagon on the slots `x, s, z`
  have H := h.hexagon_of_place ![none, some 1, some 0, some 2]
    ![none, some 0, some 2, some 1] ![none, some 0, some 1, some 2]
    ![none, some 1, some 0, some 1] ![none, none, some 0, some 1] ![none, some 1, some 0, none]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  -- `R_{xs}` commutes with `(a,sx,z)`
  have C : Commute (pullU R ![some 0, some 1, some 1, some 2] Φ)
      (pullU R ![none, some 1, some 0, none] r) :=
    commute_pullU_pullU_of_fibre R _ _ 1 (by decide) _ _
  generalize pullU R ![some 0, some 0, some 1, some 2] Φ = A₁ at *
  generalize pullU R ![some 0, some 1, some 2, none] Φ = A₂ at *
  generalize pullU R ![none, some 1, some 0, none] r = Rxs at *
  generalize pullU R ![some 0, some 2, some 1, none] Φ = A₃ at *
  generalize pullU R ![some 0, some 1, some 0, some 2] Φ = A₄ at *
  generalize pullU R ![some 0, some 1, some 2, some 2] Φ = B₁ at *
  generalize pullU R ![none, none, some 0, some 1] r = Rxz at *
  generalize pullU R ![none, some 0, some 2, some 1] Φ = B₂ at *
  generalize pullU R ![none, some 1, some 0, some 1] r = Rx at *
  generalize pullU R ![some 0, some 2, some 1, some 2] Φ = B₃ at *
  generalize pullU R ![none, some 0, some 1, some 2] Φ = S at *
  generalize pullU R ![none, some 1, some 0, some 2] Φ = X at *
  generalize pullU R ![some 0, some 1, some 1, some 2] Φ = M at *
  -- P1 : S * M * A₂ = B₁ * A₁, P2 : X * M * A₃ = B₃ * A₄, H : B₂ * Rx * X = Rxz * S * Rxs
  have e1 : A₁ * A₂⁻¹ = B₁⁻¹ * S * M := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, ← mul_assoc S, P1, inv_mul_cancel_left]
  have e2 : A₃ * A₄⁻¹ = M⁻¹ * X⁻¹ * B₃ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← P2]; group
  have e3 : M * Rxs * M⁻¹ = Rxs := by rw [C.eq, mul_inv_cancel_right]
  have e4 : S * Rxs * X⁻¹ = Rxz⁻¹ * B₂ * Rx := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, ← mul_assoc B₂, H]; group
  calc A₁ * A₂⁻¹ * Rxs * A₃ * A₄⁻¹ = (A₁ * A₂⁻¹) * Rxs * (A₃ * A₄⁻¹) := by group
    _ = B₁⁻¹ * S * (M * Rxs * M⁻¹) * X⁻¹ * B₃ := by rw [e1, e2]; group
    _ = B₁⁻¹ * (S * Rxs * X⁻¹) * B₃ := by rw [e3]; group
    _ = B₁⁻¹ * Rxz⁻¹ * B₂ * Rx * B₃ := by rw [e4]; group

end Pair

section Casimir

variable (R : Type*) [CommRing R] [Algebra ℚ R] {κ : Type*} [DecidableEq κ]

/-- The sum of the halves of the three chords between three strands has no term of degree
`0`. -/
theorem component_zero_halfChord_three (a b c : κ) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) 0
      (halfChord R a b + halfChord R a c + halfChord R b c) = 0 := by
  rw [map_add, map_add, component_zero_halfChord, component_zero_halfChord,
    component_zero_halfChord, add_zero, add_zero]

/-- The exponential of the sum of the halves of the three chords between three strands, as a
unit. -/
noncomputable def tripleTwist (a b c : κ) : (CompletedChordAlgebra R κ)ˣ :=
  GradedCompletion.expUnitB (halfChord R a b + halfChord R a c + halfChord R b c)
    (component_zero_halfChord_three R a b c)

variable {R}

/-- The exponential of the sum of the halves of the three chords between three strands commutes
with every invertible element placed on these three strands. -/
theorem commute_tripleTwist_pullU [Fintype κ] {ι : Type*} [DecidableEq ι] {a b c : κ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : κ → Option ι)
    (hf : ∀ d, f d ≠ none → d = a ∨ d = b ∨ d = c) (x : (CompletedChordAlgebra R ι)ˣ) :
    Commute (tripleTwist R a b c) (pullU R f x) := by
  apply Units.ext
  exact GradedCompletion.commute_exp_left (component_zero_halfChord_three R a b c)
    (commute_halfChord_three_pull R hab hac hbc f hf x.val)

/-- The exponential of the sum of the halves of the three chords between three strands is the
product of `R_{ab}` and of the element `R` placed on `c` and the doubled strand `(a b)`. -/
theorem tripleTwist_eq_mul [Fintype κ] {a b c : κ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e : κ → Option (Fin 2))
    (h0 : Finset.univ.filter (fun d => e d = some 0) = {c})
    (h1 : Finset.univ.filter (fun d => e d = some 1) = {a, b}) :
    tripleTwist R a b c = rMatrix R a b * pullU R e (rMatrix R (0 : Fin 2) 1) := by
  apply Units.ext
  show GradedCompletion.exp (halfChord R a b + halfChord R a c + halfChord R b c) =
    GradedCompletion.exp (halfChord R a b) * pull R e (rMatrix R (0 : Fin 2) 1).val
  rw [pull_rMatrix, pull_halfChord, h0, h1, Finset.sum_singleton, Finset.sum_pair hab,
    halfChord_comm R c a, halfChord_comm R c b, add_assoc]
  exact GradedCompletion.exp_add (component_zero_halfChord R a b)
    (by rw [map_add, component_zero_halfChord, component_zero_halfChord, add_zero])
    (commute_halfChord_add R hab hac hbc)

end Casimir

section Associator

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An associator and the inverse of the element `R = exp(u / 2)` form a braiding pair. -/
theorem IsAssociator.isBraidingPair_inv (h : IsAssociator R Φ) :
    IsBraidingPair R h.unit (rMatrix R (0 : Fin 2) 1)⁻¹ where
  pentagon := h.isBraidingPair.pentagon
  hexagon := by
    apply Units.ext
    have e1 : permute R (finRotate 3) Φ = pull R ![some 2, some 0, some 1] Φ :=
      congrArg (fun f => pull R f Φ) (by decide)
    have e2 : double R (1 : Fin 2) (rMatrix R (0 : Fin 2) 1)⁻¹.val =
        pull R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1)⁻¹.val :=
      congrArg (fun f => pull R f (rMatrix R (0 : Fin 2) 1)⁻¹.val) (by decide)
    have e3 : (rMatrix R (0 : Fin 3) 2)⁻¹.val =
        pull R ![some 0, none, some 1] (rMatrix R (0 : Fin 2) 1)⁻¹.val := by
      have := congrArg (fun u : (CompletedChordAlgebra R (Fin 3))ˣ => u⁻¹.val)
        (pullU_rMatrix_of_filter R ![some 0, none, some 1]
          (i := (0 : Fin 2)) (j := 1) (a := (0 : Fin 3)) (b := 2) (by decide) (by decide)
          (by decide))
      simp only [← map_inv] at this
      exact this.symm
    have e4 : permute R (Equiv.swap 0 1) Φ = pull R ![some 1, some 0, some 2] Φ :=
      congrArg (fun f => pull R f Φ) (by decide)
    have e5 : (rMatrix R (0 : Fin 3) 1)⁻¹.val =
        pull R ![some 0, some 1, none] (rMatrix R (0 : Fin 2) 1)⁻¹.val := by
      have := congrArg (fun u : (CompletedChordAlgebra R (Fin 3))ˣ => u⁻¹.val)
        (pullU_rMatrix_of_filter R ![some 0, some 1, none]
          (i := (0 : Fin 2)) (j := 1) (a := (0 : Fin 3)) (b := 1) (by decide) (by decide)
          (by decide))
      simp only [← map_inv] at this
      exact this.symm
    have := h.hexagon_inv
    rw [e1, e2, e3, e4, e5] at this
    exact this
  symm := by
    rw [map_inv, h.isBraidingPair.symm]

/-- The inverse of an associator is its image under the exchange of the first and the last
strand. -/
theorem IsAssociator.pullU_swap_unit (h : IsAssociator R Φ) :
    pullU R ![some 2, some 1, some 0] h.unit = h.unit⁻¹ := by
  apply Units.ext
  show pull R ![some 2, some 1, some 0] Φ = permute R (Equiv.swap 0 2) Φ
  exact congrArg (fun f => pull R f Φ) (by decide)

/-- Skew symmetry of an associator placed on any strands: exchanging the first and the last
slot inverts it. -/
theorem IsAssociator.pullU_skew (h : IsAssociator R Φ) (f f' : κ → Option (Fin 3))
    (hf : ∀ c, (f c).bind ![some 2, some 1, some 0] = f' c) :
    pullU R f' h.unit = (pullU R f h.unit)⁻¹ := by
  rw [← map_inv, ← h.pullU_swap_unit]
  exact (pullU_pullU_eq R _ _ f' hf h.unit).symm

/-- An associator placed on strands with one of its slots left empty is `1`. -/
theorem IsAssociator.pullU_eq_one (h : IsAssociator R Φ) (f : κ → Option (Fin 3)) (i : Fin 3)
    (hf : ∀ c, f c ≠ some i) : pullU R f h.unit = 1 := by
  apply Units.ext
  show pull R f Φ = 1
  -- `f` factors through the deletion of the slot `i`
  let g : κ → Option (Fin 2) := fun c => (f c).bind fun a =>
    if a = i then none
    else some ⟨(if a.val < i.val then a.val else a.val - 1) % 2, Nat.mod_lt _ (by norm_num)⟩
  have e : f = fun c => (g c).bind fun a => some (i.succAbove a) := by
    funext c
    have hc := hf c
    simp only [g]
    cases hfc : f c with
    | none => rfl
    | some a =>
      rw [hfc] at hc
      have ha : a ≠ i := fun h' => hc (by rw [h'])
      simp only [Option.bind_some, if_neg ha]
      congr 1
      have key : ∀ i a : Fin 3, a ≠ i →
          a = i.succAbove ⟨(if a.val < i.val then a.val else a.val - 1) % 2,
            Nat.mod_lt _ (by norm_num)⟩ := by decide
      exact key i a ha
  rw [e, ← pull_pull]
  show pull R g (delete R i Φ) = 1
  have hd : delete R i Φ = 1 := by
    fin_cases i
    · exact h.delete_zero
    · exact h.delete_one
    · exact h.delete_two
  rw [hd, map_one]


/-- The exchange of two doubled strands, on four strands `a, u, y, z`: with `(i, j, k)` the
associator placed on the slots `i, j, k` and `T` the exponential of half the sum of the chords
between `a`, `u` and `z`,
`(a,u,y) (au,y,z)⁻¹ = R_{z,(auy)} (z,a,uy) (za,u,y) T⁻¹ ((u,a,z) (au,z,y)⁻¹) R_{au} R_{yz}⁻¹`. -/
theorem IsAssociator.swap_four (h : IsAssociator R Φ) :
    pullU R ![some 0, some 1, some 2, none] h.unit *
        (pullU R ![some 0, some 0, some 1, some 2] h.unit)⁻¹ =
      pullU R ![some 1, some 1, some 1, some 0] (rMatrix R (0 : Fin 2) 1) *
        pullU R ![some 1, some 2, some 2, some 0] h.unit *
        pullU R ![some 0, some 1, some 2, some 0] h.unit *
        (tripleTwist R (0 : Fin 4) 1 3)⁻¹ *
        (pullU R ![some 1, some 0, none, some 2] h.unit *
          (pullU R ![some 0, some 0, some 2, some 1] h.unit)⁻¹) *
        rMatrix R (0 : Fin 4) 1 * (rMatrix R (2 : Fin 4) 3)⁻¹ := by
  have hp := h.isBraidingPair
  -- the hexagon on the slots `z, (au), y`
  have H := hp.hexagon_of_place ![some 1, some 1, some 2, some 0]
    ![some 0, some 0, some 1, some 2] ![some 0, some 0, some 2, some 1]
    ![some 1, some 1, some 1, some 0] ![none, none, some 1, some 0] ![some 1, some 1, none, some 0]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRyz : pullU R ![none, none, some 1, some 0] (rMatrix R (0 : Fin 2) 1) =
      rMatrix R (2 : Fin 4) 3 := by
    rw [pullU_rMatrix_of_filter R ![none, none, some 1, some 0] (i := (0 : Fin 2)) (j := 1)
      (a := (3 : Fin 4)) (b := 2) (by decide) (by decide) (by decide)]
    exact rMatrix_comm R (by decide)
  have hRau : pullU R ![some 0, some 1, none, none] (rMatrix R (0 : Fin 2) 1) =
      rMatrix R (0 : Fin 4) 1 :=
    pullU_rMatrix_of_filter R ![some 0, some 1, none, none] (i := (0 : Fin 2)) (j := 1)
      (a := (0 : Fin 4)) (b := 1) (by decide) (by decide) (by decide)
  -- the pentagon on the slots `z, a, u, y`
  have P3 := hp.pentagon_of_place ![some 1, some 2, some 3, some 0]
    ![some 0, some 1, some 2, none] ![some 1, some 1, some 2, some 0]
    ![some 1, some 2, none, some 0] ![some 1, some 2, some 2, some 0]
    ![some 0, some 1, some 2, some 0]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hW : pullU R ![some 1, some 0, none, some 2] h.unit =
      (pullU R ![some 1, some 2, none, some 0] h.unit)⁻¹ :=
    h.pullU_skew ![some 1, some 2, none, some 0] ![some 1, some 0, none, some 2] (by decide)
  have C1 : Commute (pullU R ![some 1, some 1, some 1, some 0] (rMatrix R (0 : Fin 2) 1))
      (pullU R ![some 0, some 1, some 2, none] h.unit) :=
    commute_pullU_pullU_of_fibre R _ _ 1 (by decide) _ _
  have hT : tripleTwist R (0 : Fin 4) 1 3 = rMatrix R (0 : Fin 4) 1 *
      pullU R ![some 1, some 1, none, some 0] (rMatrix R (0 : Fin 2) 1) :=
    tripleTwist_eq_mul (by decide) (by decide) (by decide) _ (by decide) (by decide)
  have C2 : Commute (tripleTwist R (0 : Fin 4) 1 3)
      (pullU R ![some 1, some 0, none, some 2] h.unit) :=
    commute_tripleTwist_pullU (by decide) (by decide) (by decide) _ (by decide) _
  have C3 : Commute (pullU R ![some 0, some 0, some 2, some 1] h.unit)
      (rMatrix R (0 : Fin 4) 1) := by
    rw [← hRau]
    exact commute_pullU_pullU_of_fibre R _ _ 0 (by decide) _ _
  rw [hRyz] at H
  rw [hW] at C2 ⊢
  generalize pullU R ![some 0, some 1, some 2, none] h.unit = A₁ at *
  generalize pullU R ![some 0, some 0, some 1, some 2] h.unit = A₂ at *
  generalize pullU R ![some 1, some 1, some 1, some 0] (rMatrix R (0 : Fin 2) 1) = Rz at *
  generalize pullU R ![some 1, some 2, some 2, some 0] h.unit = B₁ at *
  generalize pullU R ![some 0, some 1, some 2, some 0] h.unit = B₂ at *
  generalize tripleTwist R (0 : Fin 4) 1 3 = T at *
  generalize pullU R ![some 1, some 2, none, some 0] h.unit = W at *
  generalize pullU R ![some 0, some 0, some 2, some 1] h.unit = C at *
  generalize rMatrix R (0 : Fin 4) 1 = Rau at *
  generalize rMatrix R (2 : Fin 4) 3 = Ryz at *
  generalize pullU R ![some 1, some 1, some 2, some 0] h.unit = Z at *
  generalize pullU R ![some 1, some 1, none, some 0] (rMatrix R (0 : Fin 2) 1) = Rz₂ at *
  -- H : A₂ * Rz * Z = Ryz * C * Rz₂, P3 : A₁ * Z * W = B₁ * B₂, hT : T = Rau * Rz₂
  have e1 : A₂⁻¹ = Rz * Z * Rz₂⁻¹ * C⁻¹ * Ryz⁻¹ := by
    rw [inv_eq_iff_eq_inv]
    have : A₂ = Ryz * C * Rz₂ * Z⁻¹ * Rz⁻¹ := by rw [← H]; group
    rw [this]; group
  have e2 : A₁ * Z = B₁ * B₂ * W⁻¹ := by rw [← P3]; group
  have e3 : Rz₂⁻¹ = T⁻¹ * Rau := by rw [hT]; group
  have e4 : W⁻¹ * T⁻¹ = T⁻¹ * W⁻¹ := by
    have := C2.inv_left.eq
    exact this.symm
  have e5 : Rau * C⁻¹ = C⁻¹ * Rau := (C3.inv_left.eq).symm
  calc A₁ * A₂⁻¹ = A₁ * Rz * Z * Rz₂⁻¹ * C⁻¹ * Ryz⁻¹ := by rw [e1]; group
    _ = Rz * (A₁ * Z) * Rz₂⁻¹ * C⁻¹ * Ryz⁻¹ := by rw [← C1.eq]; group
    _ = Rz * B₁ * B₂ * (W⁻¹ * T⁻¹) * (Rau * C⁻¹) * Ryz⁻¹ := by rw [e2, e3]; group
    _ = Rz * B₁ * B₂ * T⁻¹ * (W⁻¹ * C⁻¹) * Rau * Ryz⁻¹ := by rw [e4, e5]; group

end Associator

end StrandChord
