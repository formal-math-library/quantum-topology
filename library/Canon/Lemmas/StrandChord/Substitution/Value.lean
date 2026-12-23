/-
Elements on two strands that can take the place of a chord.
-/
import Canon.Lemmas.StrandChord.GlueBead
import Canon.Lemmas.StrandChord.PullComp

/-!
# Elements that can take the place of a chord

An element `a` of the completed algebra of chord diagrams on two strands can take the place of a
chord when it has no term of degree `0`, does not change when its strands are exchanged and turns
into the sum of its two copies when its second strand is doubled.  Then its cabling along any map
of strands is the sum of its copies on the pairs of strands over its two strands
(`StrandChord.IsChordValue.pull_eq_sum`), so it behaves under cabling as one chord does.
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R]

/-- An element on two strands that can take the place of a chord: no term of degree `0`,
symmetric in the two strands and additive under doubling of a strand. -/
structure IsChordValue (a : CompletedChordAlgebra R (Fin 2)) : Prop where
  /-- There is no term of degree `0`. -/
  component_zero : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 a = 0
  /-- The element does not change when its two strands are exchanged. -/
  symm : pull R ![some 1, some 0] a = a
  /-- Doubling the second strand gives the sum of the two copies. -/
  double : pull R ![some 0, some 1, some 1] a =
    pull R ![some 0, some 1, none] a + pull R ![some 0, none, some 1] a

namespace IsChordValue

variable {a : CompletedChordAlgebra R (Fin 2)} {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- Cabling a symmetric element along a map of strands with the two names exchanged. -/
theorem pull_swap (h : IsChordValue a) (g : κ → Option (Fin 2)) :
    pull R (fun x => (g x).bind ![some 1, some 0]) a = pull R g a := by
  conv_rhs => rw [← h.symm, pull_pull]

/-- An element that can take the place of a chord vanishes when its second strand is deleted. -/
theorem pull_delete (h : IsChordValue a) : pull R ![some 0, none] a = (0 : CompletedChordAlgebra R (Fin 2)) := by
  have e := congrArg (pull R (![some 0, some 1] : Fin 2 → Option (Fin 3))) h.double
  have e1 : (fun c => ((![some 0, some 1] : Fin 2 → Option (Fin 3)) c).bind
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))) = some := funext (by decide)
  have e2 : (fun c => ((![some 0, some 1] : Fin 2 → Option (Fin 3)) c).bind
      (![some 0, some 1, none] : Fin 3 → Option (Fin 2))) = some := funext (by decide)
  have e3 : (fun c => ((![some 0, some 1] : Fin 2 → Option (Fin 3)) c).bind
      (![some 0, none, some 1] : Fin 3 → Option (Fin 2))) = ![some 0, none] := funext (by decide)
  rw [map_add, pull_pull, pull_pull, pull_pull, e1, e2, e3, pull_some] at e
  exact left_eq_add.mp e

/-- The cabling along a map with no strand over the second strand is zero. -/
theorem pull_eq_zero_of_forall_ne (h : IsChordValue a) (g : κ → Option (Fin 2))
    (hg : ∀ x, g x ≠ some 1) : pull R g a = 0 := by
  have e : (fun x => (g x).bind ![some 0, none]) = g := by
    funext x
    rcases hx : g x with _ | i
    · rfl
    · fin_cases i
      · rfl
      · exact absurd hx (hg x)
  rw [← e, ← pull_pull R, h.pull_delete, map_zero]

/-- The cabling of `a` is additive in the strands over its second strand. -/
theorem pull_eq_sum_snd (h : IsChordValue a) (g : κ → Option (Fin 2)) :
    pull R g a = ∑ y ∈ Finset.univ.filter (fun y => g y = some 1),
      pull R (fun x => if g x = some 0 then some 0 else if x = y then some 1 else none) a := by
  suffices key : ∀ (s : Finset κ) (g : κ → Option (Fin 2)),
      (Finset.univ.filter fun y => g y = some 1) = s →
      pull R g a = ∑ y ∈ s,
        pull R (fun x => if g x = some 0 then some 0 else if x = y then some 1 else none) a from
    key _ g rfl
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hs
    rw [Finset.sum_empty]
    exact h.pull_eq_zero_of_forall_ne g fun x hx =>
      Finset.notMem_empty x (hs ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  | insert y₀ s hy₀ ih =>
    intro g hs
    have hg1 : g y₀ = some 1 :=
      (Finset.mem_filter.mp (hs ▸ Finset.mem_insert_self y₀ s :
        y₀ ∈ Finset.univ.filter fun y => g y = some 1)).2
    set f : κ → Option (Fin 3) := fun x =>
      if x = y₀ then some 1 else if g x = some 0 then some 0
        else if g x = some 1 then some 2 else none with hf
    have ef : (fun x => (f x).bind ![some 0, some 1, some 1]) = g := by
      funext x
      by_cases hx : x = y₀
      · simp [hf, hx, hg1]
      · rcases hgx : g x with _ | i
        · simp [hf, hx, hgx]
        · fin_cases i <;> simp [hf, hx, hgx]
    set g' : κ → Option (Fin 2) := fun x => if x = y₀ then none else g x with hg'
    have ef2 : (fun x => (f x).bind ![some 0, none, some 1]) = g' := by
      funext x
      by_cases hx : x = y₀
      · simp [hf, hg', hx]
      · rcases hgx : g x with _ | i
        · simp [hf, hg', hx, hgx]
        · fin_cases i <;> simp [hf, hg', hx, hgx]
    have ef1 : (fun x => (f x).bind ![some 0, some 1, none]) =
        fun x => if g x = some 0 then some (0 : Fin 2) else if x = y₀ then some 1 else none := by
      funext x
      by_cases hx : x = y₀
      · simp [hf, hx, hg1]
      · rcases hgx : g x with _ | i
        · simp [hf, hx, hgx]
        · fin_cases i <;> simp [hf, hx, hgx]
    have hs' : (Finset.univ.filter fun y => g' y = some 1) = s := by
      have : (Finset.univ.filter fun y => g' y = some 1) =
          (Finset.univ.filter fun y => g y = some 1).erase y₀ := by
        ext y
        by_cases hy : y = y₀ <;> simp [hg', hy]
      rw [this, hs, Finset.erase_insert hy₀]
    have hsum : ∀ y ∈ s,
        (fun x => if g' x = some 0 then some (0 : Fin 2) else if x = y then some 1 else none) =
          fun x => if g x = some 0 then some 0 else if x = y then some 1 else none := by
      intro y hy
      funext x
      by_cases hx : x = y₀
      · subst hx
        have hne : x ≠ y := fun e => hy₀ (e ▸ hy)
        simp [hg', hg1, hne]
      · simp [hg', hx]
    have e := congrArg (pull R f) h.double
    rw [map_add, pull_pull, pull_pull, pull_pull, ef, ef1, ef2, ih g' hs'] at e
    rw [Finset.sum_insert hy₀, e]
    exact congrArg _ (Finset.sum_congr rfl fun y hy => by rw [hsum y hy])

/-- The cabling of `a` is the sum of its copies on the pairs of a strand over the first and a
strand over the second of its strands. -/
theorem pull_eq_sum (h : IsChordValue a) (g : κ → Option (Fin 2)) :
    pull R g a = ∑ x ∈ Finset.univ.filter (fun x => g x = some 0),
      ∑ y ∈ Finset.univ.filter (fun y => g y = some 1), pull R (pairOn x y) a := by
  rw [h.pull_eq_sum_snd g, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' : g y = some 1 := (Finset.mem_filter.mp hy).2
  set g₁ : κ → Option (Fin 2) := fun x =>
    if g x = some 0 then some 1 else if x = y then some 0 else none with hg₁
  have e1 : (fun x => (g₁ x).bind ![some 1, some 0]) =
      fun x => if g x = some 0 then some (0 : Fin 2) else if x = y then some 1 else none := by
    funext x
    by_cases hx : g x = some 0
    · simp [hg₁, hx]
    · by_cases hxy : x = y
      · simp [hg₁, hxy, hy']
      · simp [hg₁, hx, hxy]
  have e2 : (Finset.univ.filter fun x => g₁ x = some 1) =
      Finset.univ.filter fun x => g x = some 0 := by
    ext x
    by_cases hx : g x = some 0
    · simp [hg₁, hx]
    · by_cases hxy : x = y <;> simp [hg₁, hx, hxy, hy']
  rw [← e1, h.pull_swap, h.pull_eq_sum_snd g₁, e2]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : g x = some 0 := (Finset.mem_filter.mp hx).2
  rw [← h.pull_swap (fun z => if g₁ z = some 0 then some 0 else if z = x then some 1 else none)]
  congr 2
  funext z
  have hxy : x ≠ y := fun e => by simp [e, hy'] at hx'
  by_cases hzx : z = x
  · subst hzx
    simp [hg₁, pairOn, hx']
  · by_cases hzy : z = y
    · subst hzy
      simp [hg₁, pairOn, hy', hzx]
    · by_cases hz : g z = some 0 <;> simp [hg₁, pairOn, hzx, hzy, hz]

omit [Fintype κ] in
/-- The pair of two strands, exchanged. -/
theorem pairOn_bind_swap {x y : κ} (hxy : x ≠ y) :
    (fun z => (pairOn x y z).bind ![some 1, some 0]) = pairOn y x := by
  funext z
  by_cases hx : z = x
  · subst hx
    simp [pairOn, hxy]
  · by_cases hy : z = y <;> simp [pairOn, hx, hy, hxy.symm]

/-- The copies of `a` on two strands do not depend on the order of the strands. -/
theorem pull_pairOn_comm (h : IsChordValue a) (x y : κ) :
    pull R (pairOn x y) a = pull R (pairOn y x) a := by
  by_cases hxy : x = y
  · rw [hxy]
  · rw [← pairOn_bind_swap hxy, h.pull_swap]

end IsChordValue

end StrandChord
