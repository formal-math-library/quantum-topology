/-
The closure along the permutation of a stabilised braid.
-/
import Canon.Lemmas.StrandChord.BraidRepStabilise
import Canon.Lemmas.StrandChord.ClosureInsertLast
import Canon.Lemmas.StrandChord.GluePull

/-!
# The closure along the permutation of a stabilised braid

Let `τ` be a permutation of `n + 1` strands whose cycles are those of a permutation `π` of the
first `n` strands with the last strand put in after the strand `a`; this is the permutation of
a braid on `n` strands with a last strand and a crossing of the two last strands added.  The
closure along `τ` of a product `u' * π'.z`, where `u'` is an element `u` on the first `n`
strands with a last strand added and `π'` is `π` on `n + 1` strands, is the closure along `π` of
`u * π.G z`, where `G` glues the last strand below the strand `a`
(`ChordAlgebra.closurePerm_pull_addLast_mul`, and
`CompletedChordAlgebra.closurePerm_component_addStrand_mul` for the terms of formal sums).  For
the braid representation of an associator this computes the closure of the image of a stabilised
braid from the image of the braid and the glued image of the added crossing
(`BraidRep.closurePerm_component_braidRep_inclSucc_mul`).
-/

namespace StrandChord

open ChordDiagram

variable {n : ℕ}

/-- The gluing of the last of `n + 1` strands underneath the strand `j`: the upper piece of the new
strand `j` is the old strand `j` and its lower piece is the last strand, the other strands are
kept. -/
def glueLast (j : Fin n) (c : Fin (n + 1)) : Fin n × ℕ :=
  Fin.lastCases (j, 0) (fun i => (i, if i = j then 1 else 0)) c

/-- The last strand becomes the first piece of the strand `j`. -/
theorem glueLast_last (j : Fin n) : glueLast j (Fin.last n) = (j, 0) := by
  unfold glueLast
  rw [Fin.lastCases_last]

/-- Each of the first `n` strands keeps its number; the strand `j` becomes the second piece of
the strand `j`, after the piece that comes from the last strand. -/
theorem glueLast_castSucc (j i : Fin n) :
    glueLast j i.castSucc = (i, if i = j then 1 else 0) := by
  unfold glueLast
  rw [Fin.lastCases_castSucc]

/-- Different strands become different pieces. -/
theorem glueLast_injective (j : Fin n) : Function.Injective (glueLast j) := by
  intro c c' h
  induction c using Fin.lastCases with
  | last =>
    induction c' using Fin.lastCases with
    | last => rfl
    | cast i =>
      rw [glueLast_last, glueLast_castSucc] at h
      have h1 : j = i := congrArg Prod.fst h
      have h2 : 0 = if i = j then 1 else 0 := congrArg Prod.snd h
      rw [if_pos h1.symm] at h2
      exact absurd h2 Nat.zero_ne_one
  | cast i =>
    induction c' using Fin.lastCases with
    | last =>
      rw [glueLast_last, glueLast_castSucc] at h
      have h1 : i = j := congrArg Prod.fst h
      have h2 : (if i = j then 1 else 0) = 0 := congrArg Prod.snd h
      rw [if_pos h1] at h2
      exact absurd h2 Nat.one_ne_zero
    | cast i' =>
      rw [glueLast_castSucc, glueLast_castSucc] at h
      rw [show i = i' from congrArg Prod.fst h]

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {τ : Equiv.Perm (Fin (n + 1))} {π : Equiv.Perm (Fin n)}
  {a : Fin n}

/-- **The closure of a stabilised product.**  Let the cycles of the permutation `τ` of `n + 1`
strands be those of the permutation `π` of the first `n` strands with the last strand put in
after the strand `a`, and let `π'` be the permutation `π` on `n + 1` strands.  The closure along
`τ` of an element `u` on the first `n` strands, with a last strand added, times an element `z`
with its strands permuted by `π'` is the closure along `π` of `u` times the element got from `z`
by gluing the last strand below the strand `a`, with its strands permuted by `π`. -/
theorem closurePerm_pull_addLast_mul
    (h1 : ∀ x : Fin n, x ≠ a → τ x.castSucc = (π x).castSucc)
    (h2 : τ a.castSucc = Fin.last n) (h3 : τ (Fin.last n) = (π a).castSucc)
    {π' : Equiv.Perm (Fin (n + 1))} (hπ' : ∀ i : Fin n, π' i.castSucc = (π i).castSucc)
    (x₀ : Fin (n + 1)) (x₁ : Fin n) (u : ChordAlgebra R (Fin n))
    (z : ChordAlgebra R (Fin (n + 1))) :
    closurePerm R τ x₀
        (pull R (BraidRep.addLast n) u * pull R (fun c => some (π'.symm c)) z) =
      closurePerm R π x₁
        (u * pull R (fun k => some (π.symm k)) (glue R (glueLast a) (fun _ => false) z)) := by
  have hlast : π' (Fin.last n) = Fin.last n := by
    induction hc : π' (Fin.last n) using Fin.lastCases with
    | last => rfl
    | cast k =>
      have : π' (π.symm k).castSucc = π' (Fin.last n) := by
        rw [hπ', Equiv.apply_symm_apply, hc]
      exact absurd (π'.injective this) (Fin.castSucc_lt_last _).ne
  have hp := glueLast_injective (π a)
  rw [closurePerm_eq_closurePerm_glue R h1 h2 h3 hp (fun i => by rw [glueLast_castSucc])
    (Or.inl ⟨by rw [glueLast_last], by
      rw [glueLast_last, glueLast_castSucc, if_pos rfl]
      exact Nat.zero_lt_one⟩) x₀ x₁]
  congr 1
  have hS : ∀ b ∈ {c : Fin (n + 1) | BraidRep.addLast n c ≠ none},
      (fun _ : Fin (n + 1) => false) b = false ∧
        ∀ c, c ≠ b → (glueLast (π a) c).1 = (glueLast (π a) b).1 →
          (glueLast (π a) c).2 < (glueLast (π a) b).2 := by
    intro b hb
    refine ⟨rfl, fun c hcb hc => ?_⟩
    induction b using Fin.lastCases with
    | last => exact absurd (BraidRep.addLast_last n) hb
    | cast b =>
      induction c using Fin.lastCases with
      | last =>
        rw [glueLast_last, glueLast_castSucc] at hc ⊢
        have e : π a = b := hc
        rw [if_pos e.symm]
        exact Nat.zero_lt_one
      | cast c =>
        rw [glueLast_castSucc, glueLast_castSucc] at hc
        have e : c = b := hc
        exact absurd (by rw [e]) hcb
  have hadd : ∀ (c : Fin (n + 1)) (b : Fin n), BraidRep.addLast n c = some b ↔
      b.castSucc = c := by
    intro c b
    induction c using Fin.lastCases with
    | last =>
      rw [BraidRep.addLast_last]
      exact ⟨fun h => absurd h (Option.some_ne_none b).symm,
        fun h => absurd h (Fin.castSucc_lt_last b).ne⟩
    | cast c =>
      rw [BraidRep.addLast_castSucc, Option.some_inj]
      exact ⟨fun h => by rw [h], fun h => (Fin.castSucc_injective n h).symm⟩
  have e1 : glue R (glueLast (π a)) (fun _ => false) (pull R (BraidRep.addLast n) u) = u := by
    rw [glue_pull_of_injective hadd hp]
    exact glue_eq_self_of_mem_supportedOn (hp.comp (Fin.castSucc_injective n))
      (fun b _ => ⟨by rw [Function.comp_apply, glueLast_castSucc], rfl⟩)
      (mem_supportedOn_univ u)
  have e2 : (fun c => glueLast (π a) (π' c)) =
      fun c => (π (glueLast a c).1, (glueLast a c).2) := by
    funext c
    induction c using Fin.lastCases with
    | last => rw [hlast, glueLast_last, glueLast_last]
    | cast i =>
      rw [hπ', glueLast_castSucc, glueLast_castSucc]
      by_cases hia : i = a
      · rw [if_pos hia, if_pos (by rw [hia])]
      · rw [if_neg hia, if_neg (fun h => hia (π.injective h))]
  rw [glue_mul_of_last hp hS (pull_mem_supportedOn _ u), e1,
    glue_pull_of_injective (e := π')
      (fun k i => by rw [Option.some_inj, Equiv.symm_apply_eq]; exact eq_comm) hp,
    pull_glue_of_injective (e := π)
      (fun k i => by rw [Option.some_inj, Equiv.symm_apply_eq]; exact eq_comm)
      (glueLast_injective a), e2]

end ChordAlgebra

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {τ : Equiv.Perm (Fin (n + 1))} {π : Equiv.Perm (Fin n)}
  {a : Fin n}

/-- **The closure of a stabilised product, for formal sums.**  Let the cycles of the permutation
`τ` of `n + 1` strands be those of the permutation `π` of the first `n` strands with the last
strand put in after the strand `a`, and let `π'` be the permutation `π` on `n + 1` strands.  The
closure along `τ` of the term of degree `k` of `A` with a last strand added times `π'.Z` is the
closure along `π` of the term of degree `k` of `A` times `π.G Z`, where `G` glues the last strand
below the strand `a`. -/
theorem closurePerm_component_addStrand_mul
    (h1 : ∀ x : Fin n, x ≠ a → τ x.castSucc = (π x).castSucc)
    (h2 : τ a.castSucc = Fin.last n) (h3 : τ (Fin.last n) = (π a).castSucc)
    {π' : Equiv.Perm (Fin (n + 1))} (hπ' : ∀ i : Fin n, π' i.castSucc = (π i).castSucc)
    (x₀ : Fin (n + 1)) (x₁ : Fin n) (A : CompletedChordAlgebra R (Fin n))
    (Z : CompletedChordAlgebra R (Fin (n + 1))) (k : ℕ) :
    ChordAlgebra.closurePerm R τ x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) k
          (addStrand R (Fin.last n) A * permute R π' Z)) =
      ChordAlgebra.closurePerm R π x₁
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
          (A * permute R π (glue R (glueLast a) (fun _ => false) Z))) := by
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) q.1
      (addStrand R (Fin.last n) A) =
      ChordAlgebra.pull R (BraidRep.addLast n)
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) q.1 A) := by
    rw [BraidRep.addLast_eq]
    exact component_pull R _ _ _
  have e2 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) q.2
      (permute R π' Z) =
      ChordAlgebra.pull R (fun c => some (π'.symm c))
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) q.2 Z) :=
    component_pull R _ _ _
  have e3 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) q.2
      (permute R π (glue R (glueLast a) (fun _ => false) Z)) =
      ChordAlgebra.pull R (fun c => some (π.symm c))
        (ChordAlgebra.glue R (glueLast a) (fun _ => false)
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) q.2 Z)) := by
    rw [← component_glue]
    exact component_pull R _ _ _
  rw [e1, e2, e3]
  exact ChordAlgebra.closurePerm_pull_addLast_mul R h1 h2 h3 hπ' x₀ x₁ _ _

end CompletedChordAlgebra

namespace BraidRep

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The closure of the image of a stabilised braid.**  Let `β` be a braid on `n` strands and
`γ` a braid on `n + 1` strands whose permutation exchanges the two last strands, and let `C` be
an element that the permutations of the strands fix.  For the braid representation of an
associator, the closure along the permutation of `β γ` of the term of degree `k` of the image of
`β γ` times `C` is the closure along the permutation of `β` of the term of degree `k` of the
image of `β` times the element got from the image of `γ` times `C` by gluing the last strand
below the strand before it, with its strands permuted as `β` permutes them. -/
theorem closurePerm_component_braidRep_inclSucc_mul (h : IsAssociator R Φ) (β : BraidGroup n)
    (i : Fin n) (hi : i.val + 1 = n) (γ : BraidGroup (n + 1))
    (hγ : toPerm (n + 1) γ = adjSwap (n + 1) i) {C : CompletedChordAlgebra R (Fin (n + 1))}
    (hC : ∀ s : Equiv.Perm (Fin (n + 1)), permute R s C = C) (x₀ : Fin (n + 1)) (x₁ : Fin n)
    (k : ℕ) :
    ChordAlgebra.closurePerm R (toPerm (n + 1) (inclSucc n β * γ)) x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (n + 1))) k
          ((braidRep h (n + 1) (inclSucc n β * γ)).left.val * C)) =
      ChordAlgebra.closurePerm R (toPerm n β) x₁
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
          ((braidRep h n β).left.val *
            permute R (toPerm n β)
              (glue R (glueLast i) (fun _ => false) ((braidRep h (n + 1) γ).left.val * C)))) := by
  obtain ⟨h1, h2, h3⟩ := toPerm_inclSucc_mul_adjSwap β i hi
  have hr : (braidRep h (n + 1) (inclSucc n β)).right = toPerm (n + 1) (inclSucc n β) :=
    right_braidRepOfPair h.isBraidingPair (n + 1) _
  have e : ((braidRep h (n + 1) (inclSucc n β * γ)).left.val : CompletedChordAlgebra R _) * C =
      addStrand R (Fin.last n) (braidRep h n β).left.val *
        permute R (toPerm (n + 1) (inclSucc n β)) ((braidRep h (n + 1) γ).left.val * C) := by
    rw [map_mul (permute R _), hC, ← mul_assoc, ← left_braidRep_inclSucc h n β, ← hr, map_mul]
    rfl
  rw [e, map_mul (toPerm (n + 1)), hγ]
  exact closurePerm_component_addStrand_mul R h1 h2 h3 (toPerm_inclSucc_castSucc n β) x₀ x₁ _ _ k

end BraidRep

end StrandChord
