/-
Gluing series of chord diagrams that are drawn on strands of their own.
-/
import Canon.Lemmas.StrandChord.ElementaryTangle
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.ReverseStrands

/-!
# Series drawn on strands of their own, glued on top of each other

A series of chord diagrams on `n` strands is drawn on other strands, some of them reversed.  When
three such series are drawn on different strands and these strands are glued end to end into `n`
strands, those of the first series on top and those of the last one at the bottom, each reversed
strand being turned back, the result is the product of the three series, with their strands
permuted as they lie on the glued strands.

## Main results

* `ComplementaryLemmas.StackedCrossings.glue_placed_mul`.
-/

namespace ComplementaryLemmas

namespace StackedCrossings

open StrandChord StrandChord.CompletedChordAlgebra StrandChord.ElementaryTangle

variable {ι : Type} [DecidableEq ι] {n : ℕ}

/-- Permuting the strands is gluing them without joining any two. -/
theorem permute_eq_glue (σ : Equiv.Perm (Fin n)) (c : ℕ) (x : CompletedChordAlgebra ℂ (Fin n)) :
    permute ℂ σ x = glue ℂ (fun a => (σ a, c)) (fun _ => false) x := by
  have h := glue_pull_of_injective (R := ℂ) (e := σ) (f := fun a => some (σ.symm a))
    (fun a b => by rw [Option.some_inj, Equiv.symm_apply_eq]; exact eq_comm)
    (p := fun a : Fin n => (a, c)) (fun _ _ h => (Prod.mk.inj h).1) (fun _ => false) x
  rwa [glue_self] at h

/-- The series `x` on `n` strands, with the strands of the set `rev` reversed, drawn on the strands
`e 0, …, e (n - 1)`. -/
noncomputable def placed (e : Fin n → ι) (rev : Finset (Fin n)) (x : CompletedChordAlgebra ℂ (Fin n)) :
    CompletedChordAlgebra ℂ ι :=
  glue ℂ (fun a => (e a, 0)) (fun _ => false) (reverseStrands rev x)

/-- The chords of a series drawn on the strands `e a` end on these strands. -/
theorem supportedOn_placed {e : Fin n → ι} (he : Function.Injective e) (rev : Finset (Fin n))
    (x : CompletedChordAlgebra ℂ (Fin n)) : SupportedOn ℂ (Set.range e) (placed e rev x) := by
  intro d
  rw [placed, component_glue, ← Set.image_univ]
  exact ChordAlgebra.glue_mem_supportedOn (fun a b h => he (Prod.mk.inj h).1) _
    (ChordAlgebra.mem_supportedOn_univ _)

/-- Gluing the strands of a series back into `n` strands, the reversed ones turned again, permutes
the strands of the series. -/
theorem glue_placed {e : Fin n → ι} (he : Function.Injective e) {p : ι → Fin n × ℕ}
    (hp : Function.Injective p) {r : ι → Bool} {rev : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {c : ℕ} (h : ∀ a, p (e a) = (σ a, c) ∧ r (e a) = decide (a ∈ rev))
    (x : CompletedChordAlgebra ℂ (Fin n)) : glue ℂ p r (placed e rev x) = permute ℂ σ x := by
  have hσ : Function.Injective fun a => (σ a, c) := fun a b h => σ.injective (Prod.mk.inj h).1
  have he0 : Function.Injective fun a => (e a, 0) := fun a b h => he (Prod.mk.inj h).1
  rw [placed, reverseStrands_apply, permute_eq_glue σ c,
    glue_glue ℂ he0 hp (fun _ => false) r hσ (t := fun a => decide (a ∈ rev))
      (fun a => (congrArg Prod.fst (h a).1).symm) (fun a b _ h => absurd h (lt_irrefl _))
      (fun a => by rw [Bool.false_xor, (h a).2]),
    glue_glue ℂ (fun _ _ h => (Prod.mk.inj h).1) hσ _ _ hσ (t := fun _ => false) (fun _ => rfl)
      (fun a b _ h => absurd h (lt_irrefl _)) (fun a => (Bool.xor_self _).symm)]

/-- **Gluing three series on top of each other**, each drawn on strands of its own. -/
theorem glue_placed_mul {e : Fin 3 → Fin n → ι} (he : ∀ i, Function.Injective (e i))
    {p : ι → Fin n × ℕ} (hp : Function.Injective p) {r : ι → Bool} {rev : Fin 3 → Finset (Fin n)}
    {σ : Fin 3 → Equiv.Perm (Fin n)} {c : Fin 3 → ℕ} (hc : c 1 < c 0 ∧ c 2 < c 1)
    (h : ∀ i a, p (e i a) = (σ i a, c i) ∧ r (e i a) = decide (a ∈ rev i))
    (x : Fin 3 → CompletedChordAlgebra ℂ (Fin n)) :
    glue ℂ p r
        (placed (e 0) (rev 0) (x 0) * (placed (e 1) (rev 1) (x 1) * placed (e 2) (rev 2) (x 2))) =
      permute ℂ (σ 0) (x 0) * (permute ℂ (σ 1) (x 1) * permute ℂ (σ 2) (x 2)) := by
  have s := fun i => supportedOn_placed (he i) (rev i) (x i)
  have lt : ∀ i j, c j < c i → ∀ a b, (p (e j b)).2 < (p (e i a)).2 := fun i j hij a b => by
    rw [(h i a).1, (h j b).1]
    exact hij
  rw [glue_mul_of_supportedOn hp ?_ (s 0)
      (((s 1).mono Set.subset_union_left).mul ((s 2).mono Set.subset_union_right)),
    glue_mul_of_supportedOn hp ?_ (s 1) (s 2), glue_placed (he 0) hp (h 0),
    glue_placed (he 1) hp (h 1), glue_placed (he 2) hp (h 2)]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    exact Or.inl (lt 1 2 hc.2 a b)
  · rintro _ ⟨a, rfl⟩ _ (⟨b, rfl⟩ | ⟨b, rfl⟩) -
    · exact Or.inl (lt 0 1 hc.1 a b)
    · exact Or.inl (lt 0 2 (hc.2.trans hc.1) a b)

/-- A cup or a cap of the first two points has the element `1`, whatever its orientation. -/
theorem value_first_arc {m : ℕ} (rev : Finset (Fin (m + 1))) :
    value (cup (0 : Fin (m + 1)) rev) = (1 : CompletedChordAlgebra ℂ (Fin (m + 1))) ∧
      value (cap (0 : Fin (m + 1)) rev) = (1 : CompletedChordAlgebra ℂ (Fin (m + 1))) := by
  have inj : ∀ n : ℕ, Function.Injective fun c : Fin n => (c, 0) := fun _ _ _ h => (Prod.mk.inj h).1
  have e0 : arcPiece (0 : Fin (m + 1)) 0 = (0, 1) := rfl
  have e1 : ∀ j : Fin (m + 1), arcPiece (0 : Fin (m + 1)) j.succ = (j, 0) := fun j => by
    rw [arcPiece, Fin.castSucc_zero, if_neg (Fin.succ_ne_zero j), Fin.predAbove_zero_succ]
  have arc : Function.Injective (arcPiece (0 : Fin (m + 1))) := by
    intro s t h
    induction s using Fin.cases with
    | zero =>
      induction t using Fin.cases with
      | zero => rfl
      | succ j => exact absurd (Prod.mk.inj (e0.symm.trans (h.trans (e1 j)))).2 one_ne_zero
    | succ i =>
      induction t using Fin.cases with
      | zero => exact absurd (Prod.mk.inj ((e1 i).symm.trans (h.trans e0))).2 zero_ne_one
      | succ j => exact congrArg Fin.succ (Prod.mk.inj ((e1 i).symm.trans (h.trans (e1 j)))).1
  constructor
  · show reverseStrands rev (glue ℂ (arcPiece 0) (fun _ => false)
      (reverseStrand _ _ (uElement (0 : Fin (m + 1))))) = 1
    rw [uElement_zero, reverseStrand_eq_glue, glue_one (inj _), glue_one arc, reverseStrands_apply,
      glue_one (inj _)]
  · show reverseStrands rev (glue ℂ (arcPiece 0) (fun _ => false)
      (reverseStrand _ _ (vElement (0 : Fin (m + 1))))) = 1
    rw [vElement_zero, reverseStrand_eq_glue, glue_one (inj _), glue_one arc, reverseStrands_apply,
      glue_one (inj _)]

end StackedCrossings

end ComplementaryLemmas
