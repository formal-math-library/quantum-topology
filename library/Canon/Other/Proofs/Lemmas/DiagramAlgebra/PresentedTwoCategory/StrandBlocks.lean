import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeBlocks
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.DiagramSummand

/-!
# Products of the divided powers of a nilHecke strand

In an ungraded presented linear 2-category a dot and a crossing with the nilHecke relations on
strands of one label cut a summand out of each power of the label by the staircase followed by the
longest word. The composite of those on `a` and on `b` strands is `(a + b).choose a` copies of
that on `a + b` strands.

## Main definitions

* `Canon.TwoPresentation.IsNilHeckeStrand.strandSummand`

## Main statements

* `Canon.TwoPresentation.IsNilHeckeStrand.of_hcomp_strandSummand`
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

namespace TwoPresentation

open GradedTwoQuiver

variable {S : TwoPresentation.{w} k L X Γ} {l : L} {d c : S.quiver.Gen} {lam mu nu : X}

/-- Strands added on the right of parallel strands. -/
lemma whisker_replicate_right (g : S.quiver.Gen) {n a b p : ℕ} (hp : p + n ≤ a) :
    S.quiver.whisker k [] (List.replicate b l) (S.quiver.onStrands k l g n a p) =
      S.quiver.onStrands k l g n (a + b) p := by
  simp [GradedTwoQuiver.onStrands, hp, show p + n ≤ a + b by omega, whisker_slice,
    List.replicate_append_replicate, show a - n - p + b = a + b - n - p by omega]

/-- Strands added on the left of parallel strands. -/
lemma whisker_replicate_left (g : S.quiver.Gen) (n a b p : ℕ) :
    S.quiver.whisker k (List.replicate a l) [] (S.quiver.onStrands k l g n b p) =
      S.quiver.onStrands k l g n (a + b) (a + p) := by
  by_cases hp : p + n ≤ b
  · simp [GradedTwoQuiver.onStrands, hp, show a + p + n ≤ a + b by omega, whisker_slice,
      List.replicate_append_replicate, show a + b - n - (a + p) = b - n - p by omega]
  · simp [GradedTwoQuiver.onStrands, hp, show ¬a + p + n ≤ a + b by omega]

/-- The staircase followed by the longest word with strands added on the right. -/
lemma whisker_staircaseLongest_right (d c : S.quiver.Gen) (a b : ℕ) :
    S.quiver.whisker k [] (List.replicate b l) (S.quiver.staircaseLongest k l d c a) =
      staircase (S.quiver.onStrands k l d 1 (a + b)) a *
        longestWord (S.quiver.onStrands k l c 2 (a + b)) a := by
  rw [staircaseLongest, map_mul]
  exact congrArg₂ (· * ·)
    ((map_staircase (S.quiver.whisker k [] (List.replicate b l)).toRingHom _ a).trans
      (staircase_congr fun p hp => whisker_replicate_right d (by omega)))
    ((map_longestWord (S.quiver.whisker k [] (List.replicate b l)).toRingHom _ a).trans
      (longestWord_congr fun p hp => whisker_replicate_right c (by omega)))

/-- The staircase followed by the longest word with strands added on the left. -/
lemma whisker_staircaseLongest_left (d c : S.quiver.Gen) (a b : ℕ) :
    S.quiver.whisker k (List.replicate a l) [] (S.quiver.staircaseLongest k l d c b) =
      staircase (fun p => S.quiver.onStrands k l d 1 (a + b) (a + p)) b *
        longestWord (fun p => S.quiver.onStrands k l c 2 (a + b) (a + p)) b := by
  rw [staircaseLongest, map_mul]
  exact congrArg₂ (· * ·)
    ((map_staircase (S.quiver.whisker k (List.replicate a l) []).toRingHom _ b).trans
      (staircase_congr fun p _ => whisker_replicate_left d 1 a b p))
    ((map_longestWord (S.quiver.whisker k (List.replicate a l) []).toRingHom _ b).trans
      (longestWord_congr fun p _ => whisker_replicate_left c 2 a b p))

namespace IsNilHeckeStrand

variable (h : S.IsNilHeckeStrand l d c)
include h

/-- The staircase followed by the longest word, formed among the endomorphisms. -/
lemma endVal_staircaseLongest (m : ℕ) :
    endVal (S := S) (List.replicate m l)
        (staircase (fun a => ⟨_, h.dot_mem m a⟩) m *
          longestWord (fun a => ⟨_, h.cross_mem m a⟩) m) =
      S.quiver.staircaseLongest k l d c m := by
  rw [map_mul, map_staircase, map_longestWord]
  rfl

lemma staircaseLongest_mem_diagrams (m : ℕ) :
    S.quiver.staircaseLongest k l d c m ∈
      S.quiver.diagrams k (List.replicate m l) (List.replicate m l) := by
  rw [← h.endVal_staircaseLongest m]
  exact SetLike.coe_mem (staircase (A := S.endDiagrams _) (fun a => ⟨_, h.dot_mem m a⟩) m *
    longestWord (fun a => ⟨_, h.cross_mem m a⟩) m)

variable [Subsingleton Γ]

/-- The summand of the `m`-th power of the label cut out by the staircase and the longest word. -/
def strandSummand (m : ℕ) (hm : lam + S.quiver.pathWeight (List.replicate m l) = mu) :
    Completion S lam mu :=
  diagramSummand hm _ (h.staircaseLongest_mem_diagrams m) (h.isIdempotent_staircaseLongest lam m)

/-- The composite of the summands on `a` and on `b` strands is `(a + b).choose a` copies of that
on `a + b` strands. -/
theorem of_hcomp_strandSummand (a b : ℕ)
    (ha : mu + S.quiver.pathWeight (List.replicate a l) = nu)
    (hb : lam + S.quiver.pathWeight (List.replicate b l) = mu)
    (hab : lam + S.quiver.pathWeight (List.replicate (a + b) l) = nu) :
    K0.of (Completion.hcomp (h.strandSummand a ha) (h.strandSummand b hb)) =
      (a + b).choose a • K0.of (h.strandSummand (a + b) hab) := by
  classical
  let w := List.replicate (a + b) l
  let T : ℕ → S.endDiagrams w := fun p => ⟨_, h.cross_mem (a + b) p⟩
  let Y : ℕ → S.endDiagrams w := fun p => ⟨_, h.dot_mem (a + b) p⟩
  let φ := S.toEndRing lam w
  let G := staircase Y a * longestWord T a *
    (staircase (fun p => Y (a + p)) b * longestWord (fun p => T (a + p)) b)
  let E := staircase Y (a + b) * longestWord T (a + b)
  obtain ⟨u, v, huv, horth, hsum⟩ := (h.nilHeckeRelations lam (a + b)).exists_blockSplitting
  choose U hU using fun s => S.toEndRing_surjective lam w (u s)
  choose V hV using fun s => S.toEndRing_surjective lam w (v s)
  have eG : φ G = staircase (fun p => φ (Y p)) a * longestWord (fun p => φ (T p)) a *
      (staircase (fun p => φ (Y (a + p))) b * longestWord (fun p => φ (T (a + p))) b) := by
    simp only [G, map_mul, map_staircase, map_longestWord]
  have eE : φ E = staircase
      (fun p => φ (Y p)) (a + b) * longestWord (fun p => φ (T p)) (a + b) := by
    simp only [E, map_mul, map_staircase, map_longestWord]
  rw [← eG, ← eE] at huv
  rw [← eE] at horth
  rw [← eG] at hsum
  have val : ∀ {p q : S.endDiagrams w}, φ p = φ q →
      S.Congr lam w w (p : S.quiver.DiagramAlgebra k) q := fun e => (toEndRing_eq_iff S).1 e
  have valMul : ∀ {p q r : S.endDiagrams w}, φ (p * q) = φ r →
      S.Congr lam w w ((p : S.quiver.DiagramAlgebra k) * (q : S.quiver.DiagramAlgebra k)) r :=
    fun {p q r} e => by rw [← MulMemClass.coe_mul]; exact val e
  have hG2 : φ (G * G) = φ G := by
    rw [map_mul]
    nth_rw 1 [← hsum]
    rw [Finset.sum_mul, ← hsum]
    exact Finset.sum_congr rfl fun s _ => by rw [hsum, mul_assoc, (huv s).2.2.2]
  have hW := List.replicate_append_replicate (a := l) (n := a) (m := b)
  have hGval : S.quiver.whisker k [] (List.replicate b l) (S.quiver.staircaseLongest k l d c a) *
      S.quiver.whisker k (List.replicate a l) [] (S.quiver.staircaseLongest k l d c b) =
        (G : S.quiver.DiagramAlgebra k) := by
    show _ = endVal (S := S) w G
    simp only [G, map_mul, map_staircase, map_longestWord]
    rw [whisker_staircaseLongest_right, whisker_staircaseLongest_left]
    rfl
  have hGidem : S.Congr lam w w
      ((G : S.quiver.DiagramAlgebra k) * (G : S.quiver.DiagramAlgebra k)) G := valMul hG2
  have hmem : ∀ p : S.endDiagrams w, (p : S.quiver.DiagramAlgebra k) ∈ S.quiver.diagrams k w w :=
    fun p => p.2
  unfold strandSummand
  rw [of_hcomp_diagramSummand,
    of_diagramSummand_congr (hx' := hab) (he' := hmem G) (hee' := hGidem) hW (Congr.of_eq hGval)]
  refine (SplitK0.of_eq_sum Finset.univ
    (Y := fun _ => diagramSummand hab _ (h.staircaseLongest_mem_diagrams (a + b))
      (h.isIdempotent_staircaseLongest lam (a + b)))
    (fun s => diagramHom (U s : S.quiver.DiagramAlgebra k) (hmem (U s))
      (valMul (p := G) (q := U s) (by rw [map_mul, hU]; exact (huv s).1))
      (by
        rw [← h.endVal_staircaseLongest (a + b)]
        exact valMul (p := U s) (q := E) (by rw [map_mul, hU]; exact (huv s).2.1)))
    (fun s => diagramHom (V s : S.quiver.DiagramAlgebra k) (hmem (V s))
      (by
        rw [← h.endVal_staircaseLongest (a + b)]
        exact valMul (p := E) (q := V s) (by rw [map_mul, hV]; exact (huv s).2.2.1))
      (valMul (p := V s) (q := G) (by rw [map_mul, hV]; exact (huv s).2.2.2)))
    ?_ (fun s _ => ?_) (fun s _ s' _ hne => ?_)).trans ?_
  · rw [Finset.sum_congr rfl fun s _ => diagramHom_comp, ← diagramHom_self]
    refine diagramHom_sum Finset.univ ?_
    have := val (p := ∑ s, U s * V s) (q := G) (by
        simp only [map_sum, map_mul, hU, hV, φ]; exact hsum)
    simpa using this
  · rw [diagramHom_comp, ← diagramHom_self]
    refine diagramHom_congr ?_
    have := valMul (p := V s) (q := U s) (r := E) (by rw [map_mul, hU, hV, horth, if_pos rfl])
    exact this.trans (Congr.of_eq (h.endVal_staircaseLongest (a + b)))
  · rw [diagramHom_comp, ← diagramHom_zero]
    refine diagramHom_congr ?_
    exact valMul (p := V s) (q := U s') (r := 0) (by
        rw [map_mul, hU, hV, horth, if_neg hne, map_zero])
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
      Nat.choose_symm_add]
    rfl

end IsNilHeckeStrand

end TwoPresentation

end Canon

end
