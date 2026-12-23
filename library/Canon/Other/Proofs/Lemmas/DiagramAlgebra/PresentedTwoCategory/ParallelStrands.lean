import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence
import Canon.Other.Proofs.Lemmas.Algebra.NilHecke
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Diagrams
import Mathlib.Data.Nat.Choose.Basic

/-!
# Parallel strands of one label in a presented linear 2-category

A dot on a strand of a label `l` and a crossing of two such strands that satisfy the nilHecke
relations locally do so on any number of parallel strands. The staircase of dots followed by the
longest word in the crossings is then idempotent, and of degree zero when the degree of the
crossing is opposite to that of the dot.
-/

noncomputable section

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

namespace GradedTwoQuiver

variable (Q : GradedTwoQuiver.{w} L X Γ) (k) (l : L) (g : Q.Gen)

/-- The generator `g` on the strands in the positions `a`, …, `a + n - 1` among `m` strands of
label `l`, and zero when there are no such strands. -/
def onStrands (n m a : ℕ) : Q.DiagramAlgebra k :=
  if a + n ≤ m then Q.slice k (List.replicate a l) g (List.replicate (m - n - a) l) else 0

/-- The staircase of the dots `d` followed by the longest word in the crossings `c` on `m` strands
of label `l`. -/
def staircaseLongest (d c : Q.Gen) (m : ℕ) : Q.DiagramAlgebra k :=
  staircase (Q.onStrands k l d 1 m) m * longestWord (Q.onStrands k l c 2 m) m

end GradedTwoQuiver

namespace TwoPresentation

open GradedTwoQuiver

variable (S : TwoPresentation.{w} k L X Γ) (l : L) (d c : S.quiver.Gen)

/-- The dot `d` and the crossing `c` of strands of label `l` satisfy the nilHecke relations at
every object. -/
structure IsNilHeckeStrand : Prop where
  source_dot : S.quiver.source d = [l]
  target_dot : S.quiver.target d = [l]
  source_cross : S.quiver.source c = [l, l]
  target_cross : S.quiver.target c = [l, l]
  sq : ∀ x, S.Congr x [l, l] [l, l] (S.quiver.slice k [] c [] * S.quiver.slice k [] c []) 0
  braid : ∀ x, S.Congr x [l, l, l] [l, l, l]
    (S.quiver.slice k [] c [l] * S.quiver.slice k [l] c [] * S.quiver.slice k [] c [l])
    (S.quiver.slice k [l] c [] * S.quiver.slice k [] c [l] * S.quiver.slice k [l] c [])
  dot_cross : ∀ x, S.Congr x [l, l] [l, l]
    (S.quiver.slice k [] d [l] * S.quiver.slice k [] c [] -
      S.quiver.slice k [] c [] * S.quiver.slice k [l] d []) 1
  cross_dot : ∀ x, S.Congr x [l, l] [l, l]
    (S.quiver.slice k [] c [] * S.quiver.slice k [] d [l] -
      S.quiver.slice k [l] d [] * S.quiver.slice k [] c []) 1

variable {S} {l} {d c}

lemma replicate_append_replicate_append (l : L) (a b : ℕ) (r : List L) :
    List.replicate a l ++ (List.replicate b l ++ r) = List.replicate (a + b) l ++ r := by
  rw [← List.append_assoc, List.replicate_add]

lemma replicate_append_one (l : L) (a : ℕ) :
    List.replicate a l ++ [l] = l :: List.replicate a l := by
  rw [← List.replicate_succ', List.replicate_succ]

/-- A generator between parallel strands, placed among parallel strands, is an endomorphism. -/
lemma onStrands_mem {g : S.quiver.Gen} {n : ℕ} (hs : S.quiver.source g = List.replicate n l)
    (ht : S.quiver.target g = List.replicate n l) (m a : ℕ) :
    S.quiver.onStrands k l g n m a ∈ S.endDiagrams (List.replicate m l) := by
  unfold GradedTwoQuiver.onStrands
  split
  · have h := slice_mem_diagrams (k := k) (Q := S.quiver) (List.replicate a l) g
      (List.replicate (m - n - a) l)
    simp only [hs, ht, List.replicate_append_replicate,
      show a + n + (m - n - a) = m by omega] at h
    exact h
  · exact zero_mem _

/-- A relation between endomorphisms of `b` parallel strands, placed among `m` strands. -/
lemma congr_among {lam : X} {m a b e : ℕ} (h : a + b + e = m) {p q : S.quiver.DiagramAlgebra k}
    (hpq : ∀ x, S.Congr x (List.replicate b l) (List.replicate b l) p q) :
    S.Congr lam (List.replicate m l) (List.replicate m l)
      (S.quiver.whisker k (List.replicate a l) (List.replicate e l) p)
      (S.quiver.whisker k (List.replicate a l) (List.replicate e l) q) := by
  have := (hpq (lam + S.quiver.pathWeight (List.replicate e l))).whisker
    (List.replicate a l) (List.replicate e l)
  rwa [List.replicate_append_replicate, List.replicate_append_replicate, h] at this

/-- Two distant generators on parallel strands commute. -/
lemma commute_among {lam : X} {m a b n b' : ℕ} {g g' : S.quiver.Gen}
    (hb : S.quiver.source g = List.replicate b l) (hb' : S.quiver.target g = List.replicate b l)
    (hg : S.quiver.source g' = List.replicate b' l)
    (hg' : S.quiver.target g' = List.replicate b' l) (hn : a + b + n + b' ≤ m) :
    S.Congr lam (List.replicate m l) (List.replicate m l)
      (S.quiver.onStrands k l g b m a * S.quiver.onStrands k l g' b' m (a + b + n))
      (S.quiver.onStrands k l g' b' m (a + b + n) * S.quiver.onStrands k l g b m a) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := slide (S := S) (lam := lam) (u := List.replicate a l) (m := List.replicate n l)
    (v := List.replicate e l) (slice_mem_diagrams (k := k) (Q := S.quiver) [] g [])
    (slice_mem_diagrams (k := k) (Q := S.quiver) [] g' [])
  simpa [GradedTwoQuiver.onStrands, whisker_slice, hb, hb', hg, hg',
    List.replicate_append_replicate, replicate_append_replicate_append, ← add_assoc,
    show a + b ≤ a + b + n + b' + e by omega,
    show a + b + n + b' + e - b - a = n + b' + e by omega,
    show a + b + n + b' + e - b' - (a + b + n) = e by omega] using h

namespace IsNilHeckeStrand

variable (h : S.IsNilHeckeStrand l d c)

include h

/-- The dots on parallel strands are endomorphisms. -/
lemma dot_mem (m a : ℕ) :
    S.quiver.onStrands k l d 1 m a ∈ S.endDiagrams (List.replicate m l) :=
  onStrands_mem h.source_dot h.target_dot m a

/-- The crossings of parallel strands are endomorphisms. -/
lemma cross_mem (m a : ℕ) :
    S.quiver.onStrands k l c 2 m a ∈ S.endDiagrams (List.replicate m l) :=
  onStrands_mem h.source_cross h.target_cross m a

/-- On `m` parallel strands the dots and crossings satisfy the nilHecke relations. -/
lemma nilHeckeRelations (lam : X) (m : ℕ) :
    NilHeckeRelations (A := S.EndRing lam (List.replicate m l)) m
      (fun a => S.toEndRing lam _ ⟨_, h.cross_mem m a⟩)
      (fun a => S.toEndRing lam _ ⟨_, h.dot_mem m a⟩) where
  sq a ha := by
    have hq := congr_among (lam := lam) (a := a) (b := 2) (e := m - 2 - a) (m := m) (by omega)
      h.sq
    refine (map_mul _ _ _).symm.trans (((toEndRing_eq_iff _).2 ?_).trans (map_zero _))
    simpa [GradedTwoQuiver.onStrands, show a + 2 ≤ m by omega, whisker_slice] using hq
  braid a ha := by
    have hq := congr_among (lam := lam) (a := a) (b := 3) (e := m - 3 - a) (m := m) (by omega)
      h.braid
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    simpa [GradedTwoQuiver.onStrands, show a + 2 ≤ m by omega, show a + 1 + 2 ≤ m by omega,
      whisker_slice, show m - 2 - a = m - 3 - a + 1 by omega,
      show m - 2 - (a + 1) = m - 3 - a by omega, List.replicate_succ, replicate_append_one]
      using hq
  far a b hab hb := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show a + 2 ≤ b by omega)
    exact commute_among h.source_cross h.target_cross h.source_cross h.target_cross (by omega)
  dots a b ha hb := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ b by omega)
      exact commute_among h.source_dot h.target_dot h.source_dot h.target_dot (by omega)
    · exact Congr.refl _
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ a by omega)
      exact (commute_among h.source_dot h.target_dot h.source_dot h.target_dot (by omega)).symm
  dot_far a b ha hb hne hne' := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    rcases lt_or_ge b a with hlt | hge
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ a by omega)
      exact (commute_among h.source_dot h.target_dot h.source_cross h.target_cross
        (by omega)).symm
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show a + 2 ≤ b by omega)
      exact commute_among h.source_cross h.target_cross h.source_dot h.target_dot (by omega)
  dot_cross a ha := by
    have hq := congr_among (lam := lam) (a := a) (b := 2) (e := m - 2 - a) (m := m) (by omega)
      h.dot_cross
    rw [← map_mul, ← map_mul, ← map_sub]
    refine ((toEndRing_eq_iff _).2 ?_).trans (map_one _)
    simpa [GradedTwoQuiver.onStrands, show a + 2 ≤ m by omega, show a + 1 ≤ m by omega,
      show a + 1 + 1 ≤ m by omega, whisker_slice, show m - 1 - a = m - 2 - a + 1 by omega,
      show m - 1 - (a + 1) = m - 2 - a by omega, List.replicate_succ, replicate_append_one]
      using hq
  cross_dot a ha := by
    have hq := congr_among (lam := lam) (a := a) (b := 2) (e := m - 2 - a) (m := m) (by omega)
      h.cross_dot
    rw [← map_mul, ← map_mul, ← map_sub]
    refine ((toEndRing_eq_iff _).2 ?_).trans (map_one _)
    simpa [GradedTwoQuiver.onStrands, show a + 2 ≤ m by omega, show a + 1 ≤ m by omega,
      show a + 1 + 1 ≤ m by omega, whisker_slice, show m - 1 - a = m - 2 - a + 1 by omega,
      show m - 1 - (a + 1) = m - 2 - a by omega, List.replicate_succ, replicate_append_one]
      using hq

/-- The staircase followed by the longest word is idempotent. -/
lemma isIdempotent_staircaseLongest (lam : X) (m : ℕ) :
    S.Congr lam (List.replicate m l) (List.replicate m l)
      (S.quiver.staircaseLongest k l d c m * S.quiver.staircaseLongest k l d c m)
      (S.quiver.staircaseLongest k l d c m) := by
  set t := fun a => (⟨_, h.cross_mem m a⟩ : S.endDiagrams (List.replicate m l)) with ht
  set x := fun a => (⟨_, h.dot_mem m a⟩ : S.endDiagrams (List.replicate m l)) with hx
  have hN := h.nilHeckeRelations lam m
  have := (toEndRing_eq_iff _).1 (show
    S.toEndRing lam _ (staircase x m * longestWord t m * (staircase x m * longestWord t m)) =
      S.toEndRing lam _ (staircase x m * longestWord t m) by
    simp only [map_mul, map_longestWord, map_staircase, ht, hx]
    conv_lhs => rw [mul_assoc, ← mul_assoc (longestWord _ _) (staircase _ _),
      hN.longestWord_staircase_longestWord])
  have e₁ : ((staircase x m : S.endDiagrams (List.replicate m l)) :
      S.quiver.DiagramAlgebra k) = staircase (S.quiver.onStrands k l d 1 m) m :=
    map_staircase (S.endDiagrams (List.replicate m l)).val.toRingHom x m
  have e₂ : ((longestWord t m : S.endDiagrams (List.replicate m l)) :
      S.quiver.DiagramAlgebra k) = longestWord (S.quiver.onStrands k l c 2 m) m :=
    map_longestWord (S.endDiagrams (List.replicate m l)).val.toRingHom t m
  simp only [MulMemClass.coe_mul, e₁, e₂] at this
  exact this

/-- The staircase followed by the longest word has degree zero when the degree of the crossing is
opposite to that of the dot. -/
lemma staircaseLongest_mem {δ : Γ} (hd : ∀ μ, S.quiver.degree μ d = δ)
    (hc : ∀ μ, S.quiver.degree μ c = -δ) (μ : X) (m : ℕ) :
    S.quiver.staircaseLongest k l d c m ∈
      S.quiver.homogeneousDiagrams k μ (List.replicate m l) (List.replicate m l) 0 := by
  set w := List.replicate m l with hw
  have key : ∀ (g : S.quiver.Gen) (n : ℕ) (e : Γ), (∀ μ, S.quiver.degree μ g = e) →
      S.quiver.source g = List.replicate n l → S.quiver.target g = List.replicate n l →
      ∀ a, S.quiver.onStrands k l g n m a ∈ S.quiver.homogeneousDiagrams k μ w w e := by
    intro g n e he hs ht a
    unfold GradedTwoQuiver.onStrands
    split
    · rw [GradedTwoQuiver.homogeneousDiagrams, MonoidAlgebra.supported_eq_span_single]
      refine Submodule.subset_span ⟨FreeMonoid.of ⟨_, g, _⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [FreeMonoid.toList_of]
        refine ⟨?_, ?_⟩ <;>
          simp [IsDiagram, Slice.source, Slice.target, hs, ht, hw,
            List.replicate_append_replicate] <;> omega
      · simp [diagramDegree, Slice.degree, he]
    · exact zero_mem _
  have hx := key d 1 δ hd h.source_dot h.target_dot
  have ht := key c 2 (-δ) hc h.source_cross h.target_cross
  have hD : ∀ j : ℕ, descendingWord (S.quiver.onStrands k l c 2 m) j ∈
      S.quiver.homogeneousDiagrams k μ w w (j • -δ) := by
    intro j
    induction j with
    | zero => simpa [descendingWord] using one_mem_homogeneousDiagrams (k := k) μ w
    | succ j ih => exact mul_mem_homogeneousDiagrams (ht j) ih (succ_nsmul' _ _).symm
  have hW : ∀ j : ℕ, longestWord (S.quiver.onStrands k l c 2 m) j ∈
      S.quiver.homogeneousDiagrams k μ w w (j.choose 2 • -δ) := by
    intro j
    induction j with
    | zero => simpa [longestWord] using one_mem_homogeneousDiagrams (k := k) μ w
    | succ j ih =>
      refine mul_mem_homogeneousDiagrams ih (hD j) ?_
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm j, add_nsmul]
  have hp : ∀ j : ℕ, initialProduct (S.quiver.onStrands k l d 1 m) j ∈
      S.quiver.homogeneousDiagrams k μ w w (j • δ) := by
    intro j
    induction j with
    | zero => simpa [initialProduct] using one_mem_homogeneousDiagrams (k := k) μ w
    | succ j ih => exact mul_mem_homogeneousDiagrams ih (hx j) (succ_nsmul _ _).symm
  have hP : ∀ j : ℕ, staircase (S.quiver.onStrands k l d 1 m) j ∈
      S.quiver.homogeneousDiagrams k μ w w (j.choose 2 • δ) := by
    intro j
    induction j with
    | zero => simpa [staircase] using one_mem_homogeneousDiagrams (k := k) μ w
    | succ j ih =>
      refine mul_mem_homogeneousDiagrams (hp j) ih ?_
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_nsmul]
  exact mul_mem_homogeneousDiagrams (hP m) (hW m) (by simp)

end IsNilHeckeStrand

end TwoPresentation

end Canon
