import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.Sorted
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.SortedWord

/-!
# Sorted words span modulo shorter sequences

Level diagrams of the upward strands beside those of the downward strands, times circles at the
right, are combinations of sorted words.

## Main statements

* `Canon.CategorifiedQuantumGroup.sortedSpanning`
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X}

namespace CategorifiedQuantumGroup

open SignedIndex Generator
open GradedTwoQuiver hiding degree source target

variable {x y z : SignedSequence I} {a b : (quiver R).DiagramAlgebra k}

variable (k R) in
/-- The combinations of sorted words. -/
abbrev sortedWords (x y : SignedSequence I) : Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k {a | SortedWord k R x y a}

lemma mul_mem_sortedWords (ha : a ∈ sortedWords k R x y) (hb : b ∈ sortedWords k R y z) :
    a * b ∈ sortedWords k R x z := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, hu, _, hv, rfl⟩
  exact SortedWord.mul hu hv

lemma whisker_mem_sortedWords_of_pos {p p' : List I} (q : List I)
    (ha : a ∈ levelDiagrams k R (p.map pos) (p'.map pos)) :
    (quiver R).whisker k [] (q.map neg) a ∈
      sortedWords k R (sortedSequence p q) (sortedSequence p' q) := by
  let M : SignedSequence I → SignedSequence I → Submodule k ((quiver R).DiagramAlgebra k) :=
    fun x y => ⨅ (p : List I) (p' : List I) (_ : x = p.map pos) (_ : y = p'.map pos),
      (sortedWords k R (sortedSequence p q) (sortedSequence p' q)).comap
        ((quiver R).whisker k [] (q.map neg)).toLinearMap
  have h := levelDiagrams_le_of_slice (M := M) ?_ ?_ ha
  · simpa using (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h p) p'
  · intro x
    simp only [M, Submodule.mem_iInf, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_one]
    intro p p' h₁ h₂
    obtain rfl : p = p' := List.map_injective_iff.2 (fun _ _ h => SignedIndex.pos.inj h) (h₁ ▸ h₂)
    exact Submodule.subset_span (.one p q)
  · intro l g r y a hg ha
    simp only [M, Submodule.mem_iInf, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul,
      whisker_slice, List.nil_append] at ha ⊢
    intro p p' h₁ h₂
    rw [List.append_assoc] at h₁
    obtain ⟨p₁, e, rfl, rfl, he⟩ := List.map_eq_append_iff.1 h₁.symm
    obtain ⟨m, p₂, rfl, hm, rfl⟩ := List.map_eq_append_iff.1 he
    cases g with
    | dot s =>
      obtain ⟨i, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hm
      refine mul_mem_sortedWords (Submodule.subset_span ?_)
        (ha (p₁ ++ i :: p₂) p' (by simp [Generator.target]) h₂)
      simpa using SortedWord.dotUp (k := k) (R := R) p₁ i p₂ q
    | crossUp i j =>
      obtain rfl : m = [i, j] :=
        List.map_injective_iff.2 (fun _ _ h => SignedIndex.pos.inj h) hm
      refine mul_mem_sortedWords (Submodule.subset_span ?_)
        (ha (p₁ ++ j :: i :: p₂) p' (by simp [Generator.target]) h₂)
      simpa using SortedWord.crossUp (k := k) (R := R) p₁ i j p₂ q
    | crossDown i j => rcases m with - | ⟨c, - | ⟨d, m⟩⟩ <;> simp [Generator.source] at hm
    | cup s => simp [Generator.source, Generator.target] at hg
    | cap s => simp [Generator.source, Generator.target] at hg

lemma whisker_mem_sortedWords_of_neg {q q' : List I} (p : List I)
    (ha : a ∈ levelDiagrams k R (q.map neg) (q'.map neg)) :
    (quiver R).whisker k (p.map pos) [] a ∈
      sortedWords k R (sortedSequence p q) (sortedSequence p q') := by
  let M : SignedSequence I → SignedSequence I → Submodule k ((quiver R).DiagramAlgebra k) :=
    fun x y => ⨅ (q : List I) (q' : List I) (_ : x = q.map neg) (_ : y = q'.map neg),
      (sortedWords k R (sortedSequence p q) (sortedSequence p q')).comap
        ((quiver R).whisker k (p.map pos) []).toLinearMap
  have h := levelDiagrams_le_of_slice (M := M) ?_ ?_ ha
  · simpa using (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h q) q'
  · intro x
    simp only [M, Submodule.mem_iInf, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_one]
    intro q q' h₁ h₂
    obtain rfl : q = q' := List.map_injective_iff.2 (fun _ _ h => SignedIndex.neg.inj h) (h₁ ▸ h₂)
    exact Submodule.subset_span (.one p q)
  · intro l g r y a hg ha
    simp only [M, Submodule.mem_iInf, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul,
      whisker_slice, List.append_nil] at ha ⊢
    intro q q' h₁ h₂
    rw [List.append_assoc] at h₁
    obtain ⟨q₁, e, rfl, rfl, he⟩ := List.map_eq_append_iff.1 h₁.symm
    obtain ⟨m, q₂, rfl, hm, rfl⟩ := List.map_eq_append_iff.1 he
    cases g with
    | dot s =>
      obtain ⟨i, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hm
      refine mul_mem_sortedWords (Submodule.subset_span ?_)
        (ha (q₁ ++ i :: q₂) q' (by simp [Generator.target]) h₂)
      simpa using SortedWord.dotDown (k := k) (R := R) p q₁ i q₂
    | crossDown i j =>
      obtain rfl : m = [i, j] :=
        List.map_injective_iff.2 (fun _ _ h => SignedIndex.neg.inj h) hm
      refine mul_mem_sortedWords (Submodule.subset_span ?_)
        (ha (q₁ ++ j :: i :: q₂) q' (by simp [Generator.target]) h₂)
      simpa using SortedWord.crossDown (k := k) (R := R) p q₁ i j q₂
    | crossUp i j => rcases m with - | ⟨c, - | ⟨d, m⟩⟩ <;> simp [Generator.source] at hm
    | cup s => simp [Generator.source, Generator.target] at hg
    | cap s => simp [Generator.source, Generator.target] at hg

lemma whisker_circles_mem_sortedWords (p q : List I) (hb : b ∈ circles k R) :
    (quiver R).whisker k (sortedSequence p q) [] b ∈
      sortedWords k R (sortedSequence p q) (sortedSequence p q) := by
  induction hb using Algebra.adjoin_induction with
  | mem e he =>
    obtain ⟨⟨t, m⟩, rfl⟩ := he
    exact Submodule.subset_span (.circle p q t m)
  | algebraMap c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span (.one p q))
  | add e e' _ _ he he' => rw [map_add]; exact add_mem he he'
  | mul e e' _ _ he he' => rw [map_mul]; exact mul_mem_sortedWords he he'

variable {P : KLRParameters D k} [P.IsCyclic]

variable (R P) in
/-- Modulo diagrams through shorter sequences sorted words span the diagrams between sorted
sequences. -/
theorem sortedSpanning (lam : X) : SortedSpanning R P lam := by
  intro p q p' q' hp hq
  refine (diagrams_le_sortedSpan R P _ lam p q p' q' rfl
    (by rw [hp.length_eq, hq.length_eq])).trans (sup_le_sup (Submodule.span_le.2 ?_) le_rfl)
  rintro _ ⟨u, hu, v, hv, b, hb, rfl⟩
  exact mul_mem_sortedWords (mul_mem_sortedWords (whisker_mem_sortedWords_of_pos q hu)
    (whisker_mem_sortedWords_of_neg p' hv)) (whisker_circles_mem_sortedWords p' q' hb)

end CategorifiedQuantumGroup

end Canon

end
