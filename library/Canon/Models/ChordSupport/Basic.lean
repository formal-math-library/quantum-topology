/-
Chord diagrams on a support with line components, modulo the four-term relations: a model for the
tests of the space of chord diagrams on circles.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Kirchhoff

/-!
# Chord diagrams on lines and circles

The sources define the space of chord diagrams for any support of numbered oriented lines and
circles. The library's `ChordDiagram.Space` is the case of circles. This file gives the general
case by generators and relations, so that the tests of `ChordDiagram.Space` can state how it sits
among the spaces with lines.

A chord diagram on `k` numbered oriented components is recorded by a Gauss code, a family of `k`
words in which every name of a chord occurs twice. Two Gauss codes give the same diagram when they
differ by renaming the chords and by the choice of the starting points on the circles; on a line
there is no such choice. So the space of chord diagrams on a support whose components in `L` are
lines is spanned by the families of words, subject to: a family that is not a Gauss code is zero,
renaming, rotation of the words of the circles, and the four-term relations.

## Main definitions

* `ChordDiagram.supportRelations R k L`: the submodule of these relations.
* `ChordDiagram.SupportSpace R k L`: the space of chord diagrams on `k` components, lines for the
  indices in `L` and circles for the others.
* `ChordDiagram.SupportSpace.of R L w`: the class of a family of words.
* `ChordDiagram.SupportSpace.close`: closing some of the lines into circles.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ}

/-- The relations that define the space of chord diagrams on a support of `k` numbered oriented
components, lines for the indices in `L` and circles for the others, in the free module on the
families of `k` words: a family that is not a Gauss code is zero; renaming the letters by a map
that is injective on them gives the same element; rotating the word of a circle gives the same
element; and the four-term combinations `D₁ - D₂ + D₃ - D₄`, in which the free foot of a chord `b`
stands just before and just after each of the two feet of a chord `a`, are zero. -/
def supportRelations (R : Type*) [CommRing R] (k : ℕ) (L : Finset (Fin k)) :
    Submodule R ((Fin k → List ℕ) →₀ R) :=
  Submodule.span R
    ({x | ∃ w : Fin k → List ℕ, ¬ IsCode w ∧ x = single w 1} ∪
      {x | ∃ (w : Fin k → List ℕ) (f : ℕ → ℕ),
        (∀ c c' a b, a ∈ w c → b ∈ w c' → f a = f b → a = b) ∧
          x = single (fun c => (w c).map f) 1 - single w 1} ∪
      {x | ∃ (w : Fin k → List ℕ) (c : Fin k) (n : ℕ), c ∉ L ∧
        x = single (Function.update w c ((w c).rotate n)) 1 - single w 1} ∪
      {x | ∃ (w : Fin k → List ℕ) (a b : ℕ) (c₁ c₂ : Fin k) (i₁ i₂ : ℕ),
        IsCode (insertAt w c₁ i₁ b) ∧ IsCode (insertAfter w c₁ i₁ b) ∧
        IsCode (insertAt w c₂ i₂ b) ∧ IsCode (insertAfter w c₂ i₂ b) ∧
        (w c₁)[i₁]? = some a ∧ (w c₂)[i₂]? = some a ∧ (c₁, i₁) ≠ (c₂, i₂) ∧
          x = single (insertAt w c₁ i₁ b) 1 - single (insertAfter w c₁ i₁ b) 1
            + single (insertAt w c₂ i₂ b) 1 - single (insertAfter w c₂ i₂ b) 1})

/-- The space of chord diagrams over `R` on a support of `k` numbered oriented components, lines
for the indices in `L` and circles for the others: the free module on the families of `k` words
modulo the relations `supportRelations R k L`. -/
def SupportSpace (R : Type*) [CommRing R] (k : ℕ) (L : Finset (Fin k)) : Type _ :=
  ((Fin k → List ℕ) →₀ R) ⧸ supportRelations R k L
deriving AddCommGroup, Module R

variable (R : Type*) [CommRing R]

/-- The class of a family of words in the space of chord diagrams on a support with lines: the
class of the diagram with this Gauss code, and zero when the family is not a Gauss code. -/
def SupportSpace.of (L : Finset (Fin k)) (w : Fin k → List ℕ) : SupportSpace R k L :=
  Submodule.Quotient.mk (single w 1)

/-- The projection of the free module on the families of words onto the space of chord diagrams
on a support with lines. -/
def SupportSpace.mkQ (L : Finset (Fin k)) : ((Fin k → List ℕ) →₀ R) →ₗ[R] SupportSpace R k L :=
  (supportRelations R k L).mkQ

/-- The class of a family of words is the image of the corresponding basis vector. -/
theorem SupportSpace.of_eq_mkQ (L : Finset (Fin k)) (w : Fin k → List ℕ) :
    SupportSpace.of R L w = SupportSpace.mkQ R L (single w 1) := rfl

/-- The projection onto the space of chord diagrams on a support with lines is surjective. -/
theorem SupportSpace.mkQ_surjective (L : Finset (Fin k)) :
    Function.Surjective (SupportSpace.mkQ R (k := k) L) :=
  Submodule.mkQ_surjective _

/-- An element of the free module maps to zero exactly when it is a combination of the
relations. -/
theorem SupportSpace.mkQ_eq_zero_iff (L : Finset (Fin k)) {x : (Fin k → List ℕ) →₀ R} :
    SupportSpace.mkQ R L x = 0 ↔ x ∈ supportRelations R k L :=
  Submodule.Quotient.mk_eq_zero _

/-- Two linear maps on the space of chord diagrams on a support with lines that agree on the
classes of the families of words are equal. -/
theorem SupportSpace.hom_ext {L : Finset (Fin k)} {N : Type*} [AddCommGroup N] [Module R N]
    {φ ψ : SupportSpace R k L →ₗ[R] N}
    (h : ∀ w : Fin k → List ℕ, φ (SupportSpace.of R L w) = ψ (SupportSpace.of R L w)) :
    φ = ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := SupportSpace.mkQ_surjective R L x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single w r =>
    have h1 : SupportSpace.mkQ R L (single w r) = r • SupportSpace.of R L w := by
      rw [SupportSpace.of_eq_mkQ, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, h w]

/-- A family of words that is not a Gauss code has class zero. -/
theorem SupportSpace.of_eq_zero (L : Finset (Fin k)) {w : Fin k → List ℕ} (h : ¬ IsCode w) :
    SupportSpace.of R L w = 0 := by
  rw [SupportSpace.of_eq_mkQ, SupportSpace.mkQ_eq_zero_iff]
  exact Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨w, h, rfl⟩)))

/-- Renaming the letters of a family of words by a map that is injective on them does not change
its class. -/
theorem SupportSpace.of_map (L : Finset (Fin k)) (w : Fin k → List ℕ) (f : ℕ → ℕ)
    (hf : ∀ c c' a b, a ∈ w c → b ∈ w c' → f a = f b → a = b) :
    SupportSpace.of R L (fun c => (w c).map f) = SupportSpace.of R L w := by
  rw [← sub_eq_zero, SupportSpace.of_eq_mkQ, SupportSpace.of_eq_mkQ, ← map_sub,
    SupportSpace.mkQ_eq_zero_iff]
  exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨w, f, hf, rfl⟩)))

/-- Rotating the word of a circle does not change the class of a family of words. -/
theorem SupportSpace.of_update_rotate (L : Finset (Fin k)) (w : Fin k → List ℕ) {c : Fin k}
    (hc : c ∉ L) (n : ℕ) :
    SupportSpace.of R L (Function.update w c ((w c).rotate n)) = SupportSpace.of R L w := by
  rw [← sub_eq_zero, SupportSpace.of_eq_mkQ, SupportSpace.of_eq_mkQ, ← map_sub,
    SupportSpace.mkQ_eq_zero_iff]
  exact Submodule.subset_span (Or.inl (Or.inr ⟨w, c, n, hc, rfl⟩))

/-- Two families of words that differ by rotating the words of the circles, with the same words
on the lines, have the same class. -/
theorem SupportSpace.of_eq_of_isRotated (L : Finset (Fin k)) {w v : Fin k → List ℕ}
    (h : ∀ c, w c ~r v c) (hL : ∀ c ∈ L, v c = w c) :
    SupportSpace.of R L v = SupportSpace.of R L w := by
  have key : ∀ s : Finset (Fin k),
      SupportSpace.of R L (fun c => if c ∈ s then v c else w c) = SupportSpace.of R L w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfun : (fun c => if c ∈ insert a s then v c else w c)
          = Function.update (fun c => if c ∈ s then v c else w c) a (v a) := by
        funext c
        by_cases hca : c = a
        · subst hca
          simp
        · rw [Function.update_of_ne hca]
          simp [Finset.mem_insert, hca]
      rw [hfun, ← ih]
      by_cases haL : a ∈ L
      · rw [hL a haL]
        congr 1
        refine Function.update_eq_self_iff.mpr ?_
        simp [ha]
      · obtain ⟨n, hn⟩ := h a
        have h2 : v a = ((fun c => if c ∈ s then v c else w c) a).rotate n := by
          simp [ha, hn]
        rw [h2]
        exact SupportSpace.of_update_rotate R L _ haL n
  have := key Finset.univ
  simpa using this

/-- The four-term relation in the space of chord diagrams on a support with lines: if `a` has
feet at two different places of a code with one foot of `b` missing, the alternating sum of the
classes of the four codes with the foot of `b` put just before and just after each foot of `a`
is zero. -/
theorem SupportSpace.fourTerm_relation (L : Finset (Fin k)) {w : Fin k → List ℕ} {b : ℕ}
    (h : IsCodeMissing w b) {a : ℕ} {c₁ c₂ : Fin k} {i₁ i₂ : ℕ} (h₁ : (w c₁)[i₁]? = some a)
    (h₂ : (w c₂)[i₂]? = some a) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    SupportSpace.of R L (insertAt w c₁ i₁ b) - SupportSpace.of R L (insertAt w c₁ (i₁ + 1) b)
      + SupportSpace.of R L (insertAt w c₂ i₂ b) - SupportSpace.of R L (insertAt w c₂ (i₂ + 1) b)
        = 0 := by
  have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
  have k₁ := h.isCode_insertAt c₁ hi₁.le
  have k₂ := h.isCode_insertAt c₁ (Nat.succ_le_of_lt hi₁)
  have k₃ := h.isCode_insertAt c₂ hi₂.le
  have k₄ := h.isCode_insertAt c₂ (Nat.succ_le_of_lt hi₂)
  rw [SupportSpace.of_eq_mkQ, SupportSpace.of_eq_mkQ, SupportSpace.of_eq_mkQ,
    SupportSpace.of_eq_mkQ, ← map_sub, ← map_add, ← map_sub, SupportSpace.mkQ_eq_zero_iff]
  exact Submodule.subset_span (Or.inr ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩)

/-- With fewer lines there are more relations: the words of more components may be rotated. -/
theorem supportRelations_mono {L L' : Finset (Fin k)} (h : L' ⊆ L) :
    supportRelations R k L ≤ supportRelations R k L' := by
  refine Submodule.span_mono ?_
  rintro x (((hx | hx) | ⟨w, c, n, hc, rfl⟩) | hx)
  · exact Or.inl (Or.inl (Or.inl hx))
  · exact Or.inl (Or.inl (Or.inr hx))
  · exact Or.inl (Or.inr ⟨w, c, n, fun hc' => hc (h hc'), rfl⟩)
  · exact Or.inr hx

/-- Closing lines into circles: the linear map from the space of chord diagrams on a support
with the lines `L` to the space on the support with the fewer lines `L'`, the other lines being
closed into circles, that sends the class of a family of words to the class of the same
family. -/
def SupportSpace.close {L L' : Finset (Fin k)} (h : L' ⊆ L) :
    SupportSpace R k L →ₗ[R] SupportSpace R k L' :=
  Submodule.mapQ (supportRelations R k L) (supportRelations R k L') LinearMap.id
    (by rw [Submodule.comap_id]; exact supportRelations_mono R h)

/-- Closing lines sends the class of a family of words to the class of the same family. -/
theorem SupportSpace.close_of {L L' : Finset (Fin k)} (h : L' ⊆ L) (w : Fin k → List ℕ) :
    SupportSpace.close R h (SupportSpace.of R L w) = SupportSpace.of R L' w := rfl

/-- Closing lines into circles is surjective. -/
theorem SupportSpace.close_surjective {L L' : Finset (Fin k)} (h : L' ⊆ L) :
    Function.Surjective (SupportSpace.close R h) := by
  intro y
  obtain ⟨x, rfl⟩ := SupportSpace.mkQ_surjective R L' y
  exact ⟨SupportSpace.mkQ R L x, rfl⟩

end ChordDiagram

end
