/-
Concatenation of chord diagrams on lines: the algebra of chord diagrams on `p` lines.
-/
import Canon.Models.ChordSupport.Closing
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Concatenation of chord diagrams on lines

On a support that consists of lines only, two chord diagrams are multiplied by concatenating the
lines, in agreement with the orientation. On Gauss codes the words of the first diagram are put
in front of the words of the second, with the names of the chords kept apart
(`ChordDiagram.catWords`). Modulo the four-term relations this is a bilinear product
(`ChordDiagram.SupportSpace.concat`) that is associative and has the diagram without chords as
unit. For one line, closing the line carries it to the connected sum of chord diagrams on a
circle (`ChordDiagram.SupportSpace.toCircles_concat`), so that it is commutative
(`ChordDiagram.SupportSpace.concat_comm_one`). For any number of lines the product no longer
depends on the order of the factors after all the lines are closed
(`ChordDiagram.SupportSpace.toCircles_concat_comm`).
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ}

/-- The concatenation of two families of words: in each component the word of the first family
is put in front of the word of the second, the letters of the first renamed to odd numbers and
those of the second to even numbers. -/
def catWords (u w : Fin k → List ℕ) : Fin k → List ℕ :=
  fun c => (u c).map (fun a => 2 * a + 1) ++ (w c).map (fun a => 2 * a)

/-- The letters of a concatenation are the renamed letters of the two families. -/
theorem mem_catWords {u w : Fin k → List ℕ} {c : Fin k} {x : ℕ} :
    x ∈ catWords u w c ↔ (∃ a ∈ u c, x = 2 * a + 1) ∨ ∃ a ∈ w c, x = 2 * a := by
  unfold catWords
  rw [List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩

/-- An odd letter occurs in a concatenation as often as its half in the first family. -/
theorem count_flat_catWords_odd (u w : Fin k → List ℕ) (a : ℕ) :
    (flat (catWords u w)).count (2 * a + 1) = (flat u).count a := by
  rw [count_flat, count_flat]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold catWords
  have h0 : ((w c).map fun a => 2 * a).count (2 * a + 1) = 0 := by
    refine List.count_eq_zero.mpr fun h => ?_
    obtain ⟨y, -, hy⟩ := List.mem_map.mp h
    omega
  rw [List.count_append, List.count_map_of_injective _ _ injective_two_mul_add_one, h0, add_zero]

/-- An even letter occurs in a concatenation as often as its half in the second family. -/
theorem count_flat_catWords_even (u w : Fin k → List ℕ) (a : ℕ) :
    (flat (catWords u w)).count (2 * a) = (flat w).count a := by
  rw [count_flat, count_flat]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold catWords
  have h0 : ((u c).map fun a => 2 * a + 1).count (2 * a) = 0 := by
    refine List.count_eq_zero.mpr fun h => ?_
    obtain ⟨y, -, hy⟩ := List.mem_map.mp h
    omega
  rw [List.count_append, List.count_map_of_injective _ _ injective_two_mul, h0, zero_add]

/-- A concatenation is a Gauss code exactly when both families are. -/
theorem isCode_catWords {u w : Fin k → List ℕ} : IsCode (catWords u w) ↔ IsCode u ∧ IsCode w := by
  rw [isCode_iff_count, isCode_iff_count, isCode_iff_count]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [← count_flat_catWords_odd u w a]
      exact h _
    · rw [← count_flat_catWords_even u w a]
      exact h _
  · rintro ⟨hu, hw⟩ x
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · rw [count_flat_catWords_even]
      exact hw y
    · rw [count_flat_catWords_odd]
      exact hu y

/-- A Gauss code with one foot of `b` missing, concatenated with a Gauss code. -/
theorem IsCodeMissing.catWords_left {u w : Fin k → List ℕ} {b : ℕ} (hu : IsCodeMissing u b)
    (hw : IsCode w) : IsCodeMissing (catWords u w) (2 * b + 1) := by
  rw [isCodeMissing_iff_count] at hu ⊢
  rw [isCode_iff_count] at hw
  refine ⟨by rw [count_flat_catWords_odd]; exact hu.1, fun x hx => ?_⟩
  rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
  · rw [count_flat_catWords_even]
    exact hw y
  · rw [count_flat_catWords_odd]
    exact hu.2 y fun h => hx (by rw [h])

/-- A Gauss code concatenated with a Gauss code with one foot of `b` missing. -/
theorem IsCodeMissing.catWords_right {u w : Fin k → List ℕ} {b : ℕ} (hu : IsCode u)
    (hw : IsCodeMissing w b) : IsCodeMissing (catWords u w) (2 * b) := by
  rw [isCodeMissing_iff_count] at hw ⊢
  rw [isCode_iff_count] at hu
  refine ⟨by rw [count_flat_catWords_even]; exact hw.1, fun x hx => ?_⟩
  rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
  · rw [count_flat_catWords_even]
    exact hw.2 y fun h => hx (by rw [h])
  · rw [count_flat_catWords_odd]
    exact hu y

/-- Concatenation commutes with putting a letter into a word of the first family. -/
theorem catWords_insertAt_left (u w : Fin k → List ℕ) (c : Fin k) {p : ℕ}
    (hp : p ≤ (u c).length) (b : ℕ) :
    catWords (insertAt u c p b) w = insertAt (catWords u w) c p (2 * b + 1) := by
  funext c'
  unfold catWords insertAt
  by_cases hc : c' = c
  · subst hc
    rw [Function.update_self, Function.update_self, List.map_insertIdx,
      insertIdx_append_left _ _ (by rwa [List.length_map])]
  · rw [Function.update_of_ne hc, Function.update_of_ne hc]

/-- Concatenation commutes with putting a letter into a word of the second family. -/
theorem catWords_insertAt_right (u w : Fin k → List ℕ) (c : Fin k) (p b : ℕ) :
    catWords u (insertAt w c p b) = insertAt (catWords u w) c ((u c).length + p) (2 * b) := by
  funext c'
  unfold catWords insertAt
  by_cases hc : c' = c
  · subst hc
    rw [Function.update_self, Function.update_self, List.map_insertIdx]
    have h := insertIdx_append_right ((u c').map fun a => 2 * a + 1)
      ((w c').map fun a => 2 * a) p (2 * b)
    rw [List.length_map] at h
    exact h.symm
  · rw [Function.update_of_ne hc, Function.update_of_ne hc]

/-- The letter at a place of a word of the first family, after concatenation. -/
theorem getElem?_catWords_left {u : Fin k → List ℕ} (w : Fin k → List ℕ) {c : Fin k} {p a : ℕ}
    (h : (u c)[p]? = Option.some a) : (catWords u w c)[p]? = Option.some (2 * a + 1) := by
  unfold catWords
  have hp : p < (u c).length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map, h]
  rfl

/-- The letter at a place of a word of the second family, after concatenation. -/
theorem getElem?_catWords_right (u : Fin k → List ℕ) {w : Fin k → List ℕ} {c : Fin k} {p a : ℕ}
    (h : (w c)[p]? = Option.some a) :
    (catWords u w c)[(u c).length + p]? = Option.some (2 * a) := by
  unfold catWords
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_map, h]
  rfl

variable (R : Type*) [CommRing R]

/-- Concatenating the four codes of a four-term relation with a Gauss code gives a four-term
relation. -/
theorem SupportSpace.catWords_fourTerm_left (L : Finset (Fin k)) {u w : Fin k → List ℕ}
    (hw : IsCode w) {a b : ℕ} {c₁ c₂ : Fin k} {i₁ i₂ : ℕ} (hmiss : IsCodeMissing u b)
    (h₁ : (u c₁)[i₁]? = Option.some a) (h₂ : (u c₂)[i₂]? = Option.some a)
    (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    SupportSpace.of R L (catWords (insertAt u c₁ i₁ b) w)
      - SupportSpace.of R L (catWords (insertAt u c₁ (i₁ + 1) b) w)
      + SupportSpace.of R L (catWords (insertAt u c₂ i₂ b) w)
      - SupportSpace.of R L (catWords (insertAt u c₂ (i₂ + 1) b) w) = 0 := by
  have hi₁ : i₁ < (u c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < (u c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
  rw [catWords_insertAt_left u w c₁ hi₁.le, catWords_insertAt_left u w c₁ (Nat.succ_le_of_lt hi₁),
    catWords_insertAt_left u w c₂ hi₂.le, catWords_insertAt_left u w c₂ (Nat.succ_le_of_lt hi₂)]
  exact SupportSpace.fourTerm_relation R L (hmiss.catWords_left hw)
    (getElem?_catWords_left w h₁) (getElem?_catWords_left w h₂) hne

/-- Concatenating a Gauss code with the four codes of a four-term relation gives a four-term
relation. -/
theorem SupportSpace.catWords_fourTerm_right (L : Finset (Fin k)) {u w : Fin k → List ℕ}
    (hu : IsCode u) {a b : ℕ} {c₁ c₂ : Fin k} {i₁ i₂ : ℕ} (hmiss : IsCodeMissing w b)
    (h₁ : (w c₁)[i₁]? = Option.some a) (h₂ : (w c₂)[i₂]? = Option.some a)
    (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    SupportSpace.of R L (catWords u (insertAt w c₁ i₁ b))
      - SupportSpace.of R L (catWords u (insertAt w c₁ (i₁ + 1) b))
      + SupportSpace.of R L (catWords u (insertAt w c₂ i₂ b))
      - SupportSpace.of R L (catWords u (insertAt w c₂ (i₂ + 1) b)) = 0 := by
  rw [catWords_insertAt_right, catWords_insertAt_right, catWords_insertAt_right,
    catWords_insertAt_right, ← add_assoc, ← add_assoc]
  refine SupportSpace.fourTerm_relation R L (hmiss.catWords_right hu)
    (getElem?_catWords_right u h₁) (getElem?_catWords_right u h₂) ?_
  intro h
  rw [Prod.mk.injEq] at h
  obtain ⟨hc, hi⟩ := h
  subst hc
  exact hne (by rw [Nat.add_left_cancel hi])

/-- Renaming the letters of the first family does not change the class of a concatenation. -/
theorem SupportSpace.of_catWords_map_left (L : Finset (Fin k)) (u w : Fin k → List ℕ) (f : ℕ → ℕ)
    (hf : ∀ c c' a b, a ∈ u c → b ∈ u c' → f a = f b → a = b) :
    SupportSpace.of R L (catWords (fun c => (u c).map f) w)
      = SupportSpace.of R L (catWords u w) := by
  set g : ℕ → ℕ := fun x => if x % 2 = 1 then 2 * f (x / 2) + 1 else x with hg
  have hfun : catWords (fun c => (u c).map f) w = fun c => (catWords u w c).map g := by
    funext c
    unfold catWords
    rw [List.map_append, List.map_map, List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left fun a _ => ?_
      show 2 * f a + 1 = g (2 * a + 1)
      rw [hg]
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : (2 * a + 1) / 2 = a := by omega
      simp only [h1, h2, if_true]
    · refine List.map_congr_left fun a _ => ?_
      show 2 * a = g (2 * a)
      rw [hg]
      have h1 : ¬ (2 * a) % 2 = 1 := by omega
      simp only [h1, if_false]
  rw [hfun]
  refine SupportSpace.of_map R L _ g fun c c' x y hx hy hxy => ?_
  rcases mem_catWords.mp hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    rcases mem_catWords.mp hy with ⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩
  · have h1 : (2 * a + 1) % 2 = 1 := by omega
    have h2 : (2 * a + 1) / 2 = a := by omega
    have h1' : (2 * a' + 1) % 2 = 1 := by omega
    have h2' : (2 * a' + 1) / 2 = a' := by omega
    simp only [hg, h1, h2, h1', h2', if_true] at hxy
    have : f a = f a' := by omega
    rw [hf c c' a a' ha ha' this]
  · have h1 : (2 * a + 1) % 2 = 1 := by omega
    have h1' : ¬ (2 * a') % 2 = 1 := by omega
    simp only [hg, h1, h1', if_true, if_false] at hxy
    omega
  · have h1 : ¬ (2 * a) % 2 = 1 := by omega
    have h1' : (2 * a' + 1) % 2 = 1 := by omega
    simp only [hg, h1, h1', if_true, if_false] at hxy
    omega
  · have h1 : ¬ (2 * a) % 2 = 1 := by omega
    have h1' : ¬ (2 * a') % 2 = 1 := by omega
    simp only [hg, h1, h1', if_false] at hxy
    exact hxy

/-- Renaming the letters of the second family does not change the class of a concatenation. -/
theorem SupportSpace.of_catWords_map_right (L : Finset (Fin k)) (u w : Fin k → List ℕ)
    (f : ℕ → ℕ) (hf : ∀ c c' a b, a ∈ w c → b ∈ w c' → f a = f b → a = b) :
    SupportSpace.of R L (catWords u fun c => (w c).map f)
      = SupportSpace.of R L (catWords u w) := by
  set g : ℕ → ℕ := fun x => if x % 2 = 1 then x else 2 * f (x / 2) with hg
  have hfun : (catWords u fun c => (w c).map f) = fun c => (catWords u w c).map g := by
    funext c
    unfold catWords
    rw [List.map_append, List.map_map, List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left fun a _ => ?_
      show 2 * a + 1 = g (2 * a + 1)
      rw [hg]
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      simp only [h1, if_true]
    · refine List.map_congr_left fun a _ => ?_
      show 2 * f a = g (2 * a)
      rw [hg]
      have h1 : ¬ (2 * a) % 2 = 1 := by omega
      have h2 : (2 * a) / 2 = a := by omega
      simp only [h1, h2, if_false]
  rw [hfun]
  refine SupportSpace.of_map R L _ g fun c c' x y hx hy hxy => ?_
  rcases mem_catWords.mp hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    rcases mem_catWords.mp hy with ⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩
  · have h1 : (2 * a + 1) % 2 = 1 := by omega
    have h1' : (2 * a' + 1) % 2 = 1 := by omega
    simp only [hg, h1, h1', if_true] at hxy
    exact hxy
  · have h1 : (2 * a + 1) % 2 = 1 := by omega
    have h1' : ¬ (2 * a') % 2 = 1 := by omega
    simp only [hg, h1, h1', if_true, if_false] at hxy
    omega
  · have h1 : ¬ (2 * a) % 2 = 1 := by omega
    have h1' : (2 * a' + 1) % 2 = 1 := by omega
    simp only [hg, h1, h1', if_true, if_false] at hxy
    omega
  · have h1 : ¬ (2 * a) % 2 = 1 := by omega
    have h2 : (2 * a) / 2 = a := by omega
    have h1' : ¬ (2 * a') % 2 = 1 := by omega
    have h2' : (2 * a') / 2 = a' := by omega
    simp only [hg, h1, h2, h1', h2', if_false] at hxy
    have : f a = f a' := by omega
    rw [hf c c' a a' ha ha' this]

/-- The class of a concatenation, as a bilinear map on the free modules on the families of
words, for a support that consists of lines only. -/
def SupportSpace.concatFree (k : ℕ) :
    ((Fin k → List ℕ) →₀ R) →ₗ[R] ((Fin k → List ℕ) →₀ R) →ₗ[R]
      SupportSpace R k (Finset.univ : Finset (Fin k)) :=
  Finsupp.lift (((Fin k → List ℕ) →₀ R) →ₗ[R] SupportSpace R k Finset.univ) R (Fin k → List ℕ)
    fun u => Finsupp.lift (SupportSpace R k Finset.univ) R (Fin k → List ℕ)
      fun w => SupportSpace.of R Finset.univ (catWords u w)

/-- The bilinear map of concatenation sends two families of words to the class of their
concatenation. -/
theorem SupportSpace.concatFree_single (u w : Fin k → List ℕ) (r s : R) :
    SupportSpace.concatFree R k (single u r) (single w s)
      = (r * s) • SupportSpace.of R Finset.univ (catWords u w) := by
  unfold SupportSpace.concatFree
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, LinearMap.smul_apply,
    smul_smul]

/-- Concatenation respects the relations in the first diagram. -/
theorem SupportSpace.supportRelations_le_ker_concatFree :
    supportRelations R k Finset.univ ≤ LinearMap.ker (SupportSpace.concatFree R k) := by
  refine Submodule.span_le.mpr ?_
  rintro x (((⟨u, hu, rfl⟩ | ⟨u, f, hf, rfl⟩) | ⟨u, c, n, hc, rfl⟩) |
    ⟨u, a, b, c₁, c₂, i₁, i₂, h₁, -, -, -, ha₁, ha₂, hne, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun w s => ?_
    rw [SupportSpace.concatFree_single, LinearMap.zero_apply,
      SupportSpace.of_eq_zero R _ fun h => hu (isCode_catWords.mp h).1, smul_zero]
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun w s => ?_
    rw [map_sub, LinearMap.sub_apply, SupportSpace.concatFree_single,
      SupportSpace.concatFree_single, SupportSpace.of_catWords_map_left R _ u w f hf, sub_self,
      LinearMap.zero_apply]
  · exact absurd (Finset.mem_univ c) hc
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun w s => ?_
    have hi₁ : i₁ < (u c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hmiss : IsCodeMissing u b := IsCodeMissing.of_isCode_insertAt hi₁.le h₁
    rw [map_sub, map_add, map_sub, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.sub_apply, SupportSpace.concatFree_single, SupportSpace.concatFree_single,
      SupportSpace.concatFree_single, SupportSpace.concatFree_single, ← smul_sub, ← smul_add,
      ← smul_sub, LinearMap.zero_apply]
    by_cases hw : IsCode w
    · rw [SupportSpace.catWords_fourTerm_left R _ hw hmiss ha₁ ha₂ hne, smul_zero]
    · have hz : ∀ v : Fin k → List ℕ, SupportSpace.of R Finset.univ (catWords v w) = 0 :=
        fun v => SupportSpace.of_eq_zero R _ fun h => hw (isCode_catWords.mp h).2
      rw [hz, hz, hz, hz, sub_self, zero_add, sub_self, smul_zero]

/-- Concatenation respects the relations in the second diagram. -/
theorem SupportSpace.supportRelations_le_ker_concatFree_flip :
    supportRelations R k Finset.univ ≤ LinearMap.ker (SupportSpace.concatFree R k).flip := by
  refine Submodule.span_le.mpr ?_
  rintro x (((⟨w, hw, rfl⟩ | ⟨w, f, hf, rfl⟩) | ⟨w, c, n, hc, rfl⟩) |
    ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, -, -, -, ha₁, ha₂, hne, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun u s => ?_
    rw [LinearMap.flip_apply, SupportSpace.concatFree_single, LinearMap.zero_apply,
      SupportSpace.of_eq_zero R _ fun h => hw (isCode_catWords.mp h).2, smul_zero]
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun u s => ?_
    rw [LinearMap.flip_apply, map_sub, SupportSpace.concatFree_single,
      SupportSpace.concatFree_single, SupportSpace.of_catWords_map_right R _ u w f hf, sub_self,
      LinearMap.zero_apply]
  · exact absurd (Finset.mem_univ c) hc
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun u s => ?_
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hmiss : IsCodeMissing w b := IsCodeMissing.of_isCode_insertAt hi₁.le h₁
    rw [LinearMap.flip_apply, map_sub, map_add, map_sub, SupportSpace.concatFree_single,
      SupportSpace.concatFree_single, SupportSpace.concatFree_single,
      SupportSpace.concatFree_single, ← smul_sub, ← smul_add, ← smul_sub, LinearMap.zero_apply]
    by_cases hu : IsCode u
    · rw [SupportSpace.catWords_fourTerm_right R _ hu hmiss ha₁ ha₂ hne, smul_zero]
    · have hz : ∀ v : Fin k → List ℕ, SupportSpace.of R Finset.univ (catWords u v) = 0 :=
        fun v => SupportSpace.of_eq_zero R _ fun h => hu (isCode_catWords.mp h).1
      rw [hz, hz, hz, hz, sub_self, zero_add, sub_self, smul_zero]

/-- The product of chord diagrams on `k` lines, by concatenation of the lines: the bilinear map
on the space of chord diagrams on the support of `k` lines that sends the classes of two families
of words to the class of their concatenation. -/
def SupportSpace.concat (k : ℕ) :
    SupportSpace R k (Finset.univ : Finset (Fin k)) →ₗ[R]
      SupportSpace R k (Finset.univ : Finset (Fin k)) →ₗ[R]
        SupportSpace R k (Finset.univ : Finset (Fin k)) :=
  LinearMap.liftQ₂ (supportRelations R k Finset.univ) (supportRelations R k Finset.univ)
    (SupportSpace.concatFree R k) (SupportSpace.supportRelations_le_ker_concatFree R)
    (SupportSpace.supportRelations_le_ker_concatFree_flip R)

/-- The product of the classes of two families of words is the class of their concatenation. -/
theorem SupportSpace.concat_of (u w : Fin k → List ℕ) :
    SupportSpace.concat R k (SupportSpace.of R Finset.univ u) (SupportSpace.of R Finset.univ w)
      = SupportSpace.of R Finset.univ (catWords u w) := by
  have h := LinearMap.liftQ₂_mk (SupportSpace.supportRelations_le_ker_concatFree R (k := k))
    (SupportSpace.supportRelations_le_ker_concatFree_flip R) (single u 1) (single w 1)
  rw [SupportSpace.concatFree_single, mul_one, one_smul] at h
  exact h

/-- The diagram without chords is a left unit for concatenation. -/
theorem SupportSpace.concat_of_nil_left (x : SupportSpace R k Finset.univ) :
    SupportSpace.concat R k (SupportSpace.of R Finset.univ fun _ => []) x = x := by
  have h : SupportSpace.concat R k (SupportSpace.of R Finset.univ fun _ => [])
      = (LinearMap.id : SupportSpace R k Finset.univ →ₗ[R] SupportSpace R k Finset.univ) := by
    refine SupportSpace.hom_ext R fun w => ?_
    rw [SupportSpace.concat_of, LinearMap.id_apply]
    have hfun : catWords (fun _ => []) w = fun c => (w c).map fun a => 2 * a := by
      funext c
      unfold catWords
      rw [List.map_nil, List.nil_append]
    rw [hfun]
    exact SupportSpace.of_map R _ w _ fun _ _ _ _ _ _ h => injective_two_mul h
  rw [h, LinearMap.id_apply]

/-- The diagram without chords is a right unit for concatenation. -/
theorem SupportSpace.concat_of_nil_right (x : SupportSpace R k Finset.univ) :
    SupportSpace.concat R k x (SupportSpace.of R Finset.univ fun _ => []) = x := by
  have h : (SupportSpace.concat R k).flip (SupportSpace.of R Finset.univ fun _ => [])
      = (LinearMap.id : SupportSpace R k Finset.univ →ₗ[R] SupportSpace R k Finset.univ) := by
    refine SupportSpace.hom_ext R fun u => ?_
    rw [LinearMap.flip_apply, SupportSpace.concat_of, LinearMap.id_apply]
    have hfun : catWords u (fun _ => []) = fun c => (u c).map fun a => 2 * a + 1 := by
      funext c
      unfold catWords
      rw [List.map_nil, List.append_nil]
    rw [hfun]
    exact SupportSpace.of_map R _ u _ fun _ _ _ _ _ _ h => injective_two_mul_add_one h
  exact LinearMap.congr_fun h x

/-- Concatenation of three families of words in the two possible orders gives the same class:
the two results differ by a renaming of the letters. -/
theorem SupportSpace.of_catWords_assoc (L : Finset (Fin k)) (u v w : Fin k → List ℕ) :
    SupportSpace.of R L (catWords (catWords u v) w)
      = SupportSpace.of R L (catWords u (catWords v w)) := by
  set g : ℕ → ℕ := fun x =>
    if x % 4 = 3 then 2 * (x / 4) + 1 else if x % 4 = 1 then 4 * (x / 4) + 2 else 2 * x with hg
  have hginj : Function.Injective g := by
    intro x y h
    simp only [hg] at h
    split_ifs at h <;> omega
  have hfun : catWords u (catWords v w) = fun c => (catWords (catWords u v) w c).map g := by
    funext c
    unfold catWords
    simp only [List.map_append, List.map_map, List.append_assoc]
    congr 1
    · refine List.map_congr_left fun a _ => ?_
      show 2 * a + 1 = g (2 * (2 * a + 1) + 1)
      simp only [hg]
      split_ifs <;> omega
    · congr 1
      · refine List.map_congr_left fun a _ => ?_
        show 2 * (2 * a + 1) = g (2 * (2 * a) + 1)
        simp only [hg]
        split_ifs <;> omega
      · refine List.map_congr_left fun a _ => ?_
        show 2 * (2 * a) = g (2 * a)
        simp only [hg]
        split_ifs <;> omega
  rw [hfun]
  exact (SupportSpace.of_map R L _ g fun _ _ _ _ _ _ h => hginj h).symm

/-- Concatenation is associative. -/
theorem SupportSpace.concat_assoc (x y z : SupportSpace R k Finset.univ) :
    SupportSpace.concat R k (SupportSpace.concat R k x y) z
      = SupportSpace.concat R k x (SupportSpace.concat R k y z) := by
  have h3 : ∀ (u v : Fin k → List ℕ) (z : SupportSpace R k Finset.univ),
      SupportSpace.concat R k (SupportSpace.concat R k (SupportSpace.of R Finset.univ u)
        (SupportSpace.of R Finset.univ v)) z
        = SupportSpace.concat R k (SupportSpace.of R Finset.univ u)
          (SupportSpace.concat R k (SupportSpace.of R Finset.univ v) z) := by
    intro u v z
    have h : SupportSpace.concat R k (SupportSpace.concat R k (SupportSpace.of R Finset.univ u)
        (SupportSpace.of R Finset.univ v))
        = (SupportSpace.concat R k (SupportSpace.of R Finset.univ u)).comp
          (SupportSpace.concat R k (SupportSpace.of R Finset.univ v)) := by
      refine SupportSpace.hom_ext R fun w => ?_
      rw [LinearMap.comp_apply, SupportSpace.concat_of, SupportSpace.concat_of,
        SupportSpace.concat_of, SupportSpace.concat_of]
      exact SupportSpace.of_catWords_assoc R _ u v w
    exact LinearMap.congr_fun h z
  have h2 : ∀ (u : Fin k → List ℕ) (y z : SupportSpace R k Finset.univ),
      SupportSpace.concat R k (SupportSpace.concat R k (SupportSpace.of R Finset.univ u) y) z
        = SupportSpace.concat R k (SupportSpace.of R Finset.univ u)
          (SupportSpace.concat R k y z) := by
    intro u y z
    have h : ((SupportSpace.concat R k).flip z).comp
        (SupportSpace.concat R k (SupportSpace.of R Finset.univ u))
        = (SupportSpace.concat R k (SupportSpace.of R Finset.univ u)).comp
          ((SupportSpace.concat R k).flip z) :=
      SupportSpace.hom_ext R fun v => h3 u v z
    exact LinearMap.congr_fun h y
  have h1 : ((SupportSpace.concat R k).flip z).comp ((SupportSpace.concat R k).flip y)
      = (SupportSpace.concat R k).flip (SupportSpace.concat R k y z) :=
    SupportSpace.hom_ext R fun u => h2 u y z
  exact LinearMap.congr_fun h1 x

/-- On one component, the concatenation of two families of words is the family of the connected
sum along the circle. -/
theorem catWords_eq_sumWords (u w : Fin 1 → List ℕ) : catWords u w = sumWords 0 u w := by
  funext c
  obtain rfl : c = 0 := Subsingleton.elim _ _
  unfold catWords sumWords spliceWords
  rw [prependAt_self]

/-- Closing the line carries the concatenation of chord diagrams on one line to the connected
sum of chord diagrams on one circle. -/
theorem SupportSpace.toCircles_concat (x y : SupportSpace R 1 Finset.univ) :
    SupportSpace.toCircles R Finset.univ (SupportSpace.concat R 1 x y)
      = Space.connectedSum 0 (SupportSpace.toCircles R Finset.univ x)
        (SupportSpace.toCircles R Finset.univ y) := by
  have h2 : ∀ (u : Fin 1 → List ℕ) (y : SupportSpace R 1 Finset.univ),
      SupportSpace.toCircles R Finset.univ
          (SupportSpace.concat R 1 (SupportSpace.of R Finset.univ u) y)
        = Space.connectedSum 0 (SupportSpace.toCircles R Finset.univ
          (SupportSpace.of R Finset.univ u)) (SupportSpace.toCircles R Finset.univ y) := by
    intro u y
    have h : (SupportSpace.toCircles R Finset.univ).comp
        (SupportSpace.concat R 1 (SupportSpace.of R Finset.univ u))
        = (Space.connectedSum 0 (SupportSpace.toCircles R Finset.univ
          (SupportSpace.of R Finset.univ u))).comp (SupportSpace.toCircles R Finset.univ) := by
      refine SupportSpace.hom_ext R fun w => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, SupportSpace.concat_of,
        SupportSpace.toCircles_of, SupportSpace.toCircles_of, SupportSpace.toCircles_of]
      by_cases hu : IsCode u
      · by_cases hw : IsCode w
        · rw [Space.ofWords_of_isCode R hu, Space.ofWords_of_isCode R hw,
            Space.connectedSum_of_mk, catWords_eq_sumWords]
        · have hcat : ¬ IsCode (catWords u w) := fun h => hw (isCode_catWords.mp h).2
          unfold Space.ofWords
          rw [dif_neg hcat, dif_neg hw, map_zero]
      · have hcat : ¬ IsCode (catWords u w) := fun h => hu (isCode_catWords.mp h).1
        unfold Space.ofWords
        rw [dif_neg hcat, dif_neg hu, map_zero, LinearMap.zero_apply]
    exact LinearMap.congr_fun h y
  have h1 : (SupportSpace.toCircles R Finset.univ).comp ((SupportSpace.concat R 1).flip y)
      = ((Space.connectedSum 0).flip (SupportSpace.toCircles R Finset.univ y)).comp
        (SupportSpace.toCircles R Finset.univ) :=
    SupportSpace.hom_ext R fun u => h2 u y
  exact LinearMap.congr_fun h1 x

/-- A support of one component that is a line: closing the line is a bijection onto the space
of chord diagrams on one circle. -/
theorem SupportSpace.toCircles_univ_one_bijective :
    Function.Bijective (SupportSpace.toCircles R (Finset.univ : Finset (Fin 1))) := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  rw [huniv, ← SupportSpace.lineEquiv_eq_toCircles]
  exact (SupportSpace.lineEquiv R (0 : Fin 1)).bijective

/-- Concatenation of chord diagrams on one line is commutative modulo the four-term
relations. -/
theorem SupportSpace.concat_comm_one (x y : SupportSpace R 1 Finset.univ) :
    SupportSpace.concat R 1 x y = SupportSpace.concat R 1 y x := by
  apply (SupportSpace.toCircles_univ_one_bijective R).1
  rw [SupportSpace.toCircles_concat, SupportSpace.toCircles_concat, Space.connectedSum_comm]

/-- On a support without lines, the concatenations of two families of words in the two orders
have the same class: the word of each circle is rotated, and the letters are renamed. -/
theorem SupportSpace.of_catWords_comm (u w : Fin k → List ℕ) :
    SupportSpace.of R (∅ : Finset (Fin k)) (catWords u w)
      = SupportSpace.of R ∅ (catWords w u) := by
  have hf : Function.Injective fun n : ℕ => if n % 2 = 1 then n - 1 else n + 1 := by
    intro a b h
    simp only at h
    split_ifs at h <;> omega
  have h1 := SupportSpace.of_map R (∅ : Finset (Fin k)) (catWords w u) _
    fun _ _ _ _ _ _ h => hf h
  have h2 : ∀ c, (catWords w u c).map (fun n : ℕ => if n % 2 = 1 then n - 1 else n + 1)
      = (w c).map (fun a => 2 * a) ++ (u c).map (fun a => 2 * a + 1) := by
    intro c
    unfold catWords
    rw [List.map_append, List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp_apply]
      rw [if_pos (by omega)]
      omega
    · refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp_apply]
      rw [if_neg (by omega)]
  rw [← h1]
  refine SupportSpace.of_eq_of_isRotated R ∅ (fun c => ?_) (fun c hc => absurd hc (by simp))
  rw [h2]
  exact List.isRotated_append

/-- After all the lines are closed into circles, the product of chord diagrams on `k` lines no
longer depends on the order of the factors. -/
theorem SupportSpace.toCircles_concat_comm (x y : SupportSpace R k Finset.univ) :
    SupportSpace.toCircles R Finset.univ (SupportSpace.concat R k x y)
      = SupportSpace.toCircles R Finset.univ (SupportSpace.concat R k y x) := by
  have h2 : ∀ (u : Fin k → List ℕ) (y : SupportSpace R k Finset.univ),
      SupportSpace.toCircles R Finset.univ
          (SupportSpace.concat R k (SupportSpace.of R Finset.univ u) y)
        = SupportSpace.toCircles R Finset.univ
          (SupportSpace.concat R k y (SupportSpace.of R Finset.univ u)) := by
    intro u y
    have h : (SupportSpace.toCircles R Finset.univ).comp
        (SupportSpace.concat R k (SupportSpace.of R Finset.univ u))
        = (SupportSpace.toCircles R Finset.univ).comp
          ((SupportSpace.concat R k).flip (SupportSpace.of R Finset.univ u)) := by
      refine SupportSpace.hom_ext R fun w => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        SupportSpace.concat_of, SupportSpace.concat_of, SupportSpace.toCircles_of,
        SupportSpace.toCircles_of, ← SupportSpace.toCircles_of R ∅,
        ← SupportSpace.toCircles_of R ∅, SupportSpace.of_catWords_comm]
    exact LinearMap.congr_fun h y
  have h1 : (SupportSpace.toCircles R Finset.univ).comp ((SupportSpace.concat R k).flip y)
      = (SupportSpace.toCircles R Finset.univ).comp (SupportSpace.concat R k y) :=
    SupportSpace.hom_ext R fun u => h2 u y
  exact LinearMap.congr_fun h1 x

end ChordDiagram

end
