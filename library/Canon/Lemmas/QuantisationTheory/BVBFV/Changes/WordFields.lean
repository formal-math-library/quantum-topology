/-
Lists of fields equal to one with given words.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.CollapsedFields
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SimpleCollapse

/-!
# Fields equal to one of given words

The coefficient of a simple operator for given words is read on composite fields of form degree
zero equal to one on the part.  A list of composite fields on a part has the boundary vertices of
the list of such fields of the same words.

## Main definitions

* `QuantisationTheory.BVBFV.wordFields`: the fields equal to one with the given words.

## Main results

* `QuantisationTheory.BVBFV.exists_boundaryPositions_wordFields`: the boundary vertices of a list
  and of the fields equal to one with its words correspond.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

/-- The composite field of the word `I` of form degree zero, one on its part. -/
def wordField (hA : IsClopen G.aPart) (inA : Bool) (I : {I : List ι // I ≠ []}) :
    (G.variables ι).Point :=
  ⟨Sum.inr (inA, I, 0), (⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 n) y) (Fin 0)
        ((bif inA then G.aPart else G.aPartᶜ).indicator (fun _ => (1 : ℝ)) y),
    isSmoothForm_indicator (by cases inA; exacts [hA.compl, hA]), fun y hy => by
      ext u
      exact Set.indicator_of_notMem hy fun _ => (1 : ℝ)⟩ :
    sideForms n N (bif inA then G.aPart else G.aPartᶜ) 0)⟩

open Classical in
/-- **The fields equal to one with the words `Is`**, empty words left out. -/
def wordFields (hA : IsClopen G.aPart) (inA : Bool) (Is : List (List ι)) :
    List (G.variables ι).Point :=
  Is.filterMap fun I => if hI : I ≠ [] then some (wordField hA inA ⟨I, hI⟩) else none

variable (hA : IsClopen G.aPart) (inA : Bool) {Is : List (List ι)}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A member is one of the fields equal to one. -/
theorem exists_of_mem_wordFields {x : (G.variables ι).Point} (hx : x ∈ wordFields hA inA Is) :
    ∃ I, x = wordField hA inA I := by
  obtain ⟨I, -, hI⟩ := List.mem_filterMap.1 hx
  split_ifs at hI with h
  exact ⟨⟨I, h⟩, (Option.some.inj hI).symm⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- They are fields on the part. -/
theorem isOnPart_wordFields : IsOnPart G inA (wordFields hA inA Is) := fun x hx => by
  obtain ⟨I, rfl⟩ := exists_of_mem_wordFields hA inA hx
  exact ⟨I.1, rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Their words are the given ones. -/
theorem map_fieldWord_wordFields (hIs : ∀ I ∈ Is, I ≠ []) :
    (wordFields hA inA Is).map fieldWord = Is := by
  induction Is with
  | nil => rfl
  | cons I Is ih =>
    rw [wordFields, List.filterMap_cons, dif_pos (hIs I List.mem_cons_self)]
    exact congrArg₂ List.cons rfl (ih fun J hJ => hIs J (List.mem_cons_of_mem _ hJ))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of the fields equal to one is that of the composite fields. -/
theorem listDegree_wordFields (hIs : ∀ I ∈ Is, I ≠ []) :
    (G.variables ι).listDegree (wordFields hA inA Is) =
      (Is.map fun I => compositeDegree n inA I.length).sum := by
  conv_rhs => rw [← map_fieldWord_wordFields hA inA hIs, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨I, rfl⟩ := exists_of_mem_wordFields hA inA hx
  show compositeDegree n inA I.1.length - ((0 : ℕ) : ℤ) = compositeDegree n inA I.1.length
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- On the part they are one. -/
theorem boundaryForm_wordFields (b : Fin (boundaryCount G (wordFields hA inA Is))) (y : N)
    (hy : y ∈ (bif inA then G.aPart else G.aPartᶜ)) :
    boundaryForm (G := G) ((boundaryPositions G (wordFields hA inA Is)).get b) y =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) 1⟩ := by
  obtain ⟨I, hI⟩ := exists_of_mem_wordFields hA inA
    (List.get_mem (wordFields hA inA Is) ((boundaryPositions G (wordFields hA inA Is)).get b))
  rw [boundaryForm]
  erw [hI]
  exact congrArg (fun r : ℝ => (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
    (EuclideanSpace ℝ (Fin n)) (Fin 0) r⟩ : HomForm (EuclideanSpace ℝ (Fin n))))
      (Set.indicator_of_mem hy fun _ => (1 : ℝ))

variable {inA} {S : List (G.variables ι).Point}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A field on the part has the block of its word. -/
theorem block_eq_fieldWord (hS : IsOnPart G inA S) {x : (G.variables ι).Point} (hx : x ∈ S) :
    CompositeIndex.block? x.1 = some (inA, fieldWord x) := by
  obtain ⟨J, hJ⟩ := hS x hx
  obtain ⟨r | c, α⟩ := x
  · simp [CompositeIndex.block?] at hJ
  · simp only [CompositeIndex.block?, Option.some.injEq, Prod.mk.injEq] at hJ ⊢
    exact ⟨hJ.1, rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The words of fields on a part are not empty. -/
theorem fieldWord_ne_nil (hS : IsOnPart G inA S) : ∀ I ∈ S.map fieldWord, I ≠ [] := by
  intro I hI
  obtain ⟨⟨r | c, α⟩, hx, rfl⟩ := List.mem_map.1 hI
  · obtain ⟨J, hJ⟩ := hS _ hx
    simp [CompositeIndex.block?] at hJ
  · exact c.2.1.2

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The boundary vertices of fields on a part and of the fields equal to one with their words
correspond.** -/
theorem exists_boundaryPositions_wordFields (hS : IsOnPart G inA S) :
    ∃ f : Fin (wordFields hA inA (S.map fieldWord)).length → Fin S.length,
      boundaryPositions G S =
          (boundaryPositions G (wordFields hA inA (S.map fieldWord))).map f ∧
        ∀ a, CompositeIndex.block? (S.get (f a)).1 =
          CompositeIndex.block? ((wordFields hA inA (S.map fieldWord)).get a).1 := by
  have hw := map_fieldWord_wordFields hA inA (fieldWord_ne_nil hS)
  have hlen : (wordFields hA inA (S.map fieldWord)).length = S.length := by
    simpa using congrArg List.length hw
  refine ⟨Fin.cast hlen, ?_, fun a => ?_⟩
  · rw [boundaryPositions_of_isOnPart hS,
      boundaryPositions_of_isOnPart (isOnPart_wordFields hA inA)]
    exact List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
  · rw [block_eq_fieldWord hS (List.get_mem _ _),
      block_eq_fieldWord (isOnPart_wordFields hA inA) (List.get_mem _ _)]
    simp only [List.get_eq_getElem, Fin.val_cast, Option.some.injEq, Prod.mk.injEq, true_and]
    have he := List.getElem_of_eq hw (i := a.1) (by simp)
    rw [List.getElem_map, List.getElem_map] at he
    exact he.symm

end QuantisationTheory.BVBFV
