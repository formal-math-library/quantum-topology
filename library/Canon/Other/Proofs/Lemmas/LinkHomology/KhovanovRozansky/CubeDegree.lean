import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Degree
import Mathlib.Data.ZMod.Basic

/-!
# The bidegree of the cube differential

Each edge raises the homological degree by one and keeps the quantum degree, so the homology is
that of a complex of graded vector spaces.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D : LinkDiagram} {n : ℕ}

/-- The degree that the rows of one crossing add. -/
def crossingDegree (n : ℕ) (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (T : Finset (Fin 2)) : ℤ :=
  ∑ t ∈ T, rowDegree D n s (crossingRow D c t)

lemma basisDegree_replacePart (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (S : Finset (Fin (numRows D))) (T : Finset (Fin 2)) :
    basisDegree D n s (replacePart D c S T) =
      (∑ r ∈ outerPart c S, rowDegree D n s r) + crossingDegree n s c T - s.card :=
  congrArg (· - (s.card : ℤ)) (PairMap.sum_replaceSet c S T (rowDegree D n s))

lemma sum_outer_eq (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (S : Finset (Fin (numRows D))) :
    ∑ r ∈ outerPart c S, rowDegree D n (symmDiff s {c}) r =
      ∑ r ∈ outerPart c S, rowDegree D n s r := by
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [outerPart, mem_replacePart, Finset.notMem_empty, false_and, exists_false,
    or_false] at hr
  induction r using Fin.addCases with
  | right f => simp [rowDegree]
  | left q =>
    have hq : q.divNat ≠ c := fun h => hr.2 (finProdFinEquiv.symm q).2 (by
      rw [crossingRow, ← h, finProdFinEquiv_symm_apply, ← finProdFinEquiv_symm_apply,
        Equiv.apply_symm_apply])
    simp [rowDegree, Finset.mem_symmDiff, hq]

lemma rowDegree_crossingRow (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (t : Fin 2) : rowDegree D n s (crossingRow D c t) =
      if c ∈ s ∧ t = 1 then 3 - (n : ℤ) else 1 - n := by
  simp only [rowDegree, crossingRow, Fin.append_left, Equiv.symm_apply_apply]

lemma hasDegree_localEntry (c : Fin D.numCrossings) (s : Finset (Fin D.numCrossings))
    (L T : Finset (Fin 2)) :
    HasDegree (localEntry (if c ∈ s then
        chiZero n (cornerVariable D c 0) (cornerVariable D c 1) (cornerVariable D c 2)
          (cornerVariable D c 3)
      else
        chiOne n (cornerVariable D c 0) (cornerVariable D c 1) (cornerVariable D c 2)
          (cornerVariable D c 3)) L T)
      (1 + (crossingDegree n (symmDiff s {c}) c T - (symmDiff s {c}).card) -
        (crossingDegree n s c L - s.card)) := by
  have h₀ := hasDegree_cornerVariable (D := D) c 0
  have h₁ := hasDegree_cornerVariable (D := D) c 1
  have h₂ := hasDegree_cornerVariable (D := D) c 2
  have h₃ := hasDegree_cornerVariable (D := D) c 3
  have hG := (hasDegree_crossCoeff h₀ h₁ h₂ h₃ (n + 1))
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have cases4 : ∀ X : Finset (Fin 2), X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = Finset.univ := by decide
  by_cases hcs : c ∈ s
  swap
  · have hcs' : c ∈ symmDiff s {c} := by simp [Finset.mem_symmDiff, hcs]
    have hcard : ((symmDiff s {c}).card : ℤ) = s.card + 1 := by
      have : symmDiff s {c} = insert c s := by
        ext r
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hr : r = c <;> simp [hr, hcs]
      rw [this, Finset.card_insert_of_notMem hcs]
      push_cast
      rfl
    rw [if_neg hcs, hcard]
    rcases cases4 L with rfl | rfl | rfl | rfl <;> rcases cases4 T with rfl | rfl | rfl | rfl <;>
      simp [localEntry, localIndex, chiOne, crossingDegree, rowDegree_crossingRow, hu, hcs,
        hcs'] <;>
      first
      | exact HasDegree.zero _
      | exact HasDegree.one.congr (by ring)
      | exact h₀.congr (by ring)
      | exact h₂.congr (by ring)
      | exact (h₀.sub h₂).congr (by ring)
      | exact hG.neg.congr (by push_cast; ring)
  · have hcs' : c ∉ symmDiff s {c} := by simp [Finset.mem_symmDiff, hcs]
    have hcard : ((symmDiff s {c}).card : ℤ) = s.card - 1 := by
      have : symmDiff s {c} = s.erase c := by
        ext r
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hr : r = c <;> simp [hr, hcs]
      rw [this, Finset.card_erase_of_mem hcs]
      have := Finset.card_pos.2 ⟨c, hcs⟩
      omega
    rw [if_pos hcs, hcard]
    rcases cases4 L with rfl | rfl | rfl | rfl <;> rcases cases4 T with rfl | rfl | rfl | rfl <;>
      simp [localEntry, localIndex, chiZero, crossingDegree, rowDegree_crossingRow, hu, hcs,
        hcs'] <;>
      first
      | exact HasDegree.zero _
      | exact HasDegree.one.congr (by ring)
      | exact HasDegree.one.neg.congr (by ring)
      | exact h₀.congr (by ring)
      | exact h₂.neg.congr (by ring)
      | exact (h₀.sub h₂).congr (by ring)
      | exact hG.congr (by push_cast; ring)

lemma neighbourMap_mem_part (c : Fin D.numCrossings) (s : Finset (Fin D.numCrossings))
    {p : ZMod 2} {j : ℤ} {f : ResolutionChain D}
    (hf : f ∈ resolutionPart D n (symmDiff s {c}) p j) :
    neighbourMap n s c f ∈ resolutionPart D n s p (j + 1) := by
  rw [mem_resolutionPart] at hf ⊢
  intro S
  rw [neighbourMap, crossingMap_apply]
  constructor
  · intro hp
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases he : (localIndex (localPart D c S)).1 = (localIndex T).1
    · refine mul_eq_zero_of_right _ ((hf _).1 fun h => hp ?_)
      rw [← h]
      conv_lhs => rw [← replacePart_localPart c S]
      have hcard : ∀ T, (replacePart D c S T).card = (outerPart c S).card + T.card :=
        PairMap.card_replaceSet c S
      rw [hcard, hcard, Nat.cast_add, Nat.cast_add]
      exact congrArg _ ((ZMod.natCast_eq_natCast_iff' _ _ _).2 (congrArg Fin.val he))
    · exact mul_eq_zero_of_left (if_neg he) _
  · refine HasDegree.sum _ fun T _ => ((hasDegree_localEntry c s _ T).mul (hf _).2).congr ?_
    rw [basisDegree_replacePart, sum_outer_eq]
    conv_rhs => rw [← replacePart_localPart c S, basisDegree_replacePart]
    ring

lemma edgeMap_mem_part (c : Fin D.numCrossings) (s : Finset (Fin D.numCrossings))
    (hs : c ∈ s ↔ D.isPositive c = false) {p : ZMod 2} {j : ℤ} {f : ResolutionChain D}
    (hf : f ∈ resolutionPart D n (symmDiff s {c}) p j) :
    edgeMap n D c f ∈ resolutionPart D n s p (j + 1) := by
  rw [edgeMap_eq_neighbourMap hs]
  exact neighbourMap_mem_part c s hf

/-- An edge raises the height of a resolution by one and lowers its quantum shift by one. -/
lemma height_shift_of_endsAt {s : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (hc : EndsAt s c) :
    resolutionHeight D s = resolutionHeight D (symmDiff s {c}) + 1 ∧
      resolutionShift n D s = resolutionShift n D (symmDiff s {c}) - 1 := by
  constructor
  · unfold resolutionHeight
    by_cases hp : D.isPositive c = true
    · have hcs : c ∉ s := fun h => by simp [EndsAt, hp] at hc; exact hc h
      have : symmDiff s {c} = insert c s := by
        ext r
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hr : r = c <;> simp [hr, hcs]
      rw [this, Finset.sum_insert hcs, if_pos hp]
      ring
    · have hcs : c ∈ s := hc.2 (by simpa using hp)
      have : symmDiff s {c} = s.erase c := by
        ext r
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hr : r = c <;> simp [hr, hcs]
      rw [this, ← Finset.sum_erase_add _ _ hcs, if_neg hp]
  · unfold resolutionShift
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ c),
      ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ c)]
    have he : ∀ a ∈ (Finset.univ : Finset (Fin D.numCrossings)).erase c,
        (a ∈ symmDiff s {c} ↔ a ∈ s) := fun a ha => by
      simp [Finset.mem_symmDiff, Finset.ne_of_mem_erase ha]
    rw [Finset.sum_congr rfl fun a ha =>
      show (if D.isPositive a then (if a ∈ symmDiff s {c} then (n : ℤ) else n - 1)
        else (if a ∈ symmDiff s {c} then -(n : ℤ) else 1 - n)) =
        (if D.isPositive a then (if a ∈ s then (n : ℤ) else n - 1)
          else (if a ∈ s then -(n : ℤ) else 1 - n)) by simp only [he a ha]]
    by_cases hp : D.isPositive c = true
    · have hcs : c ∉ s := fun h => by simp [EndsAt, hp] at hc; exact hc h
      simp [hp, hcs, Finset.mem_symmDiff]
      ring
    · have hcs : c ∈ s := hc.2 (by simpa using hp)
      simp [hp, hcs, Finset.mem_symmDiff]

/-- The cube differential raises the homological degree by one and keeps the quantum degree. -/
theorem linkCubeDifferential_mem_part {p : ZMod 2} {i j : ℤ} {f : CubeChain D}
    (hf : f ∈ cubePart n D p i j) :
    linkCubeDifferential n D f ∈ cubePart n D p (i + 1) j := by
  intro s
  have key : ∀ c, EndsAt s c →
      resolutionHeight D s = resolutionHeight D (symmDiff s {c}) + 1 ∧
      resolutionShift n D s = resolutionShift n D (symmDiff s {c}) - 1 :=
    fun c hc => height_shift_of_endsAt hc
  rw [linkCubeDifferential_apply]
  refine ⟨fun hi => Finset.sum_eq_zero fun c _ => ?_, sum_mem fun c _ => ?_⟩
  · split
    · next hc =>
      rw [(hf (symmDiff s {c})).1 fun h => hi (by rw [(key c hc).1, h]), map_zero, smul_zero]
    · rfl
  · split
    · next hc =>
      refine Submodule.smul_mem _ _ ?_
      have := edgeMap_mem_part c s hc (hf (symmDiff s {c})).2
      rwa [show j - resolutionShift n D (symmDiff s {c}) + 1 = j - resolutionShift n D s by
        rw [(key c hc).2]; ring] at this
    · exact zero_mem _

end Canon.LinkHomology.KhovanovRozansky
