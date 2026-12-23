import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Relabelling
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowPlacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StrictExclusion

/-!
# Removing one mark

A marking that has one mark more than another, which is joined to a neighbouring point by an arc,
gives the same complex up to isomorphism: the variable of that mark is excluded along the row of
the arc, by the same substitution in every resolution.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.Marking

variable {b : ℕ} {D : VirtualTangleDiagram b}

/-- The marking `μ` has one mark more than `μ'`: an arc of `μ` goes between this mark and the
point `value`, and with `value` put for the mark the variables at the crossings and the other arcs
are those of `μ'`. -/
structure Insertion (μ μ' : Marking D) where
  /-- The marks of `μ` are those of `μ'` and one more. -/
  mark : Option μ'.InternalMark ≃ μ.InternalMark
  /-- The neighbour of the new mark. -/
  value : μ'.Ring
  hasTotalDegree_value : HasTotalDegree value 2
  /-- The circles without marks are the same. -/
  circle : μ.MarklessCircle ≃ μ'.MarklessCircle
  /-- The arcs before the removed one. -/
  before : List (μ.Ring × μ.Ring)
  /-- The removed arc. -/
  removed : μ.Ring × μ.Ring
  /-- The arcs after the removed one. -/
  after : List (μ.Ring × μ.Ring)
  arcs_eq : μ.arcs = before ++ removed :: after
  removed_eq : removed.1 - removed.2 = exclusionForm mark value ∨
    removed.1 - removed.2 = -exclusionForm mark value
  cornerVariable_eq : ∀ c k,
    substitution mark value (μ.cornerVariable c k) = μ'.cornerVariable c k
  arcs_map : (before ++ after).map
    (Prod.map (substitution mark value) (substitution mark value)) = μ'.arcs

namespace Insertion

variable {μ μ' : Marking D} (I : Insertion μ μ')

include I in
lemma numRows_eq : μ.numRows = μ'.numRows + 1 := by
  have h₁ := congrArg List.length I.arcs_eq
  have h₂ := congrArg List.length I.arcs_map
  simp only [List.length_append, List.length_cons, List.length_map] at h₁ h₂
  simp only [numRows]
  omega

/-- The number of the removed row. -/
def removedRow : Fin μ.numRows :=
  Fin.natAdd _ ⟨I.before.length, by rw [I.arcs_eq]; simp⟩

/-- The places of the rows of `μ'` among those of `μ`. -/
def place : Fin μ'.numRows → Fin μ.numRows :=
  skipRow I.numRows_eq (D.numCrossings * 2 + I.before.length)

lemma strictMono_place : StrictMono I.place := strictMono_skipRow _ _

lemma mem_range_place (x : Fin μ.numRows) : x ∈ Set.range I.place ↔ x ≠ I.removedRow :=
  mem_range_skipRow _ _ (by simp [removedRow]) x

lemma place_row (c : Fin D.numCrossings) (t : Fin 2) :
    I.place (PairMap.row c t) = PairMap.row c t :=
  skipRow_row _ I.numRows_eq (Nat.le_add_right _ _) c t

lemma place_natAdd (r : Fin μ'.arcs.length) :
    ∃ q : Fin μ.arcs.length, I.place (Fin.natAdd _ r) = Fin.natAdd _ q ∧
      μ'.arcs.get r = Prod.map (substitution I.mark I.value) (substitution I.mark I.value)
        (μ.arcs.get q) := by
  obtain ⟨q, hq, hget⟩ := exists_skipRow_natAdd I.numRows_eq I.arcs_eq rfl
    (by simp [← I.arcs_map]) r
  refine ⟨q, hq, ?_⟩
  simp only [List.get_eq_getElem, hget, ← I.arcs_map, List.getElem_map]

variable (n : ℕ) (s : Finset (Fin D.numCrossings))

lemma first_place (i : Fin μ'.numRows) :
    μ'.first n s i = substitution I.mark I.value (μ.first n s (I.place i)) := by
  induction i using Fin.addCases with
  | left q =>
    obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [show Fin.castAdd μ'.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
      I.place_row, first_row, first_row]
    exact (map_crossingFirst (substitution I.mark I.value).toRingHom n
      (x := μ.cornerVariable c) (x' := μ'.cornerVariable c) (I.cornerVariable_eq c) t).symm
  | right r =>
    obtain ⟨q, hq, hget⟩ := I.place_natAdd r
    rw [hq]
    simp only [first, Fin.append_right, hget, Prod.map_fst, Prod.map_snd]
    exact (map_arcPolynomial (substitution I.mark I.value).toRingHom n _ _).symm

lemma second_place (i : Fin μ'.numRows) :
    μ'.second s i = substitution I.mark I.value (μ.second s (I.place i)) := by
  induction i using Fin.addCases with
  | left q =>
    obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [show Fin.castAdd μ'.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
      I.place_row, second_row, second_row]
    exact (map_crossingSecond (substitution I.mark I.value).toRingHom
      (x := μ.cornerVariable c) (x' := μ'.cornerVariable c) (I.cornerVariable_eq c) t).symm
  | right r =>
    obtain ⟨q, hq, hget⟩ := I.place_natAdd r
    rw [hq]
    simp only [second, Fin.append_right, hget, Prod.map_fst, Prod.map_snd, map_sub]

lemma rowDegree_place (i : Fin μ'.numRows) :
    μ'.rowDegree n s i = μ.rowDegree n s (I.place i) := by
  induction i using Fin.addCases with
  | left q =>
    obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [show Fin.castAdd μ'.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
      I.place_row, rowDegree_row, rowDegree_row]
  | right r =>
    obtain ⟨q, hq, -⟩ := I.place_natAdd r
    rw [hq]
    simp [rowDegree]

variable {ε : Fin b → Bool} (hε : D.isInward = ε)

lemma exists_koszulPartHom :
    ∃ φ : μ.koszulPart n hε s ⟶ μ'.koszulPart n hε s, MatrixFactorization.IsHomotopyEquiv φ ∧
      ∀ v S, φ.1 v S =
        substitution I.mark I.value (v (S.map ⟨I.place, I.strictMono_place.injective⟩)) := by
  refine exists_exclusionEquiv I.place I.strictMono_place I.removedRow I.mem_range_place
    I.hasTotalDegree_value ?_ ?_ (I.first_place n s) (I.second_place s) (I.rowDegree_place n s)
  · have h : μ.second s I.removedRow = I.removed.1 - I.removed.2 := by
      simp only [second, removedRow, Fin.append_right, List.get_eq_getElem]
      simp [I.arcs_eq]
    rw [h]
    exact I.removed_eq
  · rw [removedRow, rowDegree, Fin.append_right]

include I in
/-- Removing the mark does not change the complex. -/
theorem nonempty_tangleComplex_iso :
    Nonempty (μ.tangleComplex n hε ≅ μ'.tangleComplex n hε) := by
  choose φ hφ₁ hφ₂ using fun s => I.exists_koszulPartHom n s hε
  refine nonempty_tangleComplex_iso_of_koszulPart φ I.circle (fun s c v _ => ?_) hφ₁
  funext S
  refine (hφ₂ s (μ.neighbourMap n s c v) S).trans ?_
  refine (PairMap.map_map_embedding (substitution I.mark I.value).toRingHom
    ⟨I.place, I.strictMono_place.injective⟩ (fun c t => I.place_row c t) c
    (U' := if c ∈ s then
      chiZero n (μ'.cornerVariable c 0) (μ'.cornerVariable c 1) (μ'.cornerVariable c 2)
        (μ'.cornerVariable c 3)
      else chiOne n (μ'.cornerVariable c 0) (μ'.cornerVariable c 1) (μ'.cornerVariable c 2)
        (μ'.cornerVariable c 3)) (fun q => ?_) v S).trans ?_
  · by_cases hc : c ∈ s
    all_goals
      ext i j
      simp only [hc, if_true, if_false]
      fin_cases q <;> fin_cases i <;> fin_cases j <;>
        simp [chiZero, chiOne, map_crossCoeff, I.cornerVariable_eq]
  · exact congrFun (congrArg (μ'.neighbourMap n s c)
      (funext fun T => (hφ₂ (symmDiff s {c}) v T).symm)) S

end Insertion

end Canon.LinkHomology.KhovanovRozansky.Marking
