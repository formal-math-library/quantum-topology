/-
The labels that a list of simplices uses, and the list on their numbers.
-/
import Canon.Lemmas.NormalSurfaces.Decide.Classes
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch
import Canon.Manifold3.SphereRecognition

/-!
# The used labels of a list

The labels of a list that occur in a member are numbered in increasing order, and the members are
rewritten on these numbers, so that every number below their count is a vertex.

## Main definitions

* `NormalSurfaces.Haken.usedLabels`, `NormalSurfaces.Haken.compactMembers`.
-/

open NormalSurface

namespace NormalSurfaces.Haken

variable (d : ℕ × List (List ℕ))

/-- The labels up to the bound that occur in a member, in increasing order. -/
def usedLabels : List ℕ :=
  (List.range (d.1 + 1)).filter fun v => d.2.any fun l => decide (l.idxOf v < l.length)

/-- The members on the numbers of their labels. -/
def compactMembers : List (List ℕ) := d.2.map fun l => l.map (usedLabels d).idxOf

variable {d}

/-- The used labels are those up to the bound in a member. -/
theorem mem_usedLabels {v : ℕ} : v ∈ usedLabels d ↔ v ≤ d.1 ∧ ∃ l ∈ d.2, v ∈ l := by
  simp [usedLabels, List.idxOf_lt_length_iff]

/-- The used labels increase. -/
theorem pairwise_usedLabels : (usedLabels d).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- The used labels have no repetition. -/
theorem nodup_usedLabels : (usedLabels d).Nodup :=
  pairwise_usedLabels.imp fun h => h.ne

/-- The label with a number below the count. -/
def labelAt (i : Fin (usedLabels d).length) : Fin (d.1 + 1) :=
  ⟨(usedLabels d)[i], Nat.lt_succ_of_le (mem_usedLabels.1 (List.getElem_mem _)).1⟩

/-- The numbering increases. -/
theorem strictMono_labelAt : StrictMono (labelAt (d := d)) := fun i j h =>
  List.pairwise_iff_getElem.1 pairwise_usedLabels i j i.isLt j.isLt h

/-- A label of a member has a number. -/
theorem exists_labelAt_eq {v : Fin (d.1 + 1)} {l : List ℕ} (hl : l ∈ d.2) (hv : (v : ℕ) ∈ l) :
    ∃ i, labelAt i = v :=
  have h : (v : ℕ) ∈ usedLabels d := mem_usedLabels.2 ⟨Nat.lt_succ_iff.1 v.isLt, l, hl, hv⟩
  ⟨⟨_, List.idxOf_lt_length_iff.2 h⟩, Fin.ext (List.getElem_idxOf _)⟩

/-- Every number is a label of some member. -/
theorem exists_mem_labelAt (i : Fin (usedLabels d).length) :
    ∃ l ∈ d.2, (labelAt i : ℕ) ∈ l :=
  (mem_usedLabels.1 (List.getElem_mem _)).2

/-- The number of a label is its place. -/
theorem idxOf_labelAt (i : Fin (usedLabels d).length) :
    (usedLabels d).idxOf (labelAt i : ℕ) = i :=
  nodup_usedLabels.idxOf_getElem i i.isLt

/-- A number is in a rewritten member when its label is in the member. -/
theorem mem_map_idxOf_iff {l : List ℕ} (hl : l ∈ d.2) (hle : ∀ v ∈ l, v ≤ d.1)
    (i : Fin (usedLabels d).length) :
    (i : ℕ) ∈ l.map (usedLabels d).idxOf ↔ (labelAt i : ℕ) ∈ l := by
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, e⟩
    have hu : v ∈ usedLabels d := mem_usedLabels.2 ⟨hle v hv, l, hl, hv⟩
    rw [← idxOf_labelAt i, List.idxOf_inj hu] at e
    exact e ▸ hv
  · exact fun h => ⟨_, h, idxOf_labelAt i⟩

/-- The used labels are primitive recursive. -/
theorem primrec_usedLabels : Primrec usedLabels :=
  primrec_list_filter (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
    (primrec_list_any (Primrec.snd.comp Primrec.fst) (Primrec.nat_lt.comp
      (Primrec.list_idxOf.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.list_length.comp Primrec.snd)).decide.to₂).to₂

/-- The rewritten members are primitive recursive. -/
theorem primrec_compactMembers : Primrec compactMembers :=
  Primrec.list_map Primrec.snd (Primrec.list_map Primrec.snd (Primrec.list_idxOf.comp Primrec.snd
    (primrec_usedLabels.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂

end NormalSurfaces.Haken
