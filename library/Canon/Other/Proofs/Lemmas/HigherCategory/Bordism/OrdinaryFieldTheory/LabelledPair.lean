import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalHomotopy

/-!
# Labelled pairs of disjoint families of bordisms

Two families over one grid with disjoint members form a family with two labels. Its images under
the two projections to `⟨1⟩` are the families, and its fold is their union.

## Main definitions

* `Canon.Bordism.BordismFamilyOfDim.pair`.

## Main results

* `Canon.Bordism.BordismFamilyOfDim.pair_proj_zero`, `pair_proj_one`, `fold_part`.
-/

open CategoryTheory Set

noncomputable section

namespace Canon.Bordism.BordismFamilyOfDim

variable {D n : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- Two families over one grid with disjoint members, labelled apart. -/
def pair (v v' : BordismFamilyOfDim D n 1 k a.len) (hI : v'.intervals = v.intervals)
    (hd : Disjoint (v.part 0) (v'.part 0)) : BordismFamilyOfDim D n 2 k a.len where
  intervals := v.intervals
  part := ![v.part 0, v'.part 0]
  isBordismFamily := Fin.forall_fin_two.2 ⟨v.isBordismFamily 0, hI ▸ v'.isBordismFamily 0⟩
  disjoint i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hd | exact hd.symm

variable {v v' : BordismFamilyOfDim D n 1 k a.len} {hI : v'.intervals = v.intervals}
  {hd : Disjoint (v.part 0) (v'.part 0)}

/-- The image of a labelled family at a point is the member with that label. -/
theorem reindex_proj_part (w : BordismFamilyOfDim D n 2 k a.len) (β : Fin 2) :
    (w.reindex (SegalGamma.proj 2 β).toFun (fun _ ↦ OrderHom.id) (𝟙 a)).part 0 = w.part β := by
  ext p
  simp only [reindex, reindexPart, IntervalGrid.reindex_id, TopologicalSimplex.map_id]
  constructor
  · rintro ⟨-, γ, hγ, hp⟩
    obtain rfl : γ = β := by
      by_contra h
      simp [SegalGamma.proj, h] at hγ
    exact hp
  · exact fun hp ↦ ⟨(w.isBordismFamily β).mem_box _ hp, β, by simp [SegalGamma.proj], hp⟩

/-- The first projection of a pair is its first family. -/
theorem pair_proj_zero :
    (pair v v' hI hd).reindex (SegalGamma.proj 2 0).toFun (fun _ ↦ OrderHom.id) (𝟙 a) = v := by
  refine BordismFamilyOfDim.ext v.intervals.reindex_id (funext fun β ↦ ?_)
  obtain rfl : β = 0 := Subsingleton.elim _ _
  exact reindex_proj_part _ 0

/-- The second projection of a pair is its second family. -/
theorem pair_proj_one :
    (pair v v' hI hd).reindex (SegalGamma.proj 2 1).toFun (fun _ ↦ OrderHom.id) (𝟙 a) = v' := by
  refine BordismFamilyOfDim.ext (v.intervals.reindex_id.trans hI.symm) (funext fun β ↦ ?_)
  obtain rfl : β = 0 := Subsingleton.elim _ _
  exact reindex_proj_part _ 1

/-- The fold of a labelled family is the union of its members. -/
theorem fold_part (w : BordismFamilyOfDim D n 2 k a.len) :
    (w.reindex (SegalGamma.sumMap 2).toFun (fun _ ↦ OrderHom.id) (𝟙 a)).part 0 =
      w.part 0 ∪ w.part 1 := by
  ext p
  simp only [reindex, reindexPart, IntervalGrid.reindex_id, TopologicalSimplex.map_id]
  constructor
  · rintro ⟨-, γ, -, hp⟩
    fin_cases γ
    exacts [Or.inl hp, Or.inr hp]
  · rintro (hp | hp)
    exacts [⟨(w.isBordismFamily 0).mem_box _ hp, 0, rfl, hp⟩,
      ⟨(w.isBordismFamily 1).mem_box _ hp, 1, rfl, hp⟩]

end Canon.Bordism.BordismFamilyOfDim

namespace Canon

open Simplicial Opposite Bordism

/-- A map of labels acts on the bordisms in one direction by reindexing. -/
theorem segalSpaces_pBordOfDim_map {D : ℕ} {m m' : SegalGamma} (f : m ⟶ m')
    (b : SimplexCategory) (c : SimplexCategory)
    (v : (((PBordOfDim D 1).segalSpaces.obj m).obj (op b)).obj (op c)) :
    ((((PBordOfDim D 1).segalSpaces.map f).app (op b)).app (op c)) v =
      BordismFamilyOfDim.reindex v f.toFun (fun _ ↦ OrderHom.id) (𝟙 c) :=
  rfl

end Canon
