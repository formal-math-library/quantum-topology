/-
The index sums of the two sides of a 2–3 move agree.
-/
import Canon.Lemmas.ThreeDIndex.LatticeSum
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Weights
import Canon.Lemmas.ThreeDIndex.OneEfficient
import Canon.Lemmas.ThreeDIndex.SummandTransport

/-!
# The state sums of the two sides of a 2–3 move

Read over common index types, in the coordinates of the pentagon identity, the rows and turning
numbers of a 2–3 move form `IsTwoThreeData`, so the sums over classes of edge weights are equal.
-/

noncomputable section

open Finset Equiv HahnSeries ThreeDIndex ThreeDIndex.Moves

namespace TuraevViro.GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

namespace TwoThreeMove

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')

open Classical in
/-- The old tetrahedra, with the two of the bipyramid apart in the order of the pentagon
identity. -/
def oldTetEquiv : {t : T.Tet // t ∉ Set.range m.oldTet} ⊕ Fin 2 ≃ T.Tet :=
  Equiv.ofBijective (Sum.elim Subtype.val fun i => m.oldTet i.rev)
    ⟨(Subtype.val_injective.sumElim (m.oldTet_injective.comp Fin.rev_injective))
      fun t i h => t.2 ⟨i.rev, h.symm⟩,
    fun t => if h : t ∈ Set.range m.oldTet then
        h.elim fun j hj => ⟨Sum.inr j.rev, by simp [hj]⟩
      else ⟨Sum.inl ⟨t, h⟩, rfl⟩⟩

open Classical in
/-- The new tetrahedra, with the three of the bipyramid apart and the others named by the old
ones. -/
def newTetEquiv : {t : T.Tet // t ∉ Set.range m.oldTet} ⊕ Fin 3 ≃ T'.Tet :=
  Equiv.ofBijective (Sum.elim (fun t => (m.keep t).1) m.newTet)
    ⟨((Subtype.val_injective.comp m.keep.injective).sumElim m.newTet_injective)
      fun t k h => (m.keep t).2 ⟨k, h.symm⟩,
    fun t => if h : t ∈ Set.range m.newTet then h.elim fun k hk => ⟨Sum.inr k, hk⟩
      else ⟨Sum.inl (m.keep.symm ⟨t, h⟩), by simp⟩⟩

open Classical in
/-- The sums over classes of edge weights of a multicurve and the induced one are equal. -/
theorem exists_isIndexSum {γ : T.NormalMulticurve} {γ' : T'.NormalMulticurve}
    (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) (h : T.IsOneEfficient) (h' : T'.IsOneEfficient)
    (hγ : m.IsInduced γ γ') :
    ∃ I, T.IsIndexSum γ.turningNumber I ∧ T'.IsIndexSum γ'.turningNumber I := by
  obtain ⟨I, hI⟩ := hT.exists_isIndexSum (hT.isOneEfficient_iff.1 h) γ.turningNumber
  obtain ⟨I', hI'⟩ := hT'.exists_isIndexSum (hT'.isOneEfficient_iff.1 h') γ'.turningNumber
  suffices I = I' by exact ⟨I, hI, this ▸ hI'⟩
  obtain ⟨E, hEimage, hE⟩ := m.exists_edgeEquiv
  let σ : {t : T.Tet // t ∉ Set.range m.oldTet} ⊕ Fin 2 → Perm (Fin 3) :=
    Sum.elim (fun _ => 1) m.oldCoord
  let σ' : {t : T.Tet // t ∉ Set.range m.oldTet} ⊕ Fin 3 → Perm (Fin 3) :=
    Sum.elim (fun _ => 1) m.newCoord
  have data : IsTwoThreeData
      (fun e x c => (T.edgeCount (Equiv.refl _ e) (m.oldTetEquiv x) (σ x c) : ℤ))
      (fun o x c => (T'.edgeCount (E o) (m.newTetEquiv x) (σ' x c) : ℤ))
      (fun x c => γ.turningNumber (m.oldTetEquiv x) (σ x c))
      (fun x c => γ'.turningNumber (m.newTetEquiv x) (σ' x c)) :=
    { old_row := fun e t j => m.edgeCount_keep hE t j (some e)
      new_row := fun t j => m.edgeCount_keep hE t j none
      new_row_bipyramid := fun k c => m.edgeCount_none hE k c
      turning := fun t j => congrFun (m.turningNumber_keep γ hγ t) j
      turning_bipyramid := m.bipyramidRelation_turningNumber γ hγ
      row_bipyramid := fun e => m.bipyramidRelation_edgeCount hE e }
  obtain ⟨s, hs, rfl⟩ :=
    hI.exists_family_equiv (hT.indexSummand_add_of_mem_cuspLattice _) (Equiv.refl _) m.oldTetEquiv σ
  obtain ⟨s', hs', rfl⟩ :=
      hI'.exists_family_equiv (hT'.indexSummand_add_of_mem_cuspLattice _) E m.newTetEquiv σ'
  exact (data.hsum_eq (fun w hw => by simpa using m.restrict_mem_cuspLattice hEimage hw)
    (fun w hw => m.existsUnique_extend_mem_cuspLattice hE hw) s' s hs' hs).symm

end TwoThreeMove

end TuraevViro.GluedTetrahedra

end
