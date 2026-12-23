import Canon.Models.CoherentNerve.OpenBoxCube

universe u

namespace Canon.Models.CoherentNerve

open CategoryTheory Simplicial SSet

variable {β : Type u}

/-- The face `{b ∉ S}` of the cube `nerve (Set β)`: the chains whose largest set misses `b`. -/
def cubeFaceOut (b : β) : (nerve (Set β)).Subcomplex where
  obj _ := {x | b ∉ x.obj (Fin.last _)}
  map _ x hx h' := hx (leOfHom (x.map (homOfLE (Fin.le_last _))) h')

/-- The face `{b ∈ S}` of the cube `nerve (Set β)`: the chains whose smallest set contains
`b`. -/
def cubeFaceIn (b : β) : (nerve (Set β)).Subcomplex where
  obj _ := {x | b ∈ x.obj 0}
  map _ x hx := leOfHom (x.map (homOfLE (Fin.zero_le _))) hx

/-- HTT's open box at `i` is the union of the faces `{b ∉ S}` (`b ≠ i`) and `{b ∈ S}` (all `b`)
of the cube (HTT, proof of 1.1.5.10). -/
theorem cubeOpenBox_eq_iSup (i : β) :
    cubeOpenBox i = (⨆ b : {b // b ≠ i}, cubeFaceOut b.1) ⊔ ⨆ b : β, cubeFaceIn b := by
  ext d x
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ m => ?_
  simp only [Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union, Set.mem_iUnion]
  rw [mem_cubeOpenBox_iff]
  constructor
  · rintro (h | ⟨b, hb, h | h⟩)
    · exact Or.inr ⟨i, h⟩
    · exact Or.inl ⟨⟨b, hb⟩, h⟩
    · exact Or.inr ⟨b, h⟩
  · rintro (⟨b, h⟩ | ⟨b, h⟩)
    · exact Or.inr ⟨b.1, b.2, Or.inl h⟩
    · by_cases hb : b = i
      · subst hb
        exact Or.inl h
      · exact Or.inr ⟨b, hb, Or.inr h⟩

end Canon.Models.CoherentNerve
