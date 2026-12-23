import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Homology
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.MoveMaps

/-!
# Chain maps of disoriented complexes from their entries

A chain map between disoriented complexes is the same as a morphism from each state to each state
of the same height that commutes with the edges of the two cubes.

## Main definitions

* `ClarkMorrisonWalker.ofEntries`: the chain map with given entries.

## Main results

* `ClarkMorrisonWalker.mapEntry_ofEntries`, `ClarkMorrisonWalker.hom_ext_mapEntry`;
* `ClarkMorrisonWalker.mapEntry_comp`;
* `ClarkMorrisonWalker.isHomogeneous_of_mapEntry`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' D'' : LinkDiagram}
  {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'} {h'' : IsSquareZero R ω D''}

/-- A sum over all states of terms that vanish off a height is the sum over that height. -/
theorem sum_stateLayer_eq_sum {M : Type*} [AddCommMonoid M] {r : ℤ}
    {F : Finset (Fin D.numCrossings) → M} (hF : ∀ B, stateHeight D B ≠ r → F B = 0) :
    ∑ B : StateLayer D r, F B.1 = ∑ B, F B := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun B => stateHeight D B = r)
    (fun _ => by simp [stateHeight]) F]
  exact Finset.sum_subset (Finset.subset_univ _) fun B _ hB => hF B (by simpa using hB)

/-- An edge of the cube raises the height by one. -/
theorem edgeMap_eq_zero {B C : Finset (Fin D.numCrossings)}
    (hne : stateHeight D C ≠ stateHeight D B + 1) : edgeMap ω D B C = 0 :=
  if_neg fun he => hne (by simp only [stateHeight]; have := he.2; omega)

/-- The differential of the disoriented complex is the matrix of the edges. -/
theorem disorientedComplex_d (h : IsSquareZero R ω D) (r : ℤ) :
    (disorientedComplex D h).d r (r + 1) = bracketHom R ω D r :=
  CochainComplex.of_d _ _ _

/-- The chain map whose entries are the given morphisms: they vanish between different heights and
commute with the edges. -/
def ofEntries
    (x : ∀ (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)),
      StateHom R ω B B')
    (hx : ∀ B B', stateHeight D' B' ≠ stateHeight D B → x B B' = 0)
    (hcomm : ∀ B C, stateHeight D' C = stateHeight D B + 1 →
      ∑ B', x B B' ≫ edgeMap ω D' B' C = ∑ A, edgeMap ω D B A ≫ x A C) :
    disorientedComplex D h ⟶ disorientedComplex D' h' where
  f r B B' := x B.1 B'.1
  comm' := by
    rintro r _ (rfl : r + 1 = _)
    rw [disorientedComplex_d, disorientedComplex_d]
    refine Mat_.hom_ext _ _ fun (B : StateLayer D r) (C : StateLayer D' (r + 1)) => ?_
    show ∑ B' : StateLayer D' r, x B.1 B'.1 ≫ edgeMap ω D' B'.1 C.1 =
      ∑ A : StateLayer D (r + 1), edgeMap ω D B.1 A.1 ≫ x A.1 C.1
    rw [sum_stateLayer_eq_sum (F := fun B' => x B.1 B' ≫ edgeMap ω D' B' C.1) fun B' hB' => by
        rw [hx _ _ (by simpa [stateHeight, B.2] using hB'), Limits.zero_comp],
      sum_stateLayer_eq_sum (F := fun A => edgeMap ω D B.1 A ≫ x A C.1) fun A hA => by
        rw [hx _ _ (by simpa [stateHeight, C.2] using Ne.symm hA), Limits.comp_zero]]
    exact hcomm B.1 C.1 (by simp [stateHeight, B.2, C.2])

/-- The matrix of a chain map consists of its entries. -/
theorem f_apply_eq_mapEntry (φ : disorientedComplex D h ⟶ disorientedComplex D' h') (r : ℤ)
    (B : StateLayer D r) (B' : StateLayer D' r) : φ.f r B B' = mapEntry φ B.1 B'.1 := by
  obtain ⟨B, rfl⟩ := B
  obtain ⟨B', hB'⟩ := B'
  show _ = dite (stateHeight D' B' = stateHeight D B)
    (fun hr => φ.f (stateHeight D B) ⟨B, rfl⟩ ⟨B', hr⟩) fun _ => (0 : StateHom R ω B B')
  exact Eq.symm (dif_pos hB')

/-- The entries of a chain map between different heights vanish. -/
theorem mapEntry_eq_zero (φ : disorientedComplex D h ⟶ disorientedComplex D' h')
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hne : stateHeight D' B' ≠ stateHeight D B) : mapEntry φ B B' = 0 :=
  dif_neg hne

@[simp]
theorem mapEntry_ofEntries (x hx hcomm) (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) :
    mapEntry (ofEntries (R := R) (ω := ω) (h := h) (h' := h') x hx hcomm) B B' = x B B' := by
  by_cases hr : stateHeight D' B' = stateHeight D B
  · exact (dif_pos hr).trans rfl
  · rw [mapEntry_eq_zero _ hr, hx B B' hr]

/-- Chain maps with the same entries are equal. -/
theorem hom_ext_mapEntry {φ ψ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (H : ∀ B B', mapEntry φ B B' = mapEntry ψ B B') : φ = ψ :=
  HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _
    fun (B : StateLayer D r) (B' : StateLayer D' r) => by
      rw [f_apply_eq_mapEntry, f_apply_eq_mapEntry, H]

/-- The entries of a composite are the sums over the states between. -/
theorem mapEntry_comp (φ : disorientedComplex D h ⟶ disorientedComplex D' h')
    (ψ : disorientedComplex D' h' ⟶ disorientedComplex D'' h'')
    (B : Finset (Fin D.numCrossings)) (B'' : Finset (Fin D''.numCrossings)) :
    mapEntry (φ ≫ ψ) B B'' = ∑ B', mapEntry φ B B' ≫ mapEntry ψ B' B'' := by
  by_cases hr : stateHeight D'' B'' = stateHeight D B
  · refine (dif_pos hr).trans ?_
    show ∑ B' : StateLayer D' (stateHeight D B),
      φ.f _ ⟨B, rfl⟩ B' ≫ ψ.f _ B' ⟨B'', hr⟩ = _
    refine Eq.trans (Finset.sum_congr rfl fun B' _ => ?_)
      (sum_stateLayer_eq_sum (r := stateHeight D B)
        (F := fun B' => mapEntry φ B B' ≫ mapEntry ψ B' B'') fun B' hB' => ?_)
    · exact congrArg₂ (· ≫ ·) (f_apply_eq_mapEntry φ _ ⟨B, rfl⟩ B')
        (f_apply_eq_mapEntry ψ _ B' ⟨B'', hr⟩)
    · rw [mapEntry_eq_zero φ hB', Limits.zero_comp]
  · rw [mapEntry_eq_zero _ hr]
    refine (Finset.sum_eq_zero fun B' _ => ?_).symm
    by_cases hr' : stateHeight D' B' = stateHeight D B
    · rw [mapEntry_eq_zero ψ (hr'.symm ▸ hr), Limits.comp_zero]
    · rw [mapEntry_eq_zero φ hr', Limits.zero_comp]

/-- The entries of a chain map commute with the edges of the two cubes. -/
theorem sum_mapEntry_comp_edgeMap (φ : disorientedComplex D h ⟶ disorientedComplex D' h')
    (B : Finset (Fin D.numCrossings)) (C : Finset (Fin D'.numCrossings)) :
    ∑ B', mapEntry φ B B' ≫ edgeMap ω D' B' C = ∑ A, edgeMap ω D B A ≫ mapEntry φ A C := by
  by_cases hr : stateHeight D' C = stateHeight D B + 1
  · have e := congrFun (congrFun (φ.comm (stateHeight D B) (stateHeight D B + 1)) ⟨B, rfl⟩) ⟨C, hr⟩
    rw [disorientedComplex_d, disorientedComplex_d] at e
    refine Eq.trans (Eq.trans ?_ e) ?_
    · show ∑ B', mapEntry φ B B' ≫ edgeMap ω D' B' C =
        ∑ B' : StateLayer D' (stateHeight D B), φ.f _ ⟨B, rfl⟩ B' ≫ edgeMap ω D' B'.1 C
      simp only [f_apply_eq_mapEntry]
      exact (sum_stateLayer_eq_sum (F := fun B' => mapEntry φ B B' ≫ edgeMap ω D' B' C)
        fun B' hB' => by rw [mapEntry_eq_zero φ hB', Limits.zero_comp]).symm
    · show ∑ A : StateLayer D (stateHeight D B + 1), edgeMap ω D B A.1 ≫ φ.f _ A ⟨C, hr⟩ =
        ∑ A, edgeMap ω D B A ≫ mapEntry φ A C
      simp only [f_apply_eq_mapEntry]
      exact sum_stateLayer_eq_sum (F := fun A => edgeMap ω D B A ≫ mapEntry φ A C) fun A hA => by
        rw [edgeMap_eq_zero hA, Limits.zero_comp]
  · refine (Finset.sum_eq_zero fun B' _ => ?_).trans (Finset.sum_eq_zero fun A _ => ?_).symm
    · by_cases hB' : stateHeight D' B' = stateHeight D B
      · rw [edgeMap_eq_zero (hB' ▸ hr), Limits.comp_zero]
      · rw [mapEntry_eq_zero φ hB', Limits.zero_comp]
    · by_cases hA : stateHeight D A = stateHeight D B + 1
      · rw [mapEntry_eq_zero φ (hA ▸ hr), Limits.comp_zero]
      · rw [edgeMap_eq_zero hA, Limits.zero_comp]

/-- A chain map is homogeneous if its entries between states of one height have the Euler
characteristics that its degree and the shifts ask for. -/
theorem isHomogeneous_of_mapEntry {φ : disorientedComplex D h ⟶ disorientedComplex D' h'} {d : ℤ}
    (H : ∀ B B', stateHeight D' B' = stateHeight D B → mapEntry φ B B' ∈
      UndottedDisorientedCob.ofEulerChar R ω (d + stateShift D B - stateShift D' B') _ _) :
    IsHomogeneous φ d := fun r B B' => by
  rw [f_apply_eq_mapEntry]
  exact H B.1 B'.1 (by simp [stateHeight, B.2, B'.2])

end Canon.ClarkMorrisonWalker

end
