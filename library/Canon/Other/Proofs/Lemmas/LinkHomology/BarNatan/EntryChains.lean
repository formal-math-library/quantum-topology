import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FormalChains

/-!
# Maps of chains given by entries between states

A matrix of formal cobordisms between the states of one height of two diagrams gives a map of
Khovanov chains, whether or not it commutes with the differentials. Stated equations between
composites of such matrices and formal chain maps pass to these maps.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan CategoryTheory

variable {D D' D'' : LinkDiagram} {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
  {hD'' : (VirtualTangleDiagram.ofLinkDiagram D'').IsPlanar}

/-- The family of matrices with the given entries between states of one height. -/
def entryFamily (E : ∀ B B', StateHom ℤ hD hD' B B') : FormalFamily hD hD' := fun r r' B B' =>
  if r = r' then E (layerState B) (layerState B') else 0

theorem entryFamily_self (E : ∀ B B', StateHom ℤ hD hD' B B') (r : ℤ)
    (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
    (B' : (VirtualTangleDiagram.ofLinkDiagram D').Layer r) :
    entryFamily E r r B B' = E (layerState B) (layerState B') :=
  if_pos rfl

theorem entryFamily_of_ne (E : ∀ B B', StateHom ℤ hD hD' B B') {r r' : ℤ} (h : r ≠ r') :
    entryFamily E r r' = 0 :=
  Mat_.hom_ext _ _ fun _ _ => if_neg h

variable (R : Type*) [CommRing R]

/-- The map of chains with the given entries between states of one height. -/
def entryChains (E : ∀ B B', StateHom ℤ hD hD' B B') :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  familyChains R (hD := hD) (hD' := hD') (entryFamily E)

/-- The coefficient between two generators of the map with given entries. -/
theorem entryChains_single (E : ∀ B B', StateHom ℤ hD hD' B B')
    (g : KhovanovGenerator D.toUnorientedDiagram) (g' : KhovanovGenerator D'.toUnorientedDiagram) :
    entryChains R E (Pi.single g 1) g' =
      if g.homologicalDegree = g'.homologicalDegree then
        (((-1) ^ (g.state.card.choose 2 + g'.state.card.choose 2) *
          entryValue (hD := hD) (hD' := hD') (E g.state g'.state) g.label g'.label : ℤ) : R)
      else 0 := by
  refine (congrFun (Matrix.mulVec_single_one _ g) g').trans ?_
  show ((familyCoeff (entryFamily E) g g' : ℤ) : R) = _
  split_ifs with h
  · obtain ⟨B, x⟩ := g
    obtain ⟨B', y⟩ := g'
    let r : ℤ := (B.card : ℤ) - D.numNegative
    let i : (VirtualTangleDiagram.ofLinkDiagram D).Layer r := ⟨B, rfl⟩
    let j : (VirtualTangleDiagram.ofLinkDiagram D').Layer r := ⟨B', h.symm⟩
    refine congrArg (fun n : ℤ => (n : R)) ((familyCoeff_layer _ i j x y).trans ?_)
    exact congrArg (_ * ·) (congrArg (fun e => entryValue (hD := hD) (hD' := hD') e x y)
      (entryFamily_self E r i j))
  · rw [familyCoeff_eq_zero _ (entryFamily_of_ne E h), Int.cast_zero]

/-- A formal chain map gives the map with its entries. -/
theorem formalChains_eq_entryChains {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    {E : ∀ B B', StateHom ℤ hD hD' B B'}
    (hE : ∀ r B B', chainEntry ℤ hD hD' φ r B B' = E (layerState B) (layerState B')) :
    formalChains R φ = entryChains R E := by
  rw [formalChains, entryChains]
  congr 1
  funext r r'
  by_cases h : r = r'
  · subst h
    rw [chainFamily_self]
    exact Mat_.hom_ext _ _ fun B B' => (hE r B B').trans (entryFamily_self E r B B').symm
  · rw [chainFamily_of_ne φ h, entryFamily_of_ne E h]

/-- An equation for entries followed by a chain map passes to chains. -/
theorem formalChains_comp_entryChains
    (φ : (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D'').bracket ℤ hD'')
    {E : ∀ B B', StateHom ℤ hD hD' B B'} {E' : ∀ B B'', StateHom ℤ hD hD'' B B''}
    (h : ∀ r (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
      (B'' : (VirtualTangleDiagram.ofLinkDiagram D'').Layer r),
      ∑ A, E (layerState B) (layerState A) ≫ chainEntry ℤ hD' hD'' φ r A B'' =
        E' (layerState B) (layerState B'')) :
    formalChains R φ ∘ₗ entryChains R E = entryChains R E' := by
  rw [formalChains, entryChains, entryChains,
    familyChains_comp _ _ id fun r r' h => entryFamily_of_ne E (Ne.symm h)]
  congr 1
  funext r r''
  rw [id]
  by_cases hr : r = r''
  · subst hr
    rw [chainFamily_self]
    refine Mat_.hom_ext _ _ fun B B'' => (Mat_.comp_apply _ _ B B'').trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun A _ => ?_) ((h r B B'').trans
      (entryFamily_self E' r B B'').symm)
    exact congrArg (· ≫ φ.f r A B'') (entryFamily_self E r B A)
  · rw [chainFamily_of_ne φ hr, entryFamily_of_ne E' hr, Limits.comp_zero]

/-- An equation for a chain map followed by entries passes to chains. -/
theorem entryChains_comp_formalChains
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD')
    {E : ∀ B B'', StateHom ℤ hD' hD'' B B''} {E' : ∀ B B'', StateHom ℤ hD hD'' B B''}
    (h : ∀ r (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
      (B'' : (VirtualTangleDiagram.ofLinkDiagram D'').Layer r),
      ∑ A, chainEntry ℤ hD hD' φ r B A ≫ E (layerState A) (layerState B'') =
        E' (layerState B) (layerState B'')) :
    entryChains R E ∘ₗ formalChains R φ = entryChains R E' := by
  rw [formalChains, entryChains, entryChains,
    familyChains_comp _ _ id fun r r' h => chainFamily_of_ne φ (Ne.symm h)]
  congr 1
  funext r r''
  rw [id, chainFamily_self]
  by_cases hr : r = r''
  · subst hr
    refine Mat_.hom_ext _ _ fun B B'' => (Mat_.comp_apply _ _ B B'').trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun A _ => ?_) ((h r B B'').trans
      (entryFamily_self E' r B B'').symm)
    exact congrArg (φ.f r B A ≫ ·) (entryFamily_self E r A B'')
  · rw [entryFamily_of_ne E hr, entryFamily_of_ne E' hr, Limits.comp_zero]

end Canon.LinkHomology

end
