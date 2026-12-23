import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateColours
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Composition

/-!
# Stacks of coloured surfaces

A stack of two surfaces coloured by the same colours in the middle is coloured.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.stackSeamColour`,
  `ClarkMorrisonWalker.DisorientedSurface.stackAtomColour`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.IsColouredBy.stack`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker.DisorientedSurface

open BarNatan Sum

variable {S T U : DisorientedSmoothing} {f : DisorientedSurface S T} {g : DisorientedSurface T U}
  {cS : S.Circle ⊕ S.Mark × Bool → Bool} {cT : T.Circle ⊕ T.Mark × Bool → Bool}
  {cU : U.Circle ⊕ U.Mark × Bool → Bool} {c : f.Seam → Bool} {c' : g.Seam → Bool}

/-- The colours of the seams of a stack, those of the two surfaces agreeing at the middle. -/
def stackSeamColour (hcT : ∀ m b, atomColour cS cT c (inr (inr (f.seamOf (inr m), b))) =
      cT (inr (m, b)))
    (hcT' : ∀ m b, atomColour cT cU c' (inr (inr (g.seamOf (inl m), b))) = cT (inr (m, b))) :
    f.StackedSeam g → Bool :=
  Quot.lift (Sum.elim c c') (by
    rintro _ _ ⟨m, rfl, rfl⟩
    exact (hcT m true).trans (hcT' m true).symm)

variable (hcT : ∀ m b, atomColour cS cT c (inr (inr (f.seamOf (inr m), b))) = cT (inr (m, b)))
  (hcT' : ∀ m b, atomColour cT cU c' (inr (inr (g.seamOf (inl m), b))) = cT (inr (m, b)))

/-- The colours of the atoms of a stack. -/
def stackAtomColour : f.StackAtom g → Bool :=
  Sum.elim (cS ∘ inl) (Sum.elim (cT ∘ inl) (Sum.elim (cU ∘ inl) fun x =>
    bif x.2 then stackSeamColour hcT hcT' x.1 else !stackSeamColour hcT hcT' x.1))

theorem stackAtomColour_lower (a : SurfaceAtom S T f.Seam) :
    stackAtomColour hcT hcT' (lowerAtom f g a) = atomColour cS cT c a := by
  rcases a with a | a | ⟨z, b⟩ <;> rfl

theorem stackAtomColour_upper (a : SurfaceAtom T U g.Seam) :
    stackAtomColour hcT hcT' (upperAtom f g a) = atomColour cT cU c' a := by
  rcases a with a | a | ⟨z, b⟩ <;> rfl

theorem stackAtomColour_outer (a : SurfaceAtom S U (f.StackedSeam g)) :
    atomColour cS cU (stackSeamColour hcT hcT') a = stackAtomColour hcT hcT' (outerAtom f g a) := by
  rcases a with a | a | ⟨z, b⟩ <;> rfl

/-- The pieces of a stack of coloured surfaces have one colour each. -/
theorem stackAtomColour_eq_of_mem
    (hc : ∀ R ∈ f.regions, ∀ a ∈ R.boundary, ∀ b ∈ R.boundary,
      atomColour cS cT c a = atomColour cS cT c b)
    (hc' : ∀ R ∈ g.regions, ∀ a ∈ R.boundary, ∀ b ∈ R.boundary,
      atomColour cT cU c' a = atomColour cT cU c' b) :
    ∀ p ∈ stackPieces f g, ∀ a ∈ p.boundary, ∀ a' ∈ p.boundary,
      stackAtomColour hcT hcT' a = stackAtomColour hcT hcT' a' := by
  intro p hp a ha a' ha'
  rcases Multiset.mem_add.1 hp with h | h <;> obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.1 h <;>
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha <;>
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha'
  · rw [stackAtomColour_lower, stackAtomColour_lower, hc R hR x hx y hy]
  · rw [stackAtomColour_upper, stackAtomColour_upper, hc' R hR x hx y hy]

/-- A stack of two coloured surfaces is coloured by the colours at its ends. -/
theorem IsColouredBy.stack (hf : f.IsColouredBy cS cT) (hg : g.IsColouredBy cT cU) :
    (f.stack g).IsColouredBy cS cU := by
  obtain ⟨c, hc, hcS, hcT⟩ := hf
  obtain ⟨c', hc', hcT', hcU⟩ := hg
  refine ⟨stackSeamColour hcT hcT', fun R hR a ha b hb => ?_, fun m b => hcS m b,
    fun m b => hcU m b⟩
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
  exact (stackAtomColour_outer hcT hcT' a).trans ((label_eq_of_mem_amalgamate _
    (stackAtomColour_eq_of_mem hcT hcT' hc hc') hQ
    (ComponentData.mem_comap_boundary _ |>.1 ha)
    (ComponentData.mem_comap_boundary _ |>.1 hb)).trans (stackAtomColour_outer hcT hcT' b).symm)

end Canon.ClarkMorrisonWalker.DisorientedSurface

end
