import Canon.Other.Proofs.HigherCategory.Morita.Category

/-!
# The space of composite algebras at one parameter

Where the maps of the parameter keep composite algebras composite, the space of composite algebras
at a parameter is that of the diagram there.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ} {J : Type} [SmallCategory J] {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {j : J}
  {v : MultiSimplex (n + 1)} {q : SimplexCategory}

/-- A simplex at a parameter is one of the space of the diagram there. -/
theorem IsMoritaFamily.toConst {s : NerveSection (moritaProjection v q) (F.obj j)}
    (hs : IsMoritaFamily F s) :
    IsMoritaFamily ((Functor.const (Discrete PUnit.{1})).obj (F.obj j)) (j := ⟨⟨⟩⟩) s := by
  refine ⟨hs.1, hs.2.1, fun j' f v' g i r ↦ ?_⟩
  have h := hs.2.2 (𝟙 _) g i r
  rwa [CategoryTheory.Functor.map_id] at h

/-- If the simplices of the space of the diagram at a parameter are simplices at that parameter,
the two spaces are isomorphic. -/
theorem nonempty_moritaSpace_iso_moritaUple (D : EnMonoidalQuasicategory.{u} n)
    (hD : D.diagram = F.obj j)
    (h : ∀ {v : MultiSimplex (n + 1)} {q : SimplexCategory}
      (s : NerveSection (moritaProjection v q) (F.obj j)),
      IsMoritaFamily ((Functor.const (Discrete PUnit.{1})).obj (F.obj j)) (j := ⟨⟨⟩⟩) s →
        IsMoritaFamily F s) :
    Nonempty ((Functor.curry.obj (moritaSpace F)).obj j ≅ D.moritaUple) := by
  obtain ⟨G, hq, hs⟩ := D
  obtain rfl : G = F.obj j := hD
  refine ⟨NatIso.ofComponents (fun v ↦ NatIso.ofComponents (fun q ↦
    { hom := ↾fun s ↦ ⟨s.1, s.2.toConst⟩
      inv := ↾fun s ↦ ⟨s.1, h s.1 s.2⟩ }) fun {q q'} g ↦ ?_) fun {v v'} g ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_
    exact congrArg (fun φ ↦ s.1.transport φ (𝟙 _) g.unop) (F.map_id _)
  · refine NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_)
    exact congrArg (fun φ ↦ s.1.transport φ g.unop (𝟙 _)) (F.map_id _)

end Canon
