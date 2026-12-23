import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Composite

/-!
# Substitution of oriented planar arc diagrams

Placing oriented planar arc diagrams into the holes of another whose strings of in and out symbols
agree with theirs gives one oriented planar arc diagram, which is their composite.
-/

namespace Canon.OrientedPlanarArcDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool} {s' : ∀ i j, Fin (k' i j) → Bool}

/-- The diagram got by placing `E i` into hole `i` of `D`: their one composite, all holes filled at
once and the new ones numbered hole by hole, in the order of the holes of `D` and then in their
own. -/
noncomputable def comp (D : OrientedPlanarArcDiagram s t)
    (E : ∀ i, OrientedPlanarArcDiagram (s' i) (s i)) :
    OrientedPlanarArcDiagram (k := ArcCode.compHoles k')
      (fun p => s' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) t :=
  Classical.choose (p := fun C => IsComposite C D E) (exists_isComposite D E)

theorem comp_isComposite (D : OrientedPlanarArcDiagram s t)
    (E : ∀ i, OrientedPlanarArcDiagram (s' i) (s i)) : IsComposite (D.comp E) D E :=
  Classical.choose_spec (exists_isComposite D E)

theorem IsComposite.eq_comp {C : OrientedPlanarArcDiagram (k := ArcCode.compHoles k')
      (fun p => s' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) t}
    {D : OrientedPlanarArcDiagram s t} {E : ∀ i, OrientedPlanarArcDiagram (s' i) (s i)}
    (h : IsComposite C D E) : C = D.comp E :=
  h.unique (comp_isComposite D E)

theorem toArcCode_comp (D : OrientedPlanarArcDiagram s t)
    (E : ∀ i, OrientedPlanarArcDiagram (s' i) (s i)) :
    (D.comp E).toArcCode = D.toArcCode.comp fun i => (E i).toArcCode :=
  (comp_isComposite D E).1

end Canon.OrientedPlanarArcDiagram
