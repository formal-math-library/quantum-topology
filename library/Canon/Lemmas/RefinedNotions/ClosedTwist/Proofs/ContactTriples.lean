/-
Two-handles that carry contact classes, for contact diagrams with generic paths.
-/
import Canon.HeegaardFloer.ContactClass.Proofs
import Canon.Lemmas.RefinedNotions.ClosedTwist.DualOrientation
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ContactTheory
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BookValue

/-!
# Contact diagrams of a two-handle

When a surgery carries one contact class to another, some triple of its two-handle does so for two
contact diagrams with generic paths, in the `Spin^c` structures of the contact forms.

## Main results

* `RefinedNotions.CarriesContactClass.exists_contactDiagram`: the two contact diagrams.
-/

open FloerAnalysis HeegaardFloer Manifold3 StatementNotions FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold

namespace RefinedNotions

open OpenBookClass

variable {X X' : BasedThreeManifold} {C : Knot.Link (𝓡 3) X'.carrier 1} {T : Knot.Tube C}
  {s : (reversed X).SpinClass} {s' : (reversed X').SpinClass}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {α' : (x : X'.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The structure of a contact diagram is that of the contact form. -/
theorem isContactSpinClass_of_contactDiagram (D : ContactDiagram X α s) :
    IsContactSpinClass X.orientation α s := by
  obtain ⟨-, -, -, ⟨-, -, -, ⟨-, -, A, -, hA, h0, -⟩, -⟩, -⟩ := D.isContactDiagram
  exact (nonempty_contactDiagram_iff (h0 ▸ hA 0)).1 ⟨D⟩

/-- A distinguished generator belongs to the structure of the contact form. -/
theorem mem_spinGenerators_of_isContactDiagram (hs : IsContactSpinClass X.orientation α s)
    {n : FloerVertex (reversed X) .hat s} {x : n.diagram.Generator}
    (hx : IsContactDiagram X.orientation α n.diagram x) : x ∈ n.diagram.spinGenerators s := by
  obtain ⟨D⟩ := (nonempty_contactDiagram_iff hs.1).2 hs
  exact (keepsClasses_of_isContactDiagram hs.1 D.isContactDiagram hx D.generator.2).1

/-- **Contact diagrams with generic paths** whose classes a two-handle carries to each other. -/
theorem CarriesContactClass.exists_contactDiagram {E : DualTube X' X T}
    (h : CarriesContactClass E α α') (hw : X'.basepoint ∉ T.closedTube)
    (hs : IsContactSpinClass X.orientation α s) (hs' : IsContactSpinClass X'.orientation α' s') :
    ∃ (Z : BasedCobordism X' X) (c : X'.carrier × unitInterval → Z.bordism.carrier)
      (hZ : Z.IsTwoHandle T c) (D : ContactDiagram X α s) (D' : ContactDiagram X' α' s')
      (σ : TurnedTwoHandleTriple hZ D.vertex.diagram D.vertex.path D'.vertex.diagram
        D'.vertex.path), (∀ y, E.toBase y ∉ T.closedTube → Z.bordism.outEnd y = c (E.toBase y, 1)) ∧
        CarriesClass σ D.generator.1 D'.generator.1 := by
  obtain ⟨D, x, D', y, hd, hd', hx, hy, hb, hb', O, hO, O', hO', h⟩ := h
  obtain ⟨n, rfl⟩ := exists_vertex_eq hx hb s
  obtain ⟨n', rfl⟩ := exists_vertex_eq hy hb' s'
  obtain ⟨J, hJ, hg⟩ := exists_mem_of_holdsForGenericPath hd
    (FurtherNotions.GenericPaths.holdsForGenericPath_mem _) hO
  obtain ⟨J', hJ', hg'⟩ := exists_mem_of_holdsForGenericPath hd'
    (FurtherNotions.GenericPaths.holdsForGenericPath_mem _) hO'
  obtain ⟨Z, c, hZ, hE⟩ := ClosedTwist.exists_isTwoHandle E hw
  obtain ⟨σ, hσ⟩ := h J hJ J' hJ' (FloerTheory.GenericPaths.isRegular_of_mem hd hg)
    (FloerTheory.GenericPaths.isRegular_of_mem hd' hg') hZ hE
  exact ⟨_, _, _, ⟨{ n with path := J, mem_generic := hg },
    ⟨x, mem_spinGenerators_of_isContactDiagram hs hx⟩, hx⟩,
    ⟨{ n' with path := J', mem_generic := hg' },
      ⟨y, mem_spinGenerators_of_isContactDiagram hs' hy⟩, hy⟩, σ, hE, hσ⟩

end RefinedNotions

