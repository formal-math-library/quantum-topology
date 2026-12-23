import Canon.Lemmas.NormalSurfaces.Decide.Components
import Canon.Lemmas.Topology.TetrahedralGluing.MoveSequences
import Canon.Lemmas.Topology.TetrahedralGluing.Patch
import Canon.Published3.Triangulation.GluingComponent

/-!
# Components of a gluing of tetrahedra

A proof obtains the component of a tetrahedron in a gluing of finitely many tetrahedra by crushing
all other tetrahedra away, and numbers its tetrahedra. Up to this numbering it is the official
component.

## Main results

* `Published3.Links.GluingComponent.mem_componentTetrahedra_iff`: the tetrahedra.
* `Published3.Links.GluingComponent.reindex_componentGluing`: the gluings.
-/

open NormalSurfaces TetrahedralGluing

namespace Published3.Links.GluingComponent

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) (r : Fin n)

/-- A tetrahedron lies in the component of another exactly when no labelling that agrees on glued
faces tells the two apart. -/
theorem mem_componentTetrahedra_iff {t : Fin n} :
    t ∈ componentTetrahedra g r ↔ InComponent g r t := by
  classical
  constructor
  · intro h s hs
    induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨a, rfl⟩ := h
      exact (hs _).trans ih
  · intro h
    have hs : ∀ f : Fin n × Fin 4,
        f.1 ∈ componentTetrahedra g r → (g.partner f).1 ∈ componentTetrahedra g r :=
      fun f hf => hf.tail ⟨f.2, rfl⟩
    have := h (fun t => if t ∈ componentTetrahedra g r then 1 else 0) fun f =>
      if_congr ⟨fun hf => g.partner_partner f ▸ hs _ hf, hs f⟩ rfl rfl
    by_contra ht
    simp [ht, show r ∈ componentTetrahedra g r from .refl] at this

/-- The numbering of the tetrahedra of a component. -/
noncomputable def numbering : Fin (componentCard g r) ≃ componentTetrahedra g r :=
  Equiv.ofBijective (fun i => ⟨componentEmb g r i,
      (mem_componentTetrahedra_iff g r).2 (inComponent_componentEmb g r i)⟩)
    ⟨fun _ _ h => componentEmb_injective g r (Subtype.mk.inj h), fun t =>
      (exists_componentEmb_eq g ((mem_componentTetrahedra_iff g r).1 t.2)).imp
        fun _ h => Subtype.ext h⟩

/-- **The components agree**: the component that is computed by crushing is the official one, up to
the numbering of its tetrahedra. -/
theorem reindex_componentGluing :
    (componentGluing g r).reindex (numbering g r) = gluingComponent g r := by
  have key : ∀ i a, ((componentGluing g r).reindex (numbering g r)).partner (numbering g r i, a) =
      (gluingComponent g r).partner (numbering g r i, a) ∧
        ((componentGluing g r).reindex (numbering g r)).vertexMap (numbering g r i, a) =
          (gluingComponent g r).vertexMap (numbering g r i, a) := fun i a => by
    obtain ⟨h₁, h₂⟩ := componentGluing_partner g r i a
    simp only [reindex, Equiv.symm_apply_apply]
    exact ⟨Prod.ext (Subtype.ext (Prod.ext_iff.1 h₁).1) (Prod.ext_iff.1 h₁).2, h₂⟩
  refine Patch.gluing_ext (fun f => ?_) fun f => ?_
  · obtain ⟨i, hi⟩ := (numbering g r).surjective f.1
    simpa only [hi] using (key i f.2).1
  · obtain ⟨i, hi⟩ := (numbering g r).surjective f.1
    simpa only [hi] using (key i f.2).2

end Published3.Links.GluingComponent
