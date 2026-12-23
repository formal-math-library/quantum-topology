import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.FactorPart
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.RightHom
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible

/-!
# Landing simplices on the fibres of slices

Over a vertex `w` the simplices of the slice over `v` landing in a part are the maps of chains
into the maps factoring through the part. So they model the fibre as soon as these parts model
the space of maps from `w` to `v`.

## Main results

* `Canon.coherentNerve.isWeakEquivalence_mappingSimplex_landing`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C]
  {v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}

/-- The fibre over a vertex is that of the forgetful map of the slice. -/
theorem mem_fibre_iff {m : SimplexCategoryᵒᵖ} (σ : (SSet.overVertex v).obj m) :
    σ ∈ (fibre v w).obj m ↔
      σ ∈ (SSet.vertexFibre (SSet.overVertex.forget v) (SSet.yonedaEquiv.symm w)).obj m := by
  have h : ∀ y : (Δ[0] : SSet.{u}).obj m, (SSet.yonedaEquiv.symm w).app m y =
      (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
        (SimplexCategory.const m.unop ⦋0⦌ 0).op w := fun y ↦ by
    rw [SSet.eq_of_stdSimplex_zero y
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0))]
    exact SSet.yonedaEquiv_symm_app_objEquiv_symm w _
  exact ⟨fun hσ ↦ ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0),
    (h _).trans (Eq.symm hσ)⟩, fun ⟨y, hy⟩ ↦ hy.symm.trans (h y)⟩

variable (v w) in
/-- The fibre of the forgetful map of the slice is the cube space of the space of maps. -/
noncomputable def vertexFibreIso :
    (SSet.vertexFibre (SSet.overVertex.forget v) (SSet.yonedaEquiv.symm w) : SSet.{u}) ≅
      cubeSpace (SSet.uliftFunctor.{u, 0}.obj (point w ⟶[SSet.{0}] point v)) :=
  let e : (SSet.vertexFibre (SSet.overVertex.forget v) (SSet.yonedaEquiv.symm w) : SSet.{u}) ≅
      (fibre v w : SSet.{u}) :=
    { hom :=
        { app := fun _ ↦ ↾fun z ↦ ⟨z.1, (mem_fibre_iff z.1).2 z.2⟩
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun _ ↦ ↾fun z ↦ ⟨z.1, (mem_fibre_iff z.1).1 z.2⟩
          naturality := fun _ _ _ ↦ rfl } }
  e ≪≫ fibreIso v w

/-- The simplices of the fibre landing in a part are the maps of chains into the maps factoring
through it. -/
theorem landing_preimage_vertexFibre (D : Sub (point v)) :
    (landing D).preimage
        (SSet.vertexFibre (SSet.overVertex.forget v) (SSet.yonedaEquiv.symm w)).ι =
      (cubePart (D.factorPart (point w)).uliftPart).preimage (vertexFibreIso v w).hom :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun z ↦ by
    refine Iff.trans (mem_landing_iff D ⟨z.1, (mem_fibre_iff z.1).2 z.2⟩) ?_
    exact ⟨fun h l T ↦ h l T, fun h l T ↦ h l T⟩)

variable [∀ X Y : C, SSet.KanComplex (X ⟶[SSet.{0}] Y)]

/-- The simplices of the slice landing in a monotone family of parts model the fibre over a vertex
if the maps factoring through the parts model the space of maps. -/
theorem isWeakEquivalence_mappingSimplex_landing
    (v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)) (T₀ : SSet.{0})
    (part : T₀ _⦋0⦌ → Sub (point v))
    (P : T₀ _⦋0⦌ → (point w ⟶[SSet.{0}] point v).Subcomplex)
    (hP : ∀ t L ψ, ψ ∈ (P t).obj L ↔ ∃ φ, compAt φ (constAt (part t).hom L) = ψ)
    (hmono : ∀ e : T₀ _⦋1⦌, P (T₀.δ 1 e) ≤ P (T₀.δ 0 e))
    (h : IsWeakEquivalence ((SSet.mappingSimplex P).ι ≫ snd T₀ _)) :
    IsWeakEquivalence ((SSet.mappingSimplex fun t : (SSet.uliftFunctor.{u, 0}.obj T₀) _⦋0⦌ ↦
      (landing (part t.down)).preimage
        (SSet.vertexFibre (SSet.overVertex.forget v) (SSet.yonedaEquiv.symm w)).ι).ι ≫
          snd _ _) := by
  obtain rfl : P = fun t ↦ (part t).factorPart (point w) :=
    funext fun t ↦ Subfunctor.ext (funext fun L ↦ Set.ext fun ψ ↦ hP t L ψ)
  rw [show (fun t : (SSet.uliftFunctor.{u, 0}.obj T₀) _⦋0⦌ ↦ (landing (part t.down)).preimage
      (SSet.vertexFibre (SSet.overVertex.forget v) (SSet.yonedaEquiv.symm w)).ι) =
      fun t ↦ (cubePart ((part t.down).factorPart (point w)).uliftPart).preimage
        (vertexFibreIso v w).hom from funext fun t ↦ landing_preimage_vertexFibre _]
  exact (SSet.mappingSimplex.isWeakEquivalence_snd_preimage_iff _ (vertexFibreIso v w)).2
    (isWeakEquivalence_snd_cubePart_factorPart part hmono h)

end Canon.coherentNerve
