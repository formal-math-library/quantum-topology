import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.Basepoint
import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.Lemmas.SSet.ConeSpaceInitial

/-!
# Kan complexes inside the coherent nerve of simplicial sets

The coherent nerve of the simplicial category of Kan complexes is isomorphic to the full
sub-simplicial set of the coherent nerve of simplicial sets spanned by the Kan complexes, so
the point is a final vertex of the latter.

## Main definitions and results

* `SpacesNerve.iso`: the isomorphism.
* `SpacesNerve.isHomTerminal_point`: the point is final.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet

noncomputable section

namespace SpacesNerve

/-- The full sub-simplicial set of the coherent nerve of simplicial sets spanned by Kan
complexes. -/
abbrev KanPart : (SimplicialNerve SSet.{u}).Subcomplex :=
  SSet.fullSubcomplex _ fun v ↦ KanComplex (v.obj ⟨⟨0⟩⟩)

/-- The inclusion of Kan complexes into simplicial sets, as a simplicial functor. -/
def incl : EnrichedFunctor SSet.{u}
    (ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) SSet.{u} where
  obj K := K.obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl

/-- The map to the Kan part that composes with the inclusion of Kan complexes. -/
def toKanPart : kanComplexNerve.{u} ⟶ (KanPart.{u} : SSet.{u + 1}) where
  app _ := ↾fun S ↦ ⟨S.comp SSet incl, fun _ ↦ (S.obj _).property⟩
  naturality _ _ _ := rfl

/-- A simplex of the Kan part takes values in Kan complexes. -/
theorem kanComplex_obj {d : SimplexCategoryᵒᵖ} (σ : (KanPart.{u} : SSet.{u + 1}).obj d)
    (i : ULift.{u} (Fin (d.unop.len + 1))) : KanComplex (σ.1.obj ⟨i⟩) :=
  σ.2 (SimplexCategory.const ⦋0⦌ d.unop i.down)

/-- A simplex of the Kan part as a simplex of the nerve of Kan complexes. -/
def ofKanPart {d : SimplexCategoryᵒᵖ} (σ : (KanPart.{u} : SSet.{u + 1}).obj d) :
    kanComplexNerve.{u}.obj d where
  obj i := ⟨σ.1.obj i, kanComplex_obj σ i.as⟩
  map i j := σ.1.map i j
  map_id i := σ.1.map_id i
  map_comp i j l := σ.1.map_comp i j l

/-- The two nerves of Kan complexes are isomorphic. -/
theorem isIso_toKanPart : IsIso toKanPart.{u} := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  have left : ∀ S : kanComplexNerve.{u}.obj d, ofKanPart (toKanPart.app d S) = S := fun S ↦
    EnrichedFunctor.ext _ (fun _ ↦ rfl) fun i j ↦
      (Category.comp_id _).trans (Category.comp_id (S.map i j))
  exact ⟨fun S S' h ↦ (left S).symm.trans ((congrArg ofKanPart h).trans (left S')),
    fun σ ↦ ⟨ofKanPart σ, Subtype.ext (EnrichedFunctor.ext _ (fun _ ↦ rfl) fun i j ↦
      (Category.comp_id _).trans (Category.comp_id (σ.1.map i j)))⟩⟩

/-- The isomorphism between the two nerves of Kan complexes. -/
def iso : kanComplexNerve.{u} ≅ (KanPart.{u} : SSet.{u + 1}) :=
  have := isIso_toKanPart.{u}
  asIso toKanPart

/-- The point, as a vertex of the Kan part. -/
def point : (KanPart.{u} : SSet.{u + 1}) _⦋0⦌ :=
  iso.hom.app _ kanComplexNerve.point

/-- The point is a final vertex of the Kan part. -/
theorem isHomTerminal_point : IsHomTerminal (KanPart.{u} : SSet.{u + 1}) point :=
  (isHomTerminal_iff_of_iso iso _).2 isHomTerminal_pt

end SpacesNerve

end
